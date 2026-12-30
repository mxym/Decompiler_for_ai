cmake_minimum_required(VERSION 3.20)
project(Decompiler_for_AI VERSION 0.4.0 LANGUAGES C CXX)
if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR AND NOT CMAKE_BUILD_TYPE AND NOT CMAKE_CONFIGURATION_TYPES)
    set(CMAKE_BUILD_TYPE Release CACHE STRING "Build type" FORCE)
endif()
set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
if(MSVC)
    if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR AND NOT DEFINED CMAKE_MSVC_RUNTIME_LIBRARY)
        set(CMAKE_MSVC_RUNTIME_LIBRARY "MultiThreaded$<$<CONFIG:Debug>:Debug>")
    endif()
    add_compile_options(/utf-8)
endif()
if(WIN32)
    add_compile_definitions(NOMINMAX WIN32_LEAN_AND_MEAN)
endif()

add_library(dfa_vendors STATIC
    third_party/abseil/demangle.cc
    third_party/zydis/Zydis.c
    third_party/miniz/miniz.c
    third_party/miniz/miniz_tdef.c
    third_party/miniz/miniz_tinfl.c
    src/core/crc32.cpp)
set_source_files_properties(third_party/miniz/miniz.c PROPERTIES COMPILE_DEFINITIONS USE_EXTERNAL_MZCRC)
target_compile_definitions(dfa_vendors PUBLIC ZYDIS_STATIC_BUILD=1 ZYAN_STATIC_BUILD=1)
target_include_directories(dfa_vendors SYSTEM PUBLIC third_party/zydis third_party/miniz third_party/abseil)

set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS src/core/analysis.cl)
file(READ "${CMAKE_CURRENT_SOURCE_DIR}/src/core/analysis.cl" DFA_CL_SOURCE)
configure_file(cmake/gpu_source.hpp.in generated/gpu_source.hpp @ONLY)
add_library(dfa_core STATIC
    src/core/gpu_device.cpp
    src/core/session_search.cpp
    src/core/native_flow.cpp
    src/core/cfg/transfer_coverage.cpp
    src/core/native_function_cfg.cpp
    src/core/native_micro_ir.cpp
    src/core/native_register_ssa.cpp
    src/core/native_exception.cpp
    src/core/mapped_file.cpp
    src/core/native_cache.cpp
    src/core/native_catalog.cpp
    src/core/lifecycle_roots.cpp
    src/core/display/rust_symbol.cpp
    src/core/display/native_display.cpp
    src/core/display/compiler_noise.cpp
    src/core/discovery/catalog_discovery.cpp
    src/core/native_apx.cpp
    src/core/native_call.cpp
    src/core/native_call_inputs.cpp
    src/core/native_winapi.cpp
    src/core/native_call_peers.cpp
    src/core/native_stack_calls.cpp
    src/core/native_sysv.cpp
    src/core/native_register_calls.cpp
    src/core/native_stack_reads.cpp
    src/core/native_call_path.cpp
    src/core/native_callsite.cpp
    src/core/native_constant.cpp
    src/core/native_known_query.cpp
    src/core/native_cppname.cpp
    src/core/native_frame.cpp
    src/core/native_decompile.cpp
    src/core/native_debug.cpp
    src/core/native_elf.cpp
    src/core/native_elf_relocations.cpp
    src/core/native_elf_exception.cpp
    src/core/native_elf_exit.cpp
    src/core/native_elf_split.cpp
    src/core/native_go.cpp
    src/core/native_go_stack.cpp
    src/core/native_coff.cpp
    src/core/native_symbols.cpp
    src/core/native_unwind.cpp
    src/core/native_data.cpp
    src/core/native_function.cpp
    src/core/native_sources.cpp
    src/core/native_function_transfers.cpp
    src/core/native_target_page.cpp
    src/core/native_callback_writes.cpp
    src/core/native_dispatch_targets.cpp
    src/core/native_receiver_path.cpp
    src/core/native_factory.cpp
    src/core/native_regions.cpp
    src/core/native_cold.cpp
    src/core/native_rejoin.cpp
    src/core/native_schedule.cpp
    src/core/native_cycle_regions.cpp
    src/core/native_series.cpp
    src/core/native_return.cpp
    src/core/native_import.cpp
    src/core/native_layout.cpp
    src/core/native_leaf.cpp
    src/core/native_scalar_ssa.cpp
    src/core/native_local.cpp
    src/core/native_macho.cpp
    src/core/native_noreturn.cpp
    src/core/native_pdb.cpp
    src/core/native_project.cpp
    src/core/native_query.cpp
    src/core/native_refs.cpp
    src/core/native_stride.cpp
    src/core/native_use.cpp
    src/core/native_string_refs.cpp
    src/core/native_integer_select.cpp
    src/core/native_flag_branch.cpp
    src/core/native_state_dispatch.cpp
    src/core/native_switch.cpp
    src/core/native_switch_cases.cpp
    src/core/native_key_chains.cpp
    src/core/native_resume.cpp
    src/core/native_switch_bounds.cpp
    src/core/native_xmm.cpp
    src/core/native_xref_index.cpp
    src/core/native_xref_archive.cpp
    src/core/native_xref_ahead.cpp
    src/core/native_pointer_returns.cpp
    src/core/native_xref_flow.cpp
    src/core/native_byte_dispatch.cpp
    src/core/native_xref_replay.cpp
    src/core/native_xref_sources.cpp
    src/core/native_xref_scratch.cpp
    src/core/native_xref_visited.cpp
    src/core/pe_layout.cpp
    src/core/minidump.cpp
    src/core/dump_writer.cpp
    src/core/preflight.cpp
    src/core/v8_code_cache.cpp
    src/core/search.cpp
    src/core/search_avx2.cpp
    src/core/sha256.cpp
)
add_library(dfa::core ALIAS dfa_core)
find_package(Threads REQUIRED)
target_include_directories(dfa_core PUBLIC include PRIVATE src/core third_party/opencl "${CMAKE_CURRENT_BINARY_DIR}/generated")
target_link_libraries(dfa_core PRIVATE dfa_vendors Threads::Threads ${CMAKE_DL_LIBS})
target_compile_features(dfa_core PUBLIC cxx_std_20)
if(MSVC AND CMAKE_CXX_COMPILER_ARCHITECTURE_ID STREQUAL "x64")
    set_source_files_properties(src/core/search_avx2.cpp PROPERTIES COMPILE_OPTIONS /arch:AVX2)
endif()

add_executable(dfa src/main.cpp src/header_cli.cpp)
target_link_libraries(dfa PRIVATE dfa_core)
target_include_directories(dfa PRIVATE src/core)
target_link_libraries(dfa PRIVATE dfa_vendors)
target_compile_definitions(dfa PRIVATE DFA_VERSION="${PROJECT_VERSION}")
if(WIN32)
    target_link_libraries(dfa PRIVATE shell32)
endif()
if(MINGW)
    target_link_options(dfa PRIVATE -static)
endif()

if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)
    include(CTest)
endif()
if(BUILD_TESTING AND CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)
    add_executable(dfa_xref_unit tests/native_xref_step_unit.cpp tests/native_xref_visited_unit.cpp
                                 tests/native_xref_merge_unit.cpp)
    target_include_directories(dfa_xref_unit PRIVATE src/core)
    target_link_libraries(dfa_xref_unit PRIVATE dfa_core dfa_vendors)
    if(MINGW)
        target_link_options(dfa_xref_unit PRIVATE -static)
    endif()
    add_test(NAME xref_unit COMMAND dfa_xref_unit)
    add_executable(dfa_decode_unit tests/zydis_visible_unit.cpp)
    target_include_directories(dfa_decode_unit PRIVATE src/core)
    target_link_libraries(dfa_decode_unit PRIVATE dfa_vendors)
    if(MINGW)
        target_link_options(dfa_decode_unit PRIVATE -static)
    endif()
    add_test(NAME decode_unit COMMAND dfa_decode_unit)
    add_executable(dfa_cfg_order_unit tests/native_cfg_order_unit.cpp)
    target_include_directories(dfa_cfg_order_unit PRIVATE src/core)
    target_link_libraries(dfa_cfg_order_unit PRIVATE dfa_core dfa_vendors)
    if(MINGW)
        target_link_options(dfa_cfg_order_unit PRIVATE -static)
    endif()
    add_test(NAME cfg_order_unit COMMAND dfa_cfg_order_unit)
    add_executable(dfa_rich_cycle_unit tests/native_rich_cycle_unit.cpp)
    target_include_directories(dfa_rich_cycle_unit PRIVATE src/core)
    target_link_libraries(dfa_rich_cycle_unit PRIVATE dfa_core dfa_vendors)
    if(MINGW)
        target_link_options(dfa_rich_cycle_unit PRIVATE -static)
    endif()
    add_test(NAME rich_cycle_unit COMMAND dfa_rich_cycle_unit)
    add_executable(dfa_gpu_decode_unit tests/gpu_decode_unit.cpp)
    target_include_directories(dfa_gpu_decode_unit PRIVATE src/core third_party/opencl)
    target_link_libraries(dfa_gpu_decode_unit PRIVATE dfa_core dfa_vendors)
    if(MINGW)
        target_link_options(dfa_gpu_decode_unit PRIVATE -static)
    endif()
    add_test(NAME gpu_decode_unit COMMAND dfa_gpu_decode_unit)
    set_tests_properties(gpu_decode_unit PROPERTIES SKIP_RETURN_CODE 77)
    add_executable(dfa_search_blocks_unit tests/search_blocks_unit.cpp)
    target_include_directories(dfa_search_blocks_unit PRIVATE src/core)
    target_link_libraries(dfa_search_blocks_unit PRIVATE dfa_core dfa_vendors)
    if(MINGW)
        target_link_options(dfa_search_blocks_unit PRIVATE -static)
    endif()
    add_test(NAME search_blocks_unit COMMAND dfa_search_blocks_unit)
    if(WIN32)
        add_executable(dfa_search_disk_unit tests/search_disk_unit.cpp)
        target_include_directories(dfa_search_disk_unit PRIVATE src/core third_party/opencl)
        target_link_libraries(dfa_search_disk_unit PRIVATE dfa_core dfa_vendors)
        if(MINGW)
            target_link_options(dfa_search_disk_unit PRIVATE -static)
        endif()
        add_test(NAME search_disk_unit COMMAND dfa_search_disk_unit test-search-io)
        add_executable(dfa_current_image_unit tests/current_image_unit.cpp)
        target_link_libraries(dfa_current_image_unit PRIVATE dfa_core)
        if(MINGW)
            target_link_options(dfa_current_image_unit PRIVATE -static)
        endif()
        add_test(NAME current_image_unit COMMAND dfa_current_image_unit current-image-test.dmp)
    endif()
    find_package(Python3 3.10 QUIET COMPONENTS Interpreter)
    if(Python3_Interpreter_FOUND)
        foreach(suite native_query native_apx runtime_image evidence_views search_ranges standalone native_elf native_elf_exits native_elf_split native_macho
                      native_project native_debug native_fields native_large_fields native_pdb native_coff native_go native_callsite native_call_inputs native_stack_calls native_register_calls native_stride
                      native_alternatives native_paths native_rejoin native_dispatch native_state_dispatch native_integer_select native_flag_branch native_predicates native_loaded_conditions
                      native_frame native_spills native_returns native_exit native_notes native_sources
                      native_slots native_stack_inputs native_object_transfers native_scalar_ssa native_integer_division native_outline native_switch_forms native_switch_matrix native_switch_closure native_resume native_export_loop native_export_xref native_seh sys_core_eh sys_core_abi sys_sysv_paths sys_core_debug sys_core_flow sys_core_dataflow sys_infra_cli e0_trust e0_contract e1_display_discovery sys_infra_cache sys_infra_strings sys_infra_formats sys_infra_search sys_switch sys_key_chains sys_cycles sys_elf sys_catalog sys_simd sys_float_order sys_guard_call sys_call_groups sys_submissions sys_cleanup_exit sys_import_setup sys_slices sys_series sys_target_page sys_class_views sys_library_views native_throw_flow native_flow_values native_origin_joins native_origin_slots native_transfer_paths native_dispatch_targets d_flow_cfg d_abi d_call_definitions d_stack_evidence d_flow_ssa d_flow_facts d_flow_flags d_flow_memory d_flow_float d_flow_dispatch)
            add_test(NAME ${suite} COMMAND "${Python3_EXECUTABLE}" -B -X utf8
                     "${CMAKE_CURRENT_SOURCE_DIR}/tests/test_${suite}.py" $<TARGET_FILE:dfa>)
        endforeach()
        foreach(accelerator off on)
            add_test(NAME analysis_gpu_${accelerator} COMMAND "${Python3_EXECUTABLE}" -B -X utf8
                     "${CMAKE_CURRENT_SOURCE_DIR}/tests/test_gpu_queries.py" $<TARGET_FILE:dfa> ${accelerator})
        endforeach()
        set_tests_properties(analysis_gpu_on PROPERTIES SKIP_RETURN_CODE 77)
    endif()
endif()
if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)
    include(GNUInstallDirs)
    install(TARGETS dfa RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR})
    install(FILES README.md LICENSE NOTICE THIRD_PARTY_NOTICES.md DESTINATION ${CMAKE_INSTALL_DATADIR}/dfa)
    install(FILES docs/CLI.md DESTINATION ${CMAKE_INSTALL_DATADIR}/dfa/docs)
    install(DIRECTORY LICENSES DESTINATION ${CMAKE_INSTALL_DATADIR}/dfa)
endif()
