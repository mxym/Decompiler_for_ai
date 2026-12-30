"""Construct mixed-view tests from the public session grammar."""


def session_row(view, operands):
    return view + ("" if view.endswith(":") else " ") + operands


def view_args(view, address):
    """Return argv for the same view as a session row."""
    verb, _, modifier = view.partition(" ")
    if modifier.endswith(":"):
        return (f"--{verb}={modifier}{address}",)
    args = (f"--{verb}={address}",)
    return args + (f"--{modifier}",) if modifier else args
