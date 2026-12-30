# Material-aware machining review

Open **Material-aware machining review** from the Examples menu. This
independent asymmetric notebook shows a plain earlier cut, an explicitly
sampled later strategy, and a material-evidence report. The fidget cube's
**Ideal swept-volume timeline** also includes an optional material strategy;
its default finish is unchanged.

Strategies are ordinary functions of immutable preceding stock. A
positive witness is a sampled point strictly inside the represented
candidate cutter sweep that remains inside the preceding ideal stock.
The author chooses either all candidate rows or only whole rows with a
positive witness. Rows remain disconnected and in their original order.
A batch belongs to the exact preceding stock, including initial field,
ordered stages, cutter and path bits, and row boundaries.

No positive sample is **not** proof that a whole sweep is empty; thin
material may be missed. These are ideal geometry review and strategy
composition, not tool-holder collision checks, controller trajectories,
or machine-safe machining instructions. Keep all rows when conservative
coverage is required. Actual machining still needs independent setup,
tooling, motion, and physical verification.

Ctrl/Cmd-click a producer link in the operation group list to inspect the
authored expression; Back returns to the previous review context. A
focused leaf does not yet expose its own source glyph; navigate to its
parent and use the corresponding leaf row.
