Rough theory of private dependencies
====================================

I want a "monotonic" theory --- only equality constraints and version satisfaction.
Releasing new packages does not invalidate existing solutions.
Relaxing version bounds does not invalidate solutions.
All coherence conditions should be local, with global coherence in the all-public case a lemma, not a definition.

It turns out that deriving this over arbitrary packages made me want to write some gnarly https://ncatlab.org/nlab/show/inductive-inductive+type, which is not allowed.
So I let the LLM do an ugly workaround; that's a bummer.
I was hoping for all the propositions to be human-readable.
