import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s16357 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9076861023945032040484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 134702322573477) (lf 778327) (lf 819749701120606252)) (node (lf 3020005387) (lf 565315) (lf 1071986469458493610) (lf 7527055302971760164908)) (node (lf 1826967) (lf 8560262138234951729288) (lf 7986667575) (lf 918834385984782390)) (node (lf 24741897609229) (lf 1761367) (lf 3522881) (lf 9076770936559321677832))) (node (node (node (lf 2483134469) (lf 1098992670099800112) (lf 2483134469) (lf 2483134469)) (lf 135802102669491) (lf 8929278100447367282850) (lf 95663954444323)) (node (lf 3288440841) (lf 8412670172896167502018) (lf 15906480301) (lf 954857684640202796)) (node (lf 11611185285) (lf 114912724082885) (lf 1999084) (lf 6443089984)) (node (lf 1062946280693907620) (lf 135804653068487) (lf 3457359) (lf 936838891976294414))) (node (node (node (lf 2617319431) (lf 1108004267937939544) (lf 2617319431) (lf 2617319431)) (lf 12416630964) (lf 16443547813) (lf 900819985864613942)) (node (lf 12147925139) (lf 8486466154191170060422) (lf 1958065) (lf 918829986595995694)) (node (lf 127005875364007) (lf 14027423944) (lf 3457297) (lf 972885277557686299)) (node (lf 8781505959783715651750) (lf 6510288981) (lf 3539297) (lf 1062963871201722388))) (node (node (node (lf 7305658333200028598407) (lf 9076861052532334362712) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1564735) (lf 16577781959) (lf 13087014976)) (node (lf 118209782145171) (lf 110514274869385) (lf 2007157) (lf 954862082686713908)) (node (lf 828759099600830600) (lf 102762974726248130400632852) (lf 3391789) (lf 114361558433800)) (node (lf 12282405043) (lf 778315) (lf 3424633) (lf 7969786163542802956324)))) (node (node (node (node (lf 1335429) (lf 882806693846089776) (lf 1335429) (lf 1335429)) (lf 134702322458773) (lf 1585320401457348696) (lf 107213926957100)) (node (lf 11610988677) (lf 1614019) (lf 1639370194860933196) (lf 7527082324569524437036)) (node (lf 303139) (lf 5302231115) (lf 135805928259766) (lf 963870382258569270)) (node (lf 33538124849165) (lf 65426780905495) (lf 3293509) (lf 936838891842076684))) (node (node (node (lf 4630814725) (lf 9076770958549554233392) (lf 4630814725) (lf 4630814725)) (lf 135802102669479) (lf 7047258181) (lf 98960543318068)) (node (lf 149536802717704) (lf 8412670172895966150788) (lf 1957999) (lf 954857684640317484)) (node (lf 8412526040113556504708) (lf 114912724033677) (lf 210014103650366) (lf 109957605867592)) (node (lf 1433647) (lf 9076798002144061571222) (lf 3424599) (lf 114361558482958))) (node (node (node (lf 4764852231) (lf 8560181070686570725444) (lf 4764852231) (lf 4764852231)) (lf 516139) (lf 7986815079) (lf 109955995164736)) (node (lf 14295408773) (lf 57729259987013) (lf 1941681) (lf 95663954591790)) (node (lf 11208532105) (lf 14430150867) (lf 3375385) (lf 7969633025762309292040)) (node (lf 8781505959233624260750) (lf 6510288969) (lf 3178857) (lf 936838892513165334))) (node (node (lf 598025) (lf 4228309039) (lf 1908841) (lf 112156629106755)) (node (lf 963870385950048390) (lf 128107668906183) (lf 16443662549) (lf 918833286473154612)) (node (lf 1044936280432230536) (lf 134704738771155) (lf 3391797) (lf 7305793433487435923464)) (node (lf 16308953267) (lf 1827027) (lf 3187075) (lf 9076590807967389319204)))) (node (node (node (node (lf 1335431) (lf 1044936280431722544) (lf 1335431) (lf 1335431)) (lf 1098977826827436180) (lf 193520556802136) (lf 107213927219244)) (node (lf 1171471) (lf 1613893) (lf 15906726061) (lf 810742497369554988)) (node (lf 1400995) (lf 15772246155) (lf 7986913385) (lf 963880277192015936)) (node (lf 90673421184014633310388236) (lf 119311441748119) (lf 3293511) (lf 7969786150348663422988))) (node (node (node (lf 13221568645) (lf 972885284000301124) (lf 13221568645) (lf 13221568645)) (lf 135801968320663) (lf 6778560549) (lf 954862082686738484)) (node (lf 12013707411) (lf 98531217821732469624815622) (lf 7449731119) (lf 6715425586424339398702)) (node (lf 10847144912192639614982) (lf 1062962225558880396) (lf 3195139) (lf 963882476886474828)) (node (lf 61026049777679) (lf 1777753) (lf 3440987) (lf 6493929535256949604372))) (node (node (node (lf 10134560903) (lf 9076861041537218084932) (lf 10134560903) (lf 10134560903)) (lf 11584834534455200006170) (lf 7986798663) (lf 5235040320)) (node (lf 3691175955) (lf 57729259986953) (lf 1712305) (lf 954858784957300782)) (node (lf 12416508041) (lf 14430134419) (lf 3178789) (lf 6493992579054663139336)) (node (lf 4362477615) (lf 119311374647496) (lf 3178861) (lf 1107986673470193686))) (node (node (lf 9597722763) (lf 1564855) (lf 1908965) (lf 13087014990)) (node (lf 5972860937) (lf 114912455598217) (lf 16443416757) (lf 900819985864589366)) (node (lf 3020251147) (lf 134704738771141) (lf 3391803) (lf 936857583271591944)) (node (lf 64324987412517) (lf 6510321749) (lf 3383707) (lf 972891879727890468)))) (node (node (node (node (lf 872488965) (lf 7969876242132420296752) (lf 872488965) (lf 872488965)) (lf 11437512784544503578662) (lf 1925351) (lf 95662008434734)) (node (lf 95667109314694) (lf 97926681115941660810297348) (lf 15906676941) (lf 7896026213243641315372)) (node (lf 55528894341157) (lf 12249124504285601153092) (lf 206716105818200) (lf 963882476215304256)) (node (lf 97318390292621) (lf 135804250415303) (lf 3539273) (lf 7969885229540465754124))) (node (node (node (lf 13221666949) (lf 118761215950936) (lf 13221666949) (lf 13221666949)) (lf 9076626847213796245654) (lf 16443613413) (lf 100059853537315)) (node (lf 14161436819) (lf 127008023044231) (lf 16040960209) (lf 810743596881182766)) (node (lf 12282290311) (lf 12322920488879339946054) (lf 3449251) (lf 747674506507804684)) (node (lf 131403519221903) (lf 6510288983) (lf 3440993) (lf 936845489448812564))) (node (node (node (lf 11208351879) (lf 8707836089169320017990) (lf 11208351879) (lf 11208351879)) (lf 12752142506) (lf 15638257863) (lf 117653516083264)) (node (lf 47832446984211) (lf 57730333745161) (lf 16443662547) (lf 819754094670823476)) (node (lf 12416491657) (lf 48933972254741) (lf 3211559) (lf 936845488643506184)) (node (lf 1450159) (lf 778333) (lf 3482023) (lf 828759099465662500))) (node (node (lf 13624270987) (lf 175926223028284) (lf 16040960235) (lf 117660831187030)) (node (lf 1220749) (lf 119311039013001) (lf 974951) (lf 963870381587300406)) (node (lf 11745452171) (lf 1098997070630109380) (lf 3408193) (lf 1044949471886901256)) (node (lf 11363716796102272647188) (lf 6510338135) (lf 3506559) (lf 1098992669294493732))))) (node (node (node (node (node (lf 1106053) (lf 8707655927592038826022) (lf 1106053) (lf 1106053)) (lf 134702322573461) (lf 778319) (lf 878301994438541356)) (node (lf 5167751181) (lf 581699) (lf 1941613) (lf 7895990184446622285868)) (node (lf 1564815) (lf 8560262142083443769480) (lf 135805995245751) (lf 954863182198456374)) (node (lf 26941055082509) (lf 65426915254343) (lf 3547567) (lf 9076861008551869251592))) (node (node (node (lf 4630618117) (lf 1107999869354557488) (lf 4630618117) (lf 4630618117)) (lf 105015777091751) (lf 1876069) (lf 95668451147822)) (node (lf 1225005487863463944) (lf 7822338331541218279556) (lf 15906676941) (lf 963864884029161516)) (node (lf 15369347237) (lf 114912724082829) (lf 210014640652382) (lf 963886874261880896)) (node (lf 1062946280693907596) (lf 135804116066455) (lf 3391829) (lf 828759097989267470))) (node (node (node (lf 4764803079) (lf 1108015263054217324) (lf 4764803079) (lf 4764803079)) (lf 516157) (lf 15369543845) (lf 954863187500105782)) (node (lf 14295408787) (lf 1035945575395639430) (lf 16040730801) (lf 95662746632238)) (node (lf 127005338427527) (lf 1728595) (lf 3490065) (lf 1108015258624950299)) (node (lf 8781442908838841073806) (lf 5973385289) (lf 3162467) (lf 1098992668220751892))) (node (node (node (lf 1122313) (lf 9076861061328427384936) (lf 1122313) (lf 1122313)) (lf 4362592311) (lf 16577781927) (lf 109957605818435)) (node (lf 12282159239) (lf 119311039013063) (lf 7852679221) (lf 963869282075672628)) (node (lf 1044936280432230564) (lf 102762974708232082422267924) (lf 3359023) (lf 972878683709308936)) (node (lf 12148170899) (lf 778267) (lf 3449251) (lf 8560081973902582349860)))) (node (node (node (node (lf 1597573) (lf 891813893100847152) (lf 1597573) (lf 1597573)) (lf 828761849185206420) (lf 1585320401457348696) (lf 954857689941966892)) (node (lf 13758472325) (lf 1630403) (lf 1639370194860933164) (lf 810742496161595436)) (node (lf 319523) (lf 7181279307) (lf 135805928128694) (lf 918844280247222336)) (node (lf 59926403915789) (lf 103367511432038939215151174) (lf 3342661) (lf 7969732107153134878732))) (node (node (node (lf 9463472261) (lf 9076861030542101807152) (lf 9463472261) (lf 9463472261)) (lf 135802102669463) (lf 7047258149) (lf 900818886352986164)) (node (lf 149536802701320) (lf 1630279) (lf 7449960527) (lf 94564443078700)) (node (lf 1368103) (lf 130305886822541) (lf 1720439936224313406) (lf 954873078608461896)) (node (lf 26941189316623) (lf 9076770979996205891734) (lf 3490135) (lf 972878684111962126))) (node (node (node (lf 2617434119) (lf 972891881875374148) (lf 2617434119) (lf 2617434119)) (lf 516123) (lf 7047274567) (lf 112155286855744)) (node (lf 14295670933) (lf 40136939708425) (lf 15906513073) (lf 900815589428756526)) (node (lf 15637733541) (lf 16309199059) (lf 3408153) (lf 6493920521460625080328)) (node (lf 1450033) (lf 794713) (lf 3211625) (lf 828759098526138390))) (node (node (lf 13490004103) (lf 516151) (lf 1621353597059760200) (lf 116553870327875)) (node (lf 1543675913) (lf 119310502125705) (lf 16443662517) (lf 98962489589812)) (node (lf 1044936280432214152) (lf 134704470319301) (lf 3359031) (lf 936856483759947784)) (node (lf 16308920467) (lf 1827019) (lf 3219847) (lf 114361558663204)))) (node (node (node (node (lf 1204363) (lf 1062950678941237296) (lf 1204363) (lf 1204363)) (lf 1098979476296204436) (lf 106994141370981130044981282) (lf 878300895061114926)) (node (lf 5301985295) (lf 46734412161093) (lf 15906726093) (lf 819749694476828716)) (node (lf 1466531) (lf 1053954476615417994) (lf 7986913369) (lf 109957605818432)) (node (lf 90673421238059478307651596) (lf 122610110881991) (lf 3342663) (lf 114361558466572))) (node (node (node (lf 11074117765) (lf 1044942878038360132) (lf 11074117765) (lf 11074117765)) (lf 7010591510958326464662) (lf 15906709733) (lf 963869282075697204)) (node (lf 14161191059) (lf 127008023060679) (lf 16040943791) (lf 810743594733699118)) (node (lf 12282355879) (lf 1062963875027648652) (lf 3219847) (lf 116554675683406)) (node (lf 91276186993368266130636814) (lf 53332287348821) (lf 3318163) (lf 6493992585651732906004))) (node (node (node (lf 11208302727) (lf 972891882009591878) (lf 11208302727) (lf 11208302727)) (lf 1564851) (lf 7986798631) (lf 13086867520)) (node (lf 5838659603) (lf 57730333745221) (lf 1071986469257216176) (lf 963865984212058158)) (node (lf 15637880999) (lf 8929188018558074372242) (lf 3195173) (lf 936838891573641224)) (node (lf 4362477613) (lf 14564376788) (lf 3195245) (lf 9076861016248450646038))) (node (node (lf 11476770955) (lf 1564847) (lf 1908937) (lf 963886874261880899)) (node (lf 153937533648916) (lf 128107668906181) (lf 1103514964915290292) (lf 918834384642506806)) (node (lf 11745468587) (lf 119311307415701) (lf 3473723) (lf 7969885227341442498568)) (node (lf 64324987297813) (lf 6510321741) (lf 3408255) (lf 1044949473765949476)))) (node (node (node (node (lf 1409359877) (lf 7969885249331675054128) (lf 1409359877) (lf 1409359877)) (lf 11437512784544503578646) (lf 1990887) (lf 107214061174830)) (node (lf 1006739465) (lf 97926681115943859833552900) (lf 15906676909) (lf 819749696624312364)) (node (lf 10773348923200854310916) (lf 12249052438445024641036) (lf 206716105719896) (lf 112156629106752)) (node (lf 95119232770189) (lf 119311441649815) (lf 3391821) (lf 8707836057283482812428))) (node (node (node (lf 13221798021) (lf 127557308973160) (lf 13221798021) (lf 13221798021)) (lf 9076653869361651826838) (lf 15906676933) (lf 100066497396790)) (node (lf 945853788350218387) (lf 1035945575462789314) (lf 1958121) (lf 819750793988456494)) (node (lf 15503646887) (lf 12322848423038629232654) (lf 3482023) (lf 135252279214107)) (node (lf 96218744414351) (lf 6510288983) (lf 3473761) (lf 7969786154746709934100))) (node (node (node (lf 13355835527) (lf 9076861042636729712710) (lf 13355835527) (lf 13355835527)) (lf 4362575925) (lf 16577847527) (lf 117660831105088)) (node (lf 10256777044238822162438) (lf 12101460469257547055112) (lf 16443662515) (lf 900818886352961588)) (node (lf 12416589961) (lf 64327135043605) (lf 3260711) (lf 7969786148149640167432)) (node (lf 1450157) (lf 761939) (lf 3252619) (lf 7231916400593078714404))) (node (node (lf 13624500363) (lf 1441187619047702576) (lf 15906726091) (lf 6641611587432091074604)) (node (lf 1212556) (lf 128107132035209) (lf 974935) (lf 100062001102902)) (node (lf 15772016811) (lf 972894631594852500) (lf 3440961) (lf 8560262102494514708488)) (node (lf 11363716799950764670996) (lf 6510338127) (lf 783720904101576748) (lf 1107999868549251108))))) (node (node (node (node (node (lf 1138821) (lf 972878685722574886) (lf 1138821) (lf 1138821)) (lf 134702591025317) (lf 1827031) (lf 94568939257900)) (node (lf 11610988683) (lf 614467) (lf 59930564993069) (lf 783720899605282860)) (node (lf 1826959) (lf 8560262142083443753096) (lf 135805189939383) (lf 100062001217590)) (node (lf 59926672416805) (lf 48934106488855) (lf 3195205) (lf 936826797213990924))) (node (node (node (lf 2483200005) (lf 8560262124484747264048) (lf 2483200005) (lf 2483200005)) (lf 135802505339063) (lf 7315726437) (lf 95663954616366)) (node (lf 149534520999944) (lf 8412634141899923931268) (lf 15906676909) (lf 94564442964012)) (node (lf 12148056197) (lf 112713566560397) (lf 210014640652350) (lf 116554675683392)) (node (lf 1062944631225090188) (lf 9076798002144061571270) (lf 3490133) (lf 936845489046159374))) (node (node (node (lf 1543626759) (lf 936857587298123844) (lf 1543626759) (lf 1543626759)) (lf 499755) (lf 1892455) (lf 100062001127478)) (node (lf 117110136283283) (lf 1646665) (lf 1941737) (lf 954858784151830574)) (node (lf 127005875298439) (lf 5839167571) (lf 3522833) (lf 936825697433911304)) (node (lf 8781505959783715651726) (lf 729173) (lf 3195235) (lf 9076861015148939018260))) (node (node (node (lf 73735) (lf 9076870070726705397868) (lf 73735) (lf 73735)) (lf 4362592303) (lf 15503777959) (lf 954875276826345539)) (node (lf 14429642887) (lf 128107132035271) (lf 7852564533) (lf 98962489475124)) (node (lf 1044931881714614408) (lf 102762974726248130400518164) (lf 3457327) (lf 1044936277747367944)) (node (lf 16308936883) (lf 680011) (lf 3506553) (lf 8707655926492527198244)))) (node (node (node (node (lf 1138823) (lf 114361558761520) (lf 1138823) (lf 1138823)) (lf 1098979476296319140) (lf 193520556818524) (lf 954857684640227372)) (node (lf 13758734477) (lf 1663171) (lf 1941739) (lf 7822230229749414133804)) (node (lf 1351843) (lf 15772262603) (lf 1112522164304265398) (lf 109956397858880)) (node (lf 90671650296583557193433100) (lf 103367511432038939215151126) (lf 3162439) (lf 828759097855049740))) (node (node (node (lf 10000343173) (lf 891820490707484740) (lf 10000343173) (lf 10000343173)) (lf 100617327796375) (lf 7315693637) (lf 918833285130903604)) (node (lf 1543675923) (lf 47834058006599) (lf 7449927759) (lf 954857685445673004)) (node (lf 10847144912193109418018) (lf 1062963875027697860) (lf 3162371) (lf 963880277863219272)) (node (lf 61026184060967) (lf 9076798002144061472918) (lf 3359067) (lf 9076770939857856561166))) (node (node (node (lf 4765048839) (lf 1044949475913433156) (lf 4765048839) (lf 4765048839)) (lf 417835) (lf 7047274535) (lf 112163272884288)) (node (lf 954862087049461892) (lf 57730333745223) (lf 1908945) (lf 918829987938271278)) (node (lf 12416589991) (lf 14295916691) (lf 3424537) (lf 6493929528659879837704)) (node (lf 35737416622125) (lf 729161) (lf 3309929) (lf 7969786155846221561878))) (node (node (lf 109960357789828) (lf 516143) (lf 15638257865) (lf 10939531342)) (node (lf 5972877333) (lf 119311039013061) (lf 16443547861) (lf 954862083492184116)) (node (lf 1400875) (lf 117112149942421) (lf 3424567) (lf 7969876220142187741192)) (node (lf 8929043885775664726162) (lf 1728715) (lf 3416479) (lf 936856485638996004)))) (node (node (node (node (lf 7158066364012550996100) (lf 1071957878195994672) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1499191) (lf 1892581) (lf 95661806960675)) (node (lf 11745222795) (lf 97926090784102505085681668) (lf 15906726061) (lf 7527091331768779194412)) (node (lf 1351717) (lf 1679437) (lf 7986815065) (lf 112155421147200)) (node (lf 90673421238057828838834188) (lf 135804653084887) (lf 3424585) (lf 972878683977744396))) (node (node (node (lf 13221601413) (lf 972886383511928902) (lf 13221601413) (lf 13221601413)) (lf 9076653869361651925158) (lf 16443580645) (lf 98962489499700)) (node (lf 12013723795) (lf 118210990497927) (lf 16040911023) (lf 7822230230848925761582)) (node (lf 11745419399) (lf 61028197556295) (lf 3350935) (lf 117654187327566)) (node (lf 91277957943850287122169870) (lf 5973401685) (lf 3375457) (lf 936838892378947604))) (node (node (node (lf 13355786375) (lf 1044949476047650886) (lf 13355786375) (lf 13355786375)) (lf 1564843) (lf 6912794663) (lf 116559171977280)) (node (lf 3691175943) (lf 48933166948361) (lf 7986913395) (lf 819754092523339828)) (node (lf 15637733513) (lf 1744981) (lf 3309861) (lf 7969741112153366380552)) (node (lf 11879702701) (lf 14564376776) (lf 3244397) (lf 6494001601647080685604))) (node (node (lf 13624254603) (lf 1441187619047702576) (lf 1925227) (lf 116554675683395)) (node (lf 153937533648904) (lf 119310502109321) (lf 2023543) (lf 100060793143350)) (node (lf 11611234443) (lf 134704738771093) (lf 3350935) (lf 8560181037701221892104)) (node (lf 11363716799950764785700) (lf 6241820749) (lf 3441023) (lf 1062963872275464228)))) (node (node (node (node (lf 2483101701) (lf 972891880533196848) (lf 2483101701) (lf 2483101701)) (lf 101717107957927) (lf 1892547) (lf 954858784151855150)) (node (lf 3288457229) (lf 117111747322053) (lf 1941709) (lf 918828887084367916)) (node (lf 10773348927598900822020) (lf 12249124504285601153036) (lf 206715971502168) (lf 116553870327872)) (node (lf 130303739125901) (lf 135804250415255) (lf 3457357) (lf 9076861010750892507148))) (node (node (node (lf 1105927) (lf 135253890367606) (lf 1105927) (lf 1105927)) (lf 9076653868811560468630) (lf 15906676901) (lf 100060054945846)) (node (lf 1220629) (lf 963880284776317062) (lf 16040927441) (lf 7896026214343152943150)) (node (lf 15503515783) (lf 12322920488879339945998) (lf 3514795) (lf 891820483057057819)) (node (lf 131403384938639) (lf 729175) (lf 3490145) (lf 114361558532116))) (node (node (node (lf 13355901063) (lf 1044953874765250648) (lf 13355901063) (lf 13355901063)) (lf 4362575917) (lf 16040911047) (lf 10939531328)) (node (lf 12282159251) (lf 114912455614661) (lf 16309182643) (lf 918833285130879028)) (node (lf 15637881009) (lf 102762974726248130400632900) (lf 3309863) (lf 882806691161735176)) (node (lf 1466419) (lf 761931) (lf 3375481) (lf 7305703376888051138596))) (node (node (lf 909820592747806859) (lf 175926223028272) (lf 16040943819) (lf 6715398563727063498796)) (node (lf 1237135) (lf 8560262142083443769540) (lf 974903) (lf 900819987475267638)) (node (lf 8633859947400709554314) (lf 1098997070630109332) (lf 3473729) (lf 8707836055084459556872)) (node (lf 101716973740197) (lf 794719) (lf 810742495423397932) (lf 8707836070477622345764))))) (node (node (node (node (node (lf 1204357) (lf 9076861025044543668262) (lf 1204357) (lf 1204357)) (lf 134702591025301) (lf 1585320401457348696) (lf 94562496806956)) (node (lf 13758472331) (lf 680003) (lf 59930162339885) (lf 6715425585324827770924)) (node (lf 122058542596238) (lf 1663051) (lf 135805928259798) (lf 954863183003811894)) (node (lf 59926672416781) (lf 65426781003847) (lf 3227973) (lf 6493992581253686394892))) (node (node (node (lf 4630683653) (lf 8707836077074692112432) (lf 4630683653) (lf 4630683653)) (lf 101717107859607) (lf 7852597349) (lf 878301994975412276)) (node (lf 149536802717708) (lf 8412670170696942895236) (lf 15906480301) (lf 7822338316140471222316)) (node (lf 99517413499013) (lf 130305886871693) (lf 210014640521278) (lf 117654187327552)) (node (lf 1062946280693858444) (lf 8191327264458147414166) (lf 3359063) (lf 7969786151448175050766))) (node (node (node (lf 2617368583) (lf 7969885260326791331908) (lf 2617368583) (lf 2617368583)) (lf 499739) (lf 7449944167) (lf 107214598307894)) (node (lf 12147925125) (lf 48933166964805) (lf 1941713) (lf 963865983540789294)) (node (lf 8486322024707295297670) (lf 7718215763) (lf 3277079) (lf 936826796945555464)) (node (lf 8781505959783715618958) (lf 6510288969) (lf 3342691) (lf 6493992586751244533782))) (node (node (node (lf 73733) (lf 9076897092324469669996) (lf 73733) (lf 73733)) (lf 532543) (lf 9076870068535266164902) (lf 963882476215304259)) (node (lf 14429905047) (lf 114912455614601) (lf 7852433461) (lf 900818887963639860)) (node (lf 1044936279761125512) (lf 119311307530437) (lf 3375413) (lf 1107986672530669576)) (node (lf 12282388627) (lf 12765570287955020955674) (lf 3539321) (lf 9002803831672416895012)))) (node (node (node (node (lf 1204359) (lf 972878686393663536) (lf 1204359) (lf 1204359)) (lf 1098979476296319124) (lf 193520556818520) (lf 963864884029186092)) (node (lf 918828891447050372) (lf 1728707) (lf 15906726093) (lf 7896017206044386557996)) (node (lf 1368227) (lf 13758980235) (lf 135805122822326) (lf 954873077803057216)) (node (lf 90673421238059478307651620) (lf 119311441748167) (lf 3211591) (lf 936845488911941644))) (node (node (node (lf 11074084997) (lf 114362364133444) (lf 11074084997) (lf 11074084997)) (lf 105015642742935) (lf 7852564549) (lf 98961281540148)) (node (lf 10134659219) (lf 98531217785703672605851654) (lf 7449927727) (lf 963864884700430380)) (node (lf 10847144907794593103878) (lf 1062963875027697804) (lf 3187075) (lf 954875277631717452)) (node (lf 61026049810471) (lf 9076798001593970114710) (lf 3391835) (lf 9076861011850404134926))) (node (node (node (lf 9597689991) (lf 8560262135479863541828) (lf 9597689991) (lf 9597689991)) (lf 417819) (lf 7449927751) (lf 10939383872)) (node (lf 1237015) (lf 48933166964745) (lf 1908913) (lf 95663954706478)) (node (lf 11879637129) (lf 16309215443) (lf 3522841) (lf 7969669054559328321544)) (node (lf 3288719405) (lf 119311441764553) (lf 3342697) (lf 114361558548502))) (node (node (lf 1138699) (lf 12819292335) (lf 1908967) (lf 6443089987)) (node (lf 5972877321) (lf 128107132035269) (lf 16443547829) (lf 963869282746941492)) (node (lf 3154485291) (lf 134704470319253) (lf 3359035) (lf 8560172030501967134728)) (node (lf 1482805) (lf 14899888330) (lf 3359103) (lf 936857585150640164)))) (node (node (node (node (lf 1089541) (lf 1107986675215024176) (lf 1089541) (lf 1089541)) (lf 65424633159703) (lf 1925349) (lf 95668450885678)) (node (lf 11745222791) (lf 97926681079912863791333380) (lf 1941733) (lf 819749695416352812)) (node (lf 29140078338053) (lf 59928551661581) (lf 7852597337) (lf 954875276826345536)) (node (lf 90673421238059478307602444) (lf 122610110881943) (lf 3457353) (lf 1107986672799105036))) (node (node (node (lf 11074183301) (lf 1044943977549987910) (lf 11074183301) (lf 11074183301)) (lf 9076653869361651925142) (lf 15638241477) (lf 107214464090164)) (node (lf 14161207443) (lf 127007083520135) (lf 1958125) (lf 7896017207143898185774)) (node (lf 15503581351) (lf 61028197523471) (lf 3416479) (lf 963886874932985940)) (node (lf 97318524510351) (lf 5973401685) (lf 3408225) (lf 828759098391920660))) (node (node (node (lf 10134610055) (lf 8560262136579375169606) (lf 10134610055) (lf 10134610055)) (lf 1466539) (lf 16577798375) (lf 116553870237760)) (node (lf 5838921751) (lf 57729259970569) (lf 16577896691) (lf 7527091336166825705524)) (node (lf 12416589989) (lf 64327403610181) (lf 3162407) (lf 828759097586614280)) (node (lf 11879702701) (lf 14564360392) (lf 3285391) (lf 936839992964333604))) (node (node (lf 11476787339) (lf 1441187619047702576) (lf 7449976939) (lf 117654187327555)) (node (lf 153937533632520) (lf 128107668971721) (lf 974963) (lf 954863182198341686)) (node (lf 15772000427) (lf 134704470204565) (lf 3375425) (lf 972891877848842248)) (node (lf 11363716799950764785684) (lf 1826911) (lf 3473791) (lf 1071971071530221604)))) (node (node (node (node (lf 4630585349) (lf 1044949474571255856) (lf 4630585349) (lf 4630585349)) (lf 101717107957911) (lf 1990891) (lf 963877534318641198)) (node (lf 3288457225) (lf 117111478853765) (lf 1941677) (lf 94563235004460)) (node (lf 12148121765) (lf 100344827939107644646129676) (lf 2007277) (lf 117653516173376)) (node (lf 792728653582860428) (lf 135804116164807) (lf 3359055) (lf 6493992582353198022670))) (node (node (node (lf 1543577607) (lf 1071975470918910040) (lf 1543577607) (lf 1543577607)) (lf 12416639157) (lf 16443547845) (lf 107214598045750)) (node (lf 5704687637) (lf 1035937878814244998) (lf 1958097) (lf 819750796135940142)) (node (lf 100617059360903) (lf 14027432137) (lf 3547567) (lf 114362363183131)) (node (lf 7010555477762724118670) (lf 6510288981) (lf 3514795) (lf 1107986673335975956))) (node (node (node (lf 13356032135) (lf 1108015264664830060) (lf 13356032135) (lf 13356032135)) (lf 4094074925) (lf 16040911015) (lf 6442999872)) (node (lf 14429642899) (lf 119310502125765) (lf 1108019665060905138) (lf 98961281515572)) (node (lf 15637880969) (lf 102762089264516544363790356) (lf 3326247) (lf 891813890416492552)) (node (lf 3691421747) (lf 761883) (lf 3408249) (lf 936845490522554404))) (node (node (lf 1155085) (lf 175926223011888) (lf 15772246187) (lf 783720897457799212)) (node (lf 1564823) (lf 8560226109437932765320) (lf 7986667575) (lf 7896125297933001785398)) (node (lf 1417261) (lf 1098995421161226388) (lf 3506497) (lf 8781623031379431981064)) (node (lf 134702591025331) (lf 6376054863) (lf 878300894926897196) (lf 9076770951952484466724))))))
set_option maxRecDepth 524288 in
private def p16357 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbcc16287f3127a116416087c911cf239c49442c1851601741d182c091cf1fcc49e84590516239c179493f8fe624f422c828b05e60b1449f87d6857f015415f48e7858a239a4a0c93d05e60b1445287f2927f017c15f48bd87fa22f249cc4130976131449c45d38bd6174a49ec7ef05e61fcc3f5893d0fe20b3c0af8752927b24f40ae87f2927b1fcc0af87530fbe247c3f982f305961fb447e893b8f6a03ac3e44933858a01b247ec43711f9245e49a87b4922b00c403648fd86e624522b7c5f10ade0942179c7f30fd6057c1794557922e155c3f642f38fe60bcc3a987eb11fa24cc02b809f0f4124e63fb84770fe923f63a987c901d61ed43f5815d0fbe028447e433789ae141a157c44f066e0aba49ac02d00d90bce17987530fe6057c3f5491b86ea0f5a477c289054d22ce015806c85e71fcc3f582f30f12028449942f385e6246c3e488ef1165246e48d82f292630a2401a893085e71fbc3f582f3126705743ef491786e60dd449987ec85e702843c482f311671fc407880f90f690bce0508789013e1e8445984230fd6054c3eb89390ff60bcc3f6842f0ff2135c49a87b501d6245a49ac20706ea13ca48fc09f01fa1e82459c8b30f42027c49a48ef88b20a2c17488ee916703f43e488b30fde246e22c828b01de247c3f848b3923622cc3eb48f58506085c47a891d072f0e5c2c848b391661fec49a89398086027c3d089390b2216cc2ae891d042e245a49cc28311ea245a498c32b054922ce49888b292170c941f7439f873e0fba459c7df013e1e8448587ef11661fc407789169217246c485893592621f7a485c7d700c6072c04f80a102c21e843c4890b0fe211541418041021624ac0d4812f0abe15d42c982b1070a245e07e87c8921702843c4809f0f4201c422a80410216115c48b82f30fda24d4485812f126f06a404c490b81421e2414185590abe17ac2ba85850b260a64158838101f214344854935845623fc3e442f3851210dc1798035054a0a9c192836707de0e541ea48b38516115c17488b2926710bc3fc438380860e0a498c15d0fd524be2f585c5082524b61bb820709e524ae0388098925303bc3f849278502007c14c4925842a03a248ac2891229248e0bd825886af007c1ab49218216114c10b8130923f0ba415f49158072245248ec10b08aa04c248dc1530fd524661e9835506e60a643f64917802e007c00d87b50fda0dcc1448437122b0bcc15349138b220e5c0974383850611441c182b091c309c4470419983320962488c39d07a9243e07887b4921b22442c7490b8ff20d6c3da49098006003c1ba8907840e03321cbc5b30ab90e461cb839107dd0eb62c585c886af0a04217835705310eae1d583e90759119602f8464920b0d241d4490389ae10fc2104901887e0dc42ab45c38512170a47fc0eb01421ed447ec0f90f1123ee10b88f091f3145c3f582070ff123de00e80190f1123d62288389056108ee2308055058108e611c8253047523ce015850e91e3042c47648ef87360b02476c44d009604c2475c28b057523a602d82be91cf0e6415d48e5888604a2118c2310456058a471c0dd016a2386108824091bf08941108258828f09c4139814691bb09bc119486f90de06d246dc0af0199143e038808e8a17142c20d850e9043043c2318146903f208440f85171039236604c817500e206922b6c21b0bea137e2f1856c86970d2c26f458d8b1a207a46bc11102ea0052157c283055d208e141804d0561117e087845f0841163641085111045155e14482f500620a9a27fc2830216155c2c6813109fe0ac246ac0010aa217a429648d384a215dc2f8856e8a6f14dc2db840a8bc3146429cc5390bc1234614082968b1717a42c645358a6a162a08dc1090235233e028806c89b313641f748cd86120fcc18d48c5918a102a465c4ed09d21082464c4fb0a45231e20688c584f6230e2de85bf0afd14ce01c82a28a6300042998530918311f418948bf80ea0c8c04742c380ba0b0a45ec40d117714a445cc5ef0b6915362f1854c91630e6c45842c385160e8c23082c2916f10ac08d48a38516228a45ac37507a522ce1cc82c086d70dac1f748b185c60f52457c1e904b122b60f08234915700e406648a9815e03a2453c34907dd154e2f585528a1b135c28648a588b221ca451c39b05c60b02450c0b104b1082601b82090199227e14582bc90e70a2c15f4465851611922d0c8730b41119623282be913b043c0a3489b82e607540e2459f8b3e17c42da48998192030c00a489785160b0a44ac28b08ca0b0a449c10f08ca051a2edc5f10b3d17562ed85d4912317ac2c245a78be2169a29dc53b0b4115862f68560911f11cc18245ab8b7e16aa446c5390b5115562c485b30aa9222e2c285eb0b9522260b981c0910f116c2844885847a095c0e448838222044c12c487f90fe09e2440c173034521fe13f852890eb129c290454384c621d229ec57f014e14f42a1487d83ee21ee2bc85698bda15a243cc28d051e0fba1dac3b5068a0d8243bc05d057d21d60ef821a8b8710fc15345818bd2155a29fc53f0b0114be29785c3082521be437852890e717642fb4871836a21be2fb85658bb215922b1c5f10ac517be2f885ee90db104c2e485e90b8521ae13d827f8bde17c42bb427d84fe090c13e4411861a0cb2207c41107b2103a434c26304f9) (ReplayFast.packedGroup 6 0x10822e3c3770549170e039817c843f087c07440c5818a02ea2dfc1ab025d16f6018805500d916ce0f180ba804f0d6401345b188ae0cda2d7c1e7017516b61bb85c28b4b015444f45a387721ffa03ec30f00f9167613788848b37095c11e4027857a10a401385cb11222252023c0470356165e226812e872f0e5c1d042bb89ae0aea2cac43b054116460d585838b261624097429790f20a5a157c44f055d085e14482168aeb0a244814573821222da2b8c40111910476084811c852b0a0414a429b85020a6a158c283056104be085812e825b042c096454f8b06153a2a2c5830a8915ae2df85bc8abf16fc2d2455b8b6616422abc5d90b39151e2ec85968a8317642a045358bc61652286c5ed0a1913fe2f684fe8a6717b42cd43e78be20f9a296c5f10ad500062f4800087cf16b41f3450d8b5e0f9a128c57304a113fe2b88250800314b4000442788ba23aa1d0c04d12390e0e167838285170a2c4744147821e051a1a9c10d11c90c4e14688c0857f0a2429942a980ba228a0bec11102f90a9e14683128253043409442a385120a8a152c289055107b608981ec851f0a3c1a942a185120a9211ac2890541017e02f8892842f0ca415240ad84ae095411a401b80361fbc15380490f4203f4056401b803602b410b87f105d6112210bc0ad057e145428b87eb0ff61fe41d184610456143206dc0af120d02b63f5801b02a21f2400d82bf0fae042c02582a700aa02b43f8821711da157c2ba85cf01b60afc153844d00360b1417087ed057b10a4235421780960a9c05687f1042a085c3fd84610b8d036e43982bf08c216c2056c01b00960a9c02a82bf05d608ec3fd821711e2156c2eb8547057a245c05680da857b006c175805505160e0415e439d80aa21ca1ccc45d10e508ee175828b073208ea153c01b057e1fbc153839d058a0b3416487f10fda24043fc851107410e7615387ef00360afc3f5839d0fe2145428b87fb0ff2054411584d70a6a1f5a1cec753057e1fbc225839d0ff61fcc3eb84ff0bd2108e2e4846a873b1fac153839d10ed0a9e15f87ef00361f2421187b501da1fac3f882a7058a0b243f6803112021fe428887fb07aa0e54036804f020e094c47042a78f92108c3da80ed0fe21d4c3f582a70f121f5a211c7ef057e108c16282cd059217ac3f844238f921fbc15f87f30fae23d43fd82a70846109c21485570ff21fb43f8837709ae23e427942a78fde0afc2258283054e15d42af891d01ae0ac42c885b30b9a168a3f9c7890fd51f7e21d89308f13054400d475380360afc21384290ff224043f645eb8fda0dcc1eb45a3857e112c23545898aea157a2c2c30f065d087610e82588aaf006c15f84230852155a29ac01b057e221c3fb853502b61f7a29ac10b08960a0c0d6812f0abe15d42c982b10702142a26ac04f00d910be00280988577116c28342a7857e112c2e7846a80371d4c15f801b05ae1fb414482d90fe20b443f782c5085e0dcc01c82a7082a10fc3fc82bb07321352217c753057e006c16c87f105a21fbc162842f08930e6c1ea442f92761d4a160c5b7053317b42d1401b85320b0400d87f10fe61d4a14cc7eb05820e0400d87f10ea60afc3f782830896010c158858f0bd6161428b87f901e21ed415f85150ff6114c3f68429003e0f1414c42c18fd6006c3f88753057e145428b87fb0ff2135c16087d7089a010407787c90456143444384610fee1fbc15787a100ae22a448742c188c608a4286429789b20fbc05b835280370afc3a9801b085e0e643fd839b0f921fac16087df0a221fe40a687d711f615642f5858501d61ed41ba83d705be147c07c87ed0fea1e2447b828108520c5c14b401b85821f7c3a987eb0036010447e401b885e16243e487eb05821f7c3a982bf11c61fec22485110ff205343eb810b116a1ed4473801b08ba1fdc07e83d507a61e8416f835503621fb409782810852157c29a829891cf16243e4842f00ba225a471c42f0b121f2402e87eb08c208ac28688a911c603a244ac281053116262c487fb0ea60afc28887f901d622d43da4589912a1f5c3a9842f01d61ed415f83d505be1fb41408429003e0afc48c85890b66157447882150a15225644a87ea8263042c098442f8ea61fbc02187eb057e112c141842f07020ac42c885b30aba0b043ef88e7029a1f5c085812f01fa1e840d884c10fed23f60a687d691cf1f243a987ef00861fac15f844b050610bc1c082b10b2216cc2e6855d112a1f5c0858131042a03ac3da8241040e1fe4213846a912b0b040a687de885f10bc3fd82bf08d214443fc83d507a60dc417f442f8fd610bc43bc22b0a150abe08582af0362244a217c42f0f911fce15f80ef0f920e8c2d845c7857e145c3fc85c589ae14222d8c5150ff516a61c583e70b52178c2d845378a6e168a26ac5110ff5114e26b843f125910be3a982bf08d203ac3da83d505fe0dcc1e942c185821f2448f8752874324443fd42f380be2252160c8ff0ea50afe3f9893d08b20a2c17982c505820afc3a942c18fe624f422c828b05e60b1421782c1127e085c47387fa873f0e841cf44138abe104c2ba85c685831fcc49e845905160bcc16282c10fe203bc217c8770f910b0649f810b00820b043fd8453026215642f585c50fe624f43f5894100ba1f2407587b5121223f43fc87ed09aa10bc14089388583)) (q (ReplayFast.packedGroup 6 0x96224dc5190302149a248c24d03e9113e09981c0889b077c0fa444387e20efc203443d888210f4290406f87fa01ba21bc4fb0bc216e21b0c3bf06c1105e184831c876f13d411e43998936124421042dd88020b721c9c2670a4d0e3601e838c870b0784107436987d60cba1acc43b11dd0cf609c82328653079c1a680ba862714fc2f342dd89f6149a15fc349074d0aa62738518852b0c2419e425180b2005211bc3b9081d06f62588528837314a42d0833c836b100c06d41ad867a168429541898a32060629c85f482bb0da41f741318a02149a06dc26b00df13f4293403d8b5617e2017c2a707dd007627a8236802f04cc0df4001802e000425e885e8003007440080010f0600f441580a10f3a00bc06d401d81b6000408a801d00b206b40b2401d80021e0c431813110b60b44225804301b606043ce80a102ba201c00e85510b02162c1d082b10702035c03787d282bb00043c180a102b90606000811501b6005c03881b902ca06f404c4131802e036c14a80010f06217c07e8358803b218c0008783003a15cc0c081890856047400b80db012212a43a1844d026216042114131889a01042cb813103be09a40da856504a10a5602d839881b7036c41581ad802e130c42f41ab89b607b2097c44300760a92012c0750625008620f841709e5005e01087d300021e0c00b879d013603f43d7402180021e0c00b879d00422004050812e804300844318865004a10ac22380010f06005c3ce885f0356216c2358283021200fc00c85cb0b92154c2c585730562034c0408530835700043c181ad0042218c215802500021e0c00b879d0032219422382e3052a21441a083150355009615480250fa50aa6010886300021e0c42f82d110b60b6416e4025858a008443180010f06217c168885b05b2218416b885101d61f141b982bf004a0f42151c393071e0fba14ac0010f06026c3d7805b113e0d04012c393071e0c841f740178042218c0008783004a0b1416882d905ae217c42d886110a200d41948295054610541b982a9002d0d663e982e3035b03bc430402590be06b442d80010f0600943e980f90f8a03c416ec8b110c10096000878301d6009214ac2dd035106b600087830086219401787af055e201c04f815d90560534421415786e60afa097c82b007b055c421402f81f21f14000878301d600ba012c0f90f890086000878302ba217c01082f710c203bc017402180021e0c01e882b10be02843ce835910a2007c0ae802510b60084432844f0086160c40381ad025e15642ae88910ab60ac41c08341062a0a541aa83b707a221821acc43705de06a210bc0390b5906a601a821682bb00f441580db80021e0c04f87ae804b116401240d9861a1202023c1e1046d0086000878300420b2c01a8850807b0574421402f81fa1f4a00bc0170fa50096172828a804300043c182c505961ed200bc0eb0f89000606d8001002e216c02a82eb1165005e42180170896008200bc843002e00860af8862802f000401580db108603644158017001a014c02788070f5e011c2ac855310be0be40ac880100420b2442883290546023c1b9817f0f8a00942b9402181b60364415801700a6201c02787af008e217c17c855d0ab600f4158838107a9005e000802b00da036c17c885e8003210c06d80d910561e7400b87d302b2057c0a8880110c6201c0c18021089a012c2b985510b0216fc3d7804f005e0b14175800110b500be4218151100e036441580170fa6012c0af8863089a0564400879d0042060c2b985510b0216fc3d7804f025e06a4217806c802f1e7442180d9105605640af81511002218c403842b089a00bc2a88581008e1ebc42f80db05f2005c458885a83571644468402f8042060c08d4017809a014406c882b00da001400b802f005620043ce8183023617642a840db90c206ac1c2885b0f42036c2f8886281b720041ac80db10850d6606c882b002e00c4016802b10a21f143ce83590306155206dc2cd08960144036851710ce036c42882f110bd036e2eb835506b2036c3e245d7805210ac44a85919122172c235458382a6210a1c2c1ab00a2218406c882b070a005c018802f005a00ac42888010f8a1e741ac81830b06060c2aa88a510c5155616985548b070b142aa43858356178c46741ab8356216c02a85ed0f3a00ac2f1806c83571f4c2eb87af0bda1e7443087530f120e14022802b01b220ac0d584550b06218c2c8838505620b1c3dac85f10a210dc10b458388aa0b342c182b08ea71f4c1c287af008a036441582c50f6a218c22582b10b2616243a985bf100d1ed617d885e8baf17b43ce87d310c21f243c482c50f6a012c038804f070a115415885930b12175a3e4c5ed0f3a013c45947a182b2210a2f6c7d310c21e843d787c90bd91f5e017806c8bdb013c2f645558862046c2aa8894875b0eb415847c98f421ebc162804f0fa603644158753100e210c0ac815f1002218c01081830ae6154400087b58bc6216a3d0c0d9013a20aa3c4c8070ea7054442145f182be210a2f6c06d005a03b43e245eb84aa068a2f4c0130199178e173885e837306e449540d982b6210a037c5810bc60e84009892480031154026810b050616042c585e307420ac403780d90001178e22a804d0bb316042ebc937025d173e205850d0b6d084e07c8212869707a41a545cd82f6) (ReplayFast.packedGroup 6 0xc0a03ec179010e01f21bcc26310d213f42018554863f099c201827904fe036a154c01502f20962126c1e5018e030443385ad0386050c00a421b8266058a0f2c111021e07020c9c43f066106460f281c1026e10820c6c137038505c61a483cf053a0de2068c0e301ba005200ec01d047e034208ec7590f4a026c3c740d5878a1cda068c11d00c6034406a816f04da149442f88ff04ba15cc2bc856102e2148424184c9098e1314154818f013604542c687a50f1205920b8c0d501a209b447f84e109e215cc2bd85390aee17bc10f818c823b0354068826d0a4a217c47f85730af6153408e85210ade120c154807f01061fe407d89030e5d047606a80d104da0074292885f11fe15cc2bd85390afa15042bb820701f601fc051809309e213842f7818c81ab0344292885f11f9034600e823f0a4a1a14364825d10be099c13a857b0a7215e429985610aee14b42f786250c4207bc35f84fd11f2149c29083e107b2120c24e86cd0106064c0c8831f049a05c401484310436047406a80d111a9240e1e2890e91f70d241bf837d079e1f7a0c6c8fb0e09007648482711106078412c801d0a4a217c481816f11fe099412e89070af215840c680fb018e030419e8271043e19c43e980150e6a01dc449403d807a0e2a488c35107dd232606388c89213149442f89090a42131c264880c921f02f407b49098a4a217c00e8903043e1c14292885f003a240c1368909120e13c4270857b0a7215dc2f788fa921323fc481c52511fb240c352421389c213c428c83c50d590076292885f0d0a1b2413389070fa615e42bd86d30ac214e410984e109e21b4447e83c503c209c4073801d0a31084e290856f0906132436680830f1a084c0c848f989c213c447c490784ba09ea481c2670d5609f413f81bc852f040414b4213822a084a074c05d01d1063603f80f9031923fe10f8720867b09c419e47f183c21fc242fc85f11fe1b222a8c4030aa123fe0e881cf0d4915be24e8520835f09a42f7852d035e15ba474c405020d224e20280e7020d216e2318508836704ac0d9482b8ff60962292c5250f8b127c2904525823e149428f88fe8a4b13c4270849f11a201fc3e28525047e20ac449827d0aee15f42bd85ef0a8214e447e88fb10b5224e41581d111fa1afc2ee84fd0bde224a3e2c4f109c21c9436483c504da149411f86fb09fa14642ee85ef11d1149608f849f03b6068446885250f8923fe0b981d5034106e620181b891fb23e435f48fb89fa06f428c83c50e6523e636883c511e123de12b8201034123d604d875691e313f428c47cf89f61c223dec7cf0ec203ac3de48ef85921dc2476c1e1046523a60de872091cf133440648e584da0b72093c127018e082a471c05101d1152e1da82990a950cf6071833c91c30f0c07b419f8112067a46ec069079a03da3cec3e30a4d149624f879c835f06bc29248938a4e100c367418d91260632468c11f03b6069a452c4a1034d0aa6154825d0ac22292464c1250415069628f81a4837b100c0de48c18122029a45cc3ed066122de0898864916305dc12c48a9811a03ea452c57904f51e760ed879c835f09340d7821890cf025c43348a3818e0912449c1150415221614e85be8f8b066c3e2485b8d7e216c0e880a6804b023401248778182031c00a4871853a0cca437c581025921b612b85cc90cf025400a432f86620bb4197486583c60052431c135012e070a0e4c1790391218601a83048b9b220c2e6825890bf07440e9868490b71c1404986be905709944154851823e0592421c05902c920ae13186be83cb079412c482184b2220c0bb8420900f00d41524801860a0bf402a88968fff0a7419647fb80ee05f20fec1fd04b11fe606580fa8fef020c05347f58a7e09e23f9c08d03451fc613882588f8b03e410545c782e60682259c4b3096a10821b0c3f106c108d621f82348837075c3e2421f8806106a05ac0b5043d04c6135813086af0b541ab40b1840602c21a9c43f0b8d00ee01d8352892312440c647ef8272013c0b247ed819203ea3f5c13311b904c620081308fa7100413384fb0aaa09f22b9c25d03a609d211ac57304691f261fe840a8f8b04dc25a88888f6b102c3d7c8b90a4d005e13780168f430f6c1ec826709f60e34293479d84ae047c0d042518382071403882508f1301644104387870e14323c1c26304e902c605881aa8b8f00e42e3475380a222a23a1c3cd07960ef4396402785a6009a157c04d055d17c601981648bdb10a4468447980860ac222fc47908bd126618b82d711a1123e2478499084110e621d843906f1179e26f857a8bc7037c07280148bb30cfc24e8349079e0a742c183790822232a2ebc3ab075e0d241eb45bf86920f3c1bd413b827605922d6c179038916ae1f984168b43125c24684208ab713ac2778420890f0ff403788b90815121624384850ab5106e0b780930b41105620d841509e516860e7826d096221ba037c26b00dd165e20780a70a8b15142e0459181f6085c199458388da0acc17e4573887e085c4778245811603ea0cbc3ed07d60ea20c8c197048a06422aec1d90ab915964268779059621522aec1330385156e436846a804b00941f742a984ba073415441c780b60eba0e1c1c704aa070a154c16f0325060629381810551155613f85268aa312c4438852a89870d4405d44bd83ba))) (q (q (ReplayFast.packedGroup 6 0x2b44364251815a094222fc0ad08bd0e660568398896702b425945e3815a178a2d0c0ad0b41176605685d8891f02b4247455b815a156a329c0ad1131193605688d68c7f02b44654421815a108200ac0ad002918de4398419054d189e2f781bc84ef234c13b461f8062233a30dc0fb06f60df401a843f064a0a82309c2570415182619587cf0a4117fe38d86e90c421cc2249c25b09250e1e27d8392851310041a283f1080e16d42f785a70a4e148c1c5824b0f9102b631b83cb081e02b443c85b50b6e16e42f785330a721014037865b0c7e13ec47285190c36194c27089130ade1484304864d0906020c2d540ad881e21e41fe85b50bde0e4c27a826705ba170429f827d051215cc0e581d10bfe02b43018386815b07841378259026608fc05645ff880a187a144c267051216d42e085ef0a7e01bc13e82790ae6074412d85ff0c261e3c313491384e20a240b981d7020a0712301c11f0b8d0e1e0378602851b0c240dcc26d0962024c0dc42898c6e0a2414683f312261932146c28909520ff41a688bd081a19341c385b5051a17742ed8091052a194a489c4a907fa099c2948909921217e21c3c26704d618fa146c4a90b6a16dc2f785db0a52148c12582670c9a196c3298309070e0ce2144c28d051212fc25b832c905b0b443b547658812155c2dd475d88e601b2330c4c90a4118de43c86610c6d191e07b854d0af609e2165c64705961d922e3c49f0b8d19e6189851c8cc3198420286790c43099c31046478eba0b4416b882c8c43096c3108646921f099c107484f819e03ac083809101492066111881a8f370b2440c418383061e6a424c2c106bd1dbe42782cf05b20b5442442c7858e0b343b7477585a61dd2477c2d711dd21862db840e8c6f002c31b47cd80562182111c82907121f3210ec2230439208e215846a8bab175424547c9866a0f9a3d7c42905ae249a24cc05b01310e5e1cb87ae8033006421284988d7b13ec35e478b830a1e2a1dfc3bf07e21f223ddc01f085a22523d7c455104514de1fe87bb07250fe61fe87ae876b0fc41fc8537076914960ef85248feb1fd42e049098ad6241e1e5840e920709e4435c86b0afd230e155833a8927103c461864684ff09fc32340d989260362251c4a311ff13b429048d584b609e21dcc3f90772102a45dc26d041d1d861fe8760837b09b40de425183ca0942248c25f092106061338180906f09ac35d483387fa22ec20548078b6a17bc037475f887e0a923a2c11d013e02743a2432b8656201a3aec75d05921d7a165c833059620da3b6c84f0eda23543bd47bb8f7617e23d7c7af081923f61fe8392918f0ff413388c691f3230c13e48f58026001c0474111821a04421a6c267117903161a680c481eb01a407a484b85ae212a476c49f0861222e1fe840c90af14241d7484f9116213c1658856822304440d048d585921dca445c2d105ae211a378c3f307e21c5a2f6c4870de10af615e888b0bd9230612c81ff0a41224e237889c8f6b0fc4243427f84fe0e4a2afc55f0afd17ee2ad8520841f0ff43da420d916e083c106810d10ed043e086810e83c7074c0e885fa818b078c062410f821e0582429c85310ba0b443bb48078876201a02bc05700b223b2432c1cf0d8d210e441886504b11eee2b5840c8f23013c421470f8f22062c3f043c7878e0efc387475b8f9a1d6c07587ba90d715ac207451b8796146a1e4c3c905b701a416d47f387f20e2a3cac7ab0ec6026c3ca44df84ce21ac16e421989be08623f6c1df0fe5067e090819e849b098c1264611800a18423cec0890fd919c620289048827096c0fb412d84b60974348410b8216104c09641af8bde1e740d740db8bde19c41f180da90ff166c0e0487189ea1462434c0bf07691fce0b7825f09fd128625087f290cf0be449a45e9800a17a20f8c08901f5063e2b084ff03e2063a05bc0b707dd1f3e21f84f28f5301e415347a58026003c04c479388d2018c0b2478f83aa04cc13788888f1b099c43f478983d609623b0c40108061cd239bc25b0c8d1cae09184f28ce3077c338420183be0802342c10d021e058a292c0d70a4919c627e81ae8c8f099c13c46218aee17bc16e453d8a7a09f20fac4e103e9184600180988bcf02442eec2711125163626b84150a1115b6099859c8a4b09ac280856d026107d608a81f485530cfc438424d8a86179c13a421389ea0e4a100c275032321ec0fa401d89fa1f3a005c01d04e6220c00581e1047e0cf43f582591192040406e8179032106d63c9876101361ea20c8c879002904de3c688f50f45002e00e8273110614940ec81370ade148424b848d096e218c005819101f6031c06082a90cc218440e98620832303e40da400b84e6095c0f181c50322002c2aa41b584b208440bc8125011d04de00e81d904e6220c29284e109e213ac27781b50426188413e84b30afa150409b80fb040609342e64137803a09cc44184ef09d612cc28f84f103b2149403f81370ab621b42e680d9038a07fc10088f30b1a11cc0b5413783b204dc46081c28427074c34d86ab09fa084c20185dd0bde0e4a109c69b09fa084a0dac7250e421bec1e281b50c4b13f40c446218ce219841bc86468b1b0f5c20e880e8aab041443c886688b70034001808e886313c4290441d879a0f1439543e187d2041a0e4c41d08b6072400a43038566) (ReplayFast.packedGroup 6 0x17bc13383fd05060a1433588d5067606f431880910c3a01f4305429d8072085c1ac852084f7099c05e83fd05020a1c141828504f60fcc20385b50b6e0f9c2998319090614841a987410e7a1cfc1ba82e307ad09ee16d840f0cca1704109853f11aa18b2106c171017a065c1fe820d0c960b0432b82130c52093e1f98281050e0a1420385b50b6e0f9c2b48533048e093c18c874d03ed08360b8819707fa02f4140828305b6195c2ec86490792153c46e4171832e05c413d820d04260a741f984930c590a760cb83fd0c0d083613380fb07fa0a041438283050a0a7415285cf10661d0439e824709520f5c15188c505c60ba410681cb09a509ee0b883fd06ba181c1f8827a86bb101407d808b010e178c2b788a902e20d2410984e909da22141f7830d08420a04141835d0aee15f42f7854711fa01bc27a83af0572005405d81e7079219021aec26704f2235412e85fc82e303ec03f83fd05020a0c2cf864b0ade1384202817107e2195c44285350c9105c61408287081605c42db821305320d7432b427b887622a4306825d04ce074c435827a85b70a0414383f1109221b20cbc03d032e19da109c3490c7a13c421880cb0ff21f7c1bf41978cbe0b6c05e828104ce002c31a81970abe19d20cbc25b04ce10141a483ef0f0a18bc13388d50aee15ec2f7854d01e619bc06784030426065a204c527080619ba16dc2db0cbe099c00586350cea02fc140855e86570cac29042db8cbe099c20284090016138431a88d50afa15ec2a385390a3213d427e864501ce24141e782db0cc5157e12d84e70abe09e2204c0fb11f614820b8c62905020a0c142840b0b6e16ec29982990a8e16641e486570c920d241e783ef02e2192c2cf85a90632193c1208215081118f61a484f101960f3c1be462f879e198a2d9c35101be03042d942c187e60a0414382850c5e0c64241852109c20d74160840e8c5f14cc43045358792103c29a85b88c330fec19d45a987e60a0414285a901f510ee14e867507ea19a214ec3f107e6199201ec29d050600f421d86528c0f102c2e0853f050e0a142e7824b048e09e2023c23f008d10261f9840b0b6a176c2cf840907e61d9403f87f90816170429f85b50bb618bc44c868488130fcc14182850c7a09c404186070ca21a14204833901221864254889a8ecb096c143828504c2092c2e7459f85020a141f9859e88f7138427d8518887722342dc840e853b0a7432f42a588f603ec01c8353054a10ec29045a980fe167e3b2831a88130a0c14280930812167c19d4599817e166201ec5a9049600f22d4c28705060a1420084fb0b51157e2af83628b33139c1b1454f8a9e16623e4c46105150b6e140828305b51e1603486468e9b120c159c4e10a41093606b824c853f0a7c2df429d84ce00f20b8c28105060a740b8830d108e0acc300403d850e0a0c20084fb007a0b72342c283050a0cea1b2c405057d0d8e1b183db06c907f60cd81fc8cdb1554083465d90e208f232dc4e10a3903163fc81e1047e23243f880730caa0344062465583c208fc464833d00290e1611f838484ef099c0b7825d04ed0f760b981e70342132c0198014837318ec1ee81b88ca70f6c1ec84fb0715193e24183170a420d4c1ba88308c87115c11585c48c7f0b7c1d7463b84da12c445e462387e6222a128c1e704a1185e12e88c68bf7002c3734009801217ea305c0090f91034600480d0839300240e44555801215521ccc009073112ce00484b28bc700242f145a1801216822ecc0090bb1123e004848e8ab700242ad46058012194a2bac0090ae91806004863e88430024210401580120052025c04b1241154607680f10e9908be1398258845b08bc11682588857079c26144238856108a265c1d711010d9e190836707dd117e137825703d2117a100c25b04010e1e1fe8386858f0b3c1634327880a22da131c2550cb50836193820c831f097c0c741c988c60722100c2630401093612d824c897309b42a842618fea102a0f1c4c502c906be27e81ae8223077c20940098012127c0ed81108013002413081e304fa15dc2bf85ef0ad6241c33681bd0c45098613988828013072c00441e38c0a193c10f888304e6185a08ec2070481044e25c84cb0385043e11f811c821b0f2c2434009821e002431d810d0016032c08981d30c02182c32e87b48227232c005410d8012220c1308113021a0844278863b021e078c30086430ae615fc2b583bf0015078e00488830226043410884e10caa18ec0f184fd0625078e13981e286271464189827c8cbb0f14305465591ae002231dc009021e18ec32e8113021a0f2c342821109e21952342c0cb0cab1ed432a4009821e0904004410f84e2220a008c4030f1900260878685001200443ae4747867e1ffa3a2c06911c1171e0eb85c6823b04cc45640a1823a1d143a380a10f09117e0e2845f037d1da6163876883cb07140f2855491af0f2c00548d382f60362467c1d11195050e0a181cb0385232e47c89068aaf0c242a085570a76029418d833b00c60a4415583008a8b151405448b786a2037c1d442458192091244cc09d04f921e6187809890ef016c44f486d87e2102a23dc03506560a9421f8520841b11ec03a82a6815b02b41064821815a20822fdc0ad0bf5210e05688b68f9f02b442147c9815a21da068c0ad01a1173605685cc8cb7)) (q (ReplayFast.packedGroup 6 0x31e07d826508320f5c0bb85b3034a040c15287c5018e080c10484eb09de208421a849f019510d6027805b08da0bfa20cc1d502ee16cc13281a502060a943e280c7040613ac277820700b6013c41083ab08ae0c041e583411071069620281d5020e09540bb85b304ca1f1410481a483ab05dc2d980e501fe0754063433d80de1aea063c0c701f50cbe2b288ef105a2112188c26704da20da063c0c70f8a1934101825883ab02140ea4265842605de197817684a309cc3364177867a0944132840506921e741e783ef0f8a0d041ba84e901f60214153841902ee0c4400a86370176079c42b4311880a0c441d785c511be177402787bc8623015402d85dd04821ef2132c0e701be039407f8391087610b400282a7083e07b4458425184ca03ec3e2833d010a02242f18405069219c41b284ed09d20c44012846108421424139817303ae0944458426581f210d43e28265067a0c4620283490ce20d9427483ef08c2142430085dd0622126221ac0f901ce037c07280fd08ea10b421a824107961e5223ac0ff01ca037c073843b8f3a193421d8258865f22a40468405094e21d423a8119090205c4248848507ae0cbc19f83ed0c7e0cca248c415004216342ba85dd10f20cc2242c405064e0ea445588b8890322a423a8875094e023406f82091156069c268833288eb21d4454840506921e741ba83ef061e0c342f186050c020ae41b244518d8206e438a443b83561f120eac0890bc5067e0b981d5033d0ede1d783b7074d10d60448433805a03ea217c2b9027a119a216c0cd002a021407d4409823210bc06643b7876213d44874361893e076c090433d8f8a0084202833d005f004c1a8802e867b1f14202849f03b60cf412a817702ea0a9c26c84f30242005410684410f220a0a090c0890242069a19ec1a10346048c04284f3083e0a9c26c432b80de1bd2160c0850679099624f84ca843b1b843da86d48433189403741eb80b60052095c5f5025608620c8c41f0832141a0c5c4b30282070a0bfc21d115e12cc0e04119801e000c06640d587960352060c4f9080d02ae273851c807b0304393817f0e6a1d840c886d302e21abc0e9849d00161bbc12d852109c209f41bc85770af215f43c687090bde15842b48541095a12ac1c984f7007a02ac248806300d20454396847308a100f6384852109c21b4c03f80fb017a07ec0c58119007a076409988028323002c377825b04c905fe06087270e621cd414686d300161bbc12d876102fe1abc0e980830e6e0de43c6857d0e1212a42a08409014d05fe139825b093e171c0b98521022a0964270873703ba0642087c3c5017e157a060c32b021e0cac060849d02e202341e588cb03a2234424986b681830304195810f920e099c2da85c10bde14fc47e84f504fa0b040e9843b11aa09bc087868e81830cac13383fd120e16d42f78529095223f42dd85410b6e14cc24f852102fe03042e381d702e6132c1398353006611040f2807f038a106c12c81c10f1e07ac048814b086613cc21080a509a60fcc1aa847509020d0418382c5063a0c6c3dd842d0baa161a060c9070b6a17bc47e85c10a7e1cdc46581d1086a030435b432b86561a8c1b0856f0796138438f81b9081e1b1c2da85b70b7217bc2b4854d0a7201bc37c8273076e1b8c28e851908d213d424280bd017e03ec391808b010e128c27481d901a212cc4318133049e079c11e448584be03dc0fd8063022a11460ec813302c90ede13984e1114613ac27781e10fe217340bc814101a219721b0c32b0d460ff438c83f30106188c2da85b70b7616e42f785330a721c7c0dc85ab119a1b1c24181d904e614841e584e100de1be4099836109d213b4259855d0382146407e8257076d0d86148871f0e460f4c149871108e6155c048855d096a12fc400432b86c205c419543618796127c290871907e6121c37c832b0b8e05cc1378441115e12cc3c7433d81120052093c4e7017e0d82060c23f023e07843f88613067a049c0ba80c10029104e27380bf0825113e137844e85830b0434181d10d4510ee27e8698886b13f435e443389fa1bfa204c0910ab9042e03480a8807b00f40854407807a12121e4c03d125d0dfe01e852e86bf00f4298414588da0514233426584ca074413a86270aed0d760f3855486b312b4291845106710d4e0eb860286571c7c0dc86c68633023445242e983a6185a16dc1d311950b060e98864853b0e641ee426187960982143c4db050b12cc0e2417182e60754250403d82e200f414283c50ce90a160b8803d077a19dc109865f0c6a099c39b85770bde10240b8803d076213d427e867101ce1912141c4050bc6041a140c17702ea00ba13dc87b022108d614e8235065603ea127c08701160052106c435086614820cbc0e50bc6181414f4171879600f20a1c2b506c9032e26881a6807b00f40a181970196199c1fe8287050a05c433982db07e202f42e788a90496091c307865903a623120b8c0cb0cce127432c8431092618ca065c3fd0b520b0405e86730196093c3194143832e05c4106827b05020a0c0a18213081e16ec2e085470a7e1cdc1e485d90c55050e20780bd0b6e0a6418c82670b8214fc46a863107fa16d42f785290952176c14182850cd60ba419d81bd0122187424e88d30012050c13e431985020a1c1f8835e85d3170429f85b50bb6) (ReplayFast.packedGroup 6 0xfbc18483430b9d019631185b90a7215342db85330b6a17bc1dd83f309f615c428c851b09c2139427184e7088e148424b84c7006e006c08481f311ba03dc079846b00ce019406985cb1122154c1e4835f0f5e046c1858081063504a631185b50bde04a431185b90a7215342db85330ac216d42f783bb07e613ec472857105ba0fe433f86150492090c28c851b09c2139427184470a42120c0ca831d03e60c2c46e837f084506660eb817304e2132c04281e904b206fc04b83dc829b13ec188820e827f00a401e86230b7214e41dd847b0f8904a647286b2824f13843e24125817e0afa07ac50107190306014803c814b13ec1444057893e134a019c1d30d2900a61e580330052015c063845704ba030434a8213014a121a02bc0c7005200cc02b84570252030612e825b0d1102961f886a68053031c01983cb00ae00a41fd86f280531a741e585dd0e2a024404a809707fa103c2da85b70b7616e42f785db0ad20a642a0854d0a7204a436e825f014a1c5c05f812709ce0ecc3a281fb07ca147401483590579029630280fb00fe023c052829f00d21c2a019c0f507e600cc17486230b6a14dc27a834d0952232c0e58261048e176c1fe80c7080a015c13983f301820c241f3834307de049407e81c50b5a05ec1534125880a041c1d78091041503d61f9803305d2188c2e0853f0e6e16d4063840500ae177407381290122176c1fe83f30d160c240ff82610556091c1db834307cd0306086869680670fcc063803300ae10ec1fe840d0b6e16e42998539027e03042d9814d07e60ff420681d901820f2c2dc854d080a03d407980f711ba033c031820904a211cc092816a829b0fcc1fe840d03b203042d983cb010616e42a685b70a66101413980f501e603dc46e80cf00c60824083825108e6106409285ab02ca120c0dd88c081eb0fcc08686390dee0f2c1fe840d0b76150404185b90a7215342db85330b6a176c2f7840504e6213c07a841906120d642d588cd06b6147428c84f7080d03061e583f307fa103404185b90a7216dc14c8533043a043437b8639024e0a4c27383e5068e147428c80c1063904fe1f98083018e10141a4821307de0904183831d0906148427084ed09d200dc25983cb021a147428c863908d213e427b81d910c605ac203802b126500ce1fe805702520fcc20685bb0a8216dc29985b50bb6177404a809101ce08542028273070207040ec8133027a24441f7825106860d240158083014a01a409f814d0dbe1b6c184861908e614341cb816500661ce209fc71d06120a5430c84ad119a16ac14e8478827b066421a82a68253177404b809501ce101413985b303c204fc094860b027a094449180330a0a156c10841c18bba02441f9840d0b6a176c02b80c70d3e0a5425483cb0b7214e4073827303b204cc0e08257047a13d428285030a321684159426187fa099c130445784ce047a21dc10d0d2506360ec84b5031910d60bd81c08867196c29043858b36005a09fc26f03c209640bc8923028204fc2ad860b070910ae13687ec856f0adc15343c388fe05f215bc47f04b10a4e1e18292806300e40184145856e05121dac3ed0c350ece1e2859885c3031c01e426985c216f20d7c269035d0a261d98288857f0eec1da41e584e60792149c2930b31081e30081fd896e148208fc3cb120501de2ee87f100ee1952023c27101ce011a02bc0c7080a015c1a4821307de07f413880e70bba001c30880790a1e026415380fb00b6123408f82bf1236148202bc0c703fa09c42ee86110a1e03ec02b80070199015e13887f100ee1fec04c848d00ae081c29043fb900e103a1fcc67f01061b020fec0c708560fe40fe83fb0bf2073c2b586230d810fe613381d303a21a0433e84fd07e60fe2215c8cb121207f220cc10d0de90fee34f81b90cfd04a630580fa806f04a401b803301f500ae0158432878f058c3eb816883d305cc0f443ab879e24121d2c8db075d0cee281850506750a561fd8294867b11c4210429d921a1eea0f4c13f03d2096210bc141042d07a60f4814105390cee110882086570d241bd42b984ae02ec32642178a0a08e2016c349005a014403640318b2a085c290402d806200b41bd405180a2015415f40e181f2004e070842a800f004c00387a50505099602c804f02d1095607c87bc845f0b64169876a84170aac0ff4209878e17b2101c6c50c761c7202ec349074a017448241ff87f60c2419d41fd865606e419e41d582e608ba0d2c495004214820ccc47d0f5105de18388c2829b0a64093413d83c208f208fc0cd079e0d92063c177018e040e04684a711a1031e09e81d502ee16cc06380890206021400a80f9023e1f142758405020e09540a682b90732076c0d0414d880a041c129820b09d609542ee83ab10b601840ad851f0341040e09e81770b66031c0428089002a10140ea82650206016c027805907560e9c1a782a50f8a13bc0a6850908ae0c041a080f9033207f43de41998a12115c0b3816503fe06620a6c1e10a0a208209ec1770b66031c0428089002a10140ea80f904ca0f5c15a81a5020e094c12a87c509d6047c105806b00c204f40a68399034106960bb87c504ca0a942d980c7010a022400a8059009e040c04883d7056a0ec403f81a505ee165c0e58850834b0bfc27784eb0b2e072c28f846d11ee2082065c545081d)))) (q (q (q (ReplayFast.packedGroup 6 0xcc00f80010012032c01e840f0b6a17bc2028065048a178c03782510daa030c00940a58002002407983fd0066007c0b88065000200242b786e10dbe0fc4221810d0b721b5429c80a5007a101407380f481e70f0437040cf84e603440a0859d06ba08f2000c103000101f620281970755019604a807c8003000400f8033001215bc12284e1079609cc067824100ca00f42ec8405114e103c18785b90506178c2a68097025201b407d83230f79033e00f8001006615bc25184e9096609cc4698601048a0504065803d0a0a17740738405012a053411e4001800200cc24e856f09c20f2c48385b70b720a642a68539019e23c437b40cf8012090401983f1017e1d141b180f301ee17b414880cf00c60cfc12a83328003007c0198171093a15bc0048037000200f448385dd012a101407385b90a720f2c07a40018796002420a84e1003e0e04092833707a61a840c384fb000206140ec882881eb138401b8871008f04cc0ec826f047a053401580f502c9007e0658033008e15bc170803d003e040e12d8456803f101427083fd003e011c36183cb0432103c35d85b50b6e16e413885dd01ce176c2b485390122146427a81030692229c0bb83ae820719fc12f84e103de1b1401080bf0ff612f40fb40cb806615bc2708065877610dc207401f8796007c01980470ade1384032803d05c2176424981b90e1a1a7c10c8069039e1bd42f380ca80cb00cc2b784e10311007e1e581b900660ff402381ef0ade1384010821d007a0b8400f84430816040c38e83df037e1c0c0e682710bba0774415401f808e06e4032826d07fa16d42db85b90b8217bc14c854d0a7214fc2948737095e1c7405f83b30156237400f80f6843b0494310871c803f007c15e414d83ce053210dc37307a1084e45785a0841f0f9419c42078762081a102c3cb083907b602386b8823702e408d41e1844a0cea0e6c1cd04ed06ce449816a830f13ec2d1418383061c3c0c3878a83071ff40c18826826309ec3c1410388861aa2069c00908861a32063c7c1030a1ee2056c1d905090206263852080ef1db4098876f058e1dd2014c7810e9e0e243b94009806607bc0238273018e025404b8009036e01da004c1ef008e031c04a80d303de011c0638273012e025445187cf0376210c491808100520e04056849d0ade0024285820508de119c269816505ce049a056c8a3015a147c2ad846f09a60cfc1e340c783de011c0ec81ef008e09cc2b784ef09d612cc0e2818d04c5020625a84b7001101de45187ce805307bc023803d005209cc2d988a30aaa01f41414065862a0192023c0c7008e1acc0198077007a020435d84fb018a1b1414486c280ef16cc08186c507e2043403b86ba823713740f640c7818e011c0dc86de818f011c01981030796031c01e826d03721c7427d83f1041d031e0198103018e0f2c0dc826d07fa1a7c38e816f039e0fc422188bb021a16d427a86f50ac609c40f085dd01ce02440d9823c808f233c0238267042615cc33d811b05c1084e46780470aee15fc2f7856b070e23f403783bf007a13d435886b501ce19c41d8840e820713c42b74047919e040c16d82670796103c2da85ef05ba23f4037803d09ea011c33e4103820600ca108c6110a1d082e2b4844c84131ddc103c22f02fd080e3bc8853059a1dc20ffc75b0aa21ec4077874a81ab0ef406a41fb894a23fa0ccc25b033209e20fac6010add02ae1e280aa83e70bfc1ea41e986d60cc20f2c87d032900de21e8036827f15a427f816d027d062627d818911c9070612d84de824f049c47541bf839a077c13b40838106074c053419990f607ea0c7c78903c905fe426885d05aa1de2093c877024d04c63b6876f0ed1049e22e8465038503063ce860506520052040c3bb07fa09ac28080c107b6083a019c029010200f401986f102370e1c0bf85f8806701940148081007a0eec08d8127026223b43e987a101ae00ca098c6210f42035c36b412787b60f6406086f2823701940148081007a0eec062811b09f60e1c3e986210bea14e40e98519024e1a2208dc3bb00ca13ec08d818f0a321384098418f8bca05fe2b5823682631a7406286dd0a4219842418497096e131401b813102fe1b02098c4fb07be09b447281cf02de17cc2fa818f0bc1046e084845081eb11a42628432818304c406b80f48103046c04080c082370ff40328029023600f41dd83b90b6a17bc2d381310de6031427d82dd0ae21c5c12583450b9e1fcc19a871482370194014803d077216d42db85b90bde0a6429c81310de60194014803d07761b7427d811b11ca15c428d85190e2e1b04254846909c204242908661092e00dc0bfc21b021200dc138817f002e04cc431817902ca181447980fa832b096c13a417b811202140a6c0d104a104fe0d081f50a4104a605e80c9018603cc06782508237139c43440178266005c0e1818d02f6081a084c49f033101960328029007a0fcc040c3bb09f6243a032c13f005200f41f986230b6a16dc2f7853302620194040810909f610ec041841907e6105c144848308621bda084c7f102f2034e0f0823f119203443f5408180ca00a401e83bb07e6053406286230b6a17bc1f9820311ca02943614065805200f431185b50bde04c409f83bb07fa0fcc094827300ca1b542b882dd0952092c0ec81330aba025409e81050dbe) (ReplayFast.packedGroup 6 0xc7c0e2402f83be002c01b81870a4a100c01e80df012e09ac27e82410a4e04ac06d4025839e074c104401d83961f14270801d004a00cc139804506a605b420d80fd0482073c12a84030b8a099c27e849b0fa203b43df402580160a1200ec1ef04821f140e5802f115203ec04280650b8e09cc0ea80450882106c08d84db01fa04142e2802509e622240a4814b00ae0d0403e801d0fa21efc075876680cb00bc454818500ca01740e8825b063e05fa02ec177051a061a017c7c509c2127c0e580bd006603e413681a7022a082c123817703be07e42b385ef037a061a002c091000a127c290802f001601740e5849f0a420244022826d0092235412d81d10aee15e412e85ef03be13f41c983e3027d01760e58285008b171c0b9827303aa1104143402f805e00e600581cf04aa0de40b6402f893e14842708091005e02f445480fb03e2021401c80450382097c141827300c9011613381950aee096c0ef8201022a171c0224051807a0074126404586f206bc0bf403981f602140f88091048e149401e804904e60a0a017c1ef0482127c29084e1005a01240eb80330f6d00b6133819500de096c2bb81e50bde07740ea826f0311001602284d100160904002801d0a1620f2002c6610016090427084cf03960244202802d01f600bc1d8800507ae05741b880750072000c015808b0c6e0b2c1078289062500e607d84c100ea198427084cf0396024404782830bc60c341298273098607d4127842f09ea0c4c024400581f61014268800b0cc2133c00280350071001600583cf00420ec407d8051000a00ac04582ff054e0a8a028c1cb00a2021c141827301190146005858d0482138404788f500e606ac12c827300ca13f418985190e7606fc0e781770856177a017c0fb080a134433084cf005e1f3401c832b0b0604942c6832703b2093c03284fd107900e601c875f0c120d3c48540398bb2040a017c02f046a0ed41b5402f865609ec2c6820505122102016c405001609042688661099e024407c802f076200e4102802d036900e60588405007200ac0c880510b06171402e88db075101460c8837704d2236c1d3403986060c142e28377064e22aa017c6610162002c07c8405048200dc267809100a213d402e8119004217a420a809d1236027c0178039016e23a41cd839101ea0bfa05bc14702cd00be0c888db019a0ebc01782df05c61274199409f80560bac0c883a4813b1e54193802b01990176202834906ea01741f783a90c0a03fc049c07b04b10146048809309d20dd44208795110e171442d846100a224d441f8805106a0b14157409382321634420879701361d9c433883c8093061c0498176808b011401e800b0092027c04e801d0a1609043cb883d0ece00ac45f805f01ae1f4408080b711c5017e12381d303990126005801d0a16090440b40458122037c202800b006e012402280030365011600580370196011412087cb00be116c07c856f0f6e03ac3ab805300d601540b185d708de171202fc091026e014c4738162808b0e0412080db0fb205843e5805f113a01b40aa80451016111416282631021012601b80cb070203940fe824101b61f640b0805f113a01b40aa880b088a0b14408804904c507f601b81b3805609040b0c1b301b5037e2028273031a23a407280df001600dc1208161050600ac0b5820d08e6043420f834f07de0a9c24e856f049e13342c8416182f216b412c81ab03f9036e0b0816300561d72046c271011a002c0e580db037e087c0bb40db814a09f42bb85ef04de05fc0b680db031109be0de837904b9067e1378384831f09cc0cf818f07310a563cc8859062e211a149c8250f36206a148c46f067909b6133826d02ed082e0e8825b11aa09741058578851313f4124428583da07440e74185843207440c2427b905e20e4169883a84f3002c0e7421f843e061a101c20310a60b6416788548303119c004c0090841043e1e183ee80cf099c1e280bf04b61cdc2738181021e1e14323857b09f2019c29c82bd0a3909de27d827e83230d241a880cc82fb096411e819102f909d613885dd000e1022131c3ad1045000600085fa84c300042ff425f80021c2212ec0010d7d095600086d884970004380424980021bf2123c0010df5090e000872e846f0004383422f80021c92112c0010da10876000872c8433000438d420f80021c4a104c0010d21081e00086e883ef000437641cf80021b920e6c0010d35071600086aa837f000435241b980021ab20cbc0010e6506260008704830f0004390418580021b320bfc0010d9d05de00086c882db0004375413180021ca2096c0010dcd04a600086ca824b200415a82fc823f0ffc29585f50bee223429d820f0715043625982630389019600080650d7d040e1b58075011d03d619f82a681e70824103884b02fd034e00086e509ce1c92065c00110bd0296000812c80df096c098400b8002002a032c0010e0a0a34380401d80020072023c16d094100ce3e281090162075200fc06b02c90026300834a80030f2c019856f09c2011c122806f04ce007c0b880650002002410c80cb007a10142f182510186047c009825d0d0d011e1e5806f04ce011c12e811e808f01bc019856f09c20864004801f02e200dc065803d080a0ff403280010d1a1a1c06983f101ce16e4487853909ea011a037c3cb014a)) (q (ReplayFast.packedGroup 6 0x4cc01a40318a4203ec0058037000a00f445a80390306035406480c3006100e61048621037d00d60168095012e0014138800b001200dc07d813d020a18141f780b3002a00ac01a84d909e608340b2403583c61482016c00504e223a4099819f038612dc15d85208043001407d80c9018602f40048003001e008429086610102123401680318aaa005a016c25704e209b406587fb020e23a405083f7007a018c1de880d01ee05442a4823d0bde13d4293402184ae001413880fb0192030c0048003001e13a4276837506de00842028105007a00b426784d100620bcc0a78028806308cc11e815b066e1184014402d805a062c086402d81960ef43d387d300910086128800d021d003e00281090f8a127c13684e1004203ec1b7802d05021014007402d83b6068a010c1fb000a042404280210182177402280f9009e07842df83410f79000e0048005054a000c0168031006a021406040358012000c0168031006a0a940028271001600dc287808f11ea041c474807301f20fa401e88af00721484330837d098a16542d082f5027500e600288af054a10fc1b88039000a0cdc46f81c901960ef43e980490f5500e605680cb077a13ec3e980490f5900c601a82a5000a09c400580dd01ce0344160807500e600dc12c822d016a00c4080836a8063198406d402d80060024152800504e2002c07d860506ee0db41b987c50a4219840408439006e123426284b7005a03f408080a107de09a403d8231045a0602016c7c5001a04142d680cb103d00361f78079020d000e00482a5001a000c07d837706da00c429086610102123415383ef020a01ac0504003800a038c00182a508b604243e281fb06e20a840a180218f8a138400ec26d001f00e401e4009800a09c4005856f00121054010801d0232038c07d88a9001e00b4304857509b622bc11e81350b8500b60058119093a001419684d1099a12fc19f800107ae0814016805500a6013c14981c3019500b600081ff00ee032c475839f00b615b2007c0e30006003c010827107d60c941918251020e1fec02d804f115e13cc106802985fe0cbc000401d801615bc0048415000a09c400e83ed07d60c3c01d8337005203ec01688a1015e079c083823d03760262014c08b049e0344014403b80120074187800504e2002c2ee80e7013205c401b803b01c2093a01dc56f0042105424e800501f600b40f388a1036e06ec11e84d70aea0a441998165067e24d2016c0fb0ade105424e8015115600ac19984cd067e00041eb887300ed007624e856f00160074202891109b2093c0c984f2803b002c2b78021082a001419b856f04e20a5c00e810707de136414780b3017203ec4548259047a06ec2e1401d87d20074127802981f216ba00ec49d06d20cc419f8234801312742b78005048a007400480e301ba03441278585061e1334080802c80130074122856f09d2127400280090a0e16c423080290076013c023874700020f5403b810506d5011e00e849d0ade011c07c837706ea0aa403b8000808f0fb407d8325064607cc1bd403b820a00b41f680790132181400a814d017500a62b784e9003a141c23085b1057613b4122849d000a09c408383eb0e8e00043a183d500d200a403680770ec6080c22981a901f500a61ea800108c2118c01e800d00c2063401487ab107e201441a81b1055a05fa014c22102b6056418c817c8013007401e8245093a0c540028271042a002c004810707d61d1c000874307aa01a401d80290b4a23ac179842708b21d243be877b088a1d543bf8477084a12240d8886f0ba100a6002802900a608e411e815b04ae005c25080cb103100ee44f806d005100262b784ed048a13a424e827100760414004804700f201c40f44047813212cc067402d8e8e05741b58001113e01b403b400989da13a424e8009112e0c343a3802d02ba0dac000806d099a01da01dc56f09da127402c823d04ae011c00480d9061a12ec26084bf065a128401d87ee808f016402d846f08ce130425080370fdd00762b780050bba039c2028349114e176400e830d123607d407d80130a0a071c127404586921e74202810904e2039c2ee83af07de001c03c81ea8073100427d83bd0935007607385dd06ca1f243384001841e099c000825b11aa15dc2f78621007208742028131003a06f420180e70bba04a42938217051613d42eb4039801604b4120825b0c421cdc10e85770bde09c40738131080600440de827f095204a427a813303b221fa019c40104ed00be1138240805b1084247836b08210076098820f063e0922002c005003a00bc3e284e1006609f4005857d0482150401c802d017a03ec03f80a301d6076c3d180fd0f9500ce3e2824709fa00cc0eb82730016090420d85c5102d00ce12384fd02ee061c02e84b903b6011c10c402f806609e412381bf008a05dc0ec802e808b091c27e816f0972061a019c0390016099c0ca85790afa15a42a082410066077c02280510826015c0dc87f70485015e20281950afa15042bc856906920fbc02b84e1022202f407d807f014d015e2908661091a1ea43d1404584ce06542be85410aee14b42b784e100de02f407d807f014603ac27e85428067099c0ca857d0a82002c05281cd09be097c0c48403021609243fb824b00ce176411b401d803a017c065800b004a072c01781d3014a) (ReplayFast.packedGroup 5 0x9cc20d817303b6063c265402f82da0a341034027800a12fc19f81cb001611cc01382850196061401784c7034e0454136805d0f8a03ec27080bd033100be0658473000a09c40e5808901f20214068801f005e0b040f38258805f0014138833f039622bc042808901a211cc25f813900d605a40b2812311be05142108003001e069200fc271033a066c0178139003d00be46c83e10571009e0e581090047113c099855d02f2006404788f30be10066084802c800300043f080230ea20064029802e8033008c3a880010fc203c43d987d900821f7400c87e90a2a144c1c187e30fce164c0a985890faa047410a83a080330104011875100021f843ec80f10f6600643f183010a2e009a00cc0230ea200043f087d901de1f1c00c86430fcd006601f80410fba006400087e100461d443ec81530faa1154032858f11220d5c3ed82ef0035010600087e100461d4407787c701e21ecc05787d900821fa41d1822b01d1010600087e10a2a1f8c172801a807f008c3a880010fc200fc02080430f8e1f543ee87d902a61f8c28a82c30fd1009e22987e68047006c3ec81510faa008c17387dd009a0bec3f182f10fb610a422580010fc201a401385c90f6616042c583a100ca085406b83810ea61f1a011c0010fc2008c3ee8059005f1f8c266801a80470e7402a80010fc211643f18061122a1f6a00cc001077a1f82000c00100360be403880190fd2002c0b2816b0452090200cc00100360be43a8800b00e200643cf809b0f0e03e43d980eb0fb21f1c01781648033000400d82f90ea201c43f182ed0fb60b8c3ee8043089603f43e3838900de01943c3858f1122006426387e4800301c43f180230ea2016c3ee8073004601c43f18751003600043ed805b0fba012c19082a301d6086c3d9404b80e21f8c011875100021f6c0ab806c80471f6401181510fa9008e03887e307aa008c3e3839b0fba015c03a402387ae008c3ed89010fce006c1ea804b0fd20e541b38340809701c428887e2804701c43f1801b00ae1f7411d80550fd222cc3c383d706aa008c214804b098e15643f28891062e0a6a03ac61f0fb501ce22487c680e31f64038815f0ea101c600d82f7008d01be07c806d81d61eca034c2c508d5019e162889480cb0b14158400185ae0002030c2d30001017e1e6800080b70b440004059859a000202bc2c90001014e16c8000802f076400b405180f204f2027c2b707dd011e0348000807719e439b403581e60c140004031855a0002016c02d03b200c2016c4c9092e00141388035005a117c0998259022605e4050802b01a100d6002827101fa00d40dd8141042500c6002803101ce))) (q (q (ReplayFast.packedGroup 4 0x14005801f0396074c0038109026600dc0108267078a00ec3c98646800f001400f81cb004602fc12d8271001609b406583610066139c1e2803d033200ec2ee8007022a11a43f7842c803f09f42bd854d004602fc0028271004e101413e857b0a7215342bc8569017e0024001801508260f1405581dd01ee11a400f806300520e3c01a402781aa0f4c07b8063008e000c000888e8047096c00286210e6e00f42bb857d0bba17bc2a08197012206f40088009044a12a4121878f010606e2010c1b909ce082200fc04f01260fba00ec031023d00561a08001800a134425f801f08e60cfc0118000801b04cc01b816511e600b2000c4d1098e007c239833f000208fc29084e1003a09c401b85dd01ce101400382110c221fbc00a80fb03220032000c4d1098e12fc00f8473004e0cfc40888151026111c23b842500d2172c2e98891102210940058037091600bc000816b022e0bc417c8809101e0f14033401f8016007c0848004803f0014010833f01f2021404481db08e609c4068801f115e076c24f80030a420684007872a805f00bc0f6402181f60cfc0ed8473004e12fc263803f034605d4020860500d6010c01080e30481010e13281368083076c09081a70bd6033408c88db025e001c01e8521116a105413080d5066e225c1118294807f) (ReplayFast.packedGroup 3 0x188401c800d82120a12000c001001a002c0048013002a007c0ec875880270024003802b09aa005c00f400d808e002e2398009003e002400380c50212005c0ec800c8003001c3e9803d0016018c023800108e60f3c001803480171f4c01e827d0afa15042ee80910151001e002800b000e073c0fb8009078a0054017810903b20064012881d00fe14f42f383d2800f001c00580d3045e02fc0028023001203ec10c83f5004210140098015003e05ec3e181d9037e00dc28f80c70035008e00480f9000e08bc002800b04320fd4010801904e90086003800b01a608bc05f803d0a96009a00fc05d0431001e01180bf04b6)) (q (ReplayFast.packedGroup 2 0xc400987728007002c02f8007021209b400181770092061c258800f007a13ec00e400f88060d24202804507de13d418381ac8007001c00a803d01ce0024001800e8017000400680070016074c0e88015007a101407383ab09ea096c13f840302fe04240e2400d800e03140068024802b00040e98007018a) (q (ReplayFast.packedGroup 1 0x39c13f84a909ea21fa003c0010006032c0e58133000e09c40058349080a17741f7800900a1002e00080030196072c0c3800b00be011c01e83d5024e) (ReplayFast.packedGroup 0 0x1413880010396003400180cb0266001c0e9801504b6071401e84030022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16357 : (runProg 6 (evenMask 217) (s16357,get4 s16357 0) p16357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h63 h64 h72 h76 h78 h79 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u126 := (R u128 (R (R (R (R Z3313 u96 96) u112 112) u124 124) u127 127) 128)
  have u120 := (R u128 (R (R (R (R Z3315 u96 96) u112 112) u124 124) u127 127) 128)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s16357 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z7559,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1342,(R u63 (R u45 Z2394 45) 63),Z4322⟩,⟨(R u8 Z250 8),(R u49 (R u1 Z1669 1) 49),(R Z2731 u125 125),Z5422⟩,⟨(R u80 (R u79 Z757 79) 80),Z1868,(R u63 Z3018 63),(R Z5675 u112 112)⟩,⟨Z1101,Z2189,Z3619,Z6867⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7664 u40 40),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1390,(R u113 Z2521 113),(R Z4401 u112 112)⟩,⟨(R u8 Z365 8),Z1759,(R u120 Z2776 120),(R Z5457 u96 96)⟩,⟨(R u84 Z921 84),Z1951,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (R (R Z5727 u96 96) u103 103) u112 112)⟩,⟨(R Z1143 u94 94),Z2232,Z3684,(R Z7087 u40 40)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7716 u28 28),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1462 u76 76) u96 96) u124 124),(R u113 Z2557 113),Z4475⟩,⟨(R u78 Z491 78),Z1815,(R u128 (R u120 Z2875 120) 128),(R Z5533 u96 96)⟩,⟨Z980,(R (R (R Z2078 u72 72) u103 103) u112 112),Z3395,Z6541⟩,⟨Z1196,(R u12 Z2255 12),Z3764,(R Z7267 u40 40)⟩⟩,⟨⟨⟨Z139,Z7825,Z139,Z139⟩,Z1553,(R u113 Z2615 113),(R (R Z4536 u96 96) u112 112)⟩,⟨Z554,Z1848,Z2946,(R Z5601 u96 96)⟩,⟨(R u84 Z1036 84),Z2159,Z3528,(R (R Z6831 u28 28) u40 40)⟩,⟨(R u93 Z1281 93),(R u45 Z2303 45),Z3860,Z7505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7633 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1353,(R (R Z2457 u16 16) u40 40),(R Z4328 u96 96)⟩,⟨(R u78 Z290 78),(R u113 (R u65 Z1695 65) 113),(R (R Z2755 u56 56) u62 62),Z5434⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z1873 45),(R (R Z3047 u124 124) u127 127),(R Z5693 u112 112)⟩,⟨Z1112,Z2209,Z3639,(R Z6951 u40 40)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7671,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1395,(R u49 Z2525 49),(R Z4427 u96 96)⟩,⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z1763,Z2787,(R Z5481 u103 103)⟩,⟨Z934,Z1963,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5763 u103 103) u112 112)⟩,⟨Z1148,Z2238,Z3719,(R (R Z7120 u28 28) u40 40)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7735,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u29 Z1474 29),(R u49 Z2577 49),(R Z4515 u96 96)⟩,⟨(R u78 Z503 78),Z1821,(R u128 (R u120 Z2881 120) 128),(R (R Z5537 u96 96) u112 112)⟩,⟨(R u84 Z1018 84),(R u109 Z2110 109),Z3432,Z6741⟩,⟨Z1200,(R u12 Z2260 12),Z3793,(R Z7312 u40 40)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),(R u29 Z1564 29),Z2628,(R Z4603 u112 112)⟩,⟨(R Z562 u76 76),Z1852,(R u126 Z2978 126),(R Z5620 u112 112)⟩,⟨(R u84 Z1040 84),Z2165,Z3564,Z6839⟩,⟨(R u93 Z1293 93),(R u109 Z2318 109),Z3866,Z7510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7637 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1358 u94 94),(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z4352 u112 112)⟩,⟨Z300,Z1712,(R u120 Z2764 120),(R Z5438 u112 112)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 Z1917 109),(R u60 Z3054 60),(R Z5711 u96 96)⟩,⟨Z1118,Z2219,Z3649,Z6975⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7690 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1406,(R u49 Z2532 49),Z4443⟩,⟨(R u65 Z440 65),Z1789,(R u63 Z2807 63),Z5509⟩,⟨(R Z960 u20 20),(R Z1975 u110 110),Z3319,(R Z5802 u112 112)⟩,⟨Z1167,Z2242,Z3737,Z7176⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7761,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u29 Z1483 29) u61 61),(R u49 Z2589 49),(R (R Z4523 u96 96) u103 103)⟩,⟨(R u12 Z515 12),Z1828,(R u128 (R u120 Z2886 120) 128),(R Z5567 u112 112)⟩,⟨(R u84 Z1023 84),(R u109 Z2122 109),Z3488,Z6794⟩,⟨(R u8 Z1209 8),(R (R Z2290 u76 76) u112 112),Z3810,(R Z7351 u28 28)⟩⟩,⟨⟨(R u65 Z221 65),(R u93 (R u79 Z1591 79) 93),(R u120 (R u84 Z2667 84) 120),(R (R Z4632 u103 103) u112 112)⟩,⟨(R u12 Z580 12),Z1857,(R u126 Z2991 126),(R Z5653 u96 96)⟩,⟨(R u29 Z1050 29),Z2176,Z3591,(R Z6848 u40 40)⟩,⟨Z1316,(R u45 Z2330 45),Z3881,(R Z7539 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7645,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1382 u28 28),(R u113 Z2511 113),(R Z4379 u96 96)⟩,⟨(R (R Z349 u72 72) u103 103),Z1736,(R u120 Z2772 120),Z5448⟩,⟨Z901,(R Z1945 u40 40),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z5719 u96 96)⟩,⟨Z1124,Z2223,Z3660,Z7002⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7705 u28 28) u40 40),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1410,(R u113 Z2553 113),(R Z4469 u96 96)⟩,⟨(R u65 Z452 65),Z1811,(R u120 Z2869 120),(R Z5516 u112 112)⟩,⟨(R u84 Z970 84),(R Z1998 u40 40),Z3333,Z6049⟩,⟨Z1184,(R u60 Z2248 60),Z3760,(R Z7230 u40 40)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7777,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R u113 Z2604 113),(R Z4531 u96 96)⟩,⟨Z528,Z1838,(R u113 Z2927 113),(R Z5593 u112 112)⟩,⟨(R u84 Z1029 84),Z2151,Z3500,(R Z6821 u40 40)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R u45 Z2297 45),Z3830,(R Z7501 u28 28)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u113 Z2708 113),(R Z4676 u112 112)⟩,⟨(R u80 (R u78 Z708 78) 80),Z1862,(R u63 (R u60 Z3004 60) 63),(R Z5657 u96 96)⟩,⟨(R u93 Z1082 93),(R Z2183 u110 110),Z3615,(R Z6857 u40 40)⟩,⟨(R Z1331 u28 28),(R u45 Z2383 45),Z3885,(R Z7543 u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7573,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1343,(R u63 (R u45 Z2396 45) 63),Z4324⟩,⟨(R u8 Z263 8),(R u49 (R u1 Z1675 1) 49),Z2734,Z5425⟩,⟨(R u80 (R u79 Z758 79) 80),Z1869,Z3041,(R Z5680 u103 103)⟩,⟨Z1107,Z2197,Z3620,Z6876⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7665 u40 40),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1391,Z2522,(R Z4402 u112 112)⟩,⟨(R (R u8 Z374 8) u16 16),Z1760,(R u126 Z2777 126),(R Z5458 u96 96)⟩,⟨(R u84 Z922 84),Z1954,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5732 u96 96)⟩,⟨(R Z1145 u94 94),Z2235,Z3708,(R Z7107 u28 28)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7725 u28 28),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u29 Z1468 29),(R u113 Z2558 113),Z4486⟩,⟨(R u78 Z492 78),(R Z1817 u103 103),(R u120 Z2876 120),(R (R Z5534 u96 96) u103 103)⟩,⟨Z981,Z2083,Z3397,Z6681⟩,⟨Z1197,(R u12 Z2257 12),Z3765,(R Z7269 u40 40)⟩⟩,⟨⟨⟨Z141,Z7835,Z141,Z141⟩,(R u29 Z1554 29),(R u113 Z2616 113),(R Z4571 u112 112)⟩,⟨(R u79 Z555 79),Z1849,(R u60 Z2950 60),(R Z5602 u96 96)⟩,⟨(R u84 Z1037 84),Z2160,Z3536,(R Z6832 u28 28)⟩,⟨(R u93 Z1286 93),(R u45 Z2305 45),Z3861,Z7506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7634 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1354 u94 94),(R (R Z2458 u16 16) u64 64),Z4342⟩,⟨(R u78 Z291 78),(R u113 (R u65 Z1701 65) 113),(R (R Z2756 u56 56) u62 62),(R Z5435 u103 103)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z1879 45),(R (R Z3048 u124 124) u127 127),(R Z5708 u96 96)⟩,⟨Z1114,Z2210,Z3641,Z6952⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7680,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1396,(R u49 Z2526 49),Z4431⟩,⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z1765,(R u63 Z2801 63),(R (R Z5483 u103 103) u112 112)⟩,⟨Z936,Z1969,(R u63 (R Z3237 u61 61) 63),(R Z5769 u112 112)⟩,⟨Z1154,Z2239,Z3722,(R Z7121 u28 28)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7741 u40 40),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1475 29),(R u49 Z2578 49),(R Z4519 u96 96)⟩,⟨(R u78 Z504 78),Z1822,(R u120 Z2882 120),(R Z5546 u112 112)⟩,⟨(R u84 Z1019 84),(R u109 Z2115 109),Z3433,Z6752⟩,⟨Z1201,(R u60 (R u12 Z2261 12) 60),Z3794,(R Z7332 u28 28)⟩⟩,⟨⟨(R u84 Z177 84),(R u63 (R u29 Z1566 29) 63),(R (R Z2651 u20 20) u56 56),(R Z4623 u103 103)⟩,⟨(R u12 Z567 12),Z1853,(R u126 Z2979 126),(R (R Z5627 u103 103) u112 112)⟩,⟨(R u84 Z1041 84),Z2170,Z3572,(R Z6840 u40 40)⟩,⟨(R u93 Z1299 93),(R u109 Z2319 109),Z3868,(R (R Z7514 u28 28) u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7638 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1359 u94 94),(R u49 Z2505 49),Z4372⟩,⟨(R u8 Z310 8),Z1723,(R u126 Z2768 126),(R Z5443 u96 96)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z1920 u103 103),(R u60 Z3055 60),(R (R Z5712 u96 96) u112 112)⟩,⟨Z1119,Z2220,Z3651,(R (R Z6984 u28 28) u40 40)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7691 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1407,(R u113 Z2549 113),Z4447⟩,⟨(R u65 Z441 65),Z1799,(R u120 Z2817 120),(R Z5510 u96 96)⟩,⟨(R u84 Z967 84),(R Z1976 u110 110),Z3320,(R (R Z5818 u103 103) u112 112)⟩,⟨Z1169,Z2243,Z3756,Z7203⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7769 u40 40),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1489 93),(R u49 Z2590 49),(R (R Z4524 u96 96) u103 103)⟩,⟨(R u12 Z516 12),Z1832,(R u120 Z2889 120),(R Z5572 u112 112)⟩,⟨(R u84 Z1024 84),Z2133,Z3489,(R Z6798 u40 40)⟩,⟨(R u8 Z1215 8),(R (R (R Z2291 u76 76) u112 112) u124 124),Z3811,Z7390⟩⟩,⟨⟨(R u65 Z226 65),(R u93 (R u79 Z1593 79) 93),(R u120 (R u84 Z2673 84) 120),Z4651⟩,⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z1858,(R Z2996 u124 124),(R Z5654 u96 96)⟩,⟨(R u93 Z1070 93),Z2177,Z3594,Z6849⟩,⟨Z1327,(R u45 Z2331 45),Z3882,(R Z7540 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7653,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1383 u28 28),(R u113 Z2512 113),(R Z4380 u96 96)⟩,⟨(R u8 Z354 8),Z1737,(R u120 Z2773 120),(R Z5449 u112 112)⟩,⟨(R Z906 u20 20),(R Z1946 u40 40),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z5720 u96 96) u112 112)⟩,⟨Z1127,Z2224,Z3672,Z7017⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7706 u28 28) u40 40),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1411,(R u113 Z2554 113),(R Z4470 u96 96)⟩,⟨(R Z455 u77 77),(R Z1812 u103 103),(R u128 (R u120 Z2871 120) 128),(R Z5521 u96 96)⟩,⟨(R u84 Z971 84),(R Z1999 u40 40),Z3335,(R Z6525 u28 28)⟩,⟨Z1186,(R u12 Z2249 12),Z3761,Z7231⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7789,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1501 29),(R u113 Z2612 113),(R Z4532 u96 96)⟩,⟨(R Z538 u15 15),(R Z1840 u40 40),(R u113 Z2928 113),(R Z5598 u96 96)⟩,⟨(R u84 Z1032 84),Z2156,Z3503,Z6822⟩,⟨(R u120 (R u84 Z1240 84) 120),(R u45 Z2298 45),Z3854,Z7502⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1630 u16 16) u64 64),(R u113 Z2713 113),Z5418⟩,⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z1863,(R u63 (R u60 Z3005 60) 63),(R (R Z5658 u96 96) u112 112)⟩,⟨(R u93 Z1083 93),(R Z2184 u110 110),Z3616,Z6863⟩,⟨(R Z1333 u28 28),(R u45 Z2384 45),Z4314,(R Z7544 u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7581 u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1348,(R u109 (R u79 Z2421 79) 109),(R Z4326 u96 96)⟩,⟨(R u78 Z281 78),(R u49 (R u1 Z1678 1) 49),Z2744,(R Z5426 u112 112)⟩,⟨(R u80 (R u79 Z759 79) 80),Z1870,Z3045,(R (R Z5682 u103 103) u112 112)⟩,⟨Z1108,Z2198,Z3633,(R Z6893 u40 40)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7667,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1393,(R u49 Z2523 49),(R Z4403 u112 112)⟩,⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z1761,(R u126 Z2778 126),(R (R Z5459 u96 96) u112 112)⟩,⟨(R u84 Z923 84),Z1957,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5733 u96 96) u112 112)⟩,⟨(R Z1146 u94 94),Z2236,Z3713,(R Z7110 u40 40)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z7733 u40 40),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u29 Z1470 29),Z2575,(R Z4495 u112 112)⟩,⟨Z495,Z1818,(R u128 (R u120 Z2877 120) 128),(R Z5535 u96 96)⟩,⟨Z982,(R u45 Z2084 45),Z3399,(R Z6723 u40 40)⟩,⟨Z1198,(R u60 (R u12 Z2258 12) 60),Z3767,Z7285⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z7844,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,(R u29 Z1555 29),(R u113 Z2617 113),Z4595⟩,⟨(R u79 Z556 79),Z1850,(R u60 Z2961 60),(R (R Z5603 u96 96) u112 112)⟩,⟨(R u84 Z1038 84),Z2162,Z3540,(R Z6833 u28 28)⟩,⟨(R u93 Z1287 93),(R u45 Z2306 45),Z3863,Z7507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7635 u28 28) u40 40),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1355 u94 94),(R (R (R Z2459 u16 16) u40 40) u64 64),Z4343⟩,⟨(R u78 Z293 78),(R u113 (R u65 Z1704 65) 113),(R u126 (R u120 Z2762 120) 126),Z5436⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z1905 109),(R Z3049 u124 124),(R (R Z5709 u96 96) u103 103)⟩,⟨Z1116,Z2212,Z3642,(R Z6971 u28 28)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7688 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1400,(R u49 Z2528 49),Z4435⟩,⟨(R u1 Z408 1),Z1770,(R u63 Z2804 63),(R Z5489 u112 112)⟩,⟨(R Z958 u20 20),(R Z1971 u110 110),Z3317,(R Z5774 u112 112)⟩,⟨Z1155,Z2240,Z3733,Z7156⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7742 u40 40),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1477 29),(R u49 Z2579 49),(R Z4520 u96 96)⟩,⟨(R Z509 u76 76),Z1826,(R u128 (R u120 Z2883 120) 128),(R Z5554 u112 112)⟩,⟨(R u84 Z1020 84),(R u109 Z2116 109),Z3434,Z6767⟩,⟨Z1203,(R u60 (R u12 Z2262 12) 60),Z3799,Z7336⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R u63 (R u29 Z1568 29) 63),(R u120 Z2660 120),(R (R Z4630 u103 103) u112 112)⟩,⟨(R u12 Z569 12),Z1855,(R u126 Z2989 126),(R Z5633 u112 112)⟩,⟨Z1042,Z2171,Z3575,Z6841⟩,⟨Z1304,(R u109 Z2322 109),Z3875,(R Z7523 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7639 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1360,(R u113 Z2506 113),(R Z4377 u96 96)⟩,⟨(R u79 Z340 79),Z1734,(R u126 Z2769 126),Z5445⟩,⟨Z883,Z1924,(R u60 Z3060 60),(R (R Z5717 u96 96) u103 103)⟩,⟨Z1120,Z2221,Z3654,(R Z6985 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7698 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1408,(R u113 Z2550 113),(R Z4451 u112 112)⟩,⟨(R u65 Z446 65),Z1800,(R u120 Z2820 120),Z5514⟩,⟨(R u84 Z968 84),Z1989,Z3328,(R (R Z5823 u103 103) u112 112)⟩,⟨Z1172,(R u60 Z2245 60),Z3758,(R Z7207 u40 40)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7770 u40 40),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1490 93),(R u49 Z2591 49),(R Z4526 u96 96)⟩,⟨(R u12 Z520 12),Z1833,(R u49 Z2895 49),(R Z5587 u96 96)⟩,⟨(R u84 Z1025 84),Z2136,Z3495,Z6811⟩,⟨(R u84 Z1228 84),(R (R (R Z2293 u76 76) u112 112) u124 124),Z3813,Z7489⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1627 u16 16) u28 28),Z2681,(R Z4655 u112 112)⟩,⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z1859,Z2999,(R (R Z5655 u96 96) u103 103)⟩,⟨(R u93 Z1076 93),Z2178,Z3613,Z6850⟩,⟨(R Z1329 u28 28),(R u45 Z2334 45),Z3883,(R Z7541 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7660 u40 40),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1388,(R u113 Z2513 113),Z4395⟩,⟨(R u8 Z356 8),Z1749,(R u126 (R u120 Z2774 120) 126),(R Z5455 u96 96)⟩,⟨(R Z907 u20 20),(R Z1948 u40 40),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z5725 u96 96) u103 103)⟩,⟨Z1131,Z2225,Z3675,Z7029⟩⟩,⟨⟨⟨Z88,(R (R Z7710 u28 28) u40 40),Z88,Z88⟩,Z1412,(R u113 Z2555 113),(R Z4471 u96 96)⟩,⟨Z459,(R Z1813 u103 103),(R u120 Z2872 120),Z5526⟩,⟨(R u84 Z972 84),(R Z2001 u40 40),Z3337,Z6533⟩,⟨Z1193,(R u60 (R u12 Z2252 12) 60),Z3762,(R (R Z7240 u28 28) u40 40)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7797 u40 40),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1502 29),(R u113 Z2613 113),(R (R Z4534 u96 96) u112 112)⟩,⟨(R u79 Z550 79),Z1845,(R u113 Z2939 113),(R Z5599 u96 96)⟩,⟨(R u84 Z1033 84),Z2157,Z3505,(R Z6829 u28 28)⟩,⟨Z1254,(R u45 Z2299 45),Z3858,Z7503⟩⟩,⟨⟨(R Z244 u77 77),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u113 Z2719 113),Z5419⟩,⟨(R u80 (R u79 Z755 79) 80),Z1865,(R u63 (R u60 Z3006 60) 63),(R Z5667 u112 112)⟩,⟨Z1091,(R Z2185 u110 110),Z3617,Z6864⟩,⟨Z1335,(R u63 (R u45 Z2385 45) 63),Z4319,Z7547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7625,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1349,(R (R Z2456 u40 40) u64 64),(R Z4327 u96 96)⟩,⟨(R u78 Z282 78),(R u49 (R u1 Z1679 1) 49),Z2753,Z5431⟩,⟨(R u79 (R Z776 u77 77) 79),Z1871,(R (R Z3046 u124 124) u127 127),(R Z5688 u112 112)⟩,⟨Z1111,Z2203,Z3635,Z6947⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7668,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1394,(R u49 Z2524 49),Z4424⟩,⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z1762,(R u126 Z2780 126),Z5474⟩,⟨Z926,Z1960,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5738 u96 96) u112 112)⟩,⟨(R Z1147 u94 94),Z2237,Z3716,Z7111⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7734,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u29 Z1471 29),(R u49 Z2576 49),(R Z4496 u112 112)⟩,⟨(R u78 Z502 78),Z1820,(R u128 (R u120 Z2880 120) 128),(R Z5536 u96 96)⟩,⟨Z988,(R u45 Z2089 45),Z3427,(R Z6740 u40 40)⟩,⟨Z1199,(R u60 Z2259 60),Z3774,Z7308⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z7846,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,(R u63 (R u29 Z1557 29) 63),Z2626,Z4599⟩,⟨(R u79 Z557 79),Z1851,(R u60 Z2962 60),(R Z5612 u112 112)⟩,⟨(R u84 Z1039 84),Z2164,Z3563,(R Z6837 u28 28)⟩,⟨(R u93 Z1292 93),(R (R u45 Z2312 45) u61 61),Z3864,Z7509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7636 u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1356 u94 94),(R (R (R Z2460 u16 16) u40 40) u64 64),Z4347⟩,⟨(R Z296 u72 72),(R u113 (R u65 Z1705 65) 113),(R u120 Z2763 120),Z5437⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 Z1906 109),(R (R Z3050 u124 124) u127 127),(R Z5710 u96 96)⟩,⟨Z1117,Z2217,Z3644,(R Z6974 u40 40)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7689 u28 28) u40 40),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1403,(R u49 Z2530 49),(R Z4439 u103 103)⟩,⟨(R u65 Z434 65),Z1788,(R u63 Z2805 63),(R Z5494 u112 112)⟩,⟨(R Z959 u20 20),(R Z1974 u110 110),Z3318,(R Z5797 u112 112)⟩,⟨Z1161,Z2241,Z3735,Z7165⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7748,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1478 29),(R u49 Z2587 49),(R (R Z4522 u96 96) u103 103)⟩,⟨Z512,Z1827,(R u128 (R u120 Z2884 120) 128),(R (R Z5561 u103 103) u112 112)⟩,⟨(R u84 Z1021 84),(R u109 Z2121 109),Z3439,Z6772⟩,⟨(R u8 Z1204 8),Z2270,Z3800,(R (R Z7345 u28 28) u40 40)⟩⟩,⟨⟨Z194,(R u93 Z1590 93),(R u120 (R u84 Z2661 84) 120),(R (R Z4631 u103 103) u112 112)⟩,⟨(R u12 Z574 12),Z1856,(R u126 Z2990 126),(R Z5638 u112 112)⟩,⟨(R u29 Z1044 29),Z2172,Z3589,Z6842⟩,⟨Z1307,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3880,(R Z7531 u40 40)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7641 u28 28),Z35,Z35⟩,Z1380,(R u113 Z2507 113),(R Z4378 u96 96)⟩,⟨(R u79 Z343 79),Z1735,(R u126 (R u120 Z2771 120) 126),(R Z5446 u103 103)⟩,⟨Z900,Z1943,(R u60 Z3066 60),(R Z5718 u96 96)⟩,⟨Z1121,Z2222,Z3656,(R Z6990 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7699 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1409,(R u113 Z2551 113),(R Z4452 u112 112)⟩,⟨(R u65 Z447 65),Z1801,(R u128 (R u120 Z2868 120) 128),Z5515⟩,⟨(R u84 Z969 84),Z1996,Z3331,(R Z5838 u112 112)⟩,⟨Z1177,(R u12 Z2246 12),Z3759,(R Z7227 u28 28)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7776,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1493 93),(R u113 Z2603 113),(R Z4527 u96 96)⟩,⟨(R u12 Z522 12),Z1834,(R u113 Z2921 113),Z5589⟩,⟨(R u84 Z1026 84),Z2150,Z3498,(R Z6818 u28 28)⟩,⟨(R u120 Z1231 120),(R (R (R Z2294 u76 76) u112 112) u124 124),Z3823,(R Z7493 u40 40)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1628 u28 28) u64 64),(R u49 Z2682 49),(R Z4675 u112 112)⟩,⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z1861,(R u63 (R u60 Z3000 60) 63),(R Z5656 u96 96)⟩,⟨(R u93 Z1077 93),Z2182,Z3614,(R Z6856 u40 40)⟩,⟨(R Z1330 u28 28),Z2382,Z3884,(R Z7542 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7661 u40 40),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1389,(R u113 Z2515 113),Z4400⟩,⟨(R u8 Z359 8),Z1753,(R u126 (R u120 Z2775 120) 126),(R (R Z5456 u96 96) u103 103)⟩,⟨(R u84 Z920 84),Z1949,(R u128 (R u126 Z3195 126) 128),(R (R Z5726 u96 96) u103 103)⟩,⟨(R Z1142 u94 94),Z2229,Z3680,Z7083⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z7714 u28 28),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u84 Z1441 84),(R u113 Z2556 113),(R Z4472 u96 96)⟩,⟨(R u12 Z475 12),(R Z1814 u103 103),(R u128 (R u120 Z2874 120) 128),(R Z5527 u112 112)⟩,⟨Z979,(R u120 Z2068 120),Z3339,(R Z6537 u40 40)⟩,⟨Z1195,(R u60 Z2254 60),Z3763,(R Z7246 u28 28)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7810 u40 40),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1505 29),(R u113 Z2614 113),(R (R Z4535 u96 96) u112 112)⟩,⟨(R u79 Z551 79),Z1846,(R Z2942 u125 125),(R (R Z5600 u96 96) u103 103)⟩,⟨(R u84 Z1035 84),Z2158,Z3506,(R Z6830 u28 28)⟩,⟨(R u29 Z1255 29),(R u45 Z2301 45),Z3859,(R Z7504 u40 40)⟩⟩,⟨⟨Z247,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u113 Z2726 113),(R Z5420 u96 96)⟩,⟨(R u80 (R u79 Z756 79) 80),Z1867,(R u60 Z3009 60),Z5674⟩,⟨Z1095,(R Z2187 u110 110),Z3618,Z6865⟩,⟨Z1337,(R u45 Z2393 45),Z4320,Z7550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16357 ok16357)
