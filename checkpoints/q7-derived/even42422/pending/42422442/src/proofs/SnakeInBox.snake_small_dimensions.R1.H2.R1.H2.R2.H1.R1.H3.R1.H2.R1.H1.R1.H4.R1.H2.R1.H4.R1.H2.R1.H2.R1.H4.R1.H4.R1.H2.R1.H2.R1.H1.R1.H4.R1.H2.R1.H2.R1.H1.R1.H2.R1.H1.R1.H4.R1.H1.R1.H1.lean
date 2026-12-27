import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s29766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13423108168) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 138001863180308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1504262754990112782) (lf 1153052355886694412) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 16443662549) (lf 17181573296) (lf 16443662549) (lf 16443662549))) (node (node (lf 4899020807) (lf 100065759117336) (lf 4899020807) (lf 4899020807)) (node (lf 64325255864357) (lf 138005085290612) (lf 64325255864357) (lf 64325255864357)) (node (lf 778333) (lf 1107967979624333334) (lf 778333) (lf 778333)) (node (lf 17249059040) (lf 1153052362329145452) (lf 17249059040) (lf 17249059040))) (node (node (lf 46732801155093) (lf 13422362664) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548459) (lf 1044909887320129544) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 140750642249760) (lf 1925349) (lf 1925349)) (lf 3211577)) (node (node (lf 120958896808076) (lf 123157516910646) (lf 120958896808076) (lf 120958896808076)) (node (lf 127008023044231) (lf 8707745983091911983112) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 1153049058962374692) (lf 16040960235) (lf 16040960235)) (lf 3277173))) (node (node (node (lf 1204363) (lf 15033172035) (lf 1204363) (lf 1204363)) (node (lf 130304812884109) (lf 1130534358420930582) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704933397) (lf 882802293517877262) (lf 5704933397) (lf 5704933397)) (node (lf 16577880247) (lf 8707755016679445807160) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476770955) (lf 774704900767809564) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 1130533261996294212) (lf 1499191) (lf 1499191)) (node (lf 1126021967398977738) (lf 7305793441184017317910) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3383707)) (node (node (lf 118207768879251) (lf 98967589650476) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058221) (lf 828737101985218568) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 140753326932000) (lf 7047258181) (lf 7047258181)) (lf 3293511)) (node (node (lf 1368227) (lf 139652204838996) (lf 1368227) (lf 1368227)) (node (lf 7047028745) (lf 8707908112678497615880) (lf 7047028745) (lf 7047028745)) (node (lf 130307497500845) (lf 8560118003799113007142) (lf 130307497500845) (lf 130307497500845)) (lf 3506557))) (node (node (node (lf 4630814725) (lf 1008918479804039244) (lf 4630814725) (lf 4630814725)) (node (lf 97318524477583) (lf 17181925408) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839151175) (lf 13958905876) (lf 5839151175) (lf 5839151175)) (node (lf 17248985273) (lf 1098992671441977412) (lf 17248985273) (lf 17248985273))) (node (node (lf 112711552835723) (lf 100066027552796) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802102669479) (lf 138005219770486) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 140748494503968) (lf 14832803997) (lf 14832803997)) (lf 3162391)) (node (node (lf 18143619768329) (lf 7896125292435443646508) (lf 18143619768329) (lf 18143619768329)) (node (lf 614467) (lf 8707601867903835865096) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 882802294994272292) (lf 15369543845) (lf 15369543845)) (lf 3342681)) (node (node (lf 30239724216359) (lf 138000521560072) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1107962482066096140) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 9076861025044543668262) (lf 8523735143) (lf 8523735143)) (lf 774708756574732316))) (node (node (node (lf 2617434119) (lf 900803493189976088) (lf 2617434119) (lf 2617434119)) (node (lf 11879694508) (lf 1130512369261789222) (lf 11879694508) (lf 11879694508)) (node (lf 1108007568553853078) (lf 135251742343188) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089087) (lf 8707908146763358076998) (lf 2089087) (lf 2089087))) (node (node (lf 2214715405) (lf 11543085096) (lf 2214715405) (lf 2214715405)) (node (lf 31339638497305) (lf 1130538762775740532) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510338081) (lf 129754184122400) (lf 6510338081) (lf 6510338081)) (lf 3211559)) (node (node (lf 101715094462601) (lf 109963242962996) (lf 101715094462601) (lf 101715094462601)) (node (lf 117111478853765) (lf 891809492369981448) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 8560172045895129923620) (lf 16577847527) (lf 16577847527)) (lf 3260771)) (node (node (lf 57727112241189) (lf 138002669076492) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 1062946278478807052) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986913395) (lf 1062957276011003972) (lf 7986913395) (lf 7986913395)) (lf 117660831105064)))) (node (node (node (node (lf 286727) (lf 13691543628) (lf 286727) (lf 286727)) (node (lf 11068532865973856059404) (lf 138004547862548) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027423944) (lf 747675606019473422) (lf 14027423944) (lf 14027423944)) (node (lf 16443416757) (lf 140753059053672) (lf 16443416757) (lf 16443416757))) (node (node (lf 4899282953) (lf 112160387203096) (lf 4899282953) (lf 4899282953)) (node (lf 93091568025196665124454420) (lf 1130511270958104632) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 680011) (lf 936838892513165334) (lf 680011) (lf 680011)) (node (lf 3219847) (lf 1153056760509939822) (lf 3219847) (lf 3219847))) (node (node (lf 83418980840616371656237074) (lf 15033172008) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 2056383) (lf 675614713043927048) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 1071965570347876384) (lf 1925351) (lf 1925351)) (lf 3506491)) (node (node (lf 14899396750) (lf 9371954895824997842998) (lf 14899396750) (lf 14899396750)) (node (lf 8486466154191170060422) (lf 936857583271591944) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 1153055656032239652) (lf 16040943787) (lf 16040943787)) (lf 3252619))) (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 137999715434528) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7852433429) (lf 8560172033800502018062) (lf 7852433429) (lf 7852433429)) (node (lf 16577781975) (lf 9076861034940148318264) (lf 16577781975) (lf 16577781975))) (node (node (lf 909820592747806859) (lf 918820090991149084) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 65424767508503) (lf 140754334285892) (lf 65424767508503) (lf 65424767508503)) (node (lf 794717) (lf 8560181045397803286550) (lf 794717) (lf 794717)) (lf 3293449)) (node (node (lf 118207768879239) (lf 9371756731943835041836) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564735) (lf 1044909887320227848) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 140753863868448) (lf 7852564549) (lf 7852564549)) (lf 3457357)) (node (node (lf 88255274414894044227608610) (lf 7822338331533634011208) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128107132035271) (lf 8781713103371979554824) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307833036972) (lf 8560172046994641551398) (lf 130307833036972) (lf 130307833036972)) (lf 3408255))) (node (node (node (lf 11074117765) (lf 1144030866671910996) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 1130511269615927332) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426780905495) (lf 96768029392916) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153056760913526968) (lf 1153049061109858372) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 112711552966797) (lf 116558702215196) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642742935) (lf 1130534363923857512) (lf 105015642742935) (lf 105015642742935)) (node (lf 794719) (lf 891803990382395424) (lf 794719) (lf 794719)) (lf 3424537)) (node (node (lf 3825410071) (lf 100067235512366) (lf 3825410071) (lf 3825410071)) (node (lf 1663171) (lf 792724803009429512) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1062946280089419812) (lf 7986815079) (lf 7986815079)) (lf 3490139)) (node (node (lf 88859811084653856798556166) (lf 138002669043720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053954476615417994) (lf 1107962482066194444) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017663206) (lf 1153056755678101542) (lf 139654017663206) (lf 139654017663206)) (lf 13087506460))) (node (node (node (lf 10134560903) (lf 1143997876691861528) (lf 10134560903) (lf 10134560903)) (node (lf 3691421747) (lf 1130534359494672422) (lf 3691421747) (lf 3691421747)) (node (lf 6510272585) (lf 891820483057057812) (lf 6510272585) (lf 6510272585)) (node (lf 1720444884026638398) (lf 1153051260267364422) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 149535728975884) (lf 1144008871808172072) (lf 149535728975884) (lf 149535728975884)) (node (lf 101717107974297) (lf 792710509358055432) (lf 101717107974297) (lf 101717107974297)) (node (lf 1153045214564942032) (lf 882806686598234144) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244331)) (node (node (lf 101165338640520) (lf 123157382692916) (lf 101165338640520) (lf 101165338640520)) (node (lf 125907840311429) (lf 1098975075229401096) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 8560181053094384680996) (lf 16577781927) (lf 16577781927)) (lf 3211625)) (node (node (lf 31338833158153) (lf 1130485979371716622) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793800333) (lf 7305793435686459179020) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662515) (lf 140750643134532) (lf 16443662515) (lf 16443662515)) (lf 11678277678)))) (node (node (node (node (lf 1138821) (lf 14228414548) (lf 1138821) (lf 1138821)) (node (lf 103915728511141) (lf 17181925396) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 114358739009550) (lf 1728595) (lf 1728595)) (node (lf 65428660084791) (lf 140753864360052) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 900803497552822404) (lf 139648178307096) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103916265447589) (lf 1130533261190987832) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810635) (lf 828759098526203926) (lf 1810635) (lf 1810635)) (lf 3318163)) (node (node (lf 47832447000599) (lf 1144024264971190312) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004373065187498) (lf 7231799291609604079624) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990891) (lf 129756331606048) (lf 1990891) (lf 1990891)) (lf 3178821)) (node (node (lf 2214830105) (lf 123158724870216) (lf 2214830105) (lf 2214830105)) (node (lf 57729259987013) (lf 9002902895471056437256) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742797) (lf 891809494383247398) (lf 7315742797) (lf 7315742797)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 963880282359513160) (lf 1409359877) (lf 1409359877)) (node (lf 34637770711055) (lf 138001863180320) (lf 34637770711055) (lf 34637770711055)) (node (lf 134705007206597) (lf 8707908115977032499214) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372058511608756486326) (lf 936857587298123844) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1946263557) (lf 94568469331996) (lf 1946263557) (lf 1946263557)) (node (lf 93696104730989123407855638) (lf 1130534361642156102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 9076861016248450646038) (lf 6241820701) (lf 6241820701)) (lf 3408145)) (node (node (lf 12282159239) (lf 112161729380396) (lf 12282159239) (lf 12282159239)) (node (lf 12819292335) (lf 140746615422984) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 7231871364596804927524) (lf 16443580645) (lf 16443580645)) (lf 3457359)) (node (node (lf 99517413499013) (lf 9371900864724097204300) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 1153052355618258952) (lf 114912455598217) (lf 114912455598217)) (node (lf 909419) (lf 8560181054193896308774) (lf 909419) (lf 909419)) (lf 734172511369134104))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 1130533259848810532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804116164759) (lf 101166881374228) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753864818872) (lf 9076870048736472842308) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 918828892453707914) (lf 9371846795140289593372) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076653869361651925142) (lf 1071986461069115419) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1040479) (lf 1071947978161569824) (lf 1040479) (lf 1040479)) (lf 3473693)) (node (node (lf 31337759285257) (lf 116559910174766) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115943860034904130) (lf 936839991085285384) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927719) (lf 140749300858916) (lf 7449927719) (lf 7449927719)) (lf 3408225)) (node (node (lf 127005875364007) (lf 1130537656016338952) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249052438445024641036) (lf 792724803277864972) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139654017630382) (lf 1044936280431722552) (lf 139654017630382) (lf 139654017630382)) (lf 100066497314856))) (node (node (node (lf 11208351879) (lf 7822194189957278826520) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 140754334040102) (lf 12282388627) (lf 12282388627)) (node (lf 6510256153) (lf 1062977062656868372) (lf 6510256153) (lf 6510256153)) (node (lf 140204310388959) (lf 1062977069367787624) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1543675923) (lf 900818886352863272) (lf 1543675923) (lf 1543675923)) (node (lf 101717040857240) (lf 8707502788712033533960) (lf 101717040857240) (lf 101717040857240)) (node (lf 140752589668560) (lf 1107986671322202144) (lf 140752589668560) (lf 140752589668560)) (lf 3359023)) (node (node (lf 1286173) (lf 9371846808334429126708) (lf 1286173) (lf 1286173)) (node (lf 8412670170696942895236) (lf 8560117987306438590472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274569) (lf 1062963872275464228) (lf 7047274569) (lf 7047274569)) (lf 3285391)) (node (node (lf 1400875) (lf 138002669092878) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1153030365653811212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056519836713138) (lf 1071965574777389126) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 900818892459933748)))) (node (node (node (node (lf 1138823) (lf 14362632278) (lf 1138823) (lf 1138823)) (node (lf 130304812916909) (lf 1130511268676403222) (lf 130304812916909) (lf 130304812916909)) (node (lf 16309215443) (lf 1107963581577822222) (lf 16309215443) (lf 16309215443)) (node (lf 13798700558169410289718) (lf 8560172056890246201400) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 109961364447364) (lf 9371864807339775852568) (lf 109961364447364) (lf 109961364447364)) (node (lf 1098981675520925874) (lf 140754334187576) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 2056415) (lf 1107982275423682582) (lf 2056415) (lf 2056415)) (lf 3449251)) (node (node (lf 10256777044238889312262) (lf 1008923970718318632) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 499765) (lf 1153003977105915912) (lf 499765) (lf 499765)) (node (lf 8929278100447367282850) (lf 17181573152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661)) (node (node (lf 303139) (lf 123158993305676) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 1062963870396416008) (lf 57729259986953) (lf 57729259986953)) (node (lf 892973) (lf 1071953479478394918) (lf 892973) (lf 892973)) (lf 3391869))) (node (node (node (lf 2483134469) (lf 1144024269602144328) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 138004547862560) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134154714497220) (lf 82465519747092) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249001705) (lf 9076689904751377694788) (lf 17249001705) (lf 17249001705))) (node (node (lf 42334217805837) (lf 95667980976156) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091751) (lf 138004280246376) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 114360215437344) (lf 15101305045) (lf 15101305045)) (lf 3195157)) (node (node (lf 1253401) (lf 139649520484396) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 7231862342004387381256) (lf 17114325167) (lf 17114325167)) (node (lf 15906676933) (lf 8707610890496253411364) (lf 15906676933) (lf 15906676933)) (lf 3178841)) (node (node (lf 1026919682631049378) (lf 1130485978969063432) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 936859236700815496) (lf 8707502790911056789516) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523735087) (lf 8707908129171172032550) (lf 8523735087) (lf 8523735087)) (lf 13087473688))) (node (node (node (lf 4764803079) (lf 783709901133512728) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 140754334023716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 127555160834068) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 208914994790492) (lf 1044949476047650886) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 11745222795) (lf 9371900838335818137628) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 140754334613612) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 107763951239200) (lf 17114587351) (lf 17114587351)) (lf 3260709)) (node (node (lf 2214797321) (lf 9371846805035894243374) (lf 2214797321) (lf 2214797321)) (node (lf 97926681115943859833552900) (lf 9076545756577952743432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 9002839860469435924516) (lf 16040927463) (lf 16040927463)) (lf 3539297)) (node (node (lf 1035927981061849222) (lf 1130494775330652172) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082885) (lf 882802293383659532) (lf 114912724082885) (lf 114912724082885)) (node (lf 24696963180) (lf 140749837828152) (lf 24696963180) (lf 24696963180)) (lf 109955995164712))) (node (node (node (lf 13356032135) (lf 98966247473176) (lf 13356032135) (lf 13356032135)) (node (lf 29140480991253) (lf 16846028976) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549291054145634328) (lf 96767089836054) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445881521099733975230) (lf 140753864622196) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 115460667523219) (lf 12214255656) (lf 115460667523219) (lf 115460667523219)) (node (lf 516139) (lf 96766150213640) (lf 516139) (lf 516139)) (node (lf 827427) (lf 1044942872669356064) (lf 827427) (lf 827427)) (lf 3359031)) (node (node (lf 12617752716) (lf 109963377180726) (lf 12617752716) (lf 12617752716)) (node (lf 6912925767) (lf 1153022668803866632) (lf 6912925767) (lf 6912925767)) (node (lf 15638241481) (lf 140751448342564) (lf 15638241481) (lf 15638241481)) (lf 3482023)) (node (node (lf 11611234443) (lf 137999715434516) (lf 11611234443) (lf 11611234443)) (node (lf 7449665551) (lf 9076842996352382992396) (lf 7449665551) (lf 7449665551)) (node (lf 7852564565) (lf 127557308907624) (lf 7852564565) (lf 7852564565)) (lf 12215148598))))) (node (node (node (node (node (lf 155653) (lf 13422362691) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 138001997414420) (lf 1417261) (lf 1417261)) (node (lf 1504262754990080014) (lf 1153056753933271052) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 16443662517) (lf 1062977067220303976) (lf 16443662517) (lf 16443662517))) (node (node (lf 40134925950981) (lf 7379517368183718068248) (lf 40134925950981) (lf 40134925950981)) (node (lf 64325255864341) (lf 138005219508342) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 140747554947094) (lf 761931) (lf 761931)) (node (lf 3162371) (lf 9076897092324469669996) (lf 3162371) (lf 3162371))) (node (node (lf 29139004465157) (lf 13690830888) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056381) (lf 1062924286098046984) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 114362497417248) (lf 1990885) (lf 1990885)) (lf 3277113)) (node (node (lf 12819030159) (lf 139650191573046) (lf 12819030159) (lf 12819030159)) (node (lf 1035945575462789314) (lf 8781532959386884407304) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906726091) (lf 9076861023945032040484) (lf 15906726091) (lf 15906726091)) (lf 3309941))) (node (node (node (lf 1335435) (lf 15033983072) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 1130537656955863062) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 64327135158341) (lf 891809492772634638) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783975) (lf 1153030368606601272) (lf 17114783975) (lf 17114783975))) (node (node (lf 13624254603) (lf 810733698323644444) (lf 13624254603) (lf 13624254603)) (node (lf 34638441930791) (lf 1130534361507938372) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810525) (lf 8707745990788493377558) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 10268893319) (lf 7379508371979579588652) (lf 10268893319) (lf 10268893319)) (node (lf 12685058205) (lf 882780298318970888) (lf 12685058205) (lf 12685058205)) (node (lf 7047258149) (lf 1108016358136594464) (lf 7047258149) (lf 7047258149)) (lf 3342663)) (node (node (lf 1400995) (lf 123159664394326) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 9003056017858387312648) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307833233612) (lf 8707691956389057855526) (lf 130307833233612) (lf 130307833233612)) (lf 3539325))) (node (node (node (lf 9463472261) (lf 1144026468625399884) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221927) (lf 1130494776941264932) (lf 131403519221927) (lf 131403519221927)) (node (lf 7986667591) (lf 134148203479060) (lf 7986667591) (lf 7986667591)) (node (lf 16443580601) (lf 1107999870696734788) (lf 16443580601) (lf 16443580601))) (node (node (lf 95118293049477) (lf 7822239228152575868956) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669463) (lf 17181573147) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832738461) (lf 96768163627040) (lf 14832738461) (lf 14832738461)) (lf 3277079)) (node (node (lf 2214797335) (lf 9371864818334892130348) (lf 2214797335) (lf 2214797335)) (node (lf 680003) (lf 9002749773083725561864) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 891809494249029668) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359067)) (node (node (lf 56628540153895) (lf 1130504670667014152) (lf 56628540153895) (lf 56628540153895)) (node (lf 630859) (lf 96766418747404) (lf 630859) (lf 630859)) (node (lf 8523735087) (lf 1153051258119880742) (lf 8523735087) (lf 8523735087)) (lf 810737553593761820))) (node (node (node (lf 4764917767) (lf 918817891967893528) (lf 4764917767) (lf 4764917767)) (node (lf 1450158) (lf 138002669289510) (lf 1450158) (lf 1450158)) (node (lf 6510272597) (lf 17181310996) (lf 6510272597) (lf 6510272597)) (node (lf 1720444884563640414) (lf 9076843028238220197958) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214715401) (lf 918828887084204072) (lf 2214715401) (lf 2214715401)) (node (lf 1405154423445291032) (lf 140753863868443) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1585320401457348640) (lf 130853695766560) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3260711)) (node (node (lf 101165338640520) (lf 112162266251316) (lf 101165338640520) (lf 101165338640520)) (node (lf 125907571875973) (lf 114361021562888) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911047) (lf 8707745998485074772004) (lf 16040911047) (lf 16040911047)) (lf 3309923)) (node (node (lf 31338833174537) (lf 1130531059214909452) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724033677) (lf 1071953477733564428) (lf 114912724033677) (lf 114912724033677)) (node (lf 13651122103080490516530) (lf 1071964475265761348) (lf 13651122103080490516530) (lf 13651122103080490516530)) (lf 11544059948)))) (node (node (node (node (lf 548871) (lf 13690830915) (lf 548871) (lf 548871)) (node (lf 97318390292645) (lf 138004682096660) (lf 97318390292645) (lf 97318390292645)) (node (lf 15034097868) (lf 96766552965134) (lf 15034097868) (lf 15034097868)) (node (lf 134705544077493) (lf 1099008063262589036) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 79791760605869319544422404) (lf 116558433779736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716973740197) (lf 1130512370469748792) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765570287955020955674) (lf 8560027923010472411158) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3260675) (lf 1153056760912593012) (lf 3260675) (lf 3260675))) (node (node (lf 83418980840614172431630340) (lf 17046683688) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466539) (lf 6051207670890045292552) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 1107994367903711264) (lf 1990887) (lf 1990887)) (lf 3522875)) (node (node (lf 14899724438) (lf 112163608428616) (lf 14899724438) (lf 14899724438)) (node (lf 1035945575395639430) (lf 8560181037701221892104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 1153056755543883812) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277175))) (node (node (node (lf 7158066364012550996100) (lf 918844288233209928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 137999849668640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135043605) (lf 1153029266276384782) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 1153051259327840312) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 954848888546983964) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 138002669551686) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321693) (lf 8707754997987748134934) (lf 6510321693) (lf 6510321693)) (lf 3326217)) (node (node (lf 118209782161559) (lf 100067101294636) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309039) (lf 1062924286098145288) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 140753998102560) (lf 7852564517) (lf 7852564517)) (lf 3490125)) (node (node (lf 88255274378863047984037892) (lf 7896161336625625464904) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614601) (lf 9003074032256896827400) (lf 114912455614601) (lf 114912455614601)) (node (lf 1067481769849749676) (lf 8707745999584586399782) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3441023))) (node (node (node (lf 13221601413) (lf 1144031961552699459) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 1130512369127571492) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038389123694614) (lf 882795691481792532) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753999134904) (lf 9003074065242245660740) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 774704907278172292) (lf 117658213859356) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135801968320663) (lf 1130537662458789992) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523620447) (lf 114360349671456) (lf 8523620447) (lf 8523620447)) (lf 3375389)) (node (node (lf 18143619751945) (lf 8264961095818015064110) (lf 18143619751945) (lf 18143619751945)) (node (lf 1728707) (lf 6789149491433807593480) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1071953479344177188) (lf 7047274567) (lf 7047274567)) (lf 3539291)) (node (node (lf 88859811120682653817520134) (lf 1130531058946473992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 792723703766220812) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 882806693846089784) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 900827138327379996))) (node (node (node (lf 11208302727) (lf 6641602569237720039448) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 1130537658029604902) (lf 12282405043) (lf 12282405043)) (node (lf 6510272537) (lf 1044942872669356052) (lf 6510272537) (lf 6510272537)) (node (lf 14093884494345342271550) (lf 9076870049835984470086) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 149535728975880) (lf 900815587817930792) (lf 149535728975880) (lf 149535728975880)) (node (lf 12416639157) (lf 8559919828922833928200) (lf 12416639157) (lf 12416639157)) (node (lf 123709958095056) (lf 114361557778464) (lf 123709958095056) (lf 123709958095056)) (lf 3375405)) (node (node (lf 101165338640520) (lf 139650057355316) (lf 101165338640520) (lf 101165338640520)) (node (lf 8412670172896167502018) (lf 1107982274484158472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 8707755005684329529380) (lf 15503777959) (lf 15503777959)) (lf 3260777)) (node (node (lf 57728185999397) (lf 1130493675953225742) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886822541) (lf 8560172032700990390284) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880275) (lf 114362498285638) (lf 16577880275) (lf 16577880275)) (lf 918841538044854318)))) (node (node (node (node (lf 1204357) (lf 14227767363) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1130493676490096662) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1044913185855111182) (lf 5839167571) (lf 5839167571)) (node (lf 69826975031351) (lf 140753998577782) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 109960357789828) (lf 7822320290746845429784) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025317) (lf 1130534360702631992) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056413) (lf 882802294054748182) (lf 2056413) (lf 2056413)) (lf 3326211)) (node (node (lf 10256632912558071889926) (lf 954875276826345512) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548349) (lf 8559964864919107715080) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 130855843250208) (lf 1925315) (lf 1925315)) (lf 3195205)) (node (node (lf 53328528777241) (lf 139651399532616) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 9076689871766028861448) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930564993069) (lf 114361021808678) (lf 59930564993069) (lf 59930564993069)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 963880284506996808) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 138001997414432) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364932) (lf 9076861011850404134926) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249001717) (lf 8560181070686570725444) (lf 17249001717) (lf 17249001717))) (node (node (lf 3020136461) (lf 7379472334386467536924) (lf 3020136461) (lf 3020136461)) (node (lf 101717107957927) (lf 1130537660177088582) (lf 101717107957927) (lf 101717107957927)) (node (lf 761933) (lf 747687700647411744) (lf 761933) (lf 761933)) (lf 3457297)) (node (node (lf 14429642887) (lf 116559775957036) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 6125057697579801018376) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 7305658340891777351716) (lf 15638241477) (lf 15638241477)) (lf 3539279)) (node (node (lf 125906229502117) (lf 9371909876321398472788) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595131529) (lf 9076897037348888281096) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735143) (lf 8707755006783841157158) (lf 8523735143) (lf 8523735143)) (lf 810737553325326360))) (node (node (node (lf 1006706695) (lf 7379400274593406222360) (lf 1006706695) (lf 1006706695)) (node (lf 8781442908838841073806) (lf 1130534359360454692) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653068487) (lf 107763951239188) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089211) (lf 1153052359644790852) (lf 2089211) (lf 2089211))) (node (node (lf 918828892453707908) (lf 7822338307344378200092) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076626847213796245654) (lf 1130534364192292972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321431) (lf 1107976775717404704) (lf 15101321431) (lf 15101321431)) (lf 3490077)) (node (node (lf 1677893641) (lf 117659421818926) (lf 1677893641) (lf 1677893641)) (node (lf 97926090784102505085681668) (lf 8560036922513145774088) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798663) (lf 7231952429390097743908) (lf 7986798663) (lf 7986798663)) (lf 3473761)) (node (node (lf 819750800901554310) (lf 1130538755527983112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124496039062568972) (lf 7305658327697637818380) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1144045712696983726) (lf 1062950678941237304) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1335336))) (node (node (node (lf 13355835527) (lf 8264916047727113371672) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 138001058758712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704851481) (lf 1108015258624950292) (lf 5704851481) (lf 5704851481)) (node (lf 140204310388927) (lf 1108015264664830060) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013723795) (lf 918833285130780712) (lf 12013723795) (lf 12013723795)) (node (lf 516157) (lf 1152999579059339272) (lf 516157) (lf 516157)) (node (lf 140752589652176) (lf 140749836845088) (lf 140752589652176) (lf 140752589652176)) (lf 3457327)) (node (node (lf 18143888187405) (lf 7822338320538517733428) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172895966150788) (lf 8707691939896383438856) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047028777) (lf 1071971071530221604) (lf 7047028777) (lf 7047028777)) (lf 3375473)) (node (node (lf 3154485291) (lf 1130531059349127182) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 1098992667683880972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 1098987172541661254) (lf 2007157) (lf 2007157)) (lf 954862087988478004)))) (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 1130512368188047382) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 792723703900438542) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086115580952630) (lf 1153029269094957112) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1138699) (lf 8265096191712208519192) (lf 1138699) (lf 1138699)) (node (lf 1098979476296319140) (lf 1130512371275055172) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728715) (lf 140749300744214) (lf 1728715) (lf 1728715)) (lf 3482023)) (node (node (lf 10256777044238822162438) (lf 1144031961552699432) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094009373) (lf 738665108095631368) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 1108013059601661984) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 319523) (lf 139651667968076) (lf 319523) (lf 319523)) (node (lf 7047028805) (lf 1098992667415445512) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 1098975077242667046) (lf 7315497005) (lf 7315497005)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 954875284275494988) (lf 4630618117) (lf 4630618117)) (node (lf 97318524510375) (lf 138004682096672) (lf 97318524510375) (lf 97318524510375)) (node (lf 1098999269653364932) (lf 11811422228) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249001657) (lf 1153030369411907652) (lf 17249001657) (lf 17249001657))) (node (node (lf 81000834017453136196747268) (lf 98966515908636) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105015777091735) (lf 138004548681836) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 1044925280483049504) (lf 15101305037) (lf 15101305037)) (lf 3277077)) (node (node (lf 13745439023113) (lf 7822320301741961707564) (lf 13745439023113) (lf 13745439023113)) (node (lf 2089151) (lf 7305649318299359805448) (lf 2089151) (lf 2089151)) (node (lf 15906676901) (lf 9002758795676143108132) (lf 15906676901) (lf 15906676901)) (lf 3211609)) (node (node (lf 1026915284114751620) (lf 137997836353544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044945627757707400) (lf 891789696731086860) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 909359) (lf 9003056034351061729318) (lf 909359) (lf 909359)) (lf 918841536568459288))) (node (node (node (lf 1543626759) (lf 810731499300388888) (lf 1543626759) (lf 1543626759)) (node (lf 11879694508) (lf 138000521805862) (lf 11879694508) (lf 11879694508)) (node (lf 999917328870719638) (lf 129754184122388) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 208914994659388) (lf 1062963874557165638) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 11745222791) (lf 9371909845535072895004) (lf 11745222791) (lf 11745222791)) (node (lf 31339772813353) (lf 1130537662861443182) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827031) (lf 108863462883360) (lf 1827031) (lf 1827031)) (lf 3309861)) (node (node (lf 3825475609) (lf 9371900848231422787630) (lf 3825475609) (lf 3825475609)) (node (lf 117111747322053) (lf 1153012773199069192) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 1153022670682914852) (lf 16577798375) (lf 16577798375)) (lf 3162467)) (node (node (lf 8486322024707295297670) (lf 138000521592844) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 891809492638416908) (lf 114912724082829) (lf 114912724082829)) (node (lf 24696963176) (lf 891820490170613828) (lf 24696963176) (lf 24696963176)) (lf 112163272884264))) (node (node (node (lf 1122313) (lf 7379508360984463310872) (lf 1122313) (lf 1122313)) (node (lf 64324987412501) (lf 138004279984232) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549285556453179416) (lf 891795194289324054) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 9445881521099197104318) (lf 8781713156148537688168) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 29139004465171) (lf 900819985864507432) (lf 29139004465171) (lf 29139004465171)) (node (lf 11584834534455200006170) (lf 828737101985120264) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 942183) (lf 1062957271447273504) (lf 942183) (lf 942183)) (lf 3408183)) (node (node (lf 14765236364) (lf 112162400469046) (lf 14765236364) (lf 14765236364)) (node (lf 5839052807) (lf 7305793433487435923464) (lf 5839052807) (lf 5839052807)) (node (lf 128108541542600) (lf 8707908128071660404772) (lf 128108541542600) (lf 128108541542600)) (lf 3539313)) (node (node (lf 15772000427) (lf 137999849668628) (lf 15772000427) (lf 15772000427)) (node (lf 1504262754990112838) (lf 1153049057351761932) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 7852564533) (lf 129756332163180) (lf 7852564533) (lf 7852564533)) (lf 12214362166))))) (node (node (node (node (node (lf 548869) (lf 13423370312) (lf 548869) (lf 548869)) (node (lf 59926403964965) (lf 16846028820) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085556937) (lf 78067473219598) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547861) (lf 1099005864239333480) (lf 16443547861) (lf 16443547861))) (node (node (lf 2751668233) (lf 9371765728147973521432) (lf 2751668233) (lf 2751668233)) (node (lf 64324987297813) (lf 17181311003) (lf 64324987297813) (lf 64324987297813)) (node (lf 778315) (lf 6125057705276382412822) (lf 778315) (lf 778315)) (node (lf 3187075) (lf 1153056760375722092) (lf 3187075) (lf 3187075))) (node (node (lf 46732801187861) (lf 14227767336) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 1107960283042840584) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 1044943972181000224) (lf 1876163) (lf 1876163)) (lf 3359035)) (node (node (lf 14966513807) (lf 7822320307239519846454) (lf 14966513807) (lf 14966513807)) (node (lf 963880284776317062) (lf 9076680864566774104072) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726059) (lf 1153051257985663012) (lf 15906726059) (lf 15906726059)) (lf 3342709))) (node (node (node (lf 1597579) (lf 17046986878) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 1130538756467507222) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7852433477) (lf 1071953477867782158) (lf 7852433477) (lf 7852433477)) (node (lf 17114783959) (lf 140751448506424) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476787339) (lf 819740897712603164) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 1130537660042870852) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321749) (lf 1153029266813255702) (lf 6510321749) (lf 6510321749)) (lf 3211529)) (node (node (lf 12282175639) (lf 7527082324569524437036) (lf 12282175639) (lf 12282175639)) (node (lf 12684992669) (lf 891787497707929608) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 140753461166112) (lf 7315693637) (lf 7315693637)) (lf 3375437)) (node (node (lf 1466531) (lf 139652339056726) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 9076842994153359736840) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233580) (lf 9002839861568947552294) (lf 130307833233580) (lf 130307833233580)) (lf 3359103))) (node (node (node (lf 11074084997) (lf 963886881576763476) (lf 11074084997) (lf 11074084997)) (node (lf 105015240155279) (lf 138000521789476) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839052823) (lf 135247849324564) (lf 5839052823) (lf 5839052823)) (node (lf 17248886969) (lf 140751448604740) (lf 17248886969) (lf 17248886969))) (node (node (lf 112710479093893) (lf 109961632350236) (lf 112710479093893) (lf 112710479093893)) (node (lf 100617327796375) (lf 17181925584) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 828753594659684384) (lf 1826911) (lf 1826911)) (lf 3326231)) (node (node (lf 31337759301641) (lf 9371900847131911159852) (lf 31337759301641) (lf 31337759301641)) (node (lf 1614019) (lf 9076536749378697986056) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 114361021792292) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 56628540203047) (lf 1130511267736879112) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772262603) (lf 114358604791820) (lf 15772262603) (lf 15772262603)) (node (lf 140203773485231) (lf 1153052357631524902) (lf 140203773485231) (lf 140203773485231)) (lf 10940022812))) (node (node (node (lf 4765048839) (lf 963853888912687128) (lf 4765048839) (lf 4765048839)) (node (lf 1450156) (lf 1130531060959739942) (lf 1450156) (lf 1450156)) (node (lf 5839167561) (lf 882806686598234132) (lf 5839167561) (lf 5839167561)) (node (lf 1720444884563640382) (lf 9003074066341757288518) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214699017) (lf 954857684640038952) (lf 2214699017) (lf 2214699017)) (node (lf 11511025036863824265240) (lf 140754334679156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 141302345490641) (lf 135251742343200) (lf 141302345490641) (lf 141302345490641)) (lf 3309863)) (node (node (lf 10268885128) (lf 116560312827956) (lf 10268885128) (lf 10268885128)) (node (lf 125908377247941) (lf 1044931879700856840) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 1153029267752779812) (lf 16040911015) (lf 16040911015)) (lf 3342691)) (node (node (lf 57728185999399) (lf 1130533258238197772) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510062301325) (lf 140749300662284) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577896691) (lf 1098986073030033476) (lf 16577896691) (lf 16577896691)) (lf 11543273516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691805772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 138005084798996) (lf 97318390292621) (lf 97318390292621)) (node (lf 15034097864) (lf 882783596853854222) (lf 15034097864) (lf 15034097864)) (node (lf 1103514964915290292) (lf 1108015262517346412) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 110511187370117) (lf 117657945423896) (lf 110511187370117) (lf 110511187370117)) (node (lf 134702591025331) (lf 138002669436984) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827037) (lf 1153011674626949142) (lf 1827037) (lf 1827037)) (lf 3285391)) (node (node (lf 83418980840616371656237060) (lf 954873077803057192) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2056371) (lf 6124994647185017716744) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 140750776483872) (lf 1892547) (lf 1892547)) (lf 3350935)) (node (node (lf 14899724430) (lf 116561655005256) (lf 14899724430) (lf 14899724430)) (node (lf 1646665) (lf 8707754990291166740488) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 828759099599945766) (lf 1941613) (lf 1941613)) (lf 3309943))) (node (node (node (lf 1089541) (lf 954873077803057187) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 16845766688) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726246480931749908) (lf 8560181040999756775438) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577650871) (lf 1153052358839484472) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946263563) (lf 963856087935942684) (lf 1946263563) (lf 1946263563)) (node (lf 65424633159703) (lf 1130531063107223622) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820749) (lf 1107999867609726998) (lf 6241820749) (lf 6241820749)) (lf 3260685)) (node (node (lf 12282159251) (lf 7822239236948668891180) (lf 12282159251) (lf 12282159251)) (node (lf 8523341879) (lf 1071931485487104008) (lf 8523341879) (lf 8523341879)) (node (lf 6778560549) (lf 792724804888477732) (lf 6778560549) (lf 6778560549)) (lf 3359055)) (node (node (lf 88255274414891845003001860) (lf 9371900862525073948744) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595147913) (lf 9076861008551869251592) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307430383788) (lf 1153029267886997542) (lf 130307430383788) (lf 130307430383788)) (lf 3473791))) (node (node (node (lf 13221798021) (lf 702645107438092312) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 138002669273124) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164807) (lf 114360215437332) (lf 135804116164807) (lf 135804116164807)) (node (lf 135256306679992) (lf 9076861041537218084932) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 918820095354028164) (lf 123155772080156) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7010591510958326464662) (lf 1130538761970434152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 1044926379994693664) (lf 778327) (lf 778327)) (lf 3391773)) (node (node (lf 31338296188949) (lf 109962840309806) (lf 31338296188949) (lf 31338296188949)) (node (lf 1613893) (lf 7231871349203642138632) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1098975077108449316) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 88859811120685952352403462) (lf 1130533257969762312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551661581) (lf 936838891842076684) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 891813893100847160) (lf 131407344877742) (lf 131407344877742)) (lf 918841536836894748))) (node (node (node (lf 13355786375) (lf 94568200896536) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 1130538757541249062) (lf 12148170899) (lf 12148170899)) (node (lf 5839069209) (lf 1044943972181000212) (lf 5839069209) (lf 5839069209)) (node (lf 141304358953199) (lf 1153055658313941062) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 149535728959496) (lf 819754091852234792) (lf 149535728959496) (lf 149535728959496)) (node (lf 12416639129) (lf 8707493781512778776584) (lf 12416639129) (lf 12416639129)) (node (lf 140752589668572) (lf 1044936275599491104) (lf 140752589668572) (lf 140752589668572)) (lf 3391789)) (node (node (lf 12349284488) (lf 7822320306140008218676) (lf 12349284488) (lf 12349284488)) (node (lf 7822338331541218279556) (lf 140749300629512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 1153030367264423972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309929)) (node (node (lf 57727112224777) (lf 1130504671069667342) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132676) (lf 8560181039900245147660) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880243) (lf 1044943977013116998) (lf 16577880243) (lf 16577880243)) (lf 12080930868)))) (node (node (node (node (lf 1335429) (lf 14228676692) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 138000521674774) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150867) (lf 1062927584633028622) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086116386390102) (lf 7305793459875714990136) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 900803497552822404) (lf 7896107267041817853976) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 846777897163571364) (lf 1130537659237564472) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1827027) (lf 891809493309505558) (lf 1827027) (lf 1827027)) (lf 3350935)) (node (node (lf 10256777027746147745798) (lf 1008922871206674472) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094074925) (lf 8707538817509052563464) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 134154378182688) (lf 1925283) (lf 1925283)) (lf 3260741)) (node (node (lf 6509830173) (lf 116561923440716) (lf 6509830173) (lf 6509830173)) (node (lf 7047028807) (lf 1153030365385375752) (lf 7047028807) (lf 7047028807)) (node (lf 893029) (lf 1044931881714122790) (lf 893029) (lf 893029)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 1008916280780783688) (lf 4630585349) (lf 4630585349)) (node (lf 11142328842320922066958) (lf 16846028832) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 120960574963908) (lf 1153052356020912142) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577896681) (lf 8707755023276515573828) (lf 16577896681) (lf 16577896681))) (node (node (lf 5167620109) (lf 7822194192156302082076) (lf 5167620109) (lf 5167620109)) (node (lf 101717107957911) (lf 1130538759688732742) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241755165) (lf 96768029392928) (lf 6241755165) (lf 6241755165)) (lf 3522833)) (node (node (lf 14429905047) (lf 117659287601196) (lf 14429905047) (lf 14429905047)) (node (lf 17114325175) (lf 792723703497785352) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 936839992964333604) (lf 15638241445) (lf 15638241445)) (lf 3424597)) (node (node (lf 125905692565637) (lf 1130480481410842632) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035209) (lf 1153055654153191432) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927727) (lf 1153030367398641702) (lf 7449927727) (lf 7449927727)) (lf 10939990040))) (node (node (node (lf 1543577607) (lf 9371648634557661675544) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715651726) (lf 1130537657895387172) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976533143) (lf 108863462883348) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056435) (lf 1153055658179723332) (lf 2056435) (lf 2056435))) (node (node (lf 1171471) (lf 9371864809538799108124) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 1130537662727225452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603743) (lf 140748628738080) (lf 17114603743) (lf 17114603743)) (lf 3178789)) (node (node (lf 3825410069) (lf 123156980039726) (lf 3825410069) (lf 3825410069)) (node (lf 97926681079912863791333380) (lf 8707610875103090622472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 936849888569131044) (lf 7986798631) (lf 7986798631)) (lf 3490145)) (node (node (lf 1035927981531652258) (lf 140754333794312) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12249124504285601153036) (lf 9076545758776975998988) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449976937) (lf 1098979475960266808) (lf 7449976937) (lf 7449976937)) (lf 1597480))) (node (node (node (lf 11208417415) (lf 9371720692151699734552) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 138001864065092) (lf 1482805) (lf 1482805)) (node (lf 6510157849) (lf 1099009158747635732) (lf 6510157849) (lf 6510157849)) (node (lf 9445881521099734106334) (lf 140753327751276) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14161207443) (lf 954862082686615592) (lf 14161207443) (lf 14161207443)) (node (lf 499755) (lf 675614712372822024) (lf 499755) (lf 499755)) (node (lf 843877) (lf 891820483057057824) (lf 843877) (lf 843877)) (lf 3522863)) (node (node (lf 85837127663781805736280084) (lf 7896161325630509187124) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 9002839845076273135624) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 1098992669294493732) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408241)) (node (node (lf 90068884478223274941366282) (lf 137998775795732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 140751448145932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679253) (lf 1107994371796418630) (lf 7852679253) (lf 7852679253)) (lf 954870335466537012)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 1130531059885998102) (lf 103915460010125) (lf 103915460010125)) (node (lf 8929188018558074372242) (lf 936838891976294414) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783987) (lf 936857586492817464) (lf 17114783987) (lf 17114783987))) (node (node (lf 1006739467) (lf 9371900836136794882072) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675319574692) (lf 138002669535300) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056403) (lf 8781478923887937257494) (lf 2056403) (lf 2056403)) (lf 3514795)) (node (node (lf 10268893331) (lf 1144037459110920232) (lf 10268893331) (lf 10268893331)) (node (lf 499757) (lf 747672307484590088) (lf 499757) (lf 499757)) (node (lf 7315726437) (lf 140753058463776) (lf 7315726437) (lf 7315726437)) (lf 3211591)) (node (node (lf 352291) (lf 117661971955796) (lf 352291) (lf 352291)) (node (lf 4899512329) (lf 1107999866670202888) (lf 4899512329) (lf 4899512329)) (node (lf 7315497005) (lf 140749300875302) (lf 7315497005) (lf 7315497005)) (lf 3441021))) (node (node (node (lf 2483200005) (lf 963882483530252364) (lf 2483200005) (lf 2483200005)) (node (lf 97318524510351) (lf 135247849324571) (lf 97318524510351) (lf 97318524510351)) (node (lf 134155184283844) (lf 101158828113940) (lf 134155184283844) (lf 134155184283844)) (node (lf 16577798329) (lf 1044949475913433156) (lf 16577798329) (lf 16577798329))) (node (node (lf 95118293049483) (lf 7822230220953321111580) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802505339063) (lf 138004682899566) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101304989) (lf 1071946878649925664) (lf 15101304989) (lf 15101304989)) (lf 3293461)) (node (node (lf 31337759301653) (lf 9371846803936382615596) (lf 31337759301653) (lf 31337759301653)) (node (lf 565315) (lf 936838891573641224) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1153012775078117412) (lf 16443547845) (lf 16443547845)) (lf 3277145)) (node (node (lf 1026919682161262724) (lf 1130493675550572552) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044949476249747592) (lf 114358604693516) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8523735147) (lf 9076843010646034153510) (lf 8523735147) (lf 8523735147)) (lf 954852741401444376))) (node (node (node (lf 2617368583) (lf 819738698689347608) (lf 2617368583) (lf 2617368583)) (node (lf 11879694508) (lf 1130504672680280102) (lf 11879694508) (lf 11879694508)) (node (lf 1108007568553951382) (lf 130853695766548) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 208914457788476) (lf 1098992671576195142) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 95667109314694) (lf 810742494416699432) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772813337) (lf 1130538762373087342) (lf 31339772813337) (lf 31339772813337)) (node (lf 2089183) (lf 13960085536) (lf 2089183) (lf 2089183)) (lf 3326245)) (node (node (lf 3825410057) (lf 9371954891426951331886) (lf 3825410057) (lf 3825410057)) (node (lf 125907840344261) (lf 828759097586679816) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 7305793448880598712356) (lf 15638257863) (lf 15638257863)) (lf 3195235)) (node (node (lf 31338833174565) (lf 1130504670935449612) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713566560397) (lf 114361021595660) (lf 112713566560397) (lf 112713566560397)) (node (lf 24696946792) (lf 114362364067908) (lf 24696946792) (lf 24696946792)) (lf 116553870016547))) (node (node (node (lf 1677795335) (lf 7822230218754297856024) (lf 1677795335) (lf 1677795335)) (node (lf 33538930286629) (lf 138004548419692) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549291054145536024) (lf 114359275880470) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 9408965512754617893054) (lf 9076861061328427384936) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 29139004497941) (lf 963870381587218472) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564861) (lf 891787497707831304) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 1098986069003108384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567)) (node (node (lf 14765490333) (lf 116560447045686) (lf 14765490333) (lf 14765490333)) (node (lf 98531217821732469624815622) (lf 936856483759947784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 9003056033251550101540) (lf 7449976939) (lf 7449976939)) (lf 3539315)) (node (node (lf 11745452171) (lf 16845766676) (lf 11745452171) (lf 11745452171)) (node (lf 1504253957554880526) (lf 9076861010750892507148) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 7852433461) (lf 130855843790958) (lf 7852433461) (lf 7852433461)) (lf 918841538581725238))))) (node (node (node (node (node (lf 155655) (lf 13690830883) (lf 155655) (lf 155655)) (node (lf 59926403915789) (lf 138004279394324) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159329734856) (lf 675618011578810382) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547829) (lf 1108013063494090856) (lf 16443547829) (lf 16443547829))) (node (node (lf 4899151881) (lf 109961363914776) (lf 4899151881) (lf 4899151881)) (node (lf 93091568025198314593337364) (lf 17181925552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778267) (lf 792723704437309462) (lf 778267) (lf 778267)) (node (lf 3195139) (lf 1153055660998295662) (lf 3195139) (lf 3195139))) (node (node (lf 83418980732527781374738436) (lf 14362001448) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564843) (lf 140746615324680) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 1062958370958917664) (lf 1876131) (lf 1876131)) (lf 3391803)) (node (node (lf 12751913102) (lf 7896107283534492270646) (lf 12751913102) (lf 12751913102)) (node (lf 1035937878814244998) (lf 1153029265873731592) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943819) (lf 1153052357497307172) (lf 16040943819) (lf 16040943819)) (lf 3211639))) (node (node (node (lf 1335443) (lf 17046683715) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 140754333909014) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704818709) (lf 7305793436785970806798) (lf 5704818709) (lf 5704818709)) (node (lf 17114783927) (lf 8707908139066776682552) (lf 17114783927) (lf 17114783927))) (node (node (lf 13624270987) (lf 10469310492) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508519) (lf 1130538759554515012) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321741) (lf 936857584211116054) (lf 6510321741) (lf 6510321741)) (lf 3260681)) (node (node (lf 14429659287) (lf 7822230229749414133804) (lf 14429659287) (lf 14429659287)) (node (lf 103915929829532) (lf 114358336356360) (lf 103915929829532) (lf 103915929829532)) (node (lf 7315693605) (lf 1108019656671526944) (lf 7315693605) (lf 7315693605)) (lf 3391821)) (node (node (lf 29140078370853) (lf 139653010145376) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 1153049057083326472) (lf 110514274869385) (lf 110514274869385)) (node (lf 1067481769849749676) (lf 1153022670817132582) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 1008922877850550356) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221903) (lf 1130504672546062372) (lf 131403519221903) (lf 131403519221903)) (node (lf 7986667543) (lf 17180131348) (lf 7986667543) (lf 7986667543)) (node (lf 140753999134952) (lf 8707908145663846449220) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 112711552835717) (lf 112160655638556) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968418967) (lf 1130533264412213352) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338135) (lf 882796790993436704) (lf 6510338135) (lf 6510338135)) (lf 3408153)) (node (node (lf 1677910025) (lf 98967723868206) (lf 1677910025) (lf 1677910025)) (node (lf 1630403) (lf 1153011673687425032) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1044931881579905060) (lf 7449944167) (lf 7449944167)) (lf 3473755)) (node (node (lf 88858040197222780681601030) (lf 1130512367248523272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 1062926485121400844) (lf 13758980235) (lf 13758980235)) (node (lf 140203773452463) (lf 1153055656166457382) (lf 140203773452463) (lf 140203773452463)) (lf 10469531676))) (node (node (node (lf 9597689991) (lf 1008889885857480728) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 1130533259983028262) (lf 1466419) (lf 1466419)) (node (lf 5839167513) (lf 114361557778452) (lf 5839167513) (lf 5839167513)) (node (lf 1720444884563509310) (lf 9076861042636729712710) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 149534520999944) (lf 1008900880973791272) (lf 149534520999944) (lf 149534520999944)) (node (lf 1405154423310975000) (lf 140754334695542) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 141302345474257) (lf 17181311008) (lf 141302345474257) (lf 141302345474257)) (lf 3326247)) (node (node (lf 12349284502) (lf 117659824472116) (lf 12349284502) (lf 12349284502)) (node (lf 117111747289221) (lf 1062946278210371592) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 936857585150640164) (lf 16577781959) (lf 16577781959)) (lf 3178857)) (node (node (lf 57727112241161) (lf 140754333827084) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323533) (lf 1153022669072302092) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662547) (lf 1107993272284790852) (lf 16443662547) (lf 16443662547)) (lf 954870334929666092)))) (node (node (node (node (lf 1106053) (lf 14227767331) (lf 1106053) (lf 1106053)) (node (lf 130304007577771) (lf 138005219033108) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329734856) (lf 891790796242812942) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023543) (lf 140753461706862) (lf 2023543) (lf 2023543))) (node (node (lf 83572078723204) (lf 123155503644696) (lf 83572078723204) (lf 83572078723204)) (node (lf 134702322573477) (lf 1130531062167699512) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 8560036930209727168534) (lf 1810643) (lf 1810643)) (lf 3293443)) (node (node (lf 1237015) (lf 963880277192015912) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 792716006916276232) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 127557308317728) (lf 1892515) (lf 1892515)) (lf 3547567)) (node (node (lf 122058542596238) (lf 117661166649416) (lf 122058542596238) (lf 122058542596238)) (node (lf 4899528773) (lf 8781541966586139164680) (lf 4899528773) (lf 4899528773)) (node (lf 893035) (lf 882802295128490022) (lf 893035) (lf 893035)) (lf 3342711))) (node (node (node (lf 872488965) (lf 954873085252239432) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 138001057775648) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 8781541969884674048014) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310192311) (lf 1153055657374416952) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 42334217674763) (lf 6641602571436743295004) (lf 42334217674763) (lf 42334217674763)) (node (lf 93696104730989123407855654) (lf 1130533262130511942) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761941) (lf 8707908120375079010326) (lf 761941) (lf 761941)) (lf 3375377)) (node (node (lf 14429642899) (lf 109962706092076) (lf 14429642899) (lf 14429642899)) (node (lf 8523341871) (lf 1107960283042938888) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 6789149506826970382372) (lf 15906709733) (lf 15906709733)) (lf 3408207)) (node (node (lf 88255274414894044026257412) (lf 9371909869724328706120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035269) (lf 1153051256106614792) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 936857585284857894) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 882795696314450053) (lf 6346382606463792283672) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7010555477762724118670) (lf 1130531060825522212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 118211661586583) (lf 96768163627028) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999036600) (lf 1153051260133146692) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 918828891447050372) (lf 139648446742556) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925158) (lf 140754334580840) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523604055) (lf 1062940778772611104) (lf 8523604055) (lf 8523604055)) (lf 3440925)) (node (node (lf 2214797333) (lf 112161863598126) (lf 2214797333) (lf 2214797333)) (node (lf 55531042086981) (lf 7305658325498614562824) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 1107982276363206692) (lf 7449927751) (lf 7449927751)) (lf 3375457)) (node (node (lf 100617059360903) (lf 1130534357481406472) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249124504285601153092) (lf 1153011673955860492) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139654017663150) (lf 114361558761528) (lf 139654017663150) (lf 139654017663150)) (lf 1144021518205829148))) (node (node (node (lf 10134610055) (lf 7527046284777389129752) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 140748628738075) (lf 16308936883) (lf 16308936883)) (node (lf 6510256201) (lf 1062958370958917652) (lf 6510256201) (lf 6510256201)) (node (lf 141304358887647) (lf 1153056757825585222) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1204243) (lf 12080021544) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 9076428662987640897544) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214564942032) (lf 1071957873766367264) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457325)) (node (node (lf 237595) (lf 7896107282434980642868) (lf 237595) (lf 237595)) (node (lf 8412634141899923931268) (lf 7231952413996934955016) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1044949473765949476) (lf 1908841) (lf 1908841)) (lf 3342697)) (node (node (lf 57728185999369) (lf 1130512367651176462) (lf 57728185999369) (lf 57728185999369)) (node (lf 8117504253868195217548) (lf 9076689873965052117004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16309182643) (lf 1062958375522631750) (lf 16309182643) (lf 16309182643)) (lf 12080144436)))) (node (node (node (node (lf 1597573) (lf 14362001443) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 1130504671606538262) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 1071934784021987342) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086116386258998) (lf 936856486981173304) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 109961364447366) (lf 9371846792941266337816) (lf 109961364447366) (lf 109961364447366)) (node (lf 9002857885867424759972) (lf 1130538758749208632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827019) (lf 114361021677590) (lf 1827019) (lf 1827019)) (lf 3416479)) (node (node (lf 84023517546404981246148614) (lf 1144030862041055272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074909) (lf 8781325793804024987656) (lf 4094074909) (lf 4094074909)) (node (lf 1990819) (lf 135253889826848) (lf 1990819) (lf 1990819)) (lf 3293509)) (node (node (lf 6509830169) (lf 117661435084876) (lf 6509830169) (lf 6509830169)) (node (lf 4899528713) (lf 1044949471886901256) (lf 4899528713) (lf 4899528713)) (node (lf 893005) (lf 1062946280223637542) (lf 893005) (lf 893005)) (lf 3375485))) (node (node (node (lf 1409392645) (lf 1144024264971190339) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 138004279394336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134155184283858) (lf 1153056754067488782) (lf 134155184283858) (lf 134155184283858)) (node (lf 16577896633) (lf 8781541999571487998020) (lf 16577896633) (lf 16577896633))) (node (node (lf 5167751181) (lf 9371720694350722990108) (lf 5167751181) (lf 5167751181)) (node (lf 135802102669491) (lf 140754334302278) (lf 135802102669491) (lf 135802102669491)) (node (lf 761885) (lf 828752495148040224) (lf 761885) (lf 761885)) (lf 3178773)) (node (node (lf 7896026202252887867526) (lf 123156845821996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564847) (lf 6789140484234552836104) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 8560036937906308562980) (lf 16443613413) (lf 16443613413)) (lf 3424599)) (node (node (lf 810742502000967812) (lf 137997836255240) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1044949476249747652) (lf 1153056753664835592) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1040495) (lf 1044949473900167206) (lf 1040495) (lf 1040495)) (lf 10201096216))) (node (node (node (lf 2617319431) (lf 774702701744554008) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 1130538757407031332) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116066455) (lf 13960085524) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 1153056757691367492) (lf 2056427) (lf 2056427))) (node (node (lf 385039) (lf 8265096193911231774748) (lf 385039) (lf 385039)) (node (lf 9076653868811560468630) (lf 1130538762238869612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 101166881374240) (lf 1843423) (lf 1843423)) (lf 3195173)) (node (node (lf 31338296188937) (lf 139649654702126) (lf 31338296188937) (lf 31338296188937)) (node (lf 97926681115941660810297348) (lf 9002758780282980319240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 8560118002699601379364) (lf 6912794663) (lf 6912794663)) (lf 3514795)) (node (node (lf 1035923583015338118) (lf 137998104690700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601103884) (lf 828759097855115276) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 202317522370664) (lf 1107986675215024184) (lf 202317522370664) (lf 202317522370664)) (lf 109962102112296))) (node (node (node (lf 13355901063) (lf 95667712540696) (lf 13355901063) (lf 13355901063)) (node (lf 31339638579237) (lf 138001998282822) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549291054145634376) (lf 747680004065984534) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9445881521099734106302) (lf 140753461969006) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14161436819) (lf 963869282075574312) (lf 14161436819) (lf 14161436819)) (node (lf 499739) (lf 74768938336264) (lf 499739) (lf 499739)) (node (lf 942181) (lf 114362363183136) (lf 942181) (lf 942181)) (lf 3424565)) (node (node (lf 85837127663781805736280076) (lf 9371900851529957670964) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5839069255) (lf 9076626821371245559816) (lf 5839069255) (lf 5839069255)) (node (lf 15638257865) (lf 1107999868549251108) (lf 15638257865) (lf 15638257865)) (lf 3457393)) (node (node (lf 11745468587) (lf 16844587028) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 8707908114877520871436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679221) (lf 140750777352262) (lf 7852679221) (lf 7852679221)) (lf 1008913530995081268)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 1130533258909286422) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1153011674090078222) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 8560181064089500958776) (lf 16577880279) (lf 16577880279))) (node (node (lf 9597722763) (lf 9371909843336049639448) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675520925860) (lf 1130531062973005892) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 2056395) (lf 1153022669743390742) (lf 2056395) (lf 2056395)) (lf 3547567)) (node (node (lf 100615582834835) (lf 95669054717996) (lf 100615582834835) (lf 100615582834835)) (node (lf 499741) (lf 96766150311944) (lf 499741) (lf 499741)) (node (lf 7852597349) (lf 1108015258624950304) (lf 7852597349) (lf 7852597349)) (lf 3260743)) (node (node (lf 1351843) (lf 123159530176596) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 140751448113160) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 7231952430489609371686) (lf 130307900154029) (lf 130307900154029)) (lf 3473789))) (node (node (node (lf 4630683653) (lf 1008918477656555596) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155303) (lf 138005219033120) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761367) (lf 107756703186964) (lf 1761367) (lf 1761367)) (node (lf 17248985321) (lf 1062963874422947908) (lf 17248985321) (lf 17248985321))) (node (node (lf 112710479093899) (lf 9371756723147742019612) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107859607) (lf 138005085552756) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 1107975676205760544) (lf 14832804045) (lf 14832804045)) (lf 3326229)) (node (node (lf 1677910037) (lf 7822338316140471222316) (lf 1677910037) (lf 1677910037)) (node (lf 581699) (lf 8560027915313891016712) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 828759099465728036) (lf 16443547813) (lf 16443547813)) (lf 3293529)) (node (node (lf 1368103) (lf 1130494775062216712) (lf 1368103) (lf 1368103)) (node (lf 1044949476249731208) (lf 1044912086343385100) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438324271) (lf 1153049059096592422) (lf 69826438324271) (lf 69826438324271)) (lf 954870333587488792))) (node (node (node (lf 4764852231) (lf 10200875032) (lf 4764852231) (lf 4764852231)) (node (lf 11879694508) (lf 1130511269750145062) (lf 11879694508) (lf 11879694508)) (node (lf 1108003719927611542) (lf 134152230699028) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711431637323710524) (lf 1107999870830952518) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1006739465) (lf 819749693805658152) (lf 1006739465) (lf 1006739465)) (node (lf 31339772715033) (lf 140754334629998) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843297) (lf 127555160834080) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 84626873552489231146975240) (lf 100067638165556) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 112713432342661) (lf 882802293115224072) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 936856485638996004) (lf 15638257831) (lf 15638257831)) (lf 3228003)) (node (node (lf 22542605918217) (lf 1130512367516958732) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301381) (lf 1044931879969292300) (lf 121510062301381) (lf 121510062301381)) (node (lf 1990771) (lf 1044942877501489220) (lf 1990771) (lf 1990771)) (lf 116561319460904))) (node (node (node (lf 2751537159) (lf 9371756720948718764056) (lf 2751537159) (lf 2751537159)) (node (lf 31339638464533) (lf 138004682637422) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054011318296) (lf 1071939182068498454) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 17249067233) (lf 9076870070726705397868) (lf 17249067233) (lf 17249067233))) (node (node (lf 46731190542357) (lf 1144014369366392872) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548467) (lf 114358336258056) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 1107993268392067104) (lf 1892581) (lf 1892581)) (lf 3178809)) (node (node (lf 120958896808076) (lf 117659958689846) (lf 120958896808076) (lf 120958896808076)) (node (lf 127008023060679) (lf 8560172030501967134728) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 9076843009546522525732) (lf 7315742763) (lf 7315742763)) (lf 3195253)) (node (node (lf 15772016811) (lf 138001057775636) (lf 15772016811) (lf 15772016811)) (node (lf 1504262753647902734) (lf 1153051256375050252) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 13724904574675183108148) (lf 135253890302070) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 13422362659))))))
set_option maxRecDepth 524288 in
private def p29766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3945ee45e78caa179a44dc14f084e226a2f3c5e7094131de13f8523007a06b260bc521073615d237fc2e50dbe1e4c37f4c1383160cec19b85ce81a7137419d867a81a3034400880d298230ccc7554483897e0d6c1f743d7863a167432e43d387a6120c1eb4c0f8966165c74f4c0d911e06444664c0b8b6e39da04cc19f008a14fc14981bc812f02640078096981301a404b46898d4a1a1e00686890d0d301e2c383c8980b028c1ed80ce859301dc164486989c619a442cce990e9d1b263c886c88017002c0008f2885930d1c22b85670715061619c8f4280ff14cc1b5407d8a6a15ea004c05500ae0164029807d00fe03940048c0f18f6336c6648051048206845198c050ad2159468481d30592061233ec523035506160c281250cfa21642e18868980b01441efc1a103ad0026072805500ae014c02883470012301c63b8c79048215ac1c58f0109b60ccc0c5408183423bba004c34701ca015c029805107be002466e8ccb181215ac6678f0080130f7c072807f00fa020402b805300a230146048f4f19a2158c0048f210746331a604cc0b1812091c6684c0b8486090460b4c059816330c671824d1e550f7e072805700a601441ef8cdd1822332c441c2410d7b06842b581d687bf039403f807d0102015c02980510d7a0f7c60288831e5530167978ccc910706842b5824118260ea46068f4687bf1af41a383df01ca01fc03e808100ae01446028f4f0012331c1d18385026a049c4414f4f80a23cae780856b068e333e09a838a980b1af4072807f00fa020402b8053180a333a777c2bf03b13016120856b00a230147904c0d9e9e0762602c3a3181a3cac60246bd868e039403e808100ae0144661856b07163c8421f83a319b23bbc61d46918d221af27aec42f086212827adc55f03b13d660d0855f03ad3d5e20f83709eab186427b85749e8f0d1c1d4855d07111cf613582ce8e033cd4380468d8d1a1cf423d4007800e00047a382e49ea7080c1304f4f825621827a1c6530cf93cc63b8870287bf039402a805700a601441508f3107be301c63b8c7904823c02798c2a101ca015c02c805300a2303c66d8cc91e3b090478dc1a103a50f7e072807f00fa020402b805300a20d1c7a78ccb1812330c5158f1b01ba061400880a70012331c1d18f21070a13fc227836f07be1282004c0511e5e33341a3800919a2158c1c584571e6215246694f1b9e9e015c07280511996014c6048f2f199a330c03f807d0102091c6688ccf80123c6c1d18f430baa333a004c0511e5e33342a383471e620e2c27f85090ace334c78e83cb079a00246678cb31ea308542d34f3180a23cbc6668521087e115c7988cd29e9f0a8402881a11de93cc678e83cb1e6215d27a6c4df08153d2e1a2819f009a00aa7a4c41509413d1e08586b90e013d161d28efc9e870f842044f419e7a15d2774c00700023ba235cc7950d713cfe34887829e7b3cd43b44f3b8a8201341b74f398e9a1c5a777c427000e00047774ee982163ba423d4f378e763cd63ca86d69e6710fc23d4f318ed61a34205873d09be11f2797c3a91dfb157479046dd884e224a004c5470a4200240008efd0aea02dc3b781ab0d2b1a5436e46bf8d2a1afa795c4271e553cb611f823b06213cae00580010a42151c2ba8ee506ad3bbe23d8eef0e761e5405a86b9020d3ca623d8eeb06ad3c9e3b8873c9e4b128418181809e470d1c1c24f21868e0e1a78fc5630ad6094278bc3471e2d3a9e147853f0bd21832398cea70e613c762a48ee69e37303466c8241198d3c6632981db0aca15a433e4f178ad60e1a78ac56903b13c4e0d081da9be317546f84f11880a13aa787c4bd0da53c361928f0b898205f2784c4bf08693c1e1a3838a9e0b1cdc2714f03868e15ac1c54f01834215ac0ed4eff882a10ea77ec5471dcd1cb63d3872c9df71c5435dc7710d753be625d83ee9dd33ba435c4ef78f2a1c4a77ac56b03b13bce36687508d371a6c39846ed8f361bb239bce9b0ea11a6634c87369de31c5c3a686da9ddf002c00083531ddb11ec775c7131dd31e5439d4e9389863a4a74ac4fd1d2a1c4233bc6530ced3b9e00580010a420d542ba8ee58e261e543b44ee38b0216923d2c7a50bb13b8637b87910f393b7e2b085c89dbb07dc1284edb8a1614442e44ed989fe14042e44ed78d3a1e8276ac5b71d9a3b4e2ed87a58f4a1e9c3b94ed186ce10f23bbc69b0eed3a5e18d8e969d9f3a643cb4ecd89a216dc3314ecb86160962764c0c502fd3b1e0d181a506213b160fb82289d871b7c3c987108d9b1e6c3664ec181b6063275fc0f503153af61a4834b09413aee18e84b71d213a7606381b10455177674e85dc9d7317cc21b4eb780ee0e1a75ac59904113a5e25b85990cb91e6613586a183ee0c84188469782de12dc0ba441188221282240c31d0b3217643b987750d421a5c39687990cba120474b4eb3864605f2758c3211d5f098c1144ead896e196a755c12503151d6e29e83708deb1b542e8c7930dbd173e2e785090ba11a7e34f86f48d0b1a143ad84fc9d533a943344ea78ef21eb2752c7ad0de71de43794ea3846e1dcc378c7a70de13a8620a84369d3f176432e8e9d8eea3a6e3cd87989d331e9c3d24e978906100274ac7930eb53a4e06486d3864a05fa34ec69d0da53a460b780b302ee3a3e07486cd0f361ac2746c4c909c5) (ReplayFast.packedGroup 6 0x10e621c848f087913de213803f08f61cec39f87950e9a1c4c3c6835709ee18627c8cf911acd3e5e0328f969f2335547c88d352012155c0328443054e40bc8064f918342157c0eb8f911a8940be390874d0f1a18642f0902ea08b1b143868740a08311141be871f0ee21b0c08c503f8c5a117a813cc4d029e32e2339c1431971041e01d80f1084e05cc08346718ce619c40c6501b868a0dc2807d00106f93fc6260817a9ee714042e64f338936125c22c44f9807e109c0788357022e1c4427ac7930d810b166b782c51ee60d1c2ae84f5201e35543218d750a52406a27acf730aba0b1428d84f50c8635d429490351abd13d66aa8cb91ee641342ae8347058a13e427a80e3183a351479990471a6a078c04586a90e9a1b9430d81cb1aee3a5431a83891aea0e942948d5e9fdf0a940e54f739fe240846aa8d671972038c7f78c1d1a8a411c69a81e31ee5408e1a2804b207d3dce16284f51ee6409c69a4f97a01a400430d4f7380b2022c35187931f2e3074822809f209d0b1681082c51aaa078c8208d34858b351479982c520453cce02b8053209234d2162d0531ace4134807808b0d521d343728f331aee186c69a904b058a2f3230dc19b1ee50b168298d67201e41340458f331aee1a8c3c986c10aba351452681a103b23d6415083310c363224162900304c93cce355870d0e821a943ca87130c6a3ccc6ba5053a0a6351282acc1d01be2f32829d0271a6a413c7fb855702ba016404f9045204b3fbc0454e95854e0a948128d768afb1c4c21387950e7611fa15ec57d1d290ade15b82bd200541460788116a09f2f340728cb8a09b15741a380352035412e06f8d4520933074823c2411eb141160cd86a90e9a1b940e49043845e0372800d0010e4141066a28f5904823fda81fc3eb06dd0fa61f483dd094140f622684a0841f08f410780a5040140ee095816aa073187428c503780b2403281ac3a50af540ce21f838aa0631c343c7475d8f2a1d7427e501f8342076279fcf3f0e2d3d3e316838a9e67157479983a51abe0cf401a8f4e9e670d1c1c4901f1e6540be6ba863f1af140b60cd80571ee715547b945a78b02169a815c2c103b140a62c085cca04f3e447ac502588ae3222811cd55204319146bc501f8852313280ec1ff0621406e6af83a5070d3d967b287128c37111c08c46178c3613ec30b5019806a3faa80bc19b0aaa0ab40e54f919f22090480acd7307f23072809c19b0aae072a808c55f0101403e0ab8cb890cb0bb44325009a01235da806c33f0aa6110c1be50098c7235e27c8c2431eb119be65c866f1f222cf403683951acd3e460718399183a01cc6b3466f80a219bc59e806d00d201ac0338d67191234d47c88c1d067e351480681e51aaa11141be87210e9a1b94804500d9f2e1e4c3b385748cdf32e46b880e3183a351403785d51ae635e4123866f1825402e19d84dd031540260cd82631af208bc0e682ad0c7635da7cbc19b1f2d401e3b68574a00b1bfc7e75003842e083418850018e9a1b927ffc21b019e0f2c1f58d5f006a0d527fec00f003214746b885210436357c1f580ce9ff714742ba4ff980de3fde60e80e31971174e2b086310a22174a7faceef0ecd3fce1fc8d729fe3056465c4fef806231327f6c19b0a9a13f27f5c33d0a523d3e212835688c30d1c1d38f4e88bf117c24a84609fd301e478b4fe7882a11722f2c5e50a7a14627eec42706ad3f6e7ed8fdd022d1d6e1a2875a9fcb015408b8003011505060a08cb89fc70ab47e74fe1806600bc5e64fdf867e0df408a8fdd9f861c7a44ac147088a22527edc55308920df27eccfaf00b23f5e3b68fd581163f4e3a686a885ab159c036838885a70b4c18282d49fa3010c7c64c77833231da7e7c19b1f913f3611785ce9f97066c0f181c91ece022a7e4c54d00c2072a7e3c347070504f60cd80f1027a0a940e581171f8b1b8c7e1c7710d850a7e039838685370a7c17f829a9f8312e47dfc4d309d53bd603c8ef49f7b049c26d845c9f77130421b4fb9880a16b27dbc31d124130f60ae815318793ed60cf8049036d3ece17082db110116b625c84ea8b5316b428085a89f6312cc05b83d70b3a08243cf86ef8ef21bba7d7c54b0ae93eb66bc86331ae93eae3198d789f53081c4934fa78b6e12027d2c4a91f353e8e04f80ca9f430bf47cfc4d703193e7625e8f789f37166474f4f9986620b327cbc6df01ae07227cac7270f361cba754cea9046d3e4e386876e9f23152c2a68dae8357066401c820703553e3e04f80dc9f1b027c0674f8b8b6e383a7c4cec7062217b41394dfd89320c426fdcdfb1bfa17546fc4ebf9d7e12827c3c56903b53e1606e81f9013e08aa7c1c319181d3e061a284b909760dca279c5971ce913c6279848d09e11c2e17d870f0e153dfe26d84589efb0ac437ec7ab0f221bf2606cc0d1ef7065c0ca88509ef3135c2754f77813e03323bfc7950efd3dd60d181f900553dce15381ca9ee308bc2e64f6f803a14627b6c33f00ca0df27b5c6d90f031dc43c04f698342159428c4f678ba21a8a337c66f0b9d1b5e36b8f658f2a1a927b1c5d10ecd3d8638d87930d453d7e54a827f14191cd63c887349e9f011c1b84f478a3219542f584a09e57066477881ae9e530cf41aa4eef8f261c6a755ccb519be07846614ccf854e23ea664c199035531e6034809097bb)) (q (ReplayFast.packedGroup 6 0x3c567b18574967b023c44ac01101b921960d082cb1e290aa619f82a882831a1c38e4005858a2cf400281ef1aaa050402c905b1acd05061628b3d000a079c69a81a103de35546a28141209601e42b58ef51912076c0eb82a11aee090c6b98447028e19be08c866f0d891b0682281168cdf1c342db878f0c2d05061628d67167a00140f38d35034207bc6aa8d45028240546444141967a05041628d670a960cfc59e83990d8210fc1be871d0f2a1c4c3378b3d058a00146b3854b067e0e64360843f06fa1c7c3b886c303ce34d46a28ff7087e068412081d305420462337c2c5167a00140f38d35001e01c433790548d830b1459e8d67000a079c69a81a103de35546a29015058a2cf400281e71a6a403c64482c5167a359c1cc800503ce34d40d081ef1aaa35142b783bd112a0bb40e9823f0482061a22bc1a103b2075c1598f2c83b706847c94005967a0b141d08b3d08ae34d402b8c4d167a00140ed843f20c61aac38687411ff2418222bc45703b6001421f8fe516791aa619e85211fb9115e002843f167a0b146b3833f0a9601641be871b0f261a8c8318c4c83b700146a28b3d1aaa219422b805100ae01540298d35191230740d0856b048204d40ed44579aaa219459e82c5000a10fc62690630d561aa4386874d0dca1b0422b8d770c363d5469a82a1205d1b06002843f167a35540ae8c4d20c61a8c3c986c1191203c408a4865967a05741628005087e15bc6b383bd067e152c02c837d1fae1c8438d8d5f0e9a1e4c3b686a30aea3fec045851b1ae2408c7f048338886243a002c8651aee00144198b3d189a41746b3904b1a6a015c59e88651aee313416285491066418c355870d20cd417602c900d1ec2418a432cc4d1066001459e82c510ca359c2b380770c6e02046ba8d350a3e15347abc0570aea35bc831486582a600c41628fd90a3e417a002cb3d058a322402a88651a6a00146bb8447055a4192002cc89167a051c419805510ca34d4836808b1fc200b400282c50a9a3d5c3b487950e2619bc1628c8920ba159c4328d350a9a2cf402a81471fae357c1a2838aa0bb0b142b7905ca0db0b142a686ab0d521c343a6876f0dca15d47f1851f1aee417e31b8d7490cb2cf40a38833058a15bc432905d9ace0ef4222890ea04b0cfc82f4833967a0b146aa815d106634d42a6805720ba40946bb505d967a015c162854d02ba351430d86e70dbe1c343c9876f0d463fec045905d1ae140967ab876d0e9a1aa48124fd7806a3f5c60b4007949a107c00382831eba35d2834c5e7094203d420e505d9fc2086c1324fff84823e3a419c8331f0f01e47814f57858a41742ba4833967a35540ae82c50ade359c1de805920d232244198d771f0e34d47ff902490670164162854b02ba403422187210e3620cc3a687930eda1a8c39c8575182e022c23d851b1abe00b47ab4f879ace3e1c6a25069967a359c0ae844520d13d562a48f54a0d7066c11981c886af0cf41ab4fef8336072a2c2c19b0a9a3fba107c585041d41a6162854b067e2cf402c837d0e361e4c351808b00063f7a80ac2bf00ea3ff67fe81d29fff066c162854b0d561aa4386874d0ede1b940e4822f1ff635c42dd8d730ac240a27c3cffd00ea06841658f869ffb090412190148cdf351459e82c500323ff47ff866ea0cb15340cd81cb0dce1c347aac76f0f1e3d527f2c2c50742068477a904b05424194644870d028e1aac3628fe4a0cf1dbc2ba851f20c141963c7876f058a0a841608d770a923d52825c1a1209521960d08ef5058235dc2238864a0c700c40a9808aa0c335d43208d78a0bf11141be505d8a3e3eb282dc05720b6068469a505b80ae015469a8c8920970afc77a502b80e63c1a7f9c51f1f5d3e4e2b4902a8b07160c2504eb78b02168a6b7cf930d550e0e7b2808a858b3fcc162838d1ade15741a38eb7070635bc3218d750c7a35dc2f0904b0aaa018422382ad0c321e3c38686c5189a40f6078813f022d114e229903ca0b30e347904eb79d6e322282bc34700ee115c1c4504b9ade3fcc2ae8347058a0e348258d34a0a7018409e504f897e10da826c55d089b0d1c22643839fe635bc2ae82c5071a0d1c1c1844d80da0e1a1c1d04d1a6a35547f98b3d00ae078c827807719120e0c6bb8555088e04f46264383a09e00740078b3d1ade3fcc2ae8347058a0e34526839d1abe14cc1b8836f097e0e0c22684530c3e12841e2851887073fcc1a38d6f058a0e341c1500983c6015c2aa9008a09f3fcc162838d1dfa35ba826cd6f1fe615741a382c5071a412e03c8386a08315642bd4ff39ace41048258b3d00ce30746b78ff31ace0b141c68d6f071e357c299857aa097359c1cb82c4a093054414186fea083359c162838d072e0e3c59e8d5f2043011c0494ff38ab23fca7adc529085617fa37fc1e3054e1bfc30d47058f4e1c1417d42c5858a3d6c0368b3d00e63fda1c1c55d07053d6e6b782c520423d6a7fcc153085211ea7adcd67067e01446aa8f5b00d201ac6448d35054a155c0a490409eb735546b38051167a412469a8f5b1ff232227adc4451eb5412659e900f80e23fda7edc5110b993d6e19f8f5a855311241548fda9eb7078c2ab900f054a404a162c2c5167a35bc7ad9031868e15741d68386a05f068477a50098c3617847c8c61920621b9a7adcd6f20423e4221ec1a11eb5) (ReplayFast.packedGroup 6 0x1c3c35a46838eae1a0a390c7570ea91c363ab872a8ce71c3433946ab8e1a1aaa33ac74d0ce91c5e3a6873e8e271d3439047078ef21ca2359c7790d651bde3c886f68cf71e6c33d42fb8f360bea37cc79b0e4d1a2e3d3868a8dd31e9c37c46e78ee21e2a0fac78903e919e63c986788bc71df42f144fd8eca13f2362c76309f91b0e3b084fc8d271d7c27e448b8e96122a347c74709151a2e3a1848a8d071d24245467b8e8a122a17dc70705f507d637481f4801b1a2c00646798d06003233ac68f001919ce349800c8ce3158c7e3466f80ca404a293c397206d0a7e1a3829e8357149c0d546178692301a308c1eb18ed01fe1a2807e810301d404045f18abe01f22efc6550be108060d182008b17194c33a44f78ca619e2230c6530cf507560d081d487930d241e441bd833e06f20dcc19f037106ee0cf81ba86db0d141b64373868a0dca22ac6570b150e261a3838884e70694139441d869610720dbc19f036d0fae18f8eac86df0d141b7436b868a0daa1c5c07510c90e1e2b39056870b01d4808437180e2411a069c65301a50b1603c8f00845b0d1479d413d868a0e5480981cb0dce146c38683710e82046620f847e800f0f8c1b74005845a001c002811900d204f4162856f011e011c1db422d827a0014604811883a7105422c413d800e359c09e80651a6a0464002805f183a01a41f581a1024a074a107c11d0055001e813820f000a04640348f17041e001c27b8d54800f0464107800500d20b1469a854d03ca0e2c2ef8d35041e0d1c002811900d20e1474a82c503ca08b408c8005189a083c1a38069070a04841c384ff0a1e1154023846106de00ac1e380068bbf34d41078347000a046403483851d2a0b140f2838709fe10fc1648d770c364194373839b0e1a357c3a0878f08c2185c20f866108f235e42d8c4df0d0113de002811902c201a41628095008e010c6268d5f179a109c65c839b02e6224c7f88852871702440238d5f189a0b561cd8ee4845b357c1cd822c85770584604420f800a083c69a856b058a0e9c6af838d068e04640348c4d084e3e4c38987950e763eaa107c119059235dc162854d033616c400283a71abe0cf41c6834700d229346268f931dca13dc38b81e5087e1d346aa8d4507161b9428785631ae617546b885df039a017460e82d5041e0aec15a8fad0621177e11785de839715340cd8f150395177e1318d448b630a842d8902f1a6916c66268119059235dc1c68005074e357c1628521067a0d1c03484271f261c5c389874d0f2a1d8c39d847b087e18441c58fed0ac616c46b942d5845a0b14002811900d2109c7c987130f2a1cec047847b0026177a116c2c50a9a04640028161189a35540f28ee48233001408c8c89045a016c3388c1c83af01ac0d0824103ad08b616a8005023201ac09e866f0ad64162113c227060208b216acc8905aa016c60e8119000a19c60d0806b00c6359c2b583eb03ad0b56644867305a90fae1208d4485ab046400281a1027a3bd4150806b0ad6076c6bb8c89088e0b14626876f1abe0e9c7904119991219cc1f58c891a6a0184162854d03360b546bb844702321b0c36287710e1a1b8c3c781cd0ce2185a1f5cc891a6a0ab46bb82d587d60b527e4cfeb1dd611fa7e2c06d1e0d1c2624582fb0e121d227a7c061033640f47e28fc88d530e6c354476f867a14841cd84f885ab322469a8061027a0b146aa866f03ca0a941c68fcf0dc61dc4361814902320d1c16a80048cdf322409e8347000a0b146aa81490cde34d40cd854d03ca0a947e486e70e1a1d043b78c170aea357c28d83a708c2107c23d82d5887e111c16a8d768cdf35140d0813d0ad6001403681d7048635cc77a82a1191235540a48f4f1aee111c3374f4f834204f42b5800500da3d3c77a4fad858a17546b8821904c93d3e1a38f4e9f5740cc23d4f93807e1aa26bac06d0f33158c790413da04e04f23c6c2630d42099238dc3310f311c263ab87088e0704e404741db80d6076a36fc70d0dcd19c611786610b86173c6b9458583ca16122efc43f026d174e261817a86ab0acc18842a9807602dc1aa413d9ace04f462682a91aee0fae31d8d7885530b141ca8443201a1c6c3c9873908f610a483041d989b2061209ecd67027a34d41628d5503ca0e5462681d91aea3fcc141823b8ed61dc438182e683b30b141ca81e51f2e3eac6bb413d9ace0b146aa8395189a152c19f8005034201ac09e8c8901e21114154837d1aee1c7c2b481d8827b001403581a11ace04f41628395189a152c52688651a8a35dc221900d0e421c6c3a687930f1a1ce423d841f0852109c6ba8d5f0a7a0d1402383730ba60a8408f86190056177c13183c7068a06840e882430476090428c80a907d6162a2e9c0051a8a01ac0d08ffd1acd04f66aa8c4d058a152c7c98d3503ca174c64484450279174e16283951aaa3e4c69a81e51f2e35dc2e987930ece3fcc7d645d3800a01a40cd82c50a960cfc36f871b039607241be82a1045e10fc09b80210ba6037460e45d381aa0fe46b986710ba53e4e1628395189a152c19f8005034201ac7c98d770ad23f5c644844506fa1c7c0ecc7710d8640f415081d89faf31347c98d77000a01ac4324ee5807e305c77286a89f270b141ca8443201a1c6c3c9873908f6109c6af8005008e01ac0474869899621a27aac1e50c36))) (q (q (ReplayFast.packedGroup 6 0x39f41b881e91c520e1473f8eb5047e061a75ac3711eb230cc03c8eb4843b00345d690591c5208746e081e720ad41660068bad03de415e7068e7d20ab084c810421d95ae0874706504987f230ca10ec21d042606ec7da84ff0a020a2c22b8f2d0032075410082b906210876148821ca08f00fc13f81aca08b01841528feea08714fc0de501380820e4480981ac8df71bec3b45037891a1172819c4ff1e413b161908ec4a04f047c7ba502580d2058404a5023808a01ac7aa50218a6a06ea80ac2ef0c99404e79a87691f5d4046020852d201209fc807c7190d2a06b2006c00d1c19402621383569fcb182421c421d843a06da7f0ce731c9a14cc0034fdf8a5a332477883569eab157c29a8f41a03e0f7c0de871b03750d4e2a081bc815f0c1c114400d86a637046448e7f015e30cc0068eb49df7011c1d88092822f15040dd400d86a63704035800d17fa010c7aa400d86a6370481782a100d631cc0578c33013a00dc73983ab0ede024c04b843f008e011409c812b1c9a360c658833d0332016c078800d022d0d4e7a08e7d1fca0d4a3b0c21303750d4e1a98069015e3f8461943539e8239f4658835318e604fc0788efb0aae11143b04f419df631cc2a68f4103ca07847148d830132011474184291fbe399c7fc8cb1200304fc7fecfcf088a1a36346871e828303c404e803702813fe60348161011d3f7e0368f5581260eac7394141867e05047e74f418a9a3bec0578c3318e63d046c1804505aa39342a081bb04263f7a7a0c54d00ba00f42918f410cfa080c2ba87670ba23d540e44f418a9a3d027fbc6110a463d0277dc38d1df639f41ca839b1cce39347f6c06d20413bee1c680af18663bec726838f1cce01b47f0c09300863f7e5fe80e11a3d3bee1c680af186614cc7f9904100da39fc75ac3f91ccd1bee79a81ac8d6f01b41d6809286a7399c083c06d206102be0338fed00ce1adc1c68efb1c523f7c6e080af011e058468f8c7319620d4c38e86fb0e2a1aec0838bfd1d6a39f41d68e670aae3f3a37dcc730e1e1bec73e43539df638a403380af011e05846588c731a3e1adc1c68ef70d720d4c0838bfc815f3f7c6e086b7015e01146c181e11fca39f27efcefb1c521adc1c6806706e2075c1208e7d0ad63c6c2908e6705420afc6588063067a31cc22284f89df702bc0338ad71df6360c02286fb1cfa07946e081d7048213fc78d81bb037a09ac108820b1fbb0ccc18846fb9fca1ade0578067012600b402280431b0631cc5fe852d0d6e1bec7148efb83d6077473e83711b811bee15d8cb11a3e109c0838efb06ad1ade033839b1cfa0e3c7398f2f1ccd1a461e584088cf31aec36c40af80ce31cc7f08e7d06e237047f98e4d007e109c37d8011008a010c6c18bfd0a5a3f7404b8139015e38a413f81ad0db21aec7ef810c815f14b4213803f067a066c15d8cb11a3e03c403081070d6e1a4435d86790db61c5466480af06b13f76033838d075a0d5c7ee8e669fe7011c1d980929fc33f84639806705aa3fb6726804701260ec473946fb80ce1bec73e80931fcb0ed47394353807e109c1a98357079614b47e882131b053f862a2854d03ae370237dce730df6399c03383ab01251bee2a586fa9fbf05cc68f4fdd9fae1c4275aceb51ce53f6619184c302f93ad604f80431d6a3f646c182131f6a033c065832307ca05f27ecc06703c23f6275ac0670086024c04f8067071a0eac1d88e671c9a3ad47eb8fd99ffe370275ac5211d691bee16a8c72862b15340f381c884f31a943518f350ba206b466481c91fde0c5413c81f306560bec37d82b087ef015c0f3906287e30fc424883f69faf155c03285d120860722789c24d0aca3c4a3b8c24d0ee13f3e03190249f97111c30c4fb18c12181c1b94fad8a12168a050c589014208027d5c55920513e4e213813f08f53d56117825e9ea708bc7a94f3b866a0c4278ccf270e3d35ce80684431ae53b6e76d86308b0b01842c2457d8afa1c3a78bc5631e0d3c0625c84349deb0cec772c4dd03193b4629085749d8312ec1f64eb58ece3eba756c52103953a5677b8769182d3a4629483569af30bf416b4d77808e14cc1b74d738e3e3c9c23e4d7184da03e26b3c06b0125357e13880f89aab190c21b477d8efa34fa6a2c4bf1a6b10d424d83ee9973125c2754c8980d61de263bc2ed05a531361b7836d0a7a10da60ec4d70311301e0368f228ecb01b43b24bcd8abe15ea526c4dd031d224e1e380a890cb292c250400d9f860032429c52f0af5185e05183dd0c2d1e9e800866e8f3715642bd867f1db11e5603480928f273a6c74b479186663e7a3c7c67f09e11e2e25e817a8f13125421b477d9a8e0794696477984861dc62b283de8edf15ac1c447658aba0e2209ec065027913e609f84f88ec73af4834476180c63f7a3afc0571f950e661cc8fd88eaf0c6c74842a9867a0aa23aac54d1ea91bfe02b86fe820f053c083474d863a3ec23a5c1a11e311d2618e8eb4800f0d14003474780e2024a3a2c043011d1d0e033808e8e830e547f9473f854e4022395c057209117961a285e48cfb066433e4729897e3b420bac16f02e906a60cc81a8835f06640d741ad833206b20bbc16f02ed0d4619e835086a70cf41a94359867a0d620e6c19b0399071e0cd81c686fb0cfc1be41c983360722393c3371d811c3e1cd8f928d6b) (ReplayFast.packedGroup 6 0x1bc437550bd80e23c6a85dc4d509d942e62d78c0ea16f14ec0dd50b589661972859ce9721631e5c74c90af865a4242856c32d0ccd08260f982088cbf1674259865ea157135433f84ec87af12cc1eb50a98c76117a1eac3c307a93e662db84d10f49073e0e78f98a12313448484c3581ae30d2853c3190bfa196a840c7a50bb212148408774a14b125c1f950a38d061e82850c49b07e5427e38683cea13b17f4143509b897a05f2143c319050e196a84cc56503a9425e26a84eaa12b105c07c509383be3652848c5b70cd1423e2ee8658a11b105422d508b8be60a62157c1c1055d42261e18400a10f32e41f9508580e200aa841c5b90f4b1e9433450818df20f5276dc5611db541fe26b8c10a0fb159c7e3507b89a20f0c83b50798b8619a2770c0fd02e90a1e7708286a0ef19a43988400a0eb1a0c3d750738c26199a837c4d309d9418e83183d0a0db12e427650679db24102363c6c702bd418e38386d08e1b1c343d046c78d9a1b1a824c4bd02fd40d603b8f22a00f015c1cb855701163d841be4fdb884e11fc793803f0e2a4022776c155084e00fc77683569f9b14d47b8c04503751d961d687649ecb2b5c14087009c9714c42998e4a9e27010456b8ef11fd53ad62ab81c89c1b01c47894bad8012022a006c00d175a3ad41238e0c9e83135427b4f03848e097a75ac2631c193a460398798870700d40ae83831fd51aa601890631eca1aa2742c42b1d2139fe200869b0d1d1dc603887709cfb3f4c3b68e738a9a15d2733cfcd0391305e2a68c169c9b3dc40e44dc18a163f6a6c1c0490375347e2999034843b150410e45e98bd209ca658c541009a3d02639c3df0e36407a1b9c541009a0dca619c58904012eb675a8c3288ab00d4045402d8a8e15d2006c00d175a00b422a44f5852606f210ec04d203503be1ec84a0805b00b473e800d175a0e84706800d175a03bc0298c3300ae37040288ffe81df41bc0168e7d01de360c2918e4d1cfe151c10e800d175a022c08acfd3200d03be10e800d175a31cc0778c3300a6418c7398e0c81df31cc024819f1c9a347c7338347005a39f410e800d175a027c039802b01de3a14781808b0d46174427a9049087e04bc08a8cb09e0700345d6805500ae32c46e0812f1e054126039800d175a0374783822f0ad6412275ac00d1d6a2eb2739c0491fa61db48334e4d9a3e399c0068bad006a39340198d830a8239cc834c3a3000d412618a8dc09a3f39fc68f9048a0cf39fc0168e7d0a8e087410981bb0a3615d268fc00d175a419c68f9069013e00345d680591cfe00b473e8547043a05647e7808b19621a8c03780dd1fae37041208e0ca0d300345d68059043a1c8c355906902b2022a834c00d175a419e0188c72805b00b470650658a660ebc003505d809a3d52003c04b000d41561ea87070d1d2b5e1408ad69d0701dc77e4e298a5a3ca25fec55d20b92b5e29581ac805b00345d6802d08ab419c5fe440f875e15ea1f2c3c508a908fe13582d0805b00345d6823f005a00cc82a8d82847f41bc207821d1cfe00345d68ad71b8215441f286a301160e3411f8e670aba0a7c2bd8c330a6a08cc6c1906d03910f9673f855107ca38a4207821d0ba241140e48cb1045e08cc12f8c330426085c0378f8495af0f947148e7320de103c10e8e7f001a2eb42af837118662b5c04586a71e620fe473383a9205e17c42bd82a11b0614c417282811d052b5e2af838d047e17c42bd8e671b06146c298902f1d060a8414081ad0e031c04172440f801a2eb402b80531b820dc461943e5843a103c1f2802d009601247268d8318e6109c7ef88838406099233cc6430871103e0068bad20ca0e7444143e5801a2eb413183e5048a41a21f2c265042e41cc73983e5001a2eb4639803120de087413182650406084c10686791b0632c41c28dc104b2015c56b8f77011612f41c6840ea0e700345d68c73006239cc837821d04c609941018213041a360c33c8cb1070a370412c817d00ae2b5c7bb808b07c60e7472646798426360c101800d175a00c4837821d01e2190c741852b08520a146648679021541c62a881c8a0df00345d681591a3d41b60068bad00661b947e9808b071a08fc8368e66847f00345d6823f0726012c726506d801a2eb42ae829f20d33ad46194ad7801a2eb401986a51e6a3324295906c910714cc726421d9cfe00345d68ad7043a003c4418e7d20d22ff40248d8303be07a46e08e0d1c52157c22b821704c941b63218e82a0d300345d6906781ca347a82ec3a9053d3a1600681531759220e0078011001a2eb40f381ed1b8238346c1804917fa220c73383f91866090406e4883801a2eb4441905c843b39fc10e8e8517f941961c6800d175a0e5c73390618aba15ea82fc0751ea9415e82d845709fe06f40dd828b04163cb418882b91e353a160068bad20ae399c742905d81be30ca82dc211052206da742c00d175a220c73e8e0d06e237040f18e290c8a3a12441c073001a2eb40f38dc11106383282bc00d175a2b5c1fc8c3320ae39f40f381ef03da37047148e0d1b0601c41208f1b07be0acc15c84ff037a06ec148905984160c4282bc00d175a2b5c70683711b82077c0f18d831c5214d40de81bb0422082c14583111fc309141314eb581c6347a11fc00d175a0e341c98fe0843b00345d6821d1b06077c6e08e0d03da)) (q (ReplayFast.packedGroup 6 0x432c8e7c18d013e45da8e6c4dd1821472e18891c9831a471e0529176a35702d48d5517b896616748bd51c5878e45da3a5c74b00e23b927b9c4ff1ee5100606b8400a387159403a83de83f707ec18851c183e20c428bac60722e9150e2d08542a37f036401551bd83163afc09b51bb86160c0414c45df84de177a8dcc24d1dc93cfe79f8e84a36f14dc297865091af17cc304865b07d612bc46b51b5871609628d9c1b30c0e0a6a0ecc62503b146c6136802aa35f091c0c651ad86421a84763826f0a31459625f835b22ca10ca8d5c70707a93f167e2800f008e3c1c1de51a9878a0f1c10051a783fa09628d2c04b077d468e0249020a34301c480f519f8382330a8cec26f062145868b0829ca3230c4476381fb0a3146261909188a2ef062c0c6806f01b92f0e190828b20b10f9e0108136830b061449b859922ee16a449b826507cd06165e182ef05d624244478981010a06148ce517d80ce29320c2c81f1046194c19c91910d42190431d826f09ba06142c085c70a3216844cc83c3133212cc2c685af0b0217642d187750a721be474d8439079e1964212899e89e713cc4cc4bc385de0bac484888f130202148ce81f706720bbc4478909010a0c8432986a1051608ac05580ed0d621b348a3917d11990f9e8cf88cd016633741f38bc2a33f0c8c261817f07ce33728cec26312aa07048cdcb1f2332330a8c8c81f1046194c19c86a104de4644466919b0b3e168428c90390b8e19da8cdc999081602d466e821b17894646190919b08160f9c26191909f8b0efc7e283b6a33705e410d8cdca33301ac78d5197a2ae45fc4cf517d8672194c8be8999081646562cb8d10a32716bc7a15191864206028c7c40b1c0146361328ce6a317102c68c5189844a461e1458310a30b137419d8f42a3070c848afc4c322bd46062e38518a2ff18248b1517d83ee0c8406486a1051608aa279c40b09e545ee05b83d4a2f307ec1f2517784ca33828bac6510c9615e481c517387d645c62f98438a2df0354772516d84c6339a8b5c5c507c945a6313914e8ec301243b0516786463c2a2eec5970bba42d28b2c49b07d942d62cb90b4863712dc18d454386ba150a8b1c35b08713a5e74b84b71dae0c6a0e8c5190c5607441675161861608aa8afc0c903014576113822b03ee098a315c6210c561462841c32f210545061c89140a27b00f489e4bcd876a2f3236ec39d0db9440602b9100a1f700e487d46a987361aa2809c52d202515f61cd857c9d5b0e6c7565135865e41e2878c51f220d436e29591348327064c878500989a2436a770c3171dc12eb60178bac982f079460b43f787420fda207c533081d3f7e0208fde83eb00fc804419d833a07d2839c32d20e5451e18f91469fff01c47ff513b80da44ea714c0411c513ad60328eb4a1f314fc87c4e4b8a5e392a853c4af214d40661ce90189d0b00fc742465f863a197a08bc04d022d35de1d98d768edf01e43b7515b894e138a8acc4d709d9422e74d908b07d5455e25780ff063e05d2839c4cf20e513de26a833509ed451625a9144a2ab0c9484d515389260602334c33304d60494174862705a10aae74c86690cca121c1558704a2a30cec0c6485990b2199a8a7c4dd067613da8a6c48d092a452e3048436a293049419982cca10b094412a809f2109451e25b8176a28b02d40bb50398c4640e2526c33b1499450e02290b6a28300d429083990a9614847d780350ed21d9c77b8eef06ae119c885468f85ee1a3a89fc0330a460e6289ec429050a042a18ac057062944ee1d5911aa273010429683569d5b079475651378ac6172289ac285035944ce0078f20a263080c33e512f854a072a896c3e10b4544262969108a01f14b4020900ea2130104884500f9d0a0a148074e4d8aae01942e88e4ca25701042968cc89edf007c7b751099e523bc46645047875e44227ead04702a23f5436d51298b46031c2d246dd82a61b72823c52d208d449e2908f28a2470e8c89151259e0a1972891c3e1045944862b185cc843f012410f4f5b809a42da79fcf3f1eb5087e29d821f0375447e2979060a23b15842e650b7842a42da27ac53f09e9347e2ae8d1ea237010c0495119857e3c6a88bc4b7063e197235ec0790d7944562b19028a227189422c5007828e111480351038a72011c1d89102a223157c429510f825618b4168487b82a209fc43d510d884a1f7a768cfd30eda3b42885c05906f9442629c9102a20f15242ba51058362088a881c3e106dd44060f1815d011516ae28485aaa1ff0a9c47650fd8886401a87dc1ab0db63f4c5d6505180aa04ec828468d88861a348064cb18ad601e465850f9852606e287bc5390a6e10ca87ac4db0c5a04d422e50f38cae161c25050f189563b82877c12f026600aa876c415086943ae1a2834907d943a625383d4a1b707cc06b90daa1cf0ccc26d81350315439626384cb1349438e2558195063543861998125030d437e26d81270311437626d81270315436e19785c31d5143661998131030d435e26490d58956065418d90d39de6138a868c6b50eb1433e24d849708b90c6e18d80b302ed43360ca87c49af719fc2304d39968235ec0f38d3884af189426c84f684a7095c1838252a1970c8c0bc50c989aa19fc19c8460a18f12f475950c58ad20752861c1f30e99430685584f10976102285fc209046e) (ReplayFast.packedGroup 6 0x467632a919c9e93012414d425584aa093c2b2901e963b12fc7a44b1b96522c740f08b1a9d930cec8e74c33801e0372473c0a5186521ce439808511cd1d3626183231d910c6e4aa831b23c607cc3a691d8a3c7043449b48418666484a41fc83f108200aa8e9c6091f75360e8dc8d83052946e614a853f053103b635a80ec9fbb09ac7ee46498c1e19228d4d1a906210c6e18d88cc82bf02140af431b821a255418d8936a35f1a04673519f81ae16ec240431b816607cc18d498986560cbc4c446ef8d3a1eba344c68901150c6e18d86d10dde1d225a9d1d306352d2e0f58d9496672d2c59981eb16a5466e24e8493086933b69148b21198a079c67651978ab2466a074c0d701d1420619785b92101454e2589196a127454c6a3909316c9454e8a981e703da34b283bc4d120ed465e07f8174a313102c66e518396da36740ef8d50a2a72cd40f08b48a18b15942e545c789b604cc0c7410d821a0cdc2e35027892e02f405445df863e45122e3c10d067648044d344f3863e1a5a1efc4190c3e180c2ef410d87be043481384f323721e92279d02705d6409c279810d07be07dc2e38565231217222e3c9a707be13cc0fb825513020cb42e3502787be043427991f9103e208c1ef91ff09e60f7c0fb89a713020cb42e382550d02490a2e3c4f307be16dc8cf44f3821a0f7c12185c70f4a0f7c2e3810d048213cc15f871b11af12640c744f38d02269c2e38981065a16dc27945c7821a0f7c12082430b8e29341c591848b8f0f7c086881f104647fc34089a70486260419685b7212239dc3d487ad08163a6c3bb91830bb623342b7831f11ae1942086c3df03ee171c76e810d23120614411881f1dba07dc12785af134e17248cf8561218a0cb48df898104da04b416b45c787be04342e384dd235e1e96069863b2309171e08689a70d0248fc2d784f3065a0bac4c044f387be24240fb832109a242443d287a90f5a163436686b30eee13cc2ed857313220bbc4478085232e03b446680ab22a608aa086c3df03ee04341278edd103e208c19080db01b2478c32985c70366089429b9026a3c7208c40f83df021a3b740fb824f0b5e269c76c919f065a260413582cf0ac2483a8cfc4d101aa0c8484890770f520f0c8f1899922be2332086d20907be24241909241021a09ac8cf871b229248849168a2e821b0f7c08683df2487207c41191e71302269c19685af119a0c7c84887a90f5a3a6c3bb88d70bb615bc3285241a412034c4d3923f8b6e3492904c3df0d02487c086c65323ae207c4118653021a48228c4c6570b024622907c71b0caa195c28c51f983ee194c8fc871b18e6468403a8a4ca18b142427f83212189478e18f91e2a33f09ac16643df87be483c4aa83df04c62424175919f130145f6034917ca44702ac911523d83822d2291dc18b00de063291cc321246f030c0bc52358e8a05e2919c7971d3241ca917c4950315486e4e08a7303de29ea8eeca7314b6078c4e0519b8ab63d0a813c32105360a640d891b087bf098c8ee8321104624245168cd7233609ac188922f19ae466c135807507be157c66f81eb03de32d458f81b1204e48828cdc1bf03aa466c2af81ef19bd47764aa88231212467c5168cd7198626040f1826b059a2c7c0349221023e4772907c2eb24352d6e9078b5aa2a70c845e1821322a548c654c8acf03d62962917c2d1030e15a403883dea45b48ac10583111376078c515522ba45607a40f18cb2a4572c740ee8b1aa45348a40f281e3165148a666681ef1639489e2db8cee8d8f0c7c3638696846f16e42cb87a5181e176426282f50ee606343788236967b019c59e5221864201a4910808e8ccb0cbc33252259b4e2d6c0f48d3c8ccb170c33252238d3a451a910c1b10529199633287ad0de6483290fc26b0c4e0b3a900c9550b721a04900512980d204da757c31f1d5d43160d882252252088a33bd099218a19da8e5c4dd23954876035901ea4373c6c85e8075030d48661c685748b8f0ce42e35217884a386a90ac3370d4148362e1920ca42718b409a82d0a42313040c0520f968e07845d3520d81ae08e28ffc26b23c21c6c32a91fea4173dac2ff520986721374393818b031a04dc12381d88e97137419d874aa40f09b414a423781aa08da902c62f1e85480e2679134a403173c69251ff84d61c6c198865703a147f62058e24a3f7049c0b351b58c120a6a8d6c40b0b363442086c33923ae0bbc8d6860722f604328d6c339236a171e2e385c5235947e619c85c704a247de2b49184a3eb102c6754307860e08aa8f9c48f08b541e62689078a3e30cec26e91d0a3df019c0378164a3db183c325410da37e3b92084c10d000604228f5c48f09360fd28f4c1a52361479e1908337219605f405e80c3091a124c39391d70055479676b9146a3c73a6c36684b7228e1974055858d1d89429624690a49d5f3a6c3668321096e422c8a3865d061602ac75741fb8cae07ea8f0c3210366181c14b420f8246083a8efc06701253abe2c68eaea2df0cec8b751dd86420c4414a81b11ee9425608e9094985f0ddc61751db82da1e563ca81669f7710547dd51d99fb226628ebc26d0d41475625b831f23a605d28bad175207146d619d86530d4209b40fb84dd01a64614319917b237e46d40c751bf81b646fa8bdc1b105351c361eb870d22f5474e76b83eaa3a3)))) (q (q (q (ReplayFast.packedGroup 6 0xc413c926685f33b1c188858905f2092a619c0a9067645a432981b509ba252c0c5923b05a603cc926832324de0c4435091c88ddb130421a42f9a46e1bb2169c33b22d2095c09b42c7858e0be20dac0a905a630cc6068823103e252c48484dd1822034c77a8e0d229e0cec0c5923b0c3a37140089177036a3aea6e2c11d0ac2083c8df86ed1eea027c81485011d624a420dac1b51b8a424c31e816c9b8b06d45cf8043236e089a5eecbdd16c52e6e0728b9a9867252c6734bf5802230ca5cfc16103152b0e8f1912892bb0114047494b8152235e93982628e9314f430646fd87761032376d1bf223919ae19d91a11dc90be607985ec85a702a4169914f01a619ac17780a905a6453c069866b09ba0cec91d8c1121ba24dc2b0826505f2171478380a91046207c4d1917524522642335c33b09ba194c77a8c110316092c08e866a85f3166418e80a901a63bd406a85af119a02cc4c082f912a919ae1938f888bdb17b413942f983e60cac85f42d3981a4632054c0a9134d0abe26880d7253108de19686130cd61bf415740a9815216dc17c82d31d2639da054c0a90dda0cdc11b8c0d21ba268c466831f0b6e0b64607899905da260485786130f523b5474d83eb0be624242b9899105de25a4134909d22c6267a169c2f91d26266211bc6ed046e0cdc86e84d105f2268c3a488cd12120b4c4c090af0c261ea476a8e9b0ade0fac2f9865085a716dc09290e11296490470787711b3a235c169494b8b6e09041238dc505a638b446bc1e50c1e3b523a4c33721ba268c40f88231d263c348f389990816267c4b484b307862b0c20990a322bd1bb61318f8a8cd3130c94f4237846e02a460682f91d2626642cb86690b2e12cc4aa894b0b72235a11bc0a9181a0be474989990b2e0ccc11b8669881639d48c78325043619a45fa80e5173d08de4aa895d046d0be605489371d4a16642db82f90bb212043ba80e10dda1d22752d26d126d235e8408c0f0bb2038417a8ea28cc73a9411a46218c120a621aec12900ce05aa0e8c04302c502a64d3810d12d2463494e8ce722da4634054898124aa23348c081d1062e451492e84b70b1a085c8588999133e196c168d2850be6126c82741d183ee233418b925d215e12dc858899f0f52196c2f99258815345b419b918d03ee02a409282ed11ae198c17f8219042e452416888230342090c120862107ca063c0e8848d092e0fcc1fa835d0819235e466925b1331198e8b680a911ae099c95388cd24c613442db87a90eea198c2ed860f0ade193a953c0a9024a45b419b8139119a0c5c2db84b71dae38b474f8e25133e091c2ca840d097e063c1c6835b092a386c2198fdb0be60a1a926c2f1249a376215ac4c1064a030c0c040a9a31a339c1318337021a24249538cf305e207dc52085b71a4a208c68c824724fe102c2068187031a0ad424684970622400c054821923f20d7c1fa52a785c2223a952c1e1172d4a8e196866aa543452412090e09f17173c7c5529f818a05ea94ece9323154a6e30f841908b13d1e2b38f46a38b125c8e252998b8642228afc325063242d48af8998a52f3a6c85a4e778816165c73b92959cea3b6475b52938bce1832948c1bd044d4a3e827849b2509497e05392848d2f497c34b5285897e0fd494283f2a51b14ec2d1528b8042006c06e52898c4a3f9a943c6271e854a161ad840c85630b7415843dd897e12841ee843a8c5f18bc7f3525b863e496a2f7c5ef083609ca941c435086e18141b75281881a346293fc50f0a2a172293ec5fd095e0404143466b899e19aa938d27107d549ee18c90b49daf497476b90a6a4f3136c7f3527782223df2138c27105a149d61cb85570ebd49ce06982471de9481619a92049313157428c495d865e269a4a5c98912960cb44ae52718be63a82931c31f24c549be329833b09ba3bd40698257031648ec09b80f311cf0c44125c24b11cd49b62cc8f989efb0cb43098f7d20e549ae07d81030ce546ae8d5879ea4d314d40de526797ca3ed46a85265808a06f211cc0fd0d8d08d611c82f90469498e3668e9b0d2e0a0c1f552618c0a180475d525f850a0faa92ec317096204140ba5259863e12dc08686cd1d36177c8a3865d133202ac2c692590871427625b81052139496e2ef8ed721694966115836706ca06f292bc11d04e549563658e99215e269a929c55b0c6149460268352a49f019c06e524993020b6c4b451e38026006c04751d98c0a14628d7c34b068a10ca8c0c981248e269a75dc5c52301033e00c800f019d06160218d66821b06140864873810e03aa334c337249d0c6e25f83f5093610ea086d1e323b20c6c19b91af1dea0354334810d04d604c475d826510e547668f191d923c6492477a80d51d773aec4665249934e49244c051d98e1a4762927d23501b601a40c3524b831a3f440b64873863604341919235203a492c58f8ce10b3221ca6c1cd83219506160c291af821a09948d7524d9302223c16f890891af0cc409291490482235c796524ba4420a62924c10d126e1664923c32d1f3149160fe80bf1125490e20a81cf86b63c22098c131039d49063408dd8a45b1c344cc5229881a0ddc6f552218a6e1692909c1a3034209428dcc295237206ea907c53b0b4919ae309866aa03b195c80e5209882a480625f835b086547e6098812d0055095612a8075049d) (ReplayFast.packedGroup 6 0x6be01e852b035d13ee7fe844509f611ec2ff877f0e75362631c8d509b0f0e3458c8be69adb0f141f94d6583ba36725bcc0670121103e5bc86390c7a156c2078e249ab7084c08b4b798c7a18e45bc8dd8998b051c222847a96f318e431e8b791c49307e10991a297cf156c2bd4b799632156c2bd86390c7a386c31a8e2f198a2de480c87151e4e1c447778c1f242e0ea47118be7191a11ec6d381470716327a5f3cb7900b2406438885d1088a327c1c58da70aae35946ad826516f2084c5f380e519e535960ef8fdf1ea60722662c6390c7a2c642ad8e25194b0ed42bd4c8d8aae3db260fc63d0c72386c2ad838d256d2c6631e86390a66070c6468b191c460e3c70d4b19991a35946628b47183e070c29985350af2146c31e86350ab618e46b6826304ca2c6411782031b0e0e3c020912b194a39b26c3ce3b1caa0a040d486d50db217447988eb505ca36b4150921c9acb2d1c0e185330a5e18e47158d64998b070c299852f0c7232346628d659c9e0e3c7344cc5991a307c0e185330a6a146c31e86350c7235b46f4838f0082388c7368ad7194b109436d8597255932362ad8b470af211325a3cc1f038614cc29785350af2146c31e86350c722d1a615cf6b03592d1e5a38baf073a393a5a3cb47072e0e7470d815d1c7639546b28387006632947b282a1054a40bc6d64b478b32165c5a38bb5170e109489580411de1307e0e185330a6a15e431e855b0c72331460f8e79073a0e3c9588b470c5a07749128b9500f2407a60fccc50a6614d42ad8639183e35940ee8de91b5a0dc4644921d1856394c316876507f238ea60fcdc30b32165c66281c30a6614d42bc851b0c7a18d42ad8639071e3914716862d243a36d46e38d3d070e01b489d8bfd0f3236245e78c1f191a01846c3803b054a08cc2a883591d860732716c38f0a361d9495c92a71cd9370e0e185330a5e14d431e855b0c72393c6e1838f00d6407c734862d0ec933160e185330c7a18e470d839d16f2070c31c863d0a66386c1c785790ab64ad2633c28518cd32de65b8cc503be2c82715c5792099375602081ae9b1335942128d889ab337542128dca8cd735642128d52838714cc29785350af218f431a855b0c720a6c281851b12c2070c31385010a3619ac4c98ed90b6e361c1408e868cd7264c40187ff1c3638bc7158d5b0bee165c2c78e290e221a142d985c91c59070e401890112c21ffc4bc82db1c3638bc7158d5b242e17dc2cb858f131a262c71484bf0e2210cc3428415038618c43358da6a57f1b3495ec7511d194aee25d90aaa42f485c71752b7871e0e7495b52b98a6614d46b28d6d073a1d945a352b796f24ad62268e2296df2dbc2128b74a5670f3410389249cf339e45c352b1a5622d1c0ee8b78a56348945c3876f071e2e52957c49b092210ca955c15b1655371e02081dd2556371c36d8425255b3ce41ac52ab835e07741408dc69b6b35b46da81dd1c4521662658858a55312fc21952a7808210941408f2a9cf335940f48e1a9c8b00147228e79254e01042128f2b9e560d62953c0051cf20a047124dc39c5636140ee8dc2a53f1dbc316902e9f9310947e44b198272025c58c815d073a386a58ccb8716f20e3c0a48b95070e2c62778cef106b14a7625c8efe9adb35b41c78d64a53312e475050f7811a05b22c1d0f70b46195c2c1527784d249da948c26b05d20a62937c33709ba3bd40c5811d237d487e2ae8fc682eb0c5c0ba521385d6487a89fc1ed227d45ae0ff916aa0f30cbc83c50db89724562842c03d21b5064e18b81928557484c8424141865a0aaa02fc05f028113e619e84f8a24b12a4892526d864647a414e5267a4ce26342388886a4cf11d4237888aa4b30cb44a4503f825640fa8dac2ef2369461e2999186a4ab2d7c6c781e31b954936114830b211549263a884e2a483006400780caa45315ac28c521190ea11d449e51d9871611626dbc1ed03be36da8e4cea506d946e624d8491086d46de1c3818890b321642715181833e46027a4cf491eed46c6052831084db004c13691b8a3230c8c908518f882e35c28c6cb1f19be079c66151878096406a8c0c1a3044945d61c3864c87e308741f8516d8a66406a8b4c8cf016a266a8b0c8d908e221528afd15f111611ac4ce515f88e2118c44647378e6e196a752c04d1d492f765ee8cdca293190414e50bf85de05b2858c32323d20a62851c4c307d916ae27f85aa9fab045c21d4f8b832a23127c4c195114d3d9e8c2833b1e770e1c0c54ee586424642758c53906d536860368d57808a024a69bc04523bd34be148918696e3194c1358f3a96672dc469b8d2f03c207b45994d3796e207bc0f28b329a5f2cdc0f38d2e96e334dc5b881dd03d22cca5b8cda103be2dc269bcd571a6e078c59f4ea58642012c8b04d959d4a36346ca81ef16913a967528b6503ca2d72752c1e703c63742706c12708b537160ee8cb498673b1c8d88310950b0c7448f43e780320f9a4a5c60123b10be618a8f6707ed09e626090ec836b00d47ea40a98152194c0da84dd10460cec0c58ef5186609e419190cb05de3b1c04f820f008605b213cc0a9067613740c58c33023a45a432981b501a6252c4118ef50ee2453c16382f9064a367467382790b1349244844279950a043c3078dd90c7a18dc5cf8e091c222db4631854d0a3e0fdc07281e700ae)) (q (ReplayFast.packedGroup 6 0x4b5c0f28a5f14ea32242ea8aa288ef355c0288045001614fc04c904304ea0d448cd870f084e1c44777847708f618cc54c447b86ea195c32a84990ca6127422c8a970886403442289b31caa3da42db8a9288ef355c0288045001614fc04c904304ea0d442a5870f0e223bbc7e784270376127c249815505c615f426f847715063cfc10983f5081511de0f292cd0c6629c21a8ca9f140e2a3c21392c905c705542218ee90d19002e02280511aae19541818653061a002c54f8acb0a52046c5478299140e36d40de81f502aa3bb414184ff0e2a10fc3188f3105420b8a08dc5291aae281c0fa87151e4e0d4450e84451f25002e0228d570a9638b40058aa508ee3f3c5118ff90016046a23bcd570e3a3bdc0fa8a0c82372a540f28a6b15023cfc6448ad50baa2b6a005c00b023611dc23d863b1aae152c7e7871d1dee212223dcd570a9612741ba8499021e116c32a83090ca60c3416686310ac211ec0f28a93254e29ca23dca5d14be109495c44778236002c24e849308660114181830d13d211dc23d8a5d14b628ac14c817d13f606dc1418213117a05cc4ec447b808a127c1818493061a07945448a731e7e2a44517829913fe05f40db821307ea27741e6817311a511de32b865306a24b0c2ea8edf14410d460228ff8823727a4005811b008a0144326847b06a23fe450c43518886355c1a8873b0e723bdc7778feb000240321a8cd5706a211da23dcff9144911de0228d570e0611ea1a8c65300d2289422184770b62191a08dce2d0a96355c2228fcf0e3a1c7c77b8f270dce046c212835108ee0f2c7a6411b954e297c2f082ad0c31002e2a5806b0016046c4f4c42503af10a4500411b808a355c3818ffc801738b408d806b008a355c0eb8ff9144a286421287030886002c34641d782360144326411b8a96355c2b4838b02363f3c50a8c8903ae27a208dc569243a0a840ed8d570e3a1c7c77b8fc3259a018c97192d71fd6000c08d52e38a96175497184251546322453a52e39ffa4ae40a18a2ea59b0e2c9618a150baa3224510411b888a046a961ca151e7e287a95cc1491ff94a8e48685fd11e14a8616781e3199d480e0328754a21b084c1fa50c58cae194c816c243218923ae95c89cc90932b9455492c314211ff654881ef13991dce5638f3f14f513ee0f7803502ae0e620e1c1e714d501460e1877300a212641ba849d0c1e116429a86570caa067c2bb8519002e49a47f28a750886211421389fc80a31dcc0e180510a6a355c32b8655033e15dc28c801724d23f9453a827500f62a0c31a863d09f60e2c54091dd221913ee3fe8a81142a0574294842509f51ff654a8a170a5210940a384fa8fd7078c81647bb9aae2a8c5698add0a4a149c38e8ef703ea282a3b9d2e11e7e070c02885350ade0dd432b865509320c3424e819f0aee146400b92691fca21242db88eb0b2e1f6c04287bb0bb60bbc3b98e991c1a20f495192030ffa4a843f548eb8cae194c96648498ca6210c42485971542109c50441c380a24b8c0e18535208201ec6ab830f0612194c2f8825111d647743228a8691d724442dc88eaa5c714d48208a7f03874b84204405180a2070c95ccf3f1381070e02892b91399014602283b5012e024c02881391aae070c204840d25c2137c6b98a82a573271429292e3257227444e2853506ea355c32b86550932124c24e819f0c1e10cc22c8425088626ac42292e58aee1462971c9c51aae26dc32186351386274c2218eeca297195c2d14d579aae49441c6914b04393dae4e38ab51466298454581590dfd355e6ab8f6b1e554b8624f84931e7e307c1fa52df893e124c1f7821f07d9452e249849d22954b764e5839715591ab635d86ac9aaf0c246ab806709324b6e034818e93d328841fc89e89aaf0e346ab52d3a29608727b5c38d25a636847b552d9893e124c7ad8d5b07e54b4e1d092d125a62a7c24c8347033e124c32b849f0a823d1c566922914ca0e3410e822d24a24b6c96c8acaa5b709d41498a07151e054c37f52d9893a17cc82752d795424b5679f8a749ed74b4c4e2838d1392393c2b189cf022e150496889cb061e0c0c89180071ed608a2969c39b25a20e744e5838d1b414b460cf853513114b3e0718a36a59b17245694db595962a7c5668a070bc236d2914c6570caa0d1c91452cb8ca61722964cacd0c662b3a165c6550ca615a41658630a58f056451552c58b220d42961c3911d094b0631d8ace8f4f1e9c64652b993a618e44ea49898cae19541a389889f1b01241098f8ca56f14741cc52b59ed6273a958cadd255b17540064e678a8a194c79f8a910baa2a4c7fd87670ba2399a4acc5b712b14a9e2ea8f3f152148967b6920f8baa2a4a89dc3cd1e513f7e02b87549e7f195c79f4f6d8cae194c89b4f6b8cae17544e68f3f842a483a22ac39f08a93cae79589c5072e2a6a795c38f073a271a778c39515153b0e31484589d0f0e541cd8a9a9cf31264184818a9cab2a2c0328a5c9ca7298c0328aaa9c9f195c32a819f068a150428c4e458a9615345304e2f9522440c5464e2d8a42147c5524e2b843a10141b94e2580d6355a711c53d2531386e2cb91249b8f14841c88fae9b87109429485fe8c33110c2a986189b6b0a0c79f4cb3963607b40f38cb29b5b16e44344be7863a166489241c383862f9a6d3c0350a4a0d5a3bfc52d1e55) (ReplayFast.packedGroup 6 0xaf45659019084a1c547938acf0ca61a0451b84df02b211fa1c1c47704764b4454f8051005a355c1c182bd15962a7c2498653093a10cc212890d159e1a042cb840512250e0e01a852525a2355c547847b14ca015c88083830d4a2b2c77b853f03ae07d43b08bbe88f74b445478d57033e1af491482410a7e27cc5658053070511de9688a7b0477002c23b823b15363db4551423b88ee014411d847b005a14740058d570ca6271c5588ab714ee01148628e450b962a2c7fc8a330d02286c26f81431fb6280a2e5c5cb05aa280a2e5c1e50b9511ee01d8f6d139d08ee23b8051001611ec11d8ab08b9729dc8628a60847700d4016851d0016355c32b865314ee43145308e4503ce015c11d8a8b0eaa2ad42b085cb045e05743af423b8016355c15e823b156511ee01a84771aae194c23d82bd1eda2b6c56f8a3b0d02056426f8fc888f711dc028802d1eda355c549815d006a067c32a8657068e147423d85190a7e2b6c7e484df0ca61a0456f447b8ad6159c5348fdf15b911de02885d500590d461178314857b195430c41c3808a126418491df25b6024a016c00b005a2abc79f8a76805b4b443b986570ca644dc0168f3f15a6151c0e18aa105aa282211dce951fd5070e79f803b139a1ff40f38a670ad6020473c402d833e00b40e192290a7629f20e1ca5b03ce23ac01dc3ab1b4100b653a803b0a42355c0168a7e8077355c3b48ef714fa087c4ed803b224e0f2c0e140518cae4b7c36e800b15564b4455c805114c601e42ea8abd0ef229e2028c00b1556014455f8a9d057a4b4455c86530baa08ea15ed2d1157215340cd8521067a0d1c6ab8657093e195424c8493033e3d1c28c8ac1140a158c2f08e85057a2af2028c00b15564b4455c83470cae19540cf853f0a32158c3ee400b80164b7c23b835100a2278402481bb14f2194c7c689f107f208ee76c8abc80a3002c96f8051047611ec55c87bb08ee0d4455d83cd157e124c24e8a05087610ac2cc893e88ef11dc53c4351801611ec55c8abb06a21f762ea8abc86a3002c1a887dd13c10d46005847b157201441ba8657061e0c0c32980ab045240b453181e713920d444f880e114691eee32b865314f211dc55d85d5157a40b453181e703ca272404c8a8c88f7002c96f8535229614d411d800b06ea355c32b8655033e2aec23d85190ab6157c5608e530f7627848d187dd842629e23ddc52503ae1c0e3888eef201911ee0058abb08f62af411d853525be194c3dd876113c20f342db884288f7195c2ac92ca88ef195c29d8f5086a3011403383b7012508ee0058a9c80a3002c54e823b0a6a1c0c028800b25be355c0cf83512336195430686350c8609d45608a8d084e0b8a1a8c6570caa124c24e843b157e0d442cb847684771c0c028800b25be124c24e847b0a7e10ec55f842b047511ee0058ab90e0614940058d570f761d844f0847b03ad1eee0058a788e07002c96f86570dbb4a3455d447b9dee1da46e344778fb64b921a8c425121908ee2cb891283af00ec89d41c38cae4a3208dc06725b50146502800b9aae1954005811b0a96014429f919b0c1a0a4c0e1852105aa27fc0eb8a0f0c6628420ebc3750cae195424c8653093a183c221920308b21f8448d89fb1ed216dc50541c380a214fc32a919b0c1a0a4c6ab800b14022a240aa82750236152c96a8aa104763fea028c11b0a96002c02883751aae38b40e18aa50aea1d9c7778fcf1432075c552849d092610cc6ab8303061a24341dd804514023fe41a88a888387127424984330236152c005805106ea355c0e1847b121a0eec02284770e821d9c16a8eef1f9e3fe44fa44778a9611da0e1c1c308f710942138a0c8387046c716849d092610cc2a5800b00a20dd46ab8303061a24343ee83bb008a0a640de88f50a76070c23bc2d51419070e2a5833f0e8217dc3b4876705aa1a1477b92c51411046e005805106ea355c249849d153e070c2198acb084a24341dd811b151e2b2c181830d140e0d4614c828311e9070e0288d570caa14fc8cd860d04ea0a4c1a8400b80a20dd46ab865500160eec0e18a9f1396016423b853f2336281c30686dd02a6109c14981690d1a2a3c56681e30716299223bc05103862a7c00589cb006a355c565842520321c4438a87191dde3c9c3558527198a2b3450e838b14ca44049608a8e8387002c0e189c503ce297c53a90c51e7e2a8c2ea8aa0838711dc028800b0caa11ec0e186198a7e0a4c8cd860c8387002c0e1858d1e7e23ac32989fd02a615f42d88a8683871274249843300a2002c1ba83bb0a9611dc23d833f1aae070c5408a7d084a20b44e0852120322a1c2c787110c761a142f08a8283871274249843300a20dd400583bb1aae194c0e18ad5139a10940f389ad14ce43142db8ad283871274249843300a2002c1ba83bb08ee11ec30c870303862742381cd57093e124c21285990b2e24ec88689a88c33431495a85d5218a2b7c31d87ba88f7486c4e18f3f03ce1ff452e85d5218a2a4a23bc54b00a20dd400583bb1aae127c24982d903de079490d89c5137e23ac79f84770a7e1d848cd89b707ea26d421383cd135111de4e282d913a2109495c89b907161932005c0511aae01140058099208609d41a8847b08ee27fc0f289fb13fa3cfc644852994121754505447b9aae0144022800b0132410c13a83511512))) (q (q (ReplayFast.packedGroup 6 0xcdc86e47db891a05f22ebc017003e0e34049838d0a1a14141a383450bae15ec3e5c39707420e7471947bf871e0e545bf477f80821dfa3aac1950051175e282850d071a0d1c2eb838f073615ec5c546dd89b21efa2ebc345068e14341c68b7b072a175c5bf468d87362e2a173c0290a261414173868d097612f42d191950f991a367bc82e78d1a0b9c01487cb097a1eec41c85130a1a1b743af85c9247d1b7634682e700521f2c25e87bb1072144c28686dc8d1b00a4289850d080a1a343e684bd0f761f7442186dd8b9216dc51d468d880a144c28285a30b2e348451c875e85cf1d54173834714660e443468a3685cf1b743af83470d1a0b9a3afc3490696139427384a08dbb1d541a3838f1a1900a636e8345068e33d4014868d072a33e236ec029071e00a41a3868d07363412346c38d0a1a175e282857a898b1ddc2eb4029898a00a41f788471dae1fda1f7c68d0ebe1b741f7802924b620ea014c7db00511f7e19b818a80531f7c26280288fbf0d141a58f088f7f0d1c1a59112898b12dc74687bf098a1a341a287510d9a3a6c3fe914707d6445c05585f30b1a0c6c40a47bf8d1a1efc3a886cd1d36451c1e691168f7f12dc74644c5896e1f7c27184c50f7d1f7e34683450ea21ff43f0883a8f7f0d1c1a584e3098e132c41e9113108500a6014801f002e009492d883e8d1b1d5418f84b70052007c00b8345004a1a343df87e10ea23a3441f83c3228a02d483147bf8d1a21243aa882f108d1a3642487550dba12dc1a5868d07d61e8439081cf1d1a211a346c3451a021d5442485f310ce211c41a84b71d1a1d4436684f3068e0d141a5868d02aa11ac4228ce90c761162346c755109217cc43388470dba20b425b8e8d0ea23a5c3f3850d003e0d143df868d0fbe1fd4177832121160c3463982ef217e33a466383b503ca33e2433c4bf235d1a3613a850d0a0a0d1c00f8017068a06f443382ed0c76407c67a8cff198e01943464867868a219c4558281189522ae1a28c6490cf0a0c1428d5290931d5425b8ed70fee132427187510d9a3a6c279842907d520d625b848d098a20d427187510d9a3a6c27983eb08520d241a284c5096e123441a84e30ea23a6c88b858d0d9a451c05583f50fc220be417883a906b1d541a2834b0fee3b5c21a8846905f0c7c25b8e1b216a165c242909e8eab20b43aa834509ca139c5188ebc905b0d1467b43ef880a12ec1f747f7821a1fda3f0ce9b22e51b763f08835096e1b7495e47fd8d9a3a6c279842b07d51f863f084bb10561f6c41785130a0a0d142d185970ebe33ea3f0c5130a1a42ac41c85c90b6e28ec3eec4d71d791f6e1a2834b1e011eee32984d51d790fbe1a4834521d60fbc2c687738156479488b475f884a109c8ea4755868a340236ece9b0d9a0d141f584f30be610a421c882e8d7b010c8d2410982e60534084435585720d522c1c52b008230ac6e1453f863a1664254865c88f714940eb4431886231ec2238d0a886311142218c80880f101c61f84251885101e214842719f90b9e68783951a050b8e1f0853706d610c4217858309ca101a149c04106ad002e00582e70526107c23d429385ce0a4c546800b1c9e494413a8d570a7e2ae4968855b15562b041718a048a7f0b9c1498a8d0016393c6ab8a0502aa14fc55e85630aca15845558e530d1a2b0229fc2e714f20b9c0058f5b0baa2aea149c2e700164944249849d052610dc23d42e780161dcc29f83a305cd14fe00592510a7e0f84304837285cf1d7c3aa86dd0d7a002c928853f052617cc7278545022e15041a28d570cae0c3c32a83030932194c186849d0c120dcc74983e304523b0c17381ef03ca26fc7b492b485cf09d43dd87db0fba246445684a908e2065417347dd88ce118c0b688668fb7246c231891c85cf132c271875105ce3a6c79886590ed63fea3ddc915115612a40ca908b25791dce29f800b0ddf1bbc928475f80164944249849d0ebd1d560059251092612743aa875f87624b4a3aac00b0eaa08741b983af07c6272c4f180e5146d1d5600592510c1214fa36ec00b24a214fc1498e4f1aae27fc3aa89c30dba054c54792d10ab6157c1d78383152e395410e841f0d191d5600592510a7e0a4c7278545009a355c1d880971b42024c10e8139151601a420f8ffd142d1b7600592510a7e0a4c36e8a8b07461bbe304821c8dbb14fc0059251052627fc4e1803102a615041a28d570cae195402c86dd152e149c3468723083e1aac1b983f701160f8452e87fd1ed2483a36ec0590a7e002c92882931c9e355c2b48a5d03ce399c53946bd8016494429f86091c5514fe0059251022e14fc249849d086e38ac1b98e930ca61a041778c0d148118662b4864c8b97274c22189c68a7f002c9288303061a0a6223dc37325b229e223bc5d515b10af6275868084772ac42218adc838729dc2218a8280a31bbc83c402d8baa2ac2005c00b00a208ec01681c3155a00ec4e541c3a5a2271c1da81c2805b08ec028800b057a2ab40168645156d00b600584770aee002c5458535005a195c32a819f0a3211ec53b853500162a6c97087610fb60f344ef447b8a6a002c0f18a7714c20dc43b089ef01be277a23bcd5700fa0e0e5458309061a156c2af8ab52542298215ec23b25a211dc1c182bd151e078c53292d10d7a090496789f2857b4b4411d8a9f1aae) (ReplayFast.packedGroup 6 0xb5c15688fc853b06045678081156e046c14e84778c7a110c573429d83022b3c0408ab70236243c14e8adf0a9e0b0439186df068e29c403281c906a7194c2e18910868f126424e838508b50b06646837d14e2018c1c28a26853b005c0c08acf0236002c52c86570caa15643eb86430a322b942998aa9201e28420c0c081156e1264329849d072a060456f829d15ce116422185b7135d0a7608d800b14b20a740f081ed14e2076c4ea429d81022adc08d83950a96002c52c85230c6e15d457287691e6a4214508418181022adc1ca854b0236002c52c86550ca606045388565053a0b040ed86370c622754572843f03da442c7fa8740853b005c32a865701022adc0c08a711ed215940d083950ade126424e8ae708b2110c323894b0a7a26ac5548427142106061ca800b14b2148c0f0806503022b9c8838ff520190606032800b14b207841ca854b0a4639cc0e5876705423bbc1a34081801629640408181159e07841a94181942211dc573811b001629641818493061a12742ae864315ca0a741428181155210ec21587f3131214bc56c850d8bc214ac6e187850d2a16646ea4181802e28440058a5915ca0a141868303053a195c32a8493093a14cc28c843708521fca040c47715ce1264184830d093a02045548181144e1174223876f14e20b5c156898707360e74567876513a90606040847715ce06047418ace83032aa42a482d51421020623b811b010215ac2ae8acf030214341d086ed13a9143623b80810ad615740c08a710f921ee44ea418195ce2b3c5388a27088e0ab47a78a10810311dc573800b14b2126424e850d159e148c0c091070ece17440408a2708ba3f8c3b78a70810311dc286818102361ee44ea87c9010229c23e4c00b14b22b9c5678523220e00cc3b68fd300ae022c0ac8a408f73046c376c047204906062868acf07422754562806d0301143632b86550a663dbc790447789320c2479d43539fd229c208dc00b14b22a6408d89d503d211dc56785230a1a0d4c55b8387144e0e8402a912f253e29c21a9c00b06a62962286c00b14b211dc5678a99023627542868fe906a62ada286c47715ce2b3c54c800b14b2046c4ea8a710fd61b8479a8611142111de23b864b002e11dc573811b13aa2a640ae800b14b207a401986570caa14c428685191312157c55b90fd14e1143623b8ae70236275454c815d001629640d08a710dfe09fc5084477802e2a640058a590cae1954181830d0ab62c6431a8d870a322b9414b82810fe10d4e89f815714810d2e00b81a10cae19541ca838f159e2aa42af85330a310d1e2b086550ca618c421f837d072a361c56741818f32440c23b8ade82371264184811b068e2a640058a590606124c186911b13ce284414a818104fe228c0b98a40868f2b1454c800b14b20c3c24f830309260c3491881dd14220a54538827f030a01ac88889e71df62b6411583f525662aa21a2c309061a183c1678cce85cf0bf40be4029809a045c7628352804b156c5a3857a803f457c4cf89a308ce223a00bc01f002e0d141a5802510461bb440a834708c6207200fc7c9003e065441d4017802e20ea00fc0290f91005e17384df0d021ee4286801f002e023c3ea808510522ec2224c44915cd162e26a858a91cf1a0491f48d3899212a427148298b6e20a20dac1e9036922b6249849909dd22ae04280ea90d3132c89a4867865e36b2424ccd31a4608cc60c48478996138a422c4c917cd20f65ad81df03da36fa3aac75519811df63be883d03ba2d2a421c4cb210520fe0058a49084a2952289c30f0a2520f66c681e11ba120ee012882290730cb4434451380160892286c5130a1a0b9c2e443498692034a41ac4c71c3520be246843a84af0cec12b482b895606543ab480d81ae42223afc333024a08fa1a3c34706961d7a402c27311cd1ff619d90dc87a742d42cb879f0e0e0f4a3e7c33b22ed1d7e26d8e0c8eab2cc40ef8cd48dbb3c1432d45dda45632da2ebc7511d36429a282c33524250fbe340864a876f0bbc8fd42e7804a208c1a2834b0dba207423188150dda0b9a1a4c63923090b9e3aa87c8819b166c5e3402585ce1e3c17392bb05ce144c28285a307de005c1a48025019a0edc20483b50ca61d7c2ee80e10f76175c3e6cb6701ca2f82070c0e101c62bb23ddcaf101ca2ee22ebc01f004a175a2eec01f004a2f1c59580df182a33842ebd27301b90fbe1db8409076a0b9c1a486530bae1d7c2ee859707dd177600b8025019a177477a801f004a03749398be48bbb007c01280e501c22bcc06e927316d90fbe1f787cc869312f43dd42e785ce144c28288050b461ff428685c9076e175c1a48017004a12f427385dd0b6e3a042cb882b076a2ec406680e51801177625e856f108617743e7434989ae144c28288050b461ff428685c9076e0d241a584a1101a210c2cb882e901b002c2b785d70a1a14141a383450b6e2ac45518ad314a6165c7148ca50e223b544e78eef0a4d20163fe850d076e1414202857a8ffb3e747bc83b7097615bc40687c90bbb0c7c2ee43b78bae20142898505068e005c1a28025076e10142d1880d0b2e20bc32987bb0ebe12f406687fd0f9120be289850d0b9220a42db8e8115a61d7a416d0b901a51ff605a8bfe8fef134c22d47f58b9a03742dd80d718491f9e26b84bd09d91f8631980d28fbb)) (q (ReplayFast.packedGroup 6 0x3e5a1a2c63f004a00cc1a285331a3e41042bd855f06a60d1c0f481df14b90d4e1a9839715150d4e1cb8ab305023daa1a3c30d0612157c167849d0932116432989110706243c47d861304762a5c536835302ba49d21a2c34509320c240f481df14ba0dc40c64345893a18fc249843300160c341818297004a1264184852f068e2a94570839d031a0dc41a28a6a868f00cc184830d05022b5c95188f50db63cac79c815d2032119442d8aa711ee1cfc887902f14bd060608981810102038c293863f092612742a9853308662a041a389c114ea10941ce896c8a5f12742498433152a14bc95145538aa6143c2bd4553802e195432b86390a4e18fc24c849d1312146422c855f068e070c8ee88f68a5f2a241ce89c28a4f002c181830d0c7e0a5a0c0c08101c6044c31f8493093a06041a5c533008e10dc80d41818c7218fc1a586530d02137c0058a73148a2a045418a2d14ea056c2f080410b063f240ee838f0302296a1a5c63f068f002c5398a4505022a02160c00b0582291c52a828313f10b067af8281050a27fa15ec52f0b49076e2af921c8237002c52b827f141d044e00b800b149e038c54780810cae19541848653061a044c4e581e90066046c532805703b64b7415e8acd059e0a9c30d87d111fe1b8479a8ad715960b0428c85630b6e2b22160c00b149e00cc28d85371992166456342bd94ca002c5278033151e07a41c38a1d028a0a943198f651595076e0718a8f0102044c08d8a650016293c4e581e9068a194c76a891082371264184818b0342272c08d83872452076c1ce82bc83b72a3c0ed82bd953e14f432641db8016293c0f49011140d046e0058a4f139600cc54781e9155a016496e811b0272022c35286a31e6a3bbc56b8acb0c664034566411ba5ba272c0058a4f151e0c0c186829510f6281a089c0e31572002c181830d02363db456481db052a044a0edc00b149e2a3c13f8a06822728dc18184930ca61274503817d02262a7c21a84270b6e25da08dcaad146e002c5278a8f0606124c186849d052a281c0be827f02262a7c21a838f084e25b2089ca070016293c1878303008e440c2248ac707c6278c1158173040e22ba071c08100161264249849d05820af40898a4f01c6272c08d8aad012e0aec50e845b0c820bbc5038445159610dc142842912e9046e08982c101020af407189cb14f6046c7b6830f06120aec13181db04b1046e24c849d053e159c60382bb08b9038e32986810c8218ec26f8a3715962b340ac8315155a0d1c1ce8a9f01c603944f989e302360a7a1a3c00b149e05640198499061206347e4829f153e13fc072800713c50c5602c83971ae5046e27f800682270af404081130236296c18a869513810c5631d83470e8e07b454183a1220e1d9c777852703033fa453b411b868e06643a386530a9a078408d89c10c8218ec5408a830bc20e843ec89110aea1da43b3875d0ba20d2c18a85bf14fd046e1a381e10a9a1d1c0c085750ece046c1a5ceef0cae3db453b8e4d191a15840e1411b830206fc18783090ca629fc128811a83030e541cd8a7714ea3db48818a7f0baa29f2089c081057a0d1c3a386410c7606042a681e106960e842a98499093a025c09c816104c6099422e822f04061dbc37086e31e6a3f0c6648001000600f450789f5055a044a3b7ceb5039201846038a1a8aa7195c1ca839b138e27147b689cf0baa273429c912c869707842a68499061215d43b487671e6a17441a5818b0576274484289b68697078401983151ea619f20c0c0810ca60af434084df0c760d1c3a38181093212741ca839b0742154c3b7834b138d1dbe035809702c23bec0ed8e868aa7298452f8fed137d060624c8309031a062c3dc806f14da0aec4df81810dda44fc8838a610ed63c9c791843f08f90d1e0058653148a1a04320863b09be28a41a3876f0f72154a3b7c00b072a0e6c1d08a4b14923fb44de455386061264184818d031601bc15d89bd0aa608bc7c28260868f002c249849d0ede1ee45218347137a440c04b8433149220fc176839b13091ee624c8309031a062c038824122311dbe005849906120a843b78a43031a090485e476f8016295c1568a13068e0aec4de4347837e002c52b86530742056402b85531ae608bc5259115068d1d1e32086468ddb002c0f381ed14851a5624c83090576062a323c00b0a46147c52a45538016290c52a8a5703ce0c547b190f08a9f0e844e442bd857a020223bc06b0e8e090444a42bd8932124c32982bc8697412c1a544498926127462641db893212740ed834b88ba1dba1a3c11b14a50b063228080853b002c52d8a4503be27020c0d2c7137d046e2dd89588103002c52c811b01022adc0c08acf14220a74554852d071e07d43888eef058229c423b8c8c8583046c0408ab703022b3c508800b14b20a74554852d071e07d43888eef05822754213849d092610d41c2834703b6289c22489aa85830b64293840f15cd0a7600b8081156e0604567829d023614cc31e8ae70aa628440058a590cae195424c849d08b2110c1a582c110621c7c28c8fc30abe29c40ef806513aa011c8128a27055a40f21a5c181159e14cc0408ab70236124c24e839713aa011c6aa901a853b06045678081156e046c24c849d053a18f423b845906960e5c1c789d50dda2aa21a5ca2715ce0c24186834b14e2) (ReplayFast.packedGroup 6 0xd1600b8ee4861f005c8f442e5802e30ca171c01712950b3600b91f8841f005c10742cb802e3aea155c01724c10a4e00b91be8413005c8f341d7802e47fa0e5c0170555072600b90388353005c3154185802e43ba0c0c0171ee9046e00b85188057005c01541158a9a015c29181e90066046c7f7811501160b7437d8e72822b148c08a411b8a9a148c0f48f1481c73c8428483c8817301a403381888103221c0c888c48073011c1b640078a92151c56e4001802e00040408007034202e42b780e30cae195408d864d0ad24a7c28c81410a72060401c8a930baa2a420c0c6531db1046e00b81a10cae195429e92291ed2046c0a0c00b151607ac525411b801600e45238a9303da29cc4e1847707f227b201cc00b03d607bc5298a45137a11dc1fc89ea8003001c7f480810072001c0d080e30cae000408d81410ad217941604141893a127c0058499092621940168459121d046e0038001093a127c00584990926219401680e300720c0c186811b0c1e116414a896e8237001c000800b01c6020401c81a10cae0c0c1868a570ad2179414b88f0805b002c21f8443088a295c1658a128003038c01c800b06060c3414a88f1002e038c00380390caa195c0d08081000214f428c849d093215a422c802d10662a2c13f8a02805b046c54b4001802e02e40718007010206842b786570caa000429c86190a31000607180b90a46001c01c856f005a2a445578ad50a963ebc14087690ece3cd4777864d035a3f3c0008a1f06fa10fc165402d81c60b04005830d0606038c14b80b90a46001c01c85990352248c79a85130ed243147d7802c810300e400380b901c602040a081810a4606145448a9b03d63ebc3b48f350c2228020c2c4990612061454581c903da29cc4e1806b012e06346088f1c8393152c16a89fe830b148c0f58f13030a07248a08ab30396010429186551dee3cd41498e29225606b420f82750c1a14dc2cd8aae8393148c32a89c713a2404c7d782750ed23bdc79a82931c5244ac20f860d0a6e16744e6418583d606140e441cb8ed2441c3198ab483934044501418583d64044789852320263ebc13a87691dee0a4c20f81850caa28344eb860d03ae14dc50441818016127c24c8493093a292443285210016291c24c8309148a28a40c5818d09f609044de8c09182246620a0cfe9000d00e600380b9007202e400383a1072a3fa44e38aab22062abc01690c514ed00e67f48e86800f02e4071808100160c3c181830d022600e40a0854f0392072c0c083a1137a27441cd89c50a7a0b8c0038295136e27344da822b04fe081c46e41cb8742270a0e4c3a1137d0606005830d060617cc14b811306120e844de8281072a0d1c4e38387059a26e415288ec828302e407189010227002c0a08113148d050600581eb03ca290a09ec795012d00e605c80e30102194c01c813d0a46044c73c8633028229b452e89fb0a9218440aa82d50db23cd452f8f270ed2011c29e85750d02406c1ca84df083e29840c08478828339e4181813d022615340e489ff028200f402384490a7a31e480d81391e16072c77892251c5d072e20f85230cae127c24c83091ce606343b4876b1e6a3c9c33e847f0406137c9108fa3250907261868e7900160c0c14a8633027a044c29181c90396283c104804718f20b941ca8a051406440c7b6852885cb0c249018a0321ba301a104c54d0caa124c24e8a01086a0e6c7568ee70c1a14dc2cb8a0883970a9c3198a0e83931534291861102aa09fc16a86d91e6a3cc43b482e51ce60a9c1ca8633156a2b0455391031eda4ac20a0c9ff05aa2a2209ec00b1486153452381e5093e12642498653093a050450989f902aa0b5452480470a7a406c20f863314ae0a9c09e86e30cde3fbc432805d13d63a4452985d514a2440c002413d83ca3c9c34084df027a11e44328181887e40d20a0c54d03ca002c4fc90530c66111c52b40398172038c01c82c10016291c52181e50282284c0a482a5200905060058a55061a0c0c14b856f093e1264249849d086e27e4214896d072a19341c388648073038c05c856f1cf20b040a0864d070e00e4535842913f50506249849d061a10dc160800b06060a5c2b7896d22ea060201cc0b90a9a038c089864700160c3418182970ca6060473989710ed21d9c79a85d1035a06a401c831d0b3200040e481cb041207cc2dc81410dd50606005830d06060a5c1878493093a3a1c1ca804715562acc8818aaf086e112450183e30852277c1158fa8822707ac0f08a5c8173038c04081130c7e0b040898081030218fc249849d06960c340898081030218e4071863f0172002c1818297092612742198965061a0c24167800b06060a5c41f850d084a2a54535834515c114361868309059e2a2452f8345154d0e0e88d806902cd0d4e0ee88f48173002c1868303052e0c3c24f8499092612742af8185222215ec115853308660fd41608f2506a62a844f280b9084a2b5205cc927117a02e44b943538b32165c492418182260204071800b06060c340c089c3137a009431f89d3052e274414083470abe44442bd89cd0a6614344e2434793a6002c4de89c306120c344df82cf068b077487f41818226060404080e3004a002c1a28a47000a295c1a3839d072e292468f8a4a868f002c24f84990612124c24e818d06e22ff4521886503c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31140f78713197e04547fb862b19a6151c1508d2304860b12389c1191a36017c59781ef0062342c1d08c45127e334c2a683f71fa61db47fd800d2246345a018cc4500be2cbc0a981191a360e840188ce50a961c4c67881ef1fee0e6465f851d1eb60032389c1191a36152c622805f165e054c1d0803119ca1c4c65f804d09ea349c28f8429073240040f38c8119a601d4475471382a644fa02fc05f197e26b468581191a36152c4d4852319ca31144d78cf113661c4c3b6857503c2334c6448d230baa345c881800c9367046468d854b008e3f3c7fc8c80935f07ac7fb49ad808e0e9c036809293573fa466949a98232346c1ca8d0b1a2e440c48989710019017e08c8d1b00be0e54685803b1a2d017e02f8d0b00760e9c4d4405f80be345a4d4cce52286011c2a081bd0ec2087411684bf07e618248dc405f8232346c2a5854119ca1d845e48047188a0ec48ef8e250126306466980690336017c640498781ba060c8d84119823230642998d17075e410468f8d2307f2342a49dc3f91a450fa660c8c1f01be2f2208ccc450232003c033807300e22cbc6858cd30062261c65f8ce5204249a41f48397135a3d846464119935232fc7a28d0b1276334c0268c4513562cbc0188153072e33948109269135a1a9c7938d17075e103410e84df023126b68808cf11fc223c24d5c04d0766477a4d4cc451352334c1b88ce4935326a46858bfd1a2d26a64c28b2f007a345c8328bc902a60e5c0ef8057011643ec351800d1fae00448234987930a2cbc0ef803300de01cc64090071a1526160338ff292eb32244b8c5d51a45144e1c68cff12e2342c04c8cd31912348c2898cf103d632fc8a192ac8a273224691854b188a1c3c3888eef1f9e0fe46408c190482144a04cc54b03c2079465f8cf1008a02647fc8d27190210947fe813f188925c61d58d1692df152c16a8c4487d301bc039843084f3136420a83e904f125b63258d870ca12566009800f026d252e95f925c82571364095493f801632c23dfc3970f7d18be16e9276825704ac317493b80164172492c00b20bd248e0058f548f8312e43e04537802614da48ec52d1ba906be14281ae9237002c81144f78cfe13da48cc53524c924562cf917892270eac6ba49118016292a487c00b1491243600589f891ff002c4de48fd8016293a47dc00b14ad23de91d91bc8d2f0c5c34b48f59d624722478c00b178523b6197920c83af0bac0eb48eb8016415a46ec4dd1ecd22560058d2e8c430bbc310487ba39e3fc242dd1b5022e3f9241fc027103d20ee19c83108edf06843b78d9d03c23822419c337067620ca40fd0cd103d20ce41288430fd120c606b882a90530c5c8a2473f8e7e1fb2411c1a1033e2f2c5e881dd17ad118626a8460903b1fa42dc8824902b2d3c0f08b8a900316e483c81c10cc513f62fd85f709f91fd62f992988df70c8437d47f383c226fa3f8c64519cd1f26134927c8f8708cc6a547c189a613a23dec65306763b1a3d8c31d1c351e260d0819f1aa235946ec476f833e35423a3c639059d1a5669f8b5d03be3632341c14f02b2056c57d44ef829e05640a18af488230c0c0be40278f6214542838023004e19fc26b84ef0e8e1ed43b78825097a1a542d188090fb249fc1e484b30b2e1e842db84d107862b4c56884110d051d1e3d887b50f62005400e80911002143c28381a1033e15ec3e98b3305e211b43c4881889df13bc3f587d289df135c013867f09de13ac20287f089df141c00a8f810972141c28b860d080e2042013c74709ae12f48378015004e145c83684ef02f610740be8303064a301425047478f621d1c3dcc7b50edf06443e2474789ae41b43b788110e8e311a3b7c7b10ede1ef23d8c7c90fa61ee43f987e70a2a141c2d2819f0f861ec43e081a71b091fce3e487c50f723a4c28c87f18fda209440485b71f051fae28785070342005400e819f012615ec3ea47d98fda49ec40447d78976421a3eaccb3163633340ef8cba8fa3143c28381a1002a00740cf882524b6202493f85b71a26334465e840503be024c2bd8b1a8f931f243dcc67f0fa61fb441284d720fe1fe439f82690fa20cdc13187b88fa343740c58819021e3df23e7c50f0a0e06840cf8cc119aa07840ef8d1d194a2cc23e4c7ed0f920b6417687f904d2436c84e88108f931f4c28380150a2e41fc8ac90db0e7e3e04306921710211eee3f485150a1e007401184bb1ef203742e6840521be035c2dd88011e4230bc40c47b98fd21454287801d00461fd23d9c67f21811ec62cc87c081c303843dd47a7897242aa3cac67f04ad1e260d081a5066604d431682d68edf1ecc76b87b08e8f03fc08087c28e7f0b6c3fc470189b24a2237dc1a5033e0a52375c40509e11a562028f9c8c5709fc30881550e01186630c8cd68c373bd400e802301b918660d0819f1b8a330a158c2690561179e1498ef48b7f1574815459d881610341d783f48b0703ac86884e28b031efc5bd4569866e3e7a2b2c4cd06ee100a2a9c4dd0f9d153e04380850f4d14de010801b069514be74d92708a53135c39345279d363ae432d4519897a42ea289c2bf23311156290805703ce39f422a44f78c4e13da286c0731e4513ee2c08563023511de2f38f5d0c19074e26981d288931e2483644338aca090c1aa81d4802f005c937434b802e42c21a3c01724d9) (ReplayFast.packedGroup 6 0x3b5c408835b027747ac784411f823e098a08cc7bd0d01033e13285150a0e04643f4813b064a3a4c2d18809019e165c25980ab21021ef4412413b82321fa408a881f0f721eec3e284b71012165c05a90810cfe209208cc11504ca047c40f8119048e15a208fc2650a2a141c74985a3019e02ac40484b30b2e0f5408f86f90eea176208fc8090966165c0d283d50b6e1c1c412879f0ca60ce43c687d88233207c3dc833720fe437440c867f104a16dc287801d1e0e141c28b81a5107e18c411d8344822b099428a850f0a0e145c0d281150232047c9398337104a172441f85b715be0d1208fc5150a1e17343f4801d0046034c40e80dd1869046668c87cf0fa5045613285150a0e0c9474985a30fce02a4404859715b220cc76340ed86721182067c1a3033e0c9411540998342067c34a406b8fe2463202fd02f23b100ee0d8830e8063046468d803119fe0e6c035805f006204641dd803a80bf339408c8d1b058a00c467f805f0232346c2908f1500be01ac5978099183201cc06780ed17922eb40a98c4481db33940358b2f0232346c7ff8f8f06a2334a067c03119fe017c08c8ed11a3502660358b2f00be046468d803119fe014c3548c4480e31f6c0c5406b8232346c0188cff00be00ec68b83ab12de342a02fc05f001a01ac0388b2e80d701ac66981191a3628fc0f781ed19ca33c40768cbe80e300ec08c8d1b0062144c672406b8232346c0f381e1165e033c65f405f99ca00ec01881191a36017c66981e70a262cba02fc1191a36017c65f81ed12ea2cba02fc1191a36017c3bc897080bf046468d8a3f0032003c038806b00f230645978d0b03de33c482d80990416017a04cd05b036e06ec14584ff0a023cb40ea820106a900ee01d8b2f013228fc08c8d1b19ca07bc67881e719a607b465f80ed001a1754691811504864264007825d05660ae482d905881db14ec10a90b70372004400782910516115c796850904020d5478d40998132345c08c8d1b006233fc01d8b2f006a1da477b8691224d02660188cff0232346c2908faf0aea342c08c8d1b0a9a26aa01dc03b0132342c08c8d1b006225bc67f403b8232346c01d8cbf03d633c462280991a16152c0188cff0e1e1c447778fcf0576320201dc03b1c4a334a04cc9ab007703b465f81191a3600ec0188cff1b420264685403b81da32fc01d800d019f450c672403b81da32fc022803119fe339468b803b23be342c0498c19023e3bdc23d8bc90426033c9208fd9036d047e37080d71d6903b608c8d1b03c203b43b4811e81db03b4685803119fe010408c8d1b03c23bdc79a91270cfa0f2c101813b0ece17440da800d0b56345c0df8913053e306402e8330836b046468d81e1006233fc0208f350cfa3bdc2cd91268277046468d811f806233fc2908e7281db33940188cff0082046468d81e100f628f468b811f191a03b43708eb5045e097c0da913081db133402085211dee3cd489391390cfa0f0c2568413055203b4245411f8082078438e87231e6a1b7c33e8f531d690466622811f19a6046465f81c7006233fc2198cf103ba404208ccc4502762cbc0838d0b038e00c467f8427023e334c2ab9001190201a402280930276046459741c782762cbc0188cff071a0e3c8268d0a8277151c08f8cd3006233fc01a813b038e1b947e99100827704ec65f803119fe0e341c98d0b0aba01f20e3c11f19a600c467f8035038e07d438c41c78396342c0e38c8100ee3cbc68b41c7827632fc08f8cd303c6015c0188cff054a41140e38551045e348c7d5800d08f62f2460f8ce483eb1aac880406f80de261a0e5c11f19a6078c75a822f039600347d585bb1a45072e0188cff006a14946d38f29006233fc1a781f5188904ee08f8cd303c6015c0188cff006a28f4296813b03961a943518ef71e6a17447778e29227244ac0d68ad7095a09dc13e8d17040a2ff46858eb50cde32340f982a3082613341e18708840b349c2988203006233fc71483cb22723bbc2e8811f19a614b40cd833d147a306419885a7001a11ec10285931792033c7978d0b0aae3ad464686850462104c38585e28663334c691884920e1072e08f8cd3006233fc09d8035220106d636d8f390d2238a209dc031073a33fa08fc03119fe311408f8b2f039632fc67283711832014c09d8cf1073a06d209dc1cb197e04ec08f8b2f188a0e1428f864319021c5469380f10d7644f20e5cce5023e2cbc1b883e88277047c5978c4502a204ec67883851901047e622855f1236487465f811f1792345c0188cff076a214c00683cd040e0ed40188cff012e3294176853119e2349c13f842b0efd047e0188cff123632fc296806b1eb2157c90e833105423114021862b06e21dc412481cb0d6e359c0478d0b071a047c640806309f118ae60c806b0c5640c468544f9886213e2315cce507f232246914547886633c228fc03119fe190c80c8d26886719146954119876a345a08ac77919c9017e219893a8063339408c8d1b188a017c59783a10062342c08a8cf1058a151c65f804d09ea24fc6938cd30a3e079c7ab45478232346c67280311a160b1402f8b2f0742311429181ed0a8e3d5c66945478232346c02f8b2f03da00c4685811519e231140a983a12096059443083a31a2d0b162a6854719a6348c03c8778822b00c468581191a36017c59783a119ca)) (q (ReplayFast.packedGroup 6 0x234a289c50711a624d43a886cd0326259c284d1d70e3604da08ac483181a232c28381151269120e60686811482144c24184a9119624d487289a50a1216dc0c9883912ce1c6c4bf45138952143e4d2886712a5045677a900b067613748bb80a507ce234c3a886cd032604544b345098952434a283c1911d2d13ee157873120f113e63a888d289c30c747d244c581564a12256c8d301ae1d3c378823489170c6470d4483832e2f9c2658e9711b511ee135908a88af0cdc2b4818b023a061212ec33304ba027c7cf4433a472432c04f81a28857033c8c243d78d9a451c055832105de098c926434381e601d409b425f880a097a1a0c567068109f606a90de8147028c13e84ab02de13241a1845687a314f41b543ad8c1248221a1c0a3032a09f21a0cf07059201cc526433d8c52187c01542cd824e1c0213ec27d1041028e13e80a310410b2e26d8095031d028e05187c6817f02fc062802684f31304165809481470f5c13c80a308661eda051c7b708ea11ac166881b09ba028c312841506270eb422c42cd906e028c425427984f20f5c189842b1fe2209c405866905990c4e270834284f30f5c23d8279062617cc40984a9067a0d047868ff10156120c3cf870707a1120e32f87e4862709e44098f0b1f760c4c41a881a88f70f5c20f842a84f309e4215c47b0ffa209a13ccf0d1e163fc4181882710161f9413c881b098e2f9a1ebc42b1036120c231881310163c341eb44838ba6206c23584690f6e02fc06281a308f63c2c40182fd245e073a1a1c4a90b2e0cf41a18341079e1c1c3cf868f0cb911ee40d84631025115e1a183410d161d3c469442b8856115c230cf0b05fa437222bc42b0996204c09390dd21be0bf41948337076e118403980dd013e05fc24784571f791186265845f08af183c33387a91d36429c3f7442b8f6e11d4215843388e2204a215c8030147136c8b3841509823a840be843502f6181417e830306c211dc0c580a30129106e20d812f1ae10ff678586691fe20bfc05f90950346009c17e91ef030d0f4e19b8185030d0b3605f82bd8346402a15cc681015109f615c82bd04fa200c232881a85730ae441387a710250ae616688130f8e135c1e987b71e163fc415c82fd1f42027c405818b0cd2068a1e9c2bd103609f42368802859b0af440d827d100605bc25b82cd0ff641fc23687b68573165c15c83d30f8e3c343f243e9855a3d3a1ebc7e50b360f4e19e83410966427c1eb42bda1ce1fec3ca8827065a0af21d6cef51d2223721c9ce9b0fea0faa1b8c02706ce10d21a8c00109410d3e7e38f2309fe003c1b7434580ee3c8219fc567053d0cc61b6836b061f003c81942e388123e72167cfbd08b618a414f42cd86860d04267907520e50b2e1b090ec858b09ac42042bda1221cc4162425f86b6097c2f99165255e16343b9848284fb09f415e87c709aa0acc15c880a857b0af47ce427d857a209c13e8f9d0f8d09f6268816f096e09f439782c589a20cfc1a085b707f50af620282bd067a0cfc1a08827101612cc2cb85b709a20f3c7ca83fa857b101419e833f0682202c2598597079e1c943968ef501aa0ff4266879510350aee2db907685730c7c19e80b507a50ace25d8f108557165c88b42a98be64822151c185031d0a5e4338876852708ec148cef3105109f61a083430cf509de18f912484bf12fc1f587a1244634d212ec4d7034a062a11dc4a7108d08c60fb825884430c14765420f898a1e7a104ced3212108062ad8b19194906b614281ac83af17847e541ada41606b200ac01509f5072600a85e6802f005400b41a9802a26220d3c01505c5069600a82cc8347005410741a1802a0b2a0cfc0150555061600a8292823700541044119802a075a067c0150391026600a81a8812b00540c24061802a1792015c0150235009e00a802a8047018480b401d809a13d200ac19f003a00540d080cf0fa608040118027011e097a013c027004606840d28099059e08c404a4099804602541998230812b033c0d087d3033e1df4100863f004e008c00a801d013234fc6c68dd7012a0ecc1d68d59071a372c11d913900ca1c0a013c0cf03421f4c0cf877d0c720802011c0cf03421f4c0cf825d0efa08040d28023004e0bf419283230fc61fb40d38d3f0e8e1cfa013c0cf03421f4c0cf825d0efa009c3f18515057a033c0d087d3033e1df410081a50c7e166414b8dd31a92382c14087ec804f033c0cf825d03461bec8c081190445008e12e80230df6033c3e9825d004e207c30c411984020884013811880471f4c067801500461f8c06587c50166208a12ec2ef04021f4c06781a1033e097412fc645212509760b080270402402c34042318fa608c43fc423b8fa6033c0d0819f1a8636440ee8dcc84630b7c3da4219888637da102c6431a9908063e980cf0342005400e819f18c635443b78789230600f4321863d1c22384c14284290a5617842ff87850f061afc79c8201012a409409c8c9b01e244f2100c38d07663fac6f441f58c4a46120eac32f1d51072e69c81cb1b72077c5d041cb83da07845aa41c789523a7a0dfc3211fb906d641e8b5b1a7a079c6c0411f865e12a46d6411586422dc2067c115019e047c0da86810f8a1f443e941b5823e033c13286530c360ce43e287d324b61fac40487c50a1e141c28b81a51d8e400c1a282190fda) (ReplayFast.packedGroup 6 0xfc42c682768d571ff493346a9933625ac41488ce8d4b265411d88c887e3259446491470d2e0fc2349c98d118a3b5c4b0468f934225ac76b88ce87e3001405583f08d170d841dd4689882a1a04189c62506251a1e31286808303060406080268d0b194c0fb883a8bd7132484445e38bc60c9480585eb02f10b1617582c48cf7123c81b46758b42167c01541818302009a339d251077519be06b89568cc70cbc92c45eb817a17aa32fc5770af200aa151c3370545196620c845c8c57038c250461ba1e624520d3c415034e0cf430cc365255106060c088928bd7030c04a44f3817a13ca2f2c995214e258a2f1ce9304be137c340918a8b6b136c19b818d031604bc0c245b384c633722a7c02b0b9e245212fc4db0a9e0c9412f8337031a062c06c92370129169e2d781f4850f0b743e4425f850e065c43b854f1d26222412f84fb1121097e77a862501aa46142d7825e8b4713ec44442878a9e1ff426f8681050e47ea210c073004d0a1e16c90df21ce42f41db84610ffa3a4c25485a312ae266c4c189a1121625ac13485fd214e070426483c3050e1e5c53784208b473a4c1db85a308c212a416c90df21ce035409385b30b4e18dc22f8fbd00e6123c7c786d28b6725ec4a788011205169e2d3826909f625222d3c4cb09f625441e185fd214e2b8c14387970843108434545a392c613ec4a3454f89be153c19b90dd1819153e8738f7b1f121ff486f80d5032a233c460854f117115c62e1866320f1153e0e084cb226a16e43314547880a0d6c1dc45178a9e1d9a287c343049d13ce0618026895b18740d044878bd603d420e423b832a177c779823a87af0cdc0fb832507ae01c41e981850346409c0c64071823a01c2215c1c104690b4618b8176857712ec272840506a104562c691ea81db045405182d101da269415d85b709ae41fc159897f131e0cb421542bba0fe25fc19689970786135c19b818d01aa0aea1b1c31f096e165c8d590b481db0ce433f8f4101da17140678b19002e0d043d98363011a0eea219c2fd239d108e35e8f7685a3108c16880a312a6269446585b9063e303c4cb84d712a6269419785b90566263c215c2090ae6241a211c0a305a2232c18f867f215612ec416899685a3108c051411b87a612546af40a385a2045408d80a287af0c9491b411b9346065446589a3023624d4270870d0b6e265c4d28669002d046e4d184a91d26046c78689970816259c4ce8597063217f474f908f08de16bc2db856f131e269400b91850c463f121e7cecf214d0b4605189a312a6065446583cf1d26265c2cb8843134a3bd406a851684cf151c2d140a387ae028c4d18267108a24d2133c9a30952045474988cb04ce0bbc4b384c91d1a3b5c13b8751133a16343668e9b228e0fac05582d084cf3a4c46589a3095210ac34089a521ca138c3a886cd1d36451c1f580ad0be6099c4b390a7133a458c4b6898e84cf12a427187511d360fac3a78e9904ee163c2ca8759063e05bc1018817045e0464190897f21160cb441c82670cce1c2c2d985e1033910ae74988cb134612a42648e8d04ee1d442c686cd1d3645ac8a383eb015617cc2158967214e4a3c4ce442b83ee0cdc190919d2366068421543d78146265c4d1925b1196102c26484871c36046c18c8966833b06742d342118b1a4a12051c9a3022a10cc4a98619119612a428789530b76028c25681c1239a25fa051c4a912a6035c0518e8c8417082c1088310814714ec05680b11d2e24d44a9881702721d443a986cd1d361acc3bb84f307d6445c075858d0b1e00241eb89670bc603ec05185e50b6a15c42ed46199d260f3a219c4330229121e2d484871a2117362e69184890f165c2cc89408867268c4a989970952430c92d850f126a232c329833b09ba0c947868c11031a062c4ce897f01aa10cc195825f12ce16bc18c90a704d2461470d87a3058e121c8e0870a8bff46e447b45938bfe1e042c945e7a4e6339a27ec26319c5028e05184fc8bcb028c34445e3814649aa2d5c0a30ce5169e05186928b47028c362459b81461d722c9c0a30d85153e05186848a8f028c33a452981461a1a28fc0d70a2f16ec12f4115822a2232241c4d10786422415d872f05e64a5a17ac5b904bf165c60785d905ea0bcc7514115822a120c4658517132e064426b851f066e141c49a85290316151c4d2825f09ae0cdc0c5810f0a5206444c78001010e14244b380fd0d8e0b8448345478ca614244b38ed70cfe41b44ce45218976101484b425f84be26748ab8ed70d96259c74c8119215e25fa28fc8cb0a2e265c0c889530a3e269419785b901ae13448488f99057614ec3d6858d078202ac35986f30d36148407588ed0a9e100a28fc9530a2e265c25d81910cfe13dc069914f12fe16bc2b0911d2052035c2c3853b0156147a29dce8f228d148625d81910a3f0fcc202898f010e03ac35786f1046a070448345178322496a241c115090615a48aa893501aa12047d385af21922692241c1150847254c8aa83cfa33e24d208ac11513450bde25b8ee0822b223408a81970992120c49a88d30e9e1d4437c8e9b05ee259c18c851685ef13242548e93132e165c70d83c321d219641e782f701561a2c8c884231339145e70d8e93132d144e0c292448907065c4224115911a3034241865309ba0cec805923b022a144c46545159de6))) (q (q (ReplayFast.packedGroup 6 0x19bc07485bb046a160c20180b10bb617640e092b6860b0c1415743f187e218c2182c195023d0abe18288cf0b4601bc0fd88cb118241cc3d6869b0c4e0abc463462783f6230483987ad0d36170c06b84630aca23248bf88c48b47402445843059d66123419182ef02c647441828d82836706cc31388511122168c749900910d9189e31388cf0c52474c23889a08c4f065c08f447b893e46a20d9c47b0c9e12ac0ca811f1d1a06cc44c447b832a12ac74687530eee1d4474d86cd0e9e1cb4378811f01ae20c4264862710ea0c8418f847b228e19742ca85bb110a02c42c182350806176c0e083988c4f06542558e8d0ea61acc3a88e9b023e035c4188615032a12ac18f84710a76197432d8873128a02ac2c685f3127a0d6c18d462188d6118c44e426f864209ba096c12d231d07e60fc88928c3b18242e6c417209d154e805811d1dea1ff426e865309860ff42a980a70942107428585110c3a17320fdc32105de0ccc135875f23c207ec04c426f85de182431092910ca2192c137925282c7432c75980c3017a12340d18189249e058a11fc2eb0c4e08fa1b8c4bf06e11b1e81484ff1dc51a163428b431afa079c69d46c585fe35e207cc2ff01f11b0e19383108d0b1a140f081ed16ad1a166dd81df1745078e36181e303ca07bc5aa41e39b72078c5d0417782ee1a12361ce2716e6079c6d146bf9872051c57b46bd972e0e545c446b786ce0692167c2cf21bd1aae093816a8d530cd4943423f866a1cf411f91c31e851a962668e7e8d270c7c18e884e8d1f2224447837906c64554428437986f222222ebc4db0bad1a2625c84368a4f0c7c2934687860205f2295c52b1f8d1a1671e839d172d14ae286852a8ce702d442645818f961602335c8511116041443c452b8ac63fa4129437b864a1a121bcc70d10d906b629581ac84cf0de41bd826688f70bac23d464f819a18a623580ec8c33137419d91c71de9185623585e28c173a6c93d45758a2e15d22f5c7510d9a451a066c0cd11120334037819703b1115695f819283b3211449840cd819a1c34037886c819b065c066845503b216bc77a80d5099217ac8ad40cd832e01bc26f85a9235a033403789390996182c8e984711265033603785a901a2185405b80cc8c2b01bc458823b1271182e3d8848b124113862dd84e08b5716ac38c45eb8e9e1cb42f54293832a0a4a19ec683067917be0ca925a8bc701bc07645df80ce1d1223bc53d08ed112625c84488b2717842c940ff81fe25922ebc095031511560378455032e21b444490c310ed115603784df04c24622099c1330f310e7e1cf845488bb18ec22e45438a8646322e0c31f1c3516860f68d508b3f19cc0da407d99da01f42ee454f8502319a2a1c95d1d5511be26c9204886b105421a846f012110d6023843488df01a4036908c88330f8c11340218042004c94582ca87eb0fd420c846f03ba2d342128b5688df2d0c2128b38883307a40f18d3b084a34c21fac66b07ea077c5b743f59b4a10946cf43ef8c522c642bd437f9d06116219ecc3d15ee05545904297891a125c1fa427b89fe3eb212fc5030a1615ea12bcceb164e078c6654225a0c2117a0d8d1eb08b1067624e85ef062105de1d0839b16f901be037827b033901be0ce806f02ee07dc1ef832109b60cdc2da87dd031a06c406385bd24ce088c2cf85a10cea091c120833d06fd06ce77985de80df137c12f817700de067412b84a90b9e24540d985cf052e349423889510b7226820d9c46f0831067612f854f00df06cc037817709be067434041b38b6201bc330817704be080c21f83df03b218940d081b30c0e08942bc80310a86137c20580051a2a343c2f085490b8108960bb806f03b20f7c0d086070366189433081f70642097c101843f09be103400283ef0b42089412180311a2a332c2f085550b8318543c38f35035e31021f7c62504ea080c1f780311a2a33dc2f0891d0db21e046e14297852e224213dc27b02ed01be26f81770d021364329868700dd16f61908e9c86ff197c1bf856c851f137c940406f86423bd419d900b230a01bc8e7826306160c84111822905160a3c7d5864c8a9f137c8c5446f85de1a1c19e86071632194220ccfbd0832049c22f82ef0d02192c32786070aba153a1f8c5670ab60ef21f7c36b0a7a23d2189c60b0c3109ee3048415209d067619b84db082a194c77a91d7030a0c4c1b08fe482ef0fc40bb84150d1e178c12f84c9033a12ac746874f0ea23a6439686cd1052064c92188891f7a183c87a868912f642b4354419d87e205dc34785e304be132425488d306321d4474d865b0be6482470d88c682ef097c2f1868f0992080c26f85d702de12ac18b8e8d0e9e1d4439686cd1d3605d492e819302ee203c44580ad0d1211bc08f865b0be617dc2fd827b033a25f431682ed07dd067619688390e0a16f42e0819c8baf097c2f1868f119212942eb8e8c8d1f178c45d84ab04be132427187510d9a0fc434792430bbe258a347c96504be178c45d84ab0992138c3a787510d9a1cb474c868f12d6439c857895e8d1f22ec344915710f11a2677a80d5024e18948c2845f0b5e0dd420141a7a4f218a40d3446f934225ac92e88ce859f049c26d82ce87e3137c20684db04be0fc43448d1887e3097c2f184df081a12a434986ab0d1e132c271875108de1b3474d86a51192) (ReplayFast.packedGroup 6 0x12a40ca826d05320ad63fe85a6853307cc46c88b50b6e09aa0f9c46301da1f740f9427d89c224e2127cdc1100907ce26488b1119e22e40f985b708c6075413e88ca8447093c11182990537193c1bc42999ef6459c13a806b083603b40cb846311150a3e8578978849f093c7ec90cb1d661234177827500d60cdc925424f85de09d4035885b049e060400b829b008a05b2136c1951191093e111827500d60cdc86e824f04d90a368258385077509b6076826d01da131c29f87971d32118c86a88d920e6230a136c463032a22d2135c31d1f35088e13a822300d5096649984631269095e86b88c084a340bc80f855f0779088e19b803b04460bbc8e68181053646ec12b8fcd0c9a1944311866d243a099412841818c060602111c3370076088c7ec90cb1d6612340c68fd1217d088e01d8223049f04941748166844700ec12b833721ba03b4177885b0952093c30385b11ee233cc6608463044607ac0ee8d1d03b6335212bd0bf007509560c681fd1bf905460a884e2849f0a6c02281bb2042168c32641518ea21b343a78e9902a223a483988de84473a343a886cd02a223920ffc99b20e625ea0a8d0e3114d04b6309832d10b100ee26f827500d60cdc01d8609025a04640ff80cd0c9e054411180db0482102c12785e3146a3464284863b18fa111c018424f8d26093c8c8853709e5093e12a8257178a19cc431422384ea01ac01d8609066e063424a848d086d05460668119064207dc304833702a2036406d824f112a088c12a82b5068d09567bb89590096062c24a882e849f036c06c824f056a0d2a127c32103ee3d24882824e82a304640a841ff84ea01ac09681190076182419b81ff04aa18740c242558c120cdc26f8ef5031a1a0424a9201051d093e19081f7066e054406c80db030a0b94005920683ff12fc1b38eff0876256491741318b021f2c3df868c825b04b406680ed098e19bc8b3803a825b00ec8b382650076182413a806b066e137c09682eb0b9a1ca41e98185051a0f9c0c682550196125424b81ff06261694942412d8076182413a806b066e137c12c826d04d604b409883d3030a0724013868103fa093c1c5864a84db00ec12c84bf0c1209d4035826d060209540c2841709f509b613a806b007609641468609066e09b41e9818506160a62146c609066e136c1d685cd000206141658b1c84b3182439441818c0e06020d0c4c90645060630a81a101a505460fb8254828b3c7c815403b807603348af407d891e428201dc07d007609d42f3806a807700ec162915e807700ec03e828f0a0a0e34520827500d60cdc117820303ee1a848eb806f112a0a346608c471a5206bc36a86db0ba23ce47428d0106be06141e98181158601dc1a187551a1a3ad466a403b87be01f46798a4104ea01ac19b84a90a0a07dc2f186a100de131c0a880d501b2036c1208631007633546418cc1054a07740a2885c82a30cdc0c38ac306862cc46238cd504b2054437f8edb0061141613283df80fa339a12ac33704aa061a11fce090b422db203ec27500d6137c03e868109ba3bd4282824d0d5101f613a806b0b62194c26e8ef520163f6439380d50c6201f4322862904ca150c2f7407d84ea01ac2d886151fb209d403586532016137439386311dea035419b862904ca17bc11f8349232e171434985dd00fa408432f83df12b118c619b806f0a11185630386030c6618c22dfc1870b7e10c22f7c6150bdd1a4e4ae829a8cef16dc4d0461588e2185210cc2191c2519be32786930c9e12a427187511d3642d4422886e8bdf17bc426450f908a2282185c30b0a1d18c60d091848c5309348fb91a085970f1c1654615908a23922f7c82b10ad106e19b841b0e9a061492282ca8b47140c27f863089f73f5414d432397ce21b20ecc6771b3901ae0ec806b128e13ec4a784a70b46255c177832300de07ec0b180ed1292198c45c8613032a2162191c5a312ae132c48f832321aa22e2191c3231e160edc4a885a788c603b22d1c4fb129e47c42f788b889f70bbc7ec88b9032a12ac27d85e3098e168a27dd0d7123d0766035887703b218a403781f5123e2a142d78fa483b321dc0ec8956828b05142c141d9832e18a4265806f17ce247a035c5a703b201ac27d86150bc604e445d84c70956065427187530eee1acc3a7872d0de2035c2dd80e90b0608d42ed85d9080602c428e839983ce0e6230ac4dd02f30c94764817889f7169c035806f12d6439443484fb0f5e22ec39084ab032a138a27dce9309f6258a2d3c06b09c224820ecc06b10f2185403585a703b1189e5f388ae8b4f21e44908fb7032e12a45f38599098e3a7c2d3896683b301ac43c861512d624842cc884283670d0478b918480d707640d9806b0642189c78587fd01da131c234866f09560654271875105de3aba337c8c50c12147c8b188c68c4f1ff407682ef02c612a42638463119206542d1ceaf2491076603581b30ffa03b426e833b23a2168c0ca883108c611a42f78933125e45fc0ec45a389c222c208ad147222e02ac08a423f9b2a1df48be895c80d706cc26e833b04c608fc3a58ef5201648ec9458bf5167a04dc03780cd1fb23dec26485a30a8601ac81085dc8b472f9c470430589c22512157c1c1120106ce0d98305055e04e486b893900de07ec8728983032a12ac27187530eee1acc3a7872d0de2)) (q (ReplayFast.packedGroup 6 0x178c26382570163234c06b85bb224a1d3c3a9853b0b061654378872d0eee02c411a84030732176a099c0130bc6118c06483190952131c26f88c90916449427188c70b1a1d440998e9b0cb617cc39482bc826707cc04f925e81d33a3489287510b1a1b3429382d109361312067cf0d0025032606480cf00de3bd40fa85af01aa004c0cb848110d9033e06480ed02f2457c78583250536065c436919f08d221dc443819f22c5032632984dd019218940fa80cd019e2c7438083c71e6609e409940cf819205e403782e9095207d42d7826b08e221b2064c32701da131c0bc84df06220324749831917ce4494436858d019e0d6c23a892e819f067c95491630936103485140c981da131c0bc8311064e130426e865301922f9c469886d123e11d43a78753125e1cb4359877701d1032607684c702f20c4419384df019212a418c84e3224a1d3c3a8858d0e5a3a6c942865b07820f142f982b506ca033c8c285af08d608fc43b40e986b603a2193c0ed098e05e41888e9308c60ba218ecbe7126505e626e801307ae05e2188c1ad09162222182ce9300250336066806f002503a62dd80e9047e176405583c10b1a47ac2504301a2f6005a17ac2ef22f60722166c4c70996227a165c4471616322c0f38c84856b4abc94242b19d1e0b4214cc60f05610a4613a9251087105ee7da817a81ff19ac08080fe8513068c0c4410181fa04044644273887e457a130c341229d096e24483fa84b312fc19d84dd0ca617fa12bc06b1dae2542127c16d06c219e4345424b8b82266a0cec12702c905464d0895105ea2652094c2690339048632984d9082a1c04090812902a108fe2648400841713bc35f42098016082a0fcc139007507ce06081f8835b04e4327412b8b6e082208ac03d035903e627187510d9a3a6c08a8526814b132c86a40a1885a44241444021977a0a145f9401380260cec26e80f903e621ec0f980130676137432980f90446028477a81270256105422d802124f201cc2f680dd014a1b0a050c0ed04460c9c05081f300260cec32984df081616a41308e011dea4a2c11f866d049e37fc0928447192d08fe1a48dfa83e7004c07c823f002e3fc402581f2847f028426f840b047e03e4009824b002e011c0f9c439033f07cc0cf918484970284009816d0f4a3c0c0688bdc847f3bd400940a181f2004c26e833b047e0b34050423f9fe201c48e741f3833e1f82050c1f300260284111832720160cec32982c7239507ce00980a1068207ca0fec4bf086e10e420b8367054507ce111832700260cec26e865301f2137c80584bf024604741638151203a0c4424d81fd03460d9c21c863524424a141f680430df9028600980f90446137c0f99185064e0cec32986c71b82028411b8a4d251647341394237824a495a050c31108f6028494241f38026461407c819f034f1ca400b4151897e12841e38370802703e400980ed09b6049c7f3846102a207cc254860f0c5a069a0f9c0f9002603b423081950fba0b2a0d3c859065a095c4954151834e004c07680f908c2054426481f3116d05460d3801301da03e423090d702a1069e07c801301da12fc26d8127082a116c7f381a70cae0f1422941f38956088c4a18929032a06d614884e28027137c00985a90d02102c73a81b5039f165c49841b58b3239d20a8c8b70e1a2352009c0f907fa054400984ab01f212fc26f8e8d0ea217ac74d85270156445c24d821082a30654009c0131182012609282ed02cd004e02484df0d02004c130824a802703e419b81510316061c24a80db01b20dc40b281cf0026024a0a8c22301f207cc19384df0d02012425582a1098e06d411b816121f2190c132823f1f1205420f9c04909be07cc13086810495095664b84451bd5092e0ca8ce6849332b42228e5e80930124165423786ce43dc0b6840d00863512024c0f90542088c26f81f30d020c9c02481b507a6006c20b8165039e024a0dac337023a068c0c285e904a9012611180f9064e18143008337097e137c0088013001e0d9c1b885e92336125424d901d062206342d2824907da47ac20680490086197c0da8f890a1d07ce07c81d18e5207442e683d283a30cdc08e8185209e12540c6419d85b608da0bfc415059d03e60ce80f90ffa046c0bf824b132905fe15a80f8823701c42a940f983a203e408d817e83a303e408d830512b505fe4a89009126503e608d819d00e21f74076822302fe074407c81f304b241cc30587a884b31c34496424b8e1a09620f9c07113290746493870d12e505fe4a2870d1361046e0bf830108c603b40ce90dd05fa05f424790e70cc601ac2658fbd0c1e0f3c33340f998220494176811b091a07440bd40718cd201c408e8513034501c619b83d3031601c424a80f882ff05fc2d387dd133624e4861895682ff067433484c30446169c86f812721ba1f7494582fd02fe02fc1ae806700e60b6422f90a904b606dc207823f1215046e6088125023506760f982230496131c0ce80ec8497092c14c8932833b067477a429985322f9a185cbe71169092e2d381f31dea088c0cec33b0c4a07d41938fbd049647340ce41f3861607cc86b89328627435c4a2430b919207ce14c84a503e6252c11190d712410b2e16588ce86031f742d342eb919e41cc46042e9908a24ca172d25d0d9a1d442528e8c859722c480488b88533) (ReplayFast.packedGroup 6 0x2ae1eb808a814b48cc32d408b814a022a054c2e70315029625e84d70f1610cc0be408b8026255400982b90026046c28f899880df0e34045406b8b32073a01dc0a9002700ec0ca806b00263dec01d406b8076065c00980ad112216dc254806b1d2609ac436406b8026137c0568681112222242058597252a302a009c01300de03b4254803b015a137c340806b119e02ac0528ecd08c61ea4234826d1d363e2c137835b11760c648b8865a814b01ac009806f01da02b446780a50b6e137c340860f0c26230487080cd0482093470740ab815a233c2db84df0d0239dc46340a580d6137c05688cf0d0222e42dc85cf04c6383a035c01307ae004c7498f0d00de03b403580d7023d01ae056846302a100ee05880a5007604dc254812d0162032426f80ad014a088c01d806b0d0208ec25481f7066e07ec09b84c7064225ec13b84e30b1a1d3c3a885bd1d321b3474d914707d602ac2f9822b001622548eb818503e6068c151848d092e4294766859d0c91032625480b1014a088c01d81fb026e03a409688c0816312a40528223007601ac0fb8337026e131c19080e9015a137c467824b04ee138c2c687510b7a1b348a380ab0456002c8eb818503e6068c151849708c64a144d040a5816203240928133019e029449080f90bc503260928133047604dc26384a9019202c427189630ea23a6c1f585f322c611a44b04133816203a445d4125816202b44b540cf835a21e2064c0b1019e132c064812512c9032606784cb016203a445e80c90c4d0496058847108c604dc2f190d510d5033e05880e9015a25dc45f8e971252032623185e28163033c0588125026603e407680c9097e14bc27c40c981f2178c76b80c921ae21c207cc46908d6132c1398887097e12ac07c4133824a02c426580cf063204cc2f180ed01d205e42388193034211d45f388b2834312a490485f30db9064e074830a82f303a45f3884e826711ac0748850824b02c406781928163033c07480ad0266049476b81790bc603b4058924321ae48420bcc4ab015a131c23584690c42225c25f80f8824b04cc07480ad22c22154235847509520c6407688d1241217cc39b88d2819f068406781a7015a137c3408317095604dc23484c700d605e425f81b309c61d3c3a88e991d36149c839865b092a25e409285f303f905e62558137098e05e417684e30e9e1d4474c9263024a327c2238ecc834f068406780ad09be1a0414984ab026e131c05684df09c61d3c3a88e9924c607fc17691fc819f033c0d0813708d202b40d38993036712fc2558137098e03e20d3c13708c602b44d040f986b603e2067c137098e03a406741a1834202b426f8681063212a409b84c701d202b4271874f0ea23a6474d82eb0cb60bb42f991ed1d99068605680e9119d04ce07481ad026505e609b8463025a25f2074c1a101d207e40bc84cb08d6178c5f3892083430c640bc80e908e212a426581ad08d611d42f180ed063a1054271874f0ea23a6474d90f50cb60aa41474179815a05e42f18845127105e623580e982f203a426583231d2605e401d887902f203a40c9c4cb062103a6056817901d23a4c422887481d302b40bc803b01d221fa0bcc06b07ae004a0baceb923a901ae05684df0b9e239c03541378bc6004a035c06b015a255a08fc46312a101ae08f806a819b049463b40c98a2a064a058c0ad06262362035c0ad00d6178c13e406b88d602b406480b110aa01ac2f190d710e901ae26380b1015a0334064885500d63b5c44e83190952138c3a88e9b0cb617cc8b18469112d02c606480ad00d602c446740cd80d6032406680ed098e033a099c133015a033442a8899059a06d2099c0ad0956129c46a40cf815a233c8b484ab21a60b42064c0c9019e02b444840e9819a2264166848a819302b406483051121032603580ad019a03b42638463091626c2056c0ad0ca60324074822309ba0cec035900b1dea1c9c8eb871b030a01bc09b82ef020706048bd40e9815a03a40818013032e21e2081c0ad00d63a4c037832507ae06b40768f0b08c621f2074c1951175032606480e9044600ec1778181060103a605680c901d2132446988450ea224843668e9b0bc6040c45d8277228e0fac2c680ab0be602b426f8463251e2592081c0ad019203a44228e93124103a605681ad12c621e492d801307ae22ea064c06b015b032405681391ef612a422a80c9015a04e477a80d51ef6234c3a986b31156229a056c0c9015a3dec0568195019202b418c87fd01da137419d8ef508c609b40748017033e10e41b084691f1503a626f88b922ee473c2dd851f014e071c10888c6815b02b4064885109560c5c074900b1dea036417284c911a6222c89281a106221d440cf858d00de1b3416880ab06361adc12c40e9819202b4428831709560cec26f8ef501aa1d5c158886d015602d42f18889098e47141398211224902b609980b10026178c263848b01d202b407dc19f034d02b609980130bc6118c18c84a9098e01bc40788d3224a1d3c3a885950b1e1cb43668e9b24c605d4168865b020603ec05685f704ce3bd406a80db080606cc2d785d50f4a0d2470f40e9802604cc2f184630952131c26f840b132a138c0cf87510d9a3a6c34b8291000902c618c84a902f2004c2f184c709be02c425f80e88163004c2f184c7091602c44a741798026)))) (q (q (q (ReplayFast.packedGroup 6 0x1c6c14787a91d3607f4040896100020cdc8eb80a50be6064c0288729030a3e7a040c0b303f2263c26880810326072446285b720fe221c17b80fd0d961b3c74c872d0d923b3409482e1120104a60c9907f110e0ccc26b8443080603540c7810f02be2402059c1f900a225e419681c9118a263c30980810062134433081930cce1ea486d92631db618ec91340818392231418b80a50be6064c02887ff02de020483f817f12f2263c196907304d21ea43d682fb1d361bcc2fd85f7222e15fc0e28729019216dc4a6812901ae02cc11a8e730a9a145a052c1930392231418f84b703f2263c148808120fe02944bc429183f2263c26781c9118a12dc18f83eb014a2d4c3cb87a112f224bc74c869d03260724462907f110e0bdc89a8961023225320fcc05103260724462841521ea0e4c3d4828e838b07244c58363118901460c981c9118a26342588051131e0c7c148907f12f202941488193131a17f44b082ef0be607e4497917b019225342fc85f500a2263c83f89790c260cb43ff92470cca04ac2c781c1038a15d20fcc193052241fc0fc89788523221c4c6805108ce263a114c193039202048ac848f059d07e60e490b3118901460e480510102439c3ee8979129a41e43d686f3055e23b2028c1c9118a0c7c4c68051066e437444391530d963a6476b8961058a0a3a028c94d0392231418f898d1dae25841db8051110d07260e481f90452264c138c1931f4e166406a8f9906523e7a114c19309aa0cec6bd916f039216bc24081f99d2624ba0e4c19313164554386892e833f471447b405180a2454a0c0cb59088e2c320b8c2df12bd04160a282e102f103ee1b78e2306d901863ad853d00c23d741e2836e81e737342228c90815718bc0d140178156054400b81370116007c1bd84dd20161c9c36980f309e5005e04586530156054419b8171002e04348eb818105ea303200bc08b06c6065425b817102f2005c07380fb032e3b8477a86d101aa1acc4558144802f0414058813702f2022c1b191cd002e06540d18269033e06840e7909c833f067c3944105832e303408290e70146119c0d0808b1e1a09c2082c19704ee3c2c19280ad81560542050c10d01cd007e246808b003e028426084c3020a065c056811d832a022c0bc827706320cd414840ad832a02b491c851f0b6a04ca082c08b003e02c4050c0a102071ff460640a1821a0a6a00fc08b014602840bc810d003e130c09b8c0d063e0bbc055900b02a20474190810502060722082c0ab02a20cec251848d0266098c30c91cf0b7607e4114401f8146041403884c1003d04160ca8363026d02860458295016204dc8e680ab034602841b18194814309a418c84a3079612fc0d081050bfa429c209909d0f3a0b6c37b873508ca028214dc13724b6039c25f8194852b065c23381a1098212fc09b8c0d0527496c0ca4291811618948c98c0e84fb3c7c79042798b32165c47141018aa241aa07fc0ff020222ea13bc17903420a1c0d1427397e62e6c68a40e782f204dc76b81a0816741cc2dc8ed28157022c26e8ef50156035407386a8815702cc0cb82030346141c09b80ab03420a1c0bc8fd9015902ae26e833b0ca6130413880ab238a2c7447b42718676137491d900b1fe2137432980ad033e02fc07a83dc8167022c77a80d50166039e2d784808167022c3fe8ef5230a03b403881370166035401d82710d62039c03d863b02d909c607680710f2604da136cbdb02e63152107c20f222d079e0f38db103be35a20f3c1ed03ce34ca133c0051b6e4a945a842618d7a0e841cb8e5884b32cb40a38c7e829331fc0a48cee84af056c0a18c9c849b3ecc43c424b90f217f4445420b85fa0c1a09fc4ef0416054c09f8b08847f13fc783423b8b6e16ec4ab422b892232e2111d0f3224108460d28271004d07fe2478f7883fb262c15588c481c312ec8ac40df81c22cac5e380df182907ee186800b0529052e62d8ce102962d9a0fcc58d1d3d07ce1d98047203505560aa81c6835f10a40d78f370365004e009868e83b3004c18a41cf80261622086c0130219071e009857c836b004c44d41b3802611e20d6c01308f9069e009847e8347004c4c041a18026267a0cbc013111d065600989988327004c4c84179802625a20a8c013126d05160098908826f004c466413380262552096c013134d0496016844503d6285a08fca1d088a2ab207cc4d3056502d627b857901f219fc290811f0fce0cec3ca80d301da16bc75b826104c6049405a89030382076205ac0d7099a203405a8733114e1a7c21540b5816a12d4266880d0e5e1be42cb83d4824b098c4a788b90b2e12cc1e184cd02de02d46f7844120a9047e33f85190a4215e407c84f70cfe135419d80d31d6e098c46091cf12f6165c05a8be0816f047c45080b71151047e05980b511c503e633f80f902370ce47a040f9895a4322057c2fd015d01b6036838881d32f440b98c4e819f18f46a740cd80e203b426984c309da437c09390dd0fba4a2c17e80cd209102c603880ed016212f417390dc819b02fc03990a906b902ae00989371332430c4aa408b80260ae2038c0b1097a456404580710162033432284bd01561a1c132808b087e135c19b856901920b8c5cf81450776012c3c540cd81620b8c058808b02da0234064c4d708ad02c6055808b00e202b6009922d126d) (ReplayFast.packedGroup 6 0x19145b640558c8a37da01ac6f500b900be33691368007018c59a802f190e051c02a80651a7e033c6a3817500060a841528d2d205e350c22282bc8007018c59a80651a7e033c6a381ef02ea00bc6438055028e000c03786a30d4e17447938585035a34b421f84451f0e350a001c063166a033c6a38175005e321c02a8147000600d46a0815d088a0aaa0aec6c10359033e0318b35005e321c0a38d891a9e07646a1828d00c62cd40178c87028e36246a781d91a86014468f8d4080cb018c59a80cf02ea351c0288d4100ca347c6a140cf805e321c0318b3500ca350c0a380cf00c62cd462480651a8600bc64381471a8e071c0da8d40819f0e946a082b5040901960318b35005e321c02a814703f611140ec81ad1a9e1ce477782590a960ae2017c063166a00bc0ae80651a7d00be0318b35059a350c13881b31a8201441dc802f1a8e07640098d4f080a09da032c063166a0b346a1805903663504028802f1a8e0e146968557019e096438f82c500c9033e1668d43005e351c22180ce859b018c59a81b31a8201440178d47051b0ea400241b3805e351c0318b35036600bc6a383af000906ce0fd8e831a8500be0318b350ade00bc84981ef07160b1469f8d4f209607646a1402f851a06cc168876d005e0b32168c28d05a2018c59a81750366486428e8d4907c20012168c54d0a9234b41c58d4e805f018c59a802f17960f8c00242cd8e2e3f4c0318b3502ea0b3469682c5035a01bc21f8f8700b2350a162c063058a2cd2166c063166a05d402b82c500dd06ce0d9828d9a820b3414682d518910a360318b3502ea15bc84981ef051a34fa166c56f00c62cd40ba83bb0a920b246a741b380c62cd40ba81b30557350c0dac3a3000906ce0318b3504e20b1400940659e4e06b2031c00503660ed41d88d471a82018c69f81551891018e62481b302c2018c2028013029e32d2031c161081606cc1da8d470756350c2a582cd0e223bbc0da82ab04b2018c0328c87057e34b2155c443088a0aac6a741b583660eac6a181b5087e11145618c86836b06cc1d88d4101da312492181b519690b360d983b51a8e0ec46a0870f189106ce1668d4303ea351c6a881b30c8a34fa0d9c2cd1a8607d46a3817f1a8214cc6a886391a9e00140238bcd1a5a155c03282a7036607348ef90410f86306a0d9c2cd1a8607d46a3817f1a82354431c8d4f0886040c20f86e31e4e06cc0ad8cb4859f134c58e42cd889a00144898d4b0aba351c1118d41220617546a442c582b232d2138c27103f50ae631e8d4684e3001415c8d41075e01ec0b682c5088a321c1388c491a8e01ec1c58d2d21260fdc7e9876d0e8218dc6a642c584e20ae46a0805900f604e416283af05790b166a883750c7202ca15ecd470a9606b478c825884e304e413842b9827209c41ba807b069a0eec09c86351a9a0ad621290191dd6069a155c2c3190d09de31c803a84e307646a7426980460ab47c8416184d2058413b8c1d04e2477a13bc16104d20aac076808d056a09dc09c82b90c7610c41d580c90b650ae62788d1d188e0ec40e38d00856b09dc13481610c8a18f426b84ed0cf61d9421880ec85630c848ae42af855e34140bf8cf8855f07d41118cf485570aac26982a908ba0eac0ff42ab89a613c427683ab23e50aa6269845b2152123c276429b9cba05fc720429589724a0a149cd6902fe3582148cddf02fe37b2147c1f51bb509de134816109ae062c17e909b02c209a426b818b066e098c13b427d8b8615c483d81c112f509de138816104d2307426b91df05663ddc83f818b066e46640c583372016304c11d8c5d17c636640b988a71182070445c427182c209a426b818b066e2fd460e426b9b2205fc6c7426982c2402c04541ad871a06b2130c38d06ad069e1c681a684b30e341be4051873a0142126c57300a1088e1cd805081130224028408381060142108c46d00a107f6232805083f70e5c02841f5872a01420f9c39100a105fe1c7805082eb0e840284163866608420a1c14304b10546069866a82030f5c0b1405d80ba0402090c451090d047618181fa820714cc0f940fd849a217a050c7950141039e201848507fd02860fe84d9014202c40cb80e704ee068408e846f095e16bc749826b02a1039e00f84d90c4a194c20a817f03ea005c11140a1826e040c07380a102420a4a073c10303fa039c0fe8179026e065c07e8103082a007c0ba41fd8f2a07f411ac01f1d6508a67f3841506fd07f6081810c8297424c13c814a83f311cc02841f185da407a0eac61f0cb1072622284431931071664a84471be906fe2db8916810f021c02841938aca01420bfc4151e6612820bbc791225105be0b6833d0025057e24d8453089e0b5a0a1c15902862c5a098c177077e0142096c00b045a08741ec8b1c82530ddc02840ff866e3c7c13e852b053e171a069c13901fd032e0c588f708220f9c4ac80ca81670ef413080508157178408a40a780ee3c5a051c179014602ac09640a582620142040c0a70841014602880810392496c46240519316064c25d80512156264a040c19300a2264c33f819300a2264c26a915101aa072446284b702de034c2d792bb22b2262c25c898d07860204114898e8103104c3524051800202044b084d10b6e09c44978051129a035c0ea857103e206fc157897880a30724000808112c2)) (q (ReplayFast.packedGroup 6 0x6968378016834741b400b41a1a156005a0cfcc1d002d065e7ce8016832b3f0400b41879f72005a0becf81002d05ee7bc801682f316b400b415b89a6005a0acc4b9002d055e26b801682a7101400b414d8cfe005a0a4c4f1002d05162768016828313ac00b413789d2005a099c4e7002d047e2728016823b12ec00b411382ea088c5af40d3802e134c3e08639045100b627f901a800f124c0be80d30226005c24c849f093a124c27682db02c20bb409c82bb0cae195432f86410c760bbc0168125000e116407681370b960474005849f0932124c24e886514060a14559411da27e076447d40078272195c32983a3226e40bc00389cb138a071c4db400782720474323800724321da43b68f351fa6047c48682d5121d047e019867d00de080c02b826514b5047654f82b5159500b600b8499093e127416d800b005a0e8c8178685021a0ad43768a9e805b126424e845901da04dc2e581ed0dda00b44884113802e034c24c849f093a124c27682db022605b41d8919a8227034c0b680170932127c24e849309da0b6c32a86570cbe034c15d830907560ec4046811d0266193408990dd01d9044e08f811305820496451836311e5044e0a081130716049208fc8fd151e2a7c08f8acb05020e2c212835314c904ce00b8499092613b43198132826f2ab42218acc8267126424e845901da005c06482630385034e069811d002e126424984ed01a6002c186914881a7005c24f849d0932124c27682bb0026034c09b814f02a626ea069c017093e127424c849309da0aec00982db07560ec48cd80d3026504de4fb8159136d04ce00b8499092613b424e89f71406056c4ff863b08b2283c088c44301d902961dd80a4821b23fc3f989ca8203151c00b40e9825237b2056c0ad04b2376a061d1830c8a028e00180a30d2902fe3229255015b09640288b60814707740f48b48811739bc0fd8bb680770b840ee826a803f05d46f64017803e005c099401f803e0cec045401f811608bc061874b09ba068c00f8197014609d401d8145039e0bac0e08d8d173e1904322923d1b36424c0449251056a363a051c01f0076028c0bc819705de1a0400b80ad01860cec08084dd0e9604cc13181a3026e05148e781c101d1028e0868178803f02fc07680c3034604440a4810d0146137419d8653002e04cc19581790272007c18c814d033e06520a6d27b181e1e5c2d786e9053246120a5cf3d243105260c88301026d04be36b806e820b0684082907f12fa04bc4d0832d02560934482412f83421ecc082c1a10162232426b82b306c62652066c17516c5032e0ba80511c91031606c91a68187022c0218238817f028404540bd84ae052202acb490006424c0ee805516b902a6079863b010b07240e240438602010c0668043098605f40218e9309ae130c17e923b0316019c05f8f7880cf174c021c0b1008608d48638043802602a4021806722aa032a021c013020a02a402182f123e9010e0098105018a02a40218085051e2c82042c5df21b21d12021c333018a02a40098043025e05140618265010a26ec87380ed066602f415b820d034a16fa061c0c304c9010e2ef80431ff2061a097c0a9231103160628f0f00ce02a400980cb84ca16a458f8ce1010a09e2062c0130116028407684671fe20682054c2fb060202a403384bd02f6004c06280cb05e20afc13285a9029503161808067097a135c17d82f5018902a625e84d70151032e17d80c584ca053205fc4bd09ae031405f83db04ba04bc17380ca80cf019c03487450f15019e26b8c1d0316019c17e9234829b0bdc0ab814d15f10c0605682fb864a455400f817c85ef05645ae42f58c8a13b2175c01704c50ba60c888c6823715642bd90670f362c6408d42e59bd205fc6fb404180820d62171c2e303f6014471d42e3972a05fc5c342e19b9605fc6e642698aaa09a216fc2df16fa07ec71842df80a205fc5c442dd88a641f216dc4e706a10b5e0bf8e6a8237162c08d8f72854313fc15080191e410b462148c6e859b322c58981df191d0b1671b81fb17050ae615c81f502ea2e3202fc4d3205e017c3fb42bd8c8a190c224807e85732e840fd8e6085570aac5c0822317410aae02881751c8d0a961528b8d02fe2e02152c05103f638d2150c50106ca0f22148c14f16510a360fa8b2483df07bc5944239a39a0a3411c8661020a09c211cc28d026e3034805810f032e05e411c828f810a0512146c10d239a303213bc6eb00750386070803a84e322440cb92bb002509660fd817f16bd085e1488223051d083604289bb163e084c10b820d06aa1f52124cd6f00dd05c612484470886329a07ec0fd02e223e416e88ee82e33ecc0b84205974e088c5c341ef84462c8a0ebc04323bd06d60da8c27044630b20dac17f03ea30a20d9c12901d906660b0838282bb051c5f6817f17d5051e0fa822317d1033e03880ec8097012c1f18f76810312e420a908d01021282032cb9508862eda031c67f023501765c9817f1709015602a921f00aa0174001806300ca1574790800f22da2d7c29680411fd22d247418b0f16ce066431e8b6b019e190c5b440cf884a0ab42aa85e103ae1e1c77b859b0b220d62032c55d1e42003c8b68fe91d06014431e8c931b1e379c0ef82ad0aaa008c37186e703ae190c6f2406380aa3a0c31e927880bb447c02ac05503f6) (ReplayFast.packedGroup 6 0x56c3ef8337022a03142eb8135018e0bc444a804e836719341c3833f033d032e0d980a501963fa4320826304ca2ccc1678ea7066e08220d9c6430c7e089474182e283530bd404b41a184560aea08ac1150b9d034e0698175059904b60f3812c832b32a41118ca082df2f545778bf905f22f0201cc137007205640bd4137823a05ea096c81516750456123823481f7090411a40e38312062c19b8bf481bf2c040fa8afc81a72c441118b128157217c0c88043114d022e13181d081070f141e3802b0702009a02dc15b026d0076132823104c5004602d80f10b560d62006c01d03f600440068e5a803b2e64006c0110572003400882a4801b004400e800d0c7207ec734400d803a07ec008808b009a003404181d301da111c65589251b6608b41ec80ab0c8a190c11c40ab98de2abc710872b01a63992045c01d03f60044006808303a603b42238cab1ad6037c055808b2371037e0ef81e91b660e1471040ab883e31bc06f80ab1cc9037e55780d382ae3d72041c1fb043a35ac0418e65011718fc734408398de0b442f080890229007600882b9003a19145d7401d96e64aac0418271003a16dc5d4408380220a9415c816f07b227345c6808b00470b040d9401d80220ae41529065165605bc08e81a10b9e037c12387cc80230074008834d055500762ae829f1d06067a008c011025a06a40698fe901c603ec6dc819b00ae008c04181cb03c6380c10e801d1ab607246388bf71f8e40d4286867120fa15146578c310466003415680f1013a0732011cfe91b72047473883d905120034011903501da111c6574023887e056c250844f195e0ab401186e31f86414463840fb81c6004409681a9243e3bf4007916d05820f640ca40e3825a391c2ae8e831946487c21f80d31fd236ac008811d0352038c229800d0af614d47258d630bc2077c13440e382b607541e290cf163200aa008c12d035200442048e3e80230d3c0ad80fb0022003c79080e309fe0dac7ae81c883532b1c55085330351034e0968b81174214cc2ae80d322660dba069c533139a487c77e800f20360b041ec80d2825b15bc0ba8b81139a2e641378bab16060a5408e83d905123fa40068b55051a10fc0ad812d0942072c22783e916290a5629e83d106de0044007834f01c60bb2137cb99139a09bc00682890ace41f4790800f01f50a2608e83d905b909be5cc89cd0ade1784144811d07b23fa45aa828d087e056c09684a10396113c1378b14851b03b481a844716290a262b7822d16820cc420f8fe903960454581402d805a0a7a13cc279172607d45d2427983f605d4731426f8bc209a212bc1570c8a0512102c3f91bc5007e10281fb003d08165b081f516c9032e0658204806300c40bf82c483df0c0416d41d18226377c0288b64835707bc0ba805119f105e60ba828c80ff01fc1a78001082a056c0ac84a105420dbc007829480ff01fc1b5803906da13fc89980b282e3056c0ac843480330064204811d04ae18fc00c82630812040e3ee80ed01921ca4070c1fd0209006600c855f0ab6142c0a481ff1efe033c076863f0c8a098c132815702f60cdc0648179023a062c8bd808b046e0bac14d8209000a153c09281dd088636ba045c10302d900c61628051171d006600c8031011605c40b680e1057905c6023813382c2476a045c0190062191401ac16d008e476a00cc55b02e200c400c830b0abe156404b89d316b2098c01a8133023e19140458b7707b207745a28337018a1c9c75f8f4a80bb08440764035812e2eda018c1710812156c185805d012e156401a918505ea038431f80ed04c607f406487290ced006618581710ab2156c00c803500ba00c40a7c0e1081100c68c2863f04c6102404b82f5006207f4076403585ae3942018c1d1037d00660b88035023e0c2c0188019012e011c4c28288806341942ad8aef00622c140338173029e19140b6884c811735dc186403582e210240b890650ab2156c1f0800d04de157c2ac855b1b923a240458c03130a06ac01a8c3684df09e40458d8b012e040c48c8fcd05ea09ba185c55b02e207ec0288e3920ca0c2c5f7430d828a19140b741718ab6397c0fd817f173a390c0818ff303a603b40348170861703940184301860205fc70c430186ea07cc18043079a0a175468442db85b6387a119cdb9186208cc73d42db844638520b3c16102cd08961f782db0449073629486e1039900be0ad849b0922433c2c3845b005e04da17dc63908bd0bde17b82fb1c790066008801901250c16182817f044631b2182cc6b03ea31a2180c1f51c290bee0bf8e5885ef07d41118e30852b056414a80110c550b3e20a82ce85eb05848fd42ed82b63d72175ce1702fe3872173cdeb02fe377216dc5311632192a08dc90503fa241a00bc11b002d0b5616d801680bf017c00b42bd857a005a154c2a9002d0a5614a8016859f3c0400b42c1859e005a040c081002d018e031801681f303e400b417782ee005a15fcef9002d0aee7608016856f1a2400b40fb81f6005a159c78f002d07fe0ff8016845708ac00b40b5816a005a064c0c9002d0a668648016851f0aec00b42818a42005a13cc58b002d0976159801684b31f5c00b4257a2b2005a0e9c1d3002d08e62248016846b15a400b420d915a005a0e7d29d002d072694c8016838b38ac00b41c39f7e005a0e0d049002d))) (q (q (ReplayFast.packedGroup 6 0x98a02bc11d04ae05aa017c11d04ae054c299857b0abe0064051401b8016006c01780b307c60292017c01b023a00e40cc401b82ee002c0068161006a07bc01b8015003607ac0f28d3303e634c200dc29303ba36c40bf8da8801b00340598153003e005607d8262801b02cc0a980a507c2003409681fb03ea2cfc5758207003e09948ae8321025202cc0a9812d03f607d459f8015014a0f6409c811d01da056c23b8685035e037a00ac10d0dda23f40ef8a64801f047401586751ad9002e0bb8057005e00540058fe91b423654098808b04ca08541098297018e3c8c81a801b001e0a8a005c0571b4200bc00a813101160164005805f018e022c0fb80fe80bf06e418781b68017022c005828b242a09940e8405980163fa4791850d0ce23f1c295800f044213fc13292150379015e01780151fd2015c603907d206a03b406981e7088e088c0ba8b8480af00bc00a81a9036606a4017801503a100be00a8fe9243e041c2ae857b0a6a00bc061853102b604740628144805f005488f81a0802b347c02b801500b2017c08e83f30f3201dc017867080bf000430b867102b604740ff84a080b33db41ec8799001e19c4160901b01423b6202bc057135a3fa402c805f00c241f481a80ed03ce05d40c081e105962d12030cfe9135a0f8c1f083d9023a056c132820b22ba0bfc18184a102be2ccc158819d05e1017e02c83d900ae002c0e282c10a1a3fa413183370039016602b805900be15043b0825880bf26b47f4826680b326b47f48f5b04cd015e4d6805907c2015a02cc0591bf6017c4d68fe91b2a41a403081c5009a06ec27a80af056e072424a850d206a063a030c9ad1fd2424a02fcfe9135a1504849405980b2140433885630142172202cc799001e006c338815b1fd226b414e901b01062c7200ac5390029015e0668df880a70ee416f403381ca2f7a004c56f027200dc004805300b2017c030813100da01bc00190930a4600cc02b8d9280df4944026837305de3ec40e4822d02d101b60048049205d01860368037001201641d1806100be04e46ce839f1bd101b601b800900b20e8c030805f00a604e4037856304f601b42ea8de3073e3662037c00900de3c1c8158077033d01be037863b001200dc7de844f02c901be01b86aa80db37841cf8d9680c340bc03c856b1f0e07c481d405f806e04e4004805900be2d7c0e38af880bf0e8c5b1405980a600dc20480cc80a700dc0bb8053019a0f8400680091fd20f8c2b7805913822ba4144805f24a21bbc80a405f806e000c1139093040e238202cc17702e9015e2a6805704924862029c56f0226054c098403982a605ea004c009006e00e43558127215100e6004903f02b610fc01b856f003e029409c803905de49440018523035a1c5c3b680532126017c247814480a748642a58df6807300dc0b64009806e15bc05980a50012494405d81c4801303b42b780370006002484981ed16c211142218b0f07162daa004c003019e00dc2b7801f014a02cc09c8039040601645b080330cfa1b6c7e9806f0012014c5ed804b1845016629180370ade007c09c803b00b219f401e8af880b3152c0a5403b80660164097867c8073033c00180370ade007c05981530272034405b8ae9227e2f6a01bc0390076018401b816104660eac038806d040101c66f68c5502aa376a036c039007601840ac8037011a04e40368ddf18b2109c038873b034d01c601f8ef70d72098428d852d0a4a351c70181bd043e09d40848bde80db110c0388039007601840ac8167006e02340368c531bce0e2c6c781e50192055c04d91cf17b205cc453409b8676060c2e78205184101b6030844302ce00dc09c815518c20e2c6278c170ed63c9c0d3842518be18cc631406182c200ec01c8139046100e601b83b1074e37ac04682f501da10fc2218dff009205ec15985a302f900de01d806d05ea03b401c8c0701d200ec17a8c07042e0f641f19103008e03b408e816103fa07d453b8dcd18aa37bc5ed816700d2073c6fb811f051e03d4013809b006e0184217876280c3058401d864c806f00dc2b08df0806f29dc1e580611be60a0c2cc80368073058401d8039046501b60b0803b05ea10246fc823303ea011c1b78deb09fe01b201dc161007608068fd80ec807710fc3b2803b010a080412a403b8476058401a823b087e1d9401d8ddb0886379c31c82e48077012411d817f087e1d940ed826b03b610fc3b28cdb02c208ec17082e700d201c41008093033237d4022826d054e000c01d88a4847710fc3b283b51bd6110c0a486391bfd08e61d98038846737746fc8dcf02aa315a118cdcb1ba2071c628422d80ee05ec11f817c844b0ac413241e7859a111c5d28dbd03be35fa0f1c11d028107560e88e051bbe0ad45b241599876337c0aa8cd8817702ec0ac82ef229a3f940b683b10281073e66d81f519bd05e60bc8b2903f6341205dcfe505de00d201bc03702e6042435680ba839b402c3ef823a82ef055c12e409182ae2de40488189003605da003c303000d01fe098807f016506c608e8144834b142c1a281d48197074488f80ac818f06a408e80cb039a0694062c3ef002e073c05081a902b61914131826503c600c419b80fb018a175c06381b1042a0fd433b41e397fa3a0c0c441cd835206ce06580a1014a3fa413181b30fba072e132826303ee) (ReplayFast.packedGroup 6 0x9e01c80aa80473e9c436401f82ae009c071818903161f7c00f80730612004c12e803f16f23bf4011808a803f055c60981cd0179006e0218157003e015c024925b1336047412e81450282000c01491fb02da03b401f80370252045400d83071a0e0f84005402982ae012402b925b1336097402682710052017c02e815704ba05c47f3822900b1017e0fc89a080af233c024c14d11ae339a023c08d006e0324131401b8006006431f803504be214c0cc84070636006c48b402982ae04740a2825d0c7200a419f91b68053055c08e814104ba05e415783d9008e12845bc809108a2062200fc157009200a412e8363003e201c009805700be22ac481405f81aa035c11a894e80af12dc18f85b71d3e163c2ca86af0d621ad474c86cd1d361dec76691571dc20fac2ed85490b2500a6001802900f605b4043808910bd00a600180570cc200a406a82350b6e173c27e402981d61abc35a872d0ef6017c8fd802880bf16dc2ed824d10bd015e0018139012e0cf2024c04910a2017c46090e700ae03b202fc157065a491c0958597118e097412688a680af055c2db843f00ae0ccc0c6805d01aa097424188c680af055c460924708ce165c46488c7030e0842024c15709a216dc02488c1215e491c3d587ad0b2e1a6434d801f04ba000c01391fb021e015c076405b96da03945f2403380662d9202cc157023a050400081790356113c07740578c2604a412d844a80ab05341694051856a0142029c16702c901360038a34808b001c106404191020644460402d8b6e165c7cc82f3181d00ae28f88b8805303b42db8192804f059c0b5401f804e266c0a68149081202d446b801e804f009c4a7804912f60cb406b827d1205009e05888c7096e0c7c024897b065a42443d48e9b0cb617cc32e806b0b1a1eb434d823501921f7406a80ed0b6e04ac07381930ade0dd4046824f07763a942f240259766110c5c8402397ea4a2c040802c803f0024704400f801237e2001c023004a000c00780b28007003c0018040801b07d40ba8b8e800708d42048025004602941f183e1000601349288541037600a412288f08007009401180a507c60f8400f800d000601b42818511008a45741208053025a02643628279026a044200fc025004602941ec83e1023a000400f8157028a18ec08e8241048a091c11e856d07ca036c06c8ebf004e0d9c1b4802b2536046a029c22505e101060128023008101161f084188083098c00f4025804a00fe2869035033d00f61428afe805f06444644025804a06a40ce4025804a00bc0d480a1004600e47f48409007a072c0e8403d881206a41ec885f027e056c22782d48073056c0d28003081100be0ad81e3004606a403f40258352056c01181b1081201fa011c645029e052200ecbb517622c1c21481be80230f8c033400b814a003c00581ee801f058404b400b85ee085c005830501da07f40948e33001e0a4c29680110db63ce43488040802309fc441891c801f38cc01f80a51c4a450c0228db11cc2099469b80930336149410981b500d2057404e8195079a0042005c2d900160294182822303ea00740078d5c803b07d407681fd014a184413f803d0db21aec08580f1032a01a415781092236051a007c0450279002e0528139012d000e02d800b0046054c05980530a6615dc08e8003007209dc322800f0182009432f89150b9e0d7c0808157066e186c01780ed012a0072017c0b30cbe195c21f841d01ea03dc801802e807302cc0298265022e030a001c023000603e407640038016008c02d81530166014c01c835f00aa0e2c03a892300b2099402b800303d2373a02cc02302a6016c03a8251001602cc2bb838b00a614cc01c835f001e03040b140558016008c02d81530166014c01c865f004a047402a89150b9e090c017c0b300a60164017811924a10156132811700b100e63228276804b0a04011c023002e016c012803900160224038827100f2018402f800b00b6008c0128039002e0224038827100f2018422f81d3087e01bc29981c522da15ec2af805504c609940fb82030b7a04d430680fd05e22dd459b81af15f501e607681290b6e2e3a038c05d0112016c01180250016018402f800b00b6008c012845f03a600e40378533038a45b42bd855f00aa098c13281f70b7a04d4178833c80df016c00580c70159018602d811d03860f8406380ca80bf017c0294023849a0224005803900b602cc05283e107c601b403083d91396008c5c5406d84ca007a030c0a5016607148ae83210112037c12680610e922e8a030c0a50166071459f828508520a4443e405f83a63dfc8c3807c80b700e409b8153012d00e608e8039003500be00e80ed07e2021200ec2fb00b5006e00d800b003a34dc01780a50a6a17c42bd805f017e0b8a02fc0190149007600d801d005f494405d821c803b006c005801d00be00bc05285350be215ec00c825280bf002c00d8017014a00be0228132803b098c01b80ac8037006c017801d0092076a00ec02f006e00bc00d800b00be054c00e801910a500760a9801700c20bd4076801d03ae04ec070401d82a6005c132801d0332082a030c26507c6440c4c2820b0039017e11c82650342086c11582be80b3000c07981e916c21114587405796c2110c5b5402f826e006c0a9800b005e015c171863f0092048c21e80bf0206)) (q (ReplayFast.packedGroup 4 0x8d419b80c9048e093c00e800f0c8219141dd80b30096007c012802108520412010cafd08862c1200fc0e502de110c5dd8bed05f22f4a007c2650406000c00d800502920194072800f075e190c00f8e6d00a238ea00fc1d91cae0144745400f814a167c928804b001d0076131829904ca080c00182d9000a18ec2078637058e01142cf820920060074072800f97e22fec01d8bce8013058409c82d90012003c31d840f1c11003e00d8005043219145b28ded03b2381a003c04302ae001c001825d0026064401c82e90c760b0c016802b0e1a068c0228041119e0cdc39388b1005e015414391d71175001e0ab800304ba004c0718189182607343a18142800b055c00f800304ba00140c4818b0fbe01cc06e82fd013e07040298013032200ac174400582ae01dc00f800304ba009c009812702c20bbc0538f871e0e142c27f8577046e00a400282630012003c70483a30c820752002c1570162097411a833701923b7410480050846001c8014005809e0e8c1b08267000a1834092802104e6039401e40298162034413280090065009e0ab82c9003e000c12e803e803f007c1648029004e00fe021803983220ba4015802d00c6233a013c1570272047412e8141004e40d2014c01f0052004c8fd803f008e05b2014c157023a09740a09035024e) (q (ReplayFast.packedGroup 3 0xcdc12e800102820f6475f818506ce16f400b824b02a231d2008c15703ee0cdc11a87df04ba000408e8141028a02941f083d9051e3afc0c2836706d216f409092930c99002e0ab801304ba04740a082710cc2004405681150b6e002a007c0090d05002e0cb8409002200c2004c1570012010c04b808f23c60974071805500260644174802d119d00260ab80b8800f000c00d8007000a011c01b91fb01da00d400580190af614c421c80e0800f05b4001c1570036001416c800304ba001c05881610012038c0c487df05523ddc13180ed0152016a004c01b000e0bbc0b080b10272000c002812701da00241318015045e) (ReplayFast.packedGroup 2 0xab801b000a000c0038009001e004c138825d0cc200042e788770b6e0cbc006812a8003055c0078271000a002400585b70026198412e823501aa214401180110ade083c2c6800120ce00c2000c157002604740a2863f046a0354138802303ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29766 : (runProg 6 (evenMask 217) (s29766,get4 s29766 0) p29766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h32 h39 h44 h56 h62 h64 h72 h74 h79 h80 h84 h96 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s29766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4514 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1091,(R Z6196 u74 74),Z1091,Z1091⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z7033 u64 64),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u124 Z2975 124),(R (R (R Z7666 u24 24) u40 40) u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u8 Z148 8),(R (R Z4991 u32 32) u96 96),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1322,(R Z6484 u24 24),Z1322,Z1322⟩,⟨(R u45 Z2297 45),(R Z7305 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z7845 u64 64),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩,⟨⟨Z475,(R (R (R Z5363 u32 32) u84 84) u96 96),Z475,Z475⟩,⟨(R u93 Z1486 93),(R Z6758 u74 74),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3582⟩,⟨⟨(R (R Z722 u74 74) u77 77),(R (R Z5658 u32 32) u96 96),(R (R Z722 u74 74) u77 77),(R (R Z722 u74 74) u77 77)⟩,⟨Z1811,Z6843,Z1811,Z1811⟩,⟨(R u113 Z2708 113),(R Z7556 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4535 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1141,Z6280,Z1141,Z1141⟩,⟨(R u44 Z2140 44),(R Z7108 u24 24),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 Z3029 124),Z7700,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z5073 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,Z6552,Z1360,Z1360⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7353,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3341⟩,⟨⟨Z542,(R (R Z5432 u32 32) u96 96),Z542,Z542⟩,⟨(R u93 Z1531 93),(R Z6782 u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),(R (R Z7482 u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5737 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u44 Z1838 44),Z6869,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2779,Z7582,Z2779,Z2779⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4604,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1180,(R (R Z6348 u64 64) u80 80),Z1180,Z1180⟩,⟨(R u44 Z2191 44),(R (R (R Z7194 u40 40) u74 74) u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3091 124),(R Z7745 u40 40),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z283,(R (R Z5127 u32 32) u96 96),Z283,Z283⟩,⟨Z1395,(R Z6624 u40 40),Z1395,Z1395⟩,⟨(R u109 Z2362 109),(R (R Z7410 u64 64) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3422⟩,⟨⟨Z570,Z5475,Z570,Z570⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6801,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7502 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3732⟩,⟨⟨Z941,(R Z5984 u24 24),Z941,Z941⟩,⟨Z1871,(R Z6915 u74 74),Z1871,Z1871⟩,⟨(R u39 Z2804 39),Z7625,(R u39 Z2804 39),(R u39 Z2804 39)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4942 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z6416,(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R Z2240 u108 108),(R (R Z7236 u24 24) u74 74),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3211,Z7782,Z3211,Z3211⟩⟩,⟨⟨(R u8 Z355 8),(R (R (R Z5316 u32 32) u84 84) u96 96),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1427,Z6704,Z1427,Z1427⟩,⟨(R u44 Z2442 44),(R (R Z7429 u24 24) u80 80),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3500⟩,⟨⟨Z599,(R (R Z5598 u32 32) u96 96),Z599,Z599⟩,⟨Z1753,(R Z6820 u24 24),Z1753,Z1753⟩,⟨(R u113 Z2612 113),Z7525,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3771⟩,⟨⟨Z993,(R Z6072 u40 40),Z993,Z993⟩,⟨Z1962,(R Z6977 u24 24),Z1962,Z1962⟩,⟨(R u49 Z2895 49),(R Z7647 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4292 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4518 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1119 u24 24),(R Z6216 u74 74),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7069 u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2988 124),(R (R Z7677 u24 24) u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u8 Z160 8),(R (R Z5003 u32 32) u96 96),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1332,Z6496,Z1332,Z1332⟩,⟨(R u45 Z2306 45),(R Z7312 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3320,(R Z7851 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z482,(R (R (R Z5368 u32 32) u84 84) u96 96),Z482,Z482⟩,⟨(R u93 Z1492 93),(R Z6764 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),(R Z7457 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3595⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z5701,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1815,(R Z6848 u40 40),Z1815,Z1815⟩,⟨(R u113 Z2720 113),(R Z7565 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4552 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1145,(R Z6296 u80 80),Z1145,Z1145⟩,⟨(R u44 Z2152 44),Z7131,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3033 124),Z7725,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z244 u77 77),(R Z5079 u84 84),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1370,(R Z6568 u64 64),Z1370,Z1370⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7364,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3357⟩,⟨⟨Z547,Z5442,Z547,Z547⟩,⟨Z1553,(R Z6787 u80 80),Z1553,Z1553⟩,⟨(R u49 Z2530 49),(R (R Z7487 u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3675⟩,⟨⟨Z905,Z5754,Z905,Z905⟩,⟨Z1850,Z6874,Z1850,Z1850⟩,⟨(R (R Z2784 u120 120) u126 126),Z7591,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,Z6364,Z1186,Z1186⟩,⟨Z2209,(R (R Z7203 u24 24) u74 74),Z2209,Z2209⟩,⟨(R u124 Z3100 124),(R Z7758 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z293,(R (R Z5141 u32 32) u96 96),Z293,Z293⟩,⟨Z1403,Z6660,Z1403,Z1403⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7414 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3434⟩,⟨⟨(R u44 Z575 44),(R (R Z5521 u32 32) u96 96),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6806 u24 24),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),(R Z7507 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3739⟩,⟨⟨Z959,(R Z6000 u40 40),Z959,Z959⟩,⟨(R Z1920 u103 103),(R Z6944 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7632 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R Z4148 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4951 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),Z6436,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2247 44),(R Z7248 u74 74),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7790 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),(R Z5326 u84 84),(R (R (R u8 Z377 8) u24 24) u40 40),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨Z1442,(R Z6719 u24 24),Z1442,Z1442⟩,⟨(R Z2482 u108 108),(R Z7434 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3521⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z5603 u32 32) u96 96),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1757,(R Z6826 u24 24),Z1757,Z1757⟩,⟨(R u113 Z2616 113),Z7533,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3794⟩,⟨⟨Z1003,Z6108,Z1003,Z1003⟩,⟨Z1968,Z6992,Z1968,Z1968⟩,⟨(R u113 Z2928 113),(R (R Z7651 u24 24) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4378 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4526 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1132,(R (R Z6232 u64 64) u74 74),Z1132,Z1132⟩,⟨Z2083,(R (R Z7074 u40 40) u80 80),Z2083,Z2083⟩,⟨Z3015,(R (R Z7686 u24 24) u64 64),Z3015,Z3015⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z5011 u32 32) u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1344,Z6516,Z1344,Z1344⟩,⟨(R u109 Z2315 109),(R Z7332 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3326⟩,⟨⟨Z522,(R Z5381 u84 84),Z522,Z522⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6769,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2515 113),(R (R Z7463 u40 40) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3632⟩,⟨⟨(R u8 Z788 8),(R (R Z5712 u32 32) u96 96),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1821,Z6853,Z1821,Z1821⟩,⟨(R u62 Z2742 62),(R Z7569 u24 24),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1165,(R Z6312 u80 80),Z1165,Z1165⟩,⟨Z2179,Z7158,Z2179,Z2179⟩,⟨Z3051,(R Z7733 u40 40),Z3051,Z3051⟩⟩,⟨⟨(R u8 Z258 8),(R (R Z5091 u32 32) u96 96),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1383,Z6588,Z1383,Z1383⟩,⟨(R u45 Z2336 45),Z7390,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3393⟩,⟨⟨(R u79 Z555 79),(R (R Z5455 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1590 93),(R (R Z6792 u64 64) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z7491,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3684⟩,⟨⟨Z926,Z5801,Z926,Z926⟩,⟨Z1857,(R Z6880 u64 64),Z1857,Z1857⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7599,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,Z4050⟩⟩,⟨⟨⟨Z88,(R (R Z4910 u32 32) u96 96),Z88,Z88⟩,⟨Z1196,Z6384,Z1196,Z1196⟩,⟨Z2231,(R (R Z7227 u24 24) u74 74),Z2231,Z2231⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7764,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R Z297 u72 72),Z5156,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1409,Z6673,Z1409,Z1409⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7419 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3455⟩,⟨⟨Z579,(R (R Z5535 u32 32) u96 96),Z579,Z579⟩,⟨Z1733,(R Z6810 u40 40),Z1733,Z1733⟩,⟨(R u49 Z2588 49),(R (R Z7511 u24 24) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3759⟩,⟨⟨Z980,Z6020,Z980,Z980⟩,⟨(R Z1946 u40 40),(R Z6959 u24 24),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7637 u24 24),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4959,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),(R Z6448 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2255 44),(R Z7278 u74 74),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3254,(R Z7803 u40 40),Z3254,Z3254⟩⟩,⟨⟨(R u1 Z408 1),(R Z5342 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1460 u84 84) u96 96),Z6743,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7442 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3536⟩,⟨⟨Z671,Z5616,Z671,Z671⟩,⟨Z1762,Z6833,Z1762,Z1762⟩,⟨(R u56 Z2634 56),(R Z7541 u40 40),(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3823⟩,⟨⟨Z1042,(R Z6140 u40 40),Z1042,Z1042⟩,⟨Z1973,(R Z7008 u64 64),Z1973,Z1973⟩,⟨Z2942,(R Z7656 u24 24),Z2942,Z2942⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4530 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1136,Z6256,Z1136,Z1136⟩,⟨(R u109 Z2121 109),(R Z7080 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3023 u60 60),Z7691,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z5028,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1356 u74 74),(R Z6532 u64 64),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u109 Z2320 109),(R Z7341 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3333⟩,⟨⟨(R Z537 u15 15),(R Z5403 u84 84),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6778 u64 64),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2521 113),(R (R (R Z7467 u40 40) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5720 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,(R Z6858 u40 40),Z1828,Z1828⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7574 u24 24),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4588,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1173 u24 24),(R Z6332 u80 80),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z7173 u74 74) u80 80),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u124 Z3083 124),Z7739,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z267,(R (R Z5104 u32 32) u96 96),Z267,Z267⟩,⟨Z1391,(R Z6608 u40 40),Z1391,Z1391⟩,⟨(R u109 Z2356 109),(R (R Z7403 u40 40) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3413⟩,⟨⟨Z565,(R (R Z5463 u32 32) u96 96),Z565,Z565⟩,⟨(R u93 Z1594 93),Z6796,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2554 113),Z7496,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3725⟩,⟨⟨(R Z931 u84 84),Z5968,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1866 u108 108),Z6896,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2796 56),Z7618,(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R (R Z4080 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4938 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,(R Z6400 u64 64),Z1200,Z1200⟩,⟨(R Z2236 u108 108),(R (R Z7232 u24 24) u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7770 u40 40),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u79 Z340 79),Z5177,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1413,(R Z6688 u64 64),Z1413,Z1413⟩,⟨(R u109 Z2420 109),(R (R Z7424 u24 24) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3493⟩,⟨⟨(R u44 Z583 44),Z5550,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1737,Z6816,Z1737,Z1737⟩,⟨(R u113 Z2602 113),Z7519,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3764⟩,⟨⟨(R Z986 u84 84),Z6052,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1951,(R Z6972 u24 24),Z1951,Z1951⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R Z7642 u24 24) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩,(R Z4275 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4980 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1315,(R (R Z6464 u24 24) u40 40),Z1315,Z1315⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z7295 u24 24) u80 80),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3260,(R (R Z7816 u40 40) u64 64),Z3260,Z3260⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R (R Z5352 u32 32) u84 84) u96 96),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u29 Z1474 29),(R (R Z6752 u24 24) u74 74),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2494 49),(R Z7447 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3572⟩,⟨⟨(R (R (R Z718 u74 74) u77 77) u80 80),(R (R Z5653 u32 32) u96 96),(R (R (R Z718 u74 74) u77 77) u80 80),(R (R (R Z718 u74 74) u77 77) u80 80)⟩,⟨(R u39 Z1782 39),(R Z6838 u64 64),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u124 Z2668 124),(R (R Z7545 u40 40) u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3830⟩,⟨⟨(R u93 Z1076 93),(R Z6180 u74 74),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1996 39),Z7025,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u62 Z2963 62),(R (R Z7661 u24 24) u40 40),(R u62 Z2963 62),(R u62 Z2963 62)⟩,(R (R Z4470 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4515 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,(R Z6200 u74 74),Z1095,Z1095⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z7036 u64 64),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u124 Z2976 124),(R Z7673 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z157,Z4992,Z157,Z157⟩,⟨Z1323,(R Z6488 u24 24),Z1323,Z1323⟩,⟨(R u45 Z2299 45),(R (R Z7306 u64 64) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3317,Z7846,Z3317,Z3317⟩⟩,⟨⟨Z476,(R (R (R Z5364 u32 32) u84 84) u96 96),Z476,Z476⟩,⟨(R u93 Z1488 93),(R Z6759 u74 74),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),(R (R Z7453 u40 40) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3585⟩,⟨⟨(R u79 Z767 79),(R (R Z5662 u32 32) u96 96),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R Z1812 u103 103),Z6844,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2713 113),Z7559,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4536 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1142,Z6284,Z1142,Z1142⟩,⟨Z2144,(R Z7109 u24 24),Z2144,Z2144⟩,⟨(R u124 Z3030 124),(R Z7704 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z5075 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1365,Z6556,Z1365,Z1365⟩,⟨Z2329,Z7357,Z2329,Z2329⟩,Z3351⟩,⟨⟨(R u79 Z543 79),Z5433,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 Z1532 93),(R Z6783 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2526 49),(R Z7484 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5738 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1845,Z6871,Z1845,Z1845⟩,⟨(R (R Z2781 u120 120) u126 126),Z7583,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1181,Z6352,Z1181,Z1181⟩,⟨(R u44 Z2197 44),(R (R Z7199 u74 74) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3093 124),(R Z7746 u40 40),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z290,Z5131,Z290,Z290⟩,⟨Z1396,(R (R Z6625 u40 40) u64 64),Z1396,Z1396⟩,⟨(R u109 Z2364 109),(R (R Z7411 u24 24) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3427⟩,⟨⟨(R u44 Z572 44),Z5480,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6803,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2574,(R Z7503 u24 24),Z2574,Z2574⟩,Z3733⟩,⟨⟨Z945,Z5988,Z945,Z945⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6934 u24 24) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u39 Z2807 39),(R Z7626 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4943 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R Z6420 u40 40),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u44 Z2243 44),(R (R (R Z7237 u24 24) u64 64) u74 74),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7785,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u8 Z358 8),(R Z5318 u84 84),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R (R Z1436 u32 32) u60 60),(R Z6705 u64 64),(R (R Z1436 u32 32) u60 60),(R (R Z1436 u32 32) u60 60)⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z7430 u24 24) u80 80),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3503⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z5599 u32 32) u96 96),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1754,(R (R Z6821 u24 24) u40 40),Z1754,Z1754⟩,⟨(R u113 Z2613 113),Z7526,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3773⟩,⟨⟨Z997,Z6080,Z997,Z997⟩,⟨Z1963,(R Z6978 u24 24),Z1963,Z1963⟩,⟨(R Z2916 u61 61),(R Z7648 u24 24),(R Z2916 u61 61),(R Z2916 u61 61)⟩,(R (R Z4326 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4519 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1122,(R Z6220 u74 74),Z1122,Z1122⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z7070 u24 24) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2992,(R Z7679 u24 24),Z2992,Z2992⟩⟩,⟨⟨Z165,(R (R Z5005 u32 32) u96 96),Z165,Z165⟩,⟨Z1335,Z6500,Z1335,Z1335⟩,⟨(R (R u45 Z2312 45) u61 61),Z7314,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3323,(R Z7852 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z483,(R (R (R Z5372 u32 32) u84 84) u96 96),Z483,Z483⟩,⟨(R u93 Z1493 93),Z6765,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),(R Z7459 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3596⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R Z5708 u32 32) u96 96),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R Z1817 u103 103),Z6850,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2731,(R Z7566 u64 64),Z2731,Z2731⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4556,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,(R Z6300 u80 80),Z1146,Z1146⟩,⟨Z2156,(R Z7136 u64 64),Z2156,Z2156⟩,⟨(R u124 Z3034 124),(R Z7726 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z247,(R Z5081 u84 84),Z247,Z247⟩,⟨Z1375,(R Z6572 u40 40),Z1375,Z1375⟩,⟨(R u45 Z2333 45),Z7365,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3359⟩,⟨⟨Z548,(R (R Z5443 u32 32) u96 96),Z548,Z548⟩,⟨(R u29 Z1564 29),(R Z6788 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),(R (R Z7488 u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3677⟩,⟨⟨Z906,Z5768,Z906,Z906⟩,⟨Z1851,Z6875,Z1851,Z1851⟩,⟨(R Z2785 u126 126),Z7592,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1190,Z6368,Z1190,Z1190⟩,⟨Z2215,(R Z7205 u74 74),Z2215,Z2215⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7760,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z5142 u32 32) u96 96),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1406,Z6664,Z1406,Z1406⟩,⟨(R u45 Z2385 45),(R (R Z7415 u40 40) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3451⟩,⟨⟨Z576,Z5527,Z576,Z576⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6807,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7508 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3741⟩,⟨⟨Z960,Z6008,Z960,Z960⟩,⟨Z1924,(R Z6947 u24 24),Z1924,Z1924⟩,⟨(R Z2835 u120 120),(R Z7633 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4953,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),Z6440,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2249 44),(R Z7251 u74 74),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3237 u61 61),Z7792,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),(R Z5330 u84 84),(R (R (R u8 Z378 8) u24 24) u40 40),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨(R u124 Z1443 124),Z6725,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7436 u40 40) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3527⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5607 u32 32) u96 96),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1759,(R Z6827 u24 24),Z1759,Z1759⟩,⟨(R u113 Z2617 113),Z7534,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3797⟩,⟨⟨Z1004,Z6116,Z1004,Z1004⟩,⟨Z1969,Z6995,Z1969,Z1969⟩,⟨(R u113 Z2933 113),(R (R Z7652 u24 24) u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4527 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,Z6240,Z1133,Z1133⟩,⟨(R u45 Z2084 45),(R Z7076 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3018,(R (R Z7687 u24 24) u64 64),Z3018,Z3018⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z5014,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1348,Z6520,Z1348,Z1348⟩,⟨(R u109 Z2316 109),(R Z7333 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3327⟩,⟨⟨(R Z533 u15 15),(R Z5383 u84 84),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1500,Z6773,Z1500,Z1500⟩,⟨(R u113 Z2516 113),(R (R Z7464 u40 40) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3633⟩,⟨⟨Z790,(R (R Z5716 u32 32) u96 96),Z790,Z790⟩,⟨Z1822,Z6854,Z1822,Z1822⟩,⟨Z2744,(R (R Z7570 u24 24) u40 40),Z2744,Z2744⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4568,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R Z6316 u80 80),Z1167,Z1167⟩,⟨(R Z2183 u108 108),Z7165,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3079 124),Z7735,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u8 Z261 8),Z5092,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1388,Z6592,Z1388,Z1388⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7398 u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3395⟩,⟨⟨(R u79 Z556 79),(R (R Z5457 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6793,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2551 113),Z7492,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3688⟩,⟨⟨Z927,Z5842,Z927,Z927⟩,⟨Z1860,Z6881,Z1860,Z1860⟩,⟨(R u56 Z2792 56),Z7600,(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4911,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1197,Z6388,Z1197,Z1197⟩,⟨Z2232,(R (R Z7228 u24 24) u74 74),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7765 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z299 u72 72),Z5158,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1410,Z6676,Z1410,Z1410⟩,⟨(R u109 Z2409 109),(R Z7421 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3456⟩,⟨⟨(R u44 Z580 44),(R (R Z5536 u32 32) u96 96),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1734,Z6812,Z1734,Z1734⟩,⟨(R u49 Z2589 49),Z7512,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3761⟩,⟨⟨(R Z983 u84 84),Z6024,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1947 u40 40),Z6962,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2839 u103 103),(R Z7638 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R (R Z4270 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4961,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,(R Z6452 u24 24),Z1304,Z1304⟩,⟨(R u44 Z2257 44),(R Z7285 u74 74),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3255,(R Z7810 u40 40),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z446 65),(R Z5343 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),(R Z6747 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7443 u64 64) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3540⟩,⟨⟨Z682,Z5618,Z682,Z682⟩,⟨Z1763,Z6834,Z1763,Z1763⟩,⟨(R u56 Z2647 56),(R Z7542 u40 40),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3826⟩,⟨⟨(R u29 Z1044 29),Z6148,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,(R Z7013 u40 40),Z1974,Z1974⟩,⟨Z2946,(R Z7657 u24 24),Z2946,Z2946⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4531 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1137,Z6260,Z1137,Z1137⟩,⟨(R u109 Z2122 109),(R Z7083 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3024 u60 60),(R Z7696 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z194,Z5037,Z194,Z194⟩,⟨(R Z1357 u74 74),Z6536,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u109 Z2322 109),(R (R Z7342 u24 24) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3335⟩,⟨⟨(R Z538 u15 15),(R Z5407 u84 84),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1508 29),(R Z6779 u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,(R Z7477 u80 80),Z2522,Z2522⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5724 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z1832 44),(R Z6860 u40 40),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2750 56),(R Z7575 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1175,(R Z6336 u80 80),Z1175,Z1175⟩,⟨(R Z2187 u74 74),(R (R (R Z7190 u24 24) u74 74) u80 80),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u124 Z3085 124),(R Z7740 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z272,(R (R Z5116 u32 32) u96 96),Z272,Z272⟩,⟨Z1392,(R Z6612 u40 40),Z1392,Z1392⟩,⟨(R u109 Z2357 109),(R Z7405 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3417⟩,⟨⟨Z567,Z5466,Z567,Z567⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6797,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2555 113),Z7498,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3726⟩,⟨⟨(R Z932 u84 84),(R Z5972 u80 80),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1868 u108 108),(R Z6908 u74 74),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7620,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,Z4088⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4939 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z6404 u24 24),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R Z2237 u108 108),(R (R Z7233 u24 24) u74 74),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7771 u40 40),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u79 Z343 79),Z5182,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1415,Z6692,Z1415,Z1415⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7425 u24 24) u80 80),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3495⟩,⟨⟨(R u44 Z584 44),Z5571,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1749,(R Z6817 u64 64),Z1749,Z1749⟩,⟨(R u113 Z2603 113),(R Z7521 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3765⟩,⟨⟨Z988,(R Z6056 u24 24),Z988,Z988⟩,⟨Z1954,(R Z6973 u24 24),Z1954,Z1954⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z7643 u24 24),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩,(R Z4280 u84 84)⟩⟩,⟨⟨⟨Z141,Z4981,Z141,Z141⟩,⟨Z1317,(R Z6472 u24 24),Z1317,Z1317⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z7298 u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3261,Z7833,Z3261,Z3261⟩⟩,⟨⟨Z465,(R Z5353 u84 84),Z465,Z465⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6753 u74 74),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2496 49),(R Z7448 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3574⟩,⟨⟨(R (R (R Z719 u74 74) u77 77) u80 80),(R (R Z5654 u32 32) u96 96),(R (R (R Z719 u74 74) u77 77) u80 80),(R (R (R Z719 u74 74) u77 77) u80 80)⟩,⟨(R u39 Z1783 39),Z6839,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7552,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3832⟩,⟨⟨(R u93 Z1077 93),(R Z6184 u74 74),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z7026 u64 64),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u62 Z2964 62),(R (R Z7662 u24 24) u40 40),(R u62 Z2964 62),(R u62 Z2964 62)⟩,(R (R Z4471 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4516 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1102,(R (R Z6204 u40 40) u74 74),Z1102,Z1102⟩,⟨Z2067,(R (R Z7038 u74 74) u80 80),Z2067,Z2067⟩,⟨(R u124 Z2986 124),(R Z7675 u24 24),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u8 Z158 8),Z5001,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1327,(R (R Z6489 u24 24) u64 64),Z1327,Z1327⟩,⟨(R u45 Z2303 45),Z7307,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3318,(R Z7848 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z478,(R (R (R Z5366 u32 32) u84 84) u96 96),Z478,Z478⟩,⟨(R u93 Z1489 93),(R Z6762 u74 74),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),(R Z7455 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3589⟩,⟨⟨(R u79 Z768 79),Z5665,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R Z1813 u103 103),Z6846,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2714 113),(R Z7560 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4550 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1143,Z6288,Z1143,Z1143⟩,⟨(R u44 Z2150 44),(R Z7114 u24 24),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3031 124),(R (R Z7711 u40 40) u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z5076 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1368,Z6560,Z1368,Z1368⟩,⟨(R u45 Z2330 45),(R Z7361 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3352⟩,⟨⟨(R u79 Z544 79),Z5434,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u93 Z1534 93),(R Z6784 u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2528 49),(R (R Z7485 u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3671⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5742 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,Z6872,Z1847,Z1847⟩,⟨(R (R Z2782 u120 120) u126 126),Z7585,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4652,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,(R Z6356 u24 24),Z1182,Z1182⟩,⟨(R u44 Z2198 44),(R (R Z7200 u74 74) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3096 124),(R (R Z7747 u40 40) u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z291,(R (R Z5138 u32 32) u96 96),Z291,Z291⟩,⟨Z1400,(R (R Z6628 u40 40) u64 64),Z1400,Z1400⟩,⟨Z2382,(R Z7412 u80 80),Z2382,Z2382⟩,Z3430⟩,⟨⟨Z573,Z5493,Z573,Z573⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6804,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R (R Z7504 u24 24) u40 40),Z2575,Z2575⟩,Z3735⟩,⟨⟨Z954,Z5992,Z954,Z954⟩,⟨(R u109 Z1905 109),(R (R Z6938 u40 40) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2828,(R Z7629 u64 64),Z2828,Z2828⟩,(R (R Z4146 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4946 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),Z6428,(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u44 Z2244 44),(R Z7238 u74 74),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7788,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u8 Z364 8),(R Z5320 u84 84),(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R Z1437 u60 60),(R Z6708 u64 64),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2469,(R (R Z7432 u24 24) u80 80),Z2469,Z2469⟩,Z3505⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z5601 u32 32) u96 96),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1755,(R Z6823 u24 24),Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R Z7530 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3774⟩,⟨⟨Z998,Z6084,Z998,Z998⟩,⟨Z1965,(R (R Z6981 u24 24) u64 64),Z1965,Z1965⟩,⟨(R u113 Z2921 113),(R Z7649 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4327 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4520 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1124,(R Z6224 u74 74),Z1124,Z1124⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7072 u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2997 u126 126),(R Z7680 u24 24),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z182,(R (R Z5006 u32 32) u96 96),Z182,Z182⟩,⟨Z1337,(R Z6504 u40 40),Z1337,Z1337⟩,⟨(R u109 Z2313 109),(R Z7319 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3324⟩,⟨⟨Z485,(R Z5375 u84 84),Z485,Z485⟩,⟨(R u93 Z1495 93),Z6766,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R Z5710 u32 32) u96 96),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1818,Z6851,Z1818,Z1818⟩,⟨Z2734,(R Z7567 u24 24),Z2734,Z2734⟩,Z3856⟩⟩,⟨⟨⟨Z35,Z4561,Z35,Z35⟩,⟨Z1147,(R (R Z6304 u24 24) u80 80),Z1147,Z1147⟩,⟨Z2161,Z7139,Z2161,Z2161⟩,⟨(R u124 Z3035 124),(R Z7729 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u8 Z249 8),(R Z5082 u84 84),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1380,Z6580,Z1380,Z1380⟩,⟨(R u45 Z2334 45),(R Z7375 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3376⟩,⟨⟨(R u79 Z550 79),Z5447,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1566 29),(R Z6789 u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2532 49),(R Z7489 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3680⟩,⟨⟨Z907,Z5773,Z907,Z907⟩,⟨Z1854,Z6876,Z1854,Z1854⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7596 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4905 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z6372 u40 40),Z1193,Z1193⟩,⟨Z2229,(R (R Z7207 u40 40) u74 74),Z2229,Z2229⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7761,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z5143 u32 32) u96 96),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1407,Z6668,Z1407,Z1407⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7417 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3452⟩,⟨⟨Z577,(R (R Z5532 u32 32) u96 96),Z577,Z577⟩,⟨Z1712,Z6808,Z1712,Z1712⟩,⟨(R u49 Z2579 49),(R Z7509 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3756⟩,⟨⟨Z962,Z6012,Z962,Z962⟩,⟨Z1943,(R Z6951 u40 40),Z1943,Z1943⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7634 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4955 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),Z6444,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2251 44),(R Z7259 u74 74),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3242,(R Z7795 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),(R Z5340 u84 84),(R (R (R u8 Z379 8) u24 24) u40 40),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨(R u124 Z1449 124),Z6726,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7438 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3528⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z5610,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1760,(R (R Z6828 u24 24) u64 64),Z1760,Z1760⟩,⟨Z2626,(R Z7538 u64 64),Z2626,Z2626⟩,Z3799⟩,⟨⟨Z1005,Z6128,Z1005,Z1005⟩,⟨Z1971,Z7003,Z1971,Z1971⟩,⟨(R u113 Z2934 113),(R Z7654 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4426 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4528 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,(R Z6248 u24 24),Z1134,Z1134⟩,⟨(R u109 Z2110 109),(R Z7077 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3020 u60 60),Z7688,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z191 u84 84),Z5015,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1354 u74 74),Z6524,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u109 Z2318 109),(R Z7334 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3328⟩,⟨⟨(R Z534 u15 15),(R Z5398 u84 84),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u29 Z1505 29),Z6774,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),(R (R Z7465 u40 40) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3637⟩,⟨⟨(R u8 Z792 8),(R (R Z5718 u32 32) u96 96),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u44 Z1826 44),(R Z6855 u64 64),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7572 u24 24),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1171 u24 24),(R (R Z6320 u40 40) u80 80),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z7169 u64 64),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u124 Z3080 124),Z7736,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u8 Z262 8),Z5095,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1389,Z6596,Z1389,Z1389⟩,⟨(R u45 Z2338 45),(R (R Z7399 u24 24) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3399⟩,⟨⟨(R u79 Z557 79),(R (R Z5458 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1592 93),(R Z6794 u24 24),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),(R Z7493 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3710⟩,⟨⟨Z928,Z5956,Z928,Z928⟩,⟨Z1863,(R Z6882 u64 64),Z1863,Z1863⟩,⟨(R u56 Z2794 56),(R Z7604 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩,(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4920,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1198,Z6392,Z1198,Z1198⟩,⟨Z2233,(R (R Z7229 u24 24) u74 74),Z2233,Z2233⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7767 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z300,Z5164,Z300,Z300⟩,⟨Z1411,Z6680,Z1411,Z1411⟩,⟨(R u109 Z2411 109),(R (R Z7422 u64 64) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3488⟩,⟨⟨(R u44 Z581 44),(R (R Z5537 u32 32) u96 96),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1735,Z6813,Z1735,Z1735⟩,⟨(R u49 Z2590 49),(R Z7514 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3762⟩,⟨⟨(R Z984 u84 84),(R Z6028 u64 64),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1948 u40 40),Z6969,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 Z2841 56),(R Z7640 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R (R (R Z4272 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4965,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,(R Z6456 u24 24),Z1307,Z1307⟩,⟨(R u44 Z2260 44),(R Z7287 u74 74),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3258,(R (R Z7811 u40 40) u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z447 65),(R Z5345 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1470 29),(R Z6748 u74 74),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2490 49),(R Z7444 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3543⟩,⟨⟨Z694,Z5632,Z694,Z694⟩,⟨Z1765,Z6836,Z1765,Z1765⟩,⟨(R Z2652 u60 60),(R Z7543 u40 40),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3827⟩,⟨⟨Z1065,(R Z6172 u74 74),Z1065,Z1065⟩,⟨Z1975,(R (R Z7015 u40 40) u64 64),Z1975,Z1975⟩,⟨(R u62 Z2952 62),(R Z7658 u24 24),(R u62 Z2952 62),(R u62 Z2952 62)⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4532 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1138,Z6272,Z1138,Z1138⟩,⟨Z2133,(R Z7087 u40 40),Z2133,Z2133⟩,⟨(R u124 Z3026 124),(R Z7697 u40 40),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u1 Z195 1),Z5041,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1358 u74 74),(R Z6540 u40 40),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2323 109),Z7349,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3337⟩,⟨⟨(R u79 Z539 79),(R Z5411 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6780 u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2523 49),(R (R Z7478 u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5732 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1833 44),(R Z6861 u40 40),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u62 Z2754 62),(R (R Z7577 u24 24) u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4600,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1177,(R Z6341 u80 80),Z1177,Z1177⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z7191 u74 74) u80 80),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u124 Z3087 124),(R Z7742 u40 40),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z281,Z5120,Z281,Z281⟩,⟨Z1393,(R Z6616 u40 40),Z1393,Z1393⟩,⟨(R u109 Z2359 109),(R Z7407 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3418⟩,⟨⟨Z568,Z5472,Z568,Z568⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6798 u40 40),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7500 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3729⟩,⟨⟨(R Z933 u84 84),Z5976,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1869 u108 108),(R (R Z6909 u40 40) u74 74),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u39 Z2801 39),Z7621,(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4940 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z6408,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R Z2238 u108 108),(R (R Z7234 u24 24) u74 74),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7773 u40 40),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5314 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1416,Z6696,Z1416,Z1416⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3496⟩,⟨⟨(R u44 Z585 44),Z5580,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1750,(R Z6818 u24 24),Z1750,Z1750⟩,⟨(R u113 Z2604 113),Z7522,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3767⟩,⟨⟨Z991,Z6060,Z991,Z991⟩,⟨Z1957,(R (R Z6974 u24 24) u40 40),Z1957,Z1957⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R Z7644 u24 24) u40 40),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,(R Z4285 u84 84)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4984,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1318,(R Z6476 u24 24),Z1318,Z1318⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z7299 u40 40) u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3263,Z7835,Z3263,Z3263⟩⟩,⟨⟨Z471,(R Z5357 u84 84),Z471,Z471⟩,⟨(R u93 Z1484 93),(R Z6755 u74 74),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),(R Z7450 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3575⟩,⟨⟨(R (R (R Z720 u74 74) u77 77) u80 80),(R (R Z5656 u32 32) u96 96),(R (R (R Z720 u74 74) u77 77) u80 80),(R (R (R Z720 u74 74) u77 77) u80 80)⟩,⟨Z1789,(R Z6840 u40 40),Z1789,Z1789⟩,⟨(R u49 Z2682 49),Z7554,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3841⟩,⟨⟨(R u93 Z1082 93),(R (R Z6188 u24 24) u74 74),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u39 Z1999 39) u40 40),Z7029,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u62 Z2965 62),(R (R Z7663 u24 24) u40 40),(R u62 Z2965 62),(R u62 Z2965 62)⟩,Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4517 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1114,(R Z6212 u74 74),Z1114,Z1114⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7053 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2987 124),(R Z7676 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u8 Z159 8),(R (R Z5002 u32 32) u96 96),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1330,(R (R Z6492 u24 24) u64 64),Z1330,Z1330⟩,⟨(R u45 Z2305 45),(R Z7308 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3319,(R Z7850 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z481,(R (R (R Z5367 u32 32) u84 84) u96 96),Z481,Z481⟩,⟨(R u93 Z1490 93),(R (R Z6763 u64 64) u74 74),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),(R Z7456 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3591⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z5666,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R Z1814 u103 103),(R Z6847 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2719 113),(R Z7563 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4551 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1144,(R Z6292 u64 64),Z1144,Z1144⟩,⟨(R u44 Z2151 44),Z7128,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3032 124),Z7718,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5077 u32 32) u84 84) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,Z6564,Z1369,Z1369⟩,⟨(R u45 Z2331 45),(R Z7362 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3355⟩,⟨⟨(R u79 Z545 79),Z5436,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z6785 u40 40) u80 80),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u49 Z2529 49),(R Z7486 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3672⟩,⟨⟨Z894,(R (R Z5746 u32 32) u96 96),Z894,Z894⟩,⟨Z1848,(R Z6873 u64 64),Z1848,Z1848⟩,⟨(R Z2783 u120 120),(R Z7587 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4656,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1184,Z6360,Z1184,Z1184⟩,⟨(R u44 Z2199 44),(R (R (R Z7201 u64 64) u74 74) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7754,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z292,(R (R Z5139 u32 32) u96 96),Z292,Z292⟩,⟨Z1402,Z6656,Z1402,Z1402⟩,⟨(R u45 Z2383 45),(R Z7413 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3433⟩,⟨⟨(R u44 Z574 44),(R (R Z5510 u32 32) u96 96),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6805 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7506 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3738⟩,⟨⟨Z957,Z5996,Z957,Z957⟩,⟨(R u109 Z1906 109),(R Z6941 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2831,(R Z7631 u64 64),Z2831,Z2831⟩,(R (R Z4147 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4947 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,Z6432,Z1254,Z1254⟩,⟨(R u44 Z2246 44),(R (R Z7240 u40 40) u74 74),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7789,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),(R Z5322 u84 84),(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z6712 u64 64),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨Z2475,(R (R (R Z7433 u24 24) u64 64) u80 80),Z2475,Z2475⟩,Z3506⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z5602 u32 32) u96 96),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1756,(R Z6824 u24 24),Z1756,Z1756⟩,⟨(R u113 Z2615 113),(R Z7531 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3793⟩,⟨⟨Z999,(R Z6100 u64 64),Z999,Z999⟩,⟨Z1966,(R Z6991 u64 64),Z1966,Z1966⟩,⟨(R u113 Z2927 113),(R Z7650 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4525 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1125,(R Z6228 u74 74),Z1125,Z1125⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7073 u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2999,(R (R Z7684 u24 24) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5007 u32 32) u96 96),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1342,Z6512,Z1342,Z1342⟩,⟨(R u109 Z2314 109),Z7326,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3325⟩,⟨⟨Z512,(R Z5376 u84 84),Z512,Z512⟩,⟨(R u93 Z1497 93),(R Z6767 u24 24),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),(R (R Z7462 u40 40) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3620⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z5711 u32 32) u96 96),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u44 Z1820 44),Z6852,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7568 u24 24),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,(R Z6308 u80 80),Z1148,Z1148⟩,⟨Z2170,Z7141,Z2170,Z2170⟩,⟨Z3044,(R Z7731 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z257,Z5089,Z257,Z257⟩,⟨Z1382,Z6584,Z1382,Z1382⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7383,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3392⟩,⟨⟨(R u79 Z551 79),(R (R Z5454 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1568 29),(R Z6791 u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),Z7490,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3682⟩,⟨⟨Z908,Z5778,Z908,Z908⟩,⟨Z1856,(R Z6877 u64 64),Z1856,Z1856⟩,⟨Z2787,(R Z7597 u40 40),Z2787,Z2787⟩,Z3885⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4906,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1195,Z6380,Z1195,Z1195⟩,⟨Z2230,(R (R Z7215 u24 24) u74 74),Z2230,Z2230⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7762 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z5147 u32 32) u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1408,(R Z6672 u64 64),Z1408,Z1408⟩,⟨(R u45 Z2394 45),(R Z7418 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3454⟩,⟨⟨(R u44 Z578 44),(R (R Z5533 u32 32) u96 96),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1729,Z6809,Z1729,Z1729⟩,⟨(R u49 Z2587 49),(R Z7510 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3758⟩,⟨⟨Z979,Z6016,Z979,Z979⟩,⟨(R Z1945 u40 40),(R Z6958 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7635 u24 24) u40 40),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4957,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),(R Z6445 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2253 44),(R Z7260 u74 74),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3245,(R Z7796 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z406,(R (R (R Z5341 u32 32) u84 84) u96 96),Z406,Z406⟩,⟨(R u124 Z1455 124),Z6729,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2485 u80 80),(R Z7440 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3531⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5611,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1761,Z6829,Z1761,Z1761⟩,⟨Z2628,(R Z7540 u40 40),Z2628,Z2628⟩,Z3800⟩,⟨⟨Z1009,Z6136,Z1009,Z1009⟩,⟨Z1972,Z7007,Z1972,Z1972⟩,⟨(R u113 Z2939 113),(R Z7655 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4427 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4529 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1135,Z6252,Z1135,Z1135⟩,⟨(R u109 Z2116 109),(R Z7078 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3022 u60 60),(R Z7689 u40 40),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z5020,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1355,Z6528,Z1355,Z1355⟩,⟨(R u109 Z2319 109),(R (R Z7335 u24 24) u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3331⟩,⟨⟨Z536,(R Z5402 u84 84),Z536,Z536⟩,⟨(R u29 Z1506 29),Z6775,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2519 113),(R (R Z7466 u40 40) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3639⟩,⟨⟨(R u8 Z795 8),(R (R Z5719 u32 32) u96 96),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u44 Z1827 44),(R Z6857 u40 40),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7573 u24 24),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4587,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1172 u24 24),(R Z6328 u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z7172 u64 64),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u124 Z3082 124),Z7737,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u8 Z263 8),Z5101,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1390,(R Z6600 u64 64),Z1390,Z1390⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7400 u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3412⟩,⟨⟨Z562,(R (R Z5459 u32 32) u96 96),Z562,Z562⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6795,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2553 113),Z7495,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3719⟩,⟨⟨(R Z930 u84 84),(R Z5964 u74 74),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1865 u108 108),(R Z6883 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7606 u40 40),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,(R (R Z4079 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4937 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1199,Z6396,Z1199,Z1199⟩,⟨Z2235,(R (R (R Z7230 u24 24) u40 40) u74 74),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7768 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z5173,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1412,Z6684,Z1412,Z1412⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z7423 u24 24) u80 80),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3489⟩,⟨⟨Z582,(R (R Z5541 u32 32) u96 96),Z582,Z582⟩,⟨Z1736,Z6815,Z1736,Z1736⟩,⟨(R u49 Z2591 49),Z7516,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3763⟩,⟨⟨(R Z985 u84 84),(R Z6036 u74 74),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1950 u40 40),(R Z6971 u24 24),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7641 u24 24),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4968 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1309,(R Z6460 u24 24),Z1309,Z1309⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z7294 u80 80),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3259,(R (R Z7814 u40 40) u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z452 65),(R Z5346 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1471 29),(R (R Z6749 u74 74) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2492 49),(R (R Z7445 u40 40) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3566⟩,⟨⟨Z695,Z5637,Z695,Z695⟩,⟨(R u39 Z1770 39),Z6837,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u124 Z2662 124),(R Z7544 u40 40),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3829⟩,⟨⟨(R u93 Z1070 93),(R (R Z6176 u74 74) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1976,Z7022,Z1976,Z1976⟩,⟨(R u62 Z2953 62),(R (R Z7659 u24 24) u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4534 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,Z6276,Z1140,Z1140⟩,⟨Z2136,(R Z7094 u64 64),Z2136,Z2136⟩,⟨(R u124 Z3028 124),Z7699,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z221 65),Z5046,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1359 u74 74),Z6548,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u109 Z2325 109),(R Z7352 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3339⟩,⟨⟨Z541,(R (R Z5420 u32 32) u96 96),Z541,Z541⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6781 u24 24) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2524 49),(R Z7481 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5733 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,(R (R Z6862 u40 40) u64 64),Z1834,Z1834⟩,⟨Z2770,Z7578,Z2770,Z2770⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4602,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1179,(R Z6344 u80 80),Z1179,Z1179⟩,⟨Z2189,(R (R Z7192 u74 74) u80 80),Z2189,Z2189⟩,⟨(R u124 Z3089 124),(R Z7743 u40 40),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z282,Z5126,Z282,Z282⟩,⟨Z1394,(R Z6620 u40 40),Z1394,Z1394⟩,⟨(R u109 Z2360 109),(R Z7409 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3420⟩,⟨⟨(R u44 Z569 44),Z5474,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6800,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7501 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3730⟩,⟨⟨Z936,Z5980,Z936,Z936⟩,⟨(R Z1870 u108 108),(R Z6911 u74 74),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2802,(R Z7622 u64 64),Z2802,Z2802⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4941 u32 32) u84 84) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z6412,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R Z2239 u108 108),(R (R Z7235 u24 24) u74 74),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7774 u40 40),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u8 Z354 8),(R Z5315 u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1421,(R Z6700 u64 64),Z1421,Z1421⟩,⟨Z2435,(R (R Z7428 u24 24) u80 80),Z2435,Z2435⟩,Z3498⟩,⟨⟨Z586,(R (R Z5587 u32 32) u96 96),Z586,Z586⟩,⟨Z1751,(R Z6819 u24 24),Z1751,Z1751⟩,⟨(R u113 Z2605 113),(R Z7523 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3769⟩,⟨⟨Z992,Z6068,Z992,Z992⟩,⟨Z1961,(R Z6976 u24 24),Z1961,Z1961⟩,⟨Z2893,(R Z7646 u24 24),Z2893,Z2893⟩,(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4990,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1321,(R Z6480 u24 24),Z1321,Z1321⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z7303 u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 Z3296 124),Z7844,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z472,(R Z5362 u84 84),Z472,Z472⟩,⟨(R u93 Z1485 93),(R (R Z6756 u40 40) u74 74),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),(R Z7451 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3581⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5657 u32 32) u96 96),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1799,Z6842,Z1799,Z1799⟩,⟨(R u49 Z2688 49),Z7555,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3843⟩,⟨⟨(R u93 Z1083 93),(R Z6192 u74 74),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u39 Z2000 39) u40 40),(R Z7030 u64 64),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R Z2970 u60 60),(R (R Z7665 u24 24) u40 40),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R (R Z4513 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29766 ok29766)
