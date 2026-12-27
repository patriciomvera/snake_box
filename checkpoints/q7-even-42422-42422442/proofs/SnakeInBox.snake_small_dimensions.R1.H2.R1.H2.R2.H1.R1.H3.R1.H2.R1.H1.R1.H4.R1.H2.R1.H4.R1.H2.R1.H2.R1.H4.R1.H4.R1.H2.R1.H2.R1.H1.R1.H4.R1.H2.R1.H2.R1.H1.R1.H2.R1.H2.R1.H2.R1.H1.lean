import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s32667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 7896071238244798824472) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620096901296) (lf 13958905883) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449927719) (lf 1107994367903711264) (lf 7449927719) (lf 7449927719))) (node (node (lf 1677795333) (lf 878297595318222876) (lf 1677795333) (lf 1677795333)) (node (lf 130304007577765) (lf 8265096193911231774748) (lf 130304007577765) (lf 130304007577765)) (node (lf 614411) (lf 9127067656) (lf 614411) (lf 614411)) (node (lf 24696963180) (lf 1071986465498316908) (lf 24696963180) (lf 24696963180))) (node (node (lf 46731190509587) (lf 918833290969448500) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447573) (lf 8265042160611307880494) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098995421161226388) (lf 17181016076) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14093884494345342271550)) (node (node (lf 10330428900450345598984) (lf 112163273293900) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 499755) (lf 918839885556187200) (lf 499755) (lf 499755)) (node (lf 778327) (lf 891795194289324054) (lf 778327) (lf 778327)) (lf 3424567))) (node (node (node (lf 1204363) (lf 3342711) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 6420241642551826022428) (lf 11879637157) (lf 11879637157)) (node (lf 125907840344261) (lf 1130538757541249062) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257865) (lf 1071986461069115424) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 963859940924637212) (lf 13624270987) (lf 13624270987)) (node (lf 11142328842320922066958) (lf 7527082324569524437036) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306155323589) (lf 107761266884616) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852564533) (lf 1153051259327840312) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516339658901) (lf 864791194952532022) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633258023) (lf 7379562419573154644020) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 140749300678670) (lf 135804116066455) (lf 135804116066455)) (lf 3178761)) (node (node (lf 18143888187405) (lf 123153758814275) (lf 18143888187405) (lf 18143888187405)) (node (lf 2056371) (lf 8265105227498765598796) (lf 2056371) (lf 2056371)) (node (lf 123709958095056) (lf 17181098006) (lf 123709958095056) (lf 123709958095056)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 15637880969) (lf 7895990175650529263644) (lf 15637880969) (lf 15637880969)) (node (lf 6912794631) (lf 16845946950) (lf 6912794631) (lf 6912794631)) (node (lf 7315693613) (lf 11812519974) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552966797) (lf 900814494413422636) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 864785694911365164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1504262754990080014) (lf 666609712812425228) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 16577880279) (lf 127556637229126) (lf 16577880279) (lf 16577880279))) (node (node (lf 47830433718291) (lf 900827140743299136) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653868811560468630) (lf 954862085505450036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 828743699054985236) (lf 1827037) (lf 1827037)) (lf 3391773)) (node (node (lf 14899396750) (lf 7084324427007554584600) (lf 14899396750) (lf 14899396750)) (node (lf 12953559197) (lf 16845438984) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 11140382752) (lf 1925315) (lf 1925315)) (lf 3359055))) (node (node (node (lf 4764803079) (lf 900827138058944536) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 819740902544556060) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 140754334629998) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735143) (lf 1107986675215024184) (lf 8523735143) (lf 8523735143))) (node (node (lf 1224996691770441736) (lf 864786796906020910) (lf 1224996691770441736) (lf 1224996691770441736)) (node (lf 31339638579237) (lf 7527082325669036064814) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 11812306956) (lf 1744981) (lf 1744981)) (node (lf 1153056760913526968) (lf 130857453863016) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14429905047) (lf 107215269642304) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719513) (lf 8265060179407863906358) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820749) (lf 108861583835156) (lf 6241820749) (lf 6241820749)) (lf 3244331)) (node (node (lf 352291) (lf 7084360455804573614104) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 16845488142) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 891813885987192864) (lf 15906709733) (lf 15906709733)) (lf 3440987)))) (node (node (node (node (lf 548871) (lf 3309929) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 8265042148516679974936) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 138004279394336) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 129756331606048) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268778631) (lf 819744752848519196) (lf 10268778631) (lf 10268778631)) (node (lf 103915460010125) (lf 1008892086894460956) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 90169080578056) (lf 1679437) (lf 1679437)) (node (lf 7852679251) (lf 140753998577782) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801155093) (lf 954862082686738484) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 8265060175009817395246) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 675618011578810382) (lf 65426781003847) (lf 65426781003847)) (lf 3219847)) (node (node (lf 101715094462601) (lf 1008922871206674499) (lf 101715094462601) (lf 101715094462601)) (node (lf 516123) (lf 8265105220901695832128) (lf 516123) (lf 516123)) (node (lf 1843423) (lf 828759098526203926) (lf 1843423) (lf 1843423)) (lf 3359035))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 11879637129) (lf 7379472334386467536924) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289221) (lf 2056368) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908937) (lf 140753461166112) (lf 1908937) (lf 1908937))) (node (node (lf 1946263557) (lf 1008913529384468508) (lf 1946263557) (lf 1946263557)) (node (lf 131403519221931) (lf 810742499382820908) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898132676) (lf 1062963870396416008) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662517) (lf 1062963874422947908) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136316053) (lf 918834390481076278) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 8265006135112823734324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 108861181181966) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3244301)) (node (node (lf 85837127663781805736280084) (lf 6641530511643681980440) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575925) (lf 963886876946251860) (lf 4362575925) (lf 4362575925)) (node (lf 140752589652176) (lf 882795691481792544) (lf 140752589652176) (lf 140752589652176)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 734172511369134104) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279761125512) (lf 7084360458003596869660) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 963880284776317062) (lf 17181573147) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693645) (lf 101166210285606) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828892453707914) (lf 954870334929666092) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12953460909) (lf 7896125292435443646508) (lf 12953460909) (lf 12953460909)) (node (lf 14027423944) (lf 828739301008474124) (lf 14027423944) (lf 14027423944)) (node (lf 16577650871) (lf 135253218738246) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615582834835) (lf 954868685058244672) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 7379562420672666271798) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 1098959680723746836) (lf 1827027) (lf 1827027)) (lf 3522845)) (node (node (lf 2214830105) (lf 7895981166252251250712) (lf 2214830105) (lf 2214830105)) (node (lf 864795044384964764) (lf 1130538755527983112) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8929278100447367282850) (lf 101166881374240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539279))) (node (node (node (lf 10134560903) (lf 963853888912908312) (lf 10134560903) (lf 10134560903)) (node (lf 24741897609229) (lf 7896071240443822080028) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 8781289765007005958152) (lf 128106595147913) (lf 128106595147913)) (node (lf 909359) (lf 114362498285638) (lf 909359) (lf 909359))) (node (node (lf 149535728959496) (lf 1008913530592428078) (lf 149535728959496) (lf 149535728959496)) (node (lf 64324987412501) (lf 810743598894448686) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308438262509879364) (lf 1153022669072302092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140753864818872) (lf 135255768875116) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 13745439023113) (lf 1008916274136809539) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 954863185017077814) (lf 12416639129) (lf 12416639129)) (node (lf 6241755165) (lf 127553281785876) (lf 6241755165) (lf 6241755165)) (lf 3391789)) (node (node (lf 1466531) (lf 7896017195049270280216) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 1130494775867523092) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 1062950674377408544) (lf 16443613413) (lf 16443613413)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 8265060162915189489688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 1130504672546062372) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 15570108448) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370117) (lf 864776894858919964) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488486540) (lf 7527055302971760164908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124496039062568972) (lf 1062946278210371592) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443662515) (lf 1153030368606601272) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371656237074) (lf 963877534721294388) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002839869819446395028) (lf 8265105211006091182126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 882783596853854222) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326211)) (node (node (lf 101165338640532) (lf 116561319805012) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564861) (lf 8265096218100487585864) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348640) (lf 8781478923887937257494) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522875))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 12416589989) (lf 8264916049926136627228) (lf 12416589989) (lf 12416589989)) (node (lf 8412634141899923931268) (lf 16845832248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726091) (lf 140749300858916) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217805837) (lf 783720904101576748) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221903) (lf 7896026213243641315372) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 129751499767816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1103514964915290292) (lf 134153572876356) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283269) (lf 1008906378532118582) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 8265042163909842763828) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 127552879132686) (lf 761931) (lf 761931)) (lf 3457297)) (node (node (lf 103364630315148) (lf 7526974227183351070744) (lf 103364630315148) (lf 103364630315148)) (node (lf 4094074925) (lf 1130484879457419272) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 1071946878649925664) (lf 1990885) (lf 1990885)) (lf 3408201))) (node (node (node (lf 11074183301) (lf 878296495538143256) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 7896017197248293535772) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 16846323828) (lf 1646665) (lf 1646665)) (node (lf 130307833233612) (lf 108862791794726) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 385039) (lf 1008900885470511148) (lf 385039) (lf 385039)) (node (lf 7717969971) (lf 8265096202707324796972) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 1062926485121400844) (lf 1728595) (lf 1728595)) (node (lf 17249001705) (lf 15973613678) (lf 17249001705) (lf 17249001705))) (node (node (lf 14429659287) (lf 963875884313002048) (lf 14429659287) (lf 14429659287)) (node (lf 1405154423445291032) (lf 8265006136212335362102) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 2056403) (lf 11812372500) (lf 2056403) (lf 2056403)) (lf 3260709)) (node (node (lf 6509830173) (lf 6715398552731947221016) (lf 6509830173) (lf 6509830173)) (node (lf 8523358271) (lf 16845471756) (lf 8523358271) (lf 8523358271)) (node (lf 7047258181) (lf 1441824) (lf 7047258181) (lf 7047258181)) (lf 3473749))) (node (node (node (lf 11208351879) (lf 1008913529116033048) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856059428) (lf 7896107269240841109532) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035209) (lf 82472499068936) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040935654) (lf 130855843790958) (lf 16040935654) (lf 16040935654))) (node (node (lf 14161191059) (lf 819754099167117364) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 8264961095818015064110) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 1062963870664851468) (lf 117112149942421) (lf 117112149942421)) (node (lf 208914994790460) (lf 1153052362329145452) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 31337759301641) (lf 954875282128011340) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622745) (lf 7527172407557188288576) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 17181081620) (lf 15101304989) (lf 15101304989)) (lf 3359023)) (node (node (lf 10773348927598900822020) (lf 7379517368183718068248) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187618913452064) (lf 1130538756333289492) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 16443547813) (lf 891820483057057824) (lf 16443547813) (lf 16443547813)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 15503646887) (lf 954846692342661144) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 1130512369261789222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 16509747232) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 918823944650850332) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 783720901618548780) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 101164197019656) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007157) (lf 127555697705016) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235091) (lf 98964502642723) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796967) (lf 7379517383576880857140) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 1044913185855111182) (lf 135804116164807) (lf 135804116164807)) (lf 3482023)) (node (node (lf 237595) (lf 117656200593475) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 1008916276150272072) (lf 1564851) (lf 1564851)) (node (lf 193520556802080) (lf 13959872534) (lf 193520556802080) (lf 193520556802080)) (lf 3440961))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 15637717129) (lf 7084333436405832597532) (lf 15637717129) (lf 15637717129)) (node (lf 5839069255) (lf 1130533261996294212) (lf 5839069255) (lf 5839069255)) (node (lf 1941613) (lf 13959987236) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 819749701120606252) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 7527136367765052981292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1504262754990112838) (lf 17180983304) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 69826975162423) (lf 9003074065242245660740) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 7822230218758660702340) (lf 107214598553654) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 8265060178308352278580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 1153051256509267982) (lf 778267) (lf 778267)) (lf 3277079)) (node (node (lf 990895282651824268) (lf 702645113209454616) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 499757) (lf 1130504670667014152) (lf 499757) (lf 499757)) (node (lf 1990887) (lf 828753594659684384) (lf 1990887) (lf 1990887)) (lf 3440973))) (node (node (node (lf 1105927) (lf 819744752580083736) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 7379517370382741323804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 1071986461069115419) (lf 57729259970569) (lf 57729259970569)) (node (lf 1067481769849749676) (lf 114361558761528) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1006739465) (lf 94566456254508) (lf 1006739465) (lf 1006739465)) (node (lf 12282388627) (lf 1008900882987483180) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 8707601870102859120652) (lf 14295916691) (lf 14295916691)) (node (lf 17248985273) (lf 140753327751276) (lf 17248985273) (lf 17248985273))) (node (node (lf 12282159251) (lf 1008911876090257472) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 8265042165009354391606) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 101165002326036) (lf 6510321749) (lf 6510321749)) (lf 3211559)) (node (node (lf 53330676293657) (lf 7895990173451506008088) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575607) (lf 1130538755796418572) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 134152230699040) (lf 7315693605) (lf 7315693605)) (lf 3473751))) (node (node (node (lf 13356032135) (lf 107212585287704) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292645) (lf 7896125283639350624284) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747592) (lf 96766150311944) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040902830) (lf 15973351534) (lf 16040902830) (lf 16040902830))) (node (node (lf 945853788350218387) (lf 864790088998453300) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93091568025196665124454420) (lf 7822284274044454305838) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 129751768203276) (lf 134704470204565) (lf 134704470204565)) (lf 1720444884563640414)) (node (node (lf 31338296188937) (lf 1008918477656555596) (lf 31338296188937) (lf 31338296188937)) (node (lf 1581241) (lf 900825487046672448) (lf 1581241) (lf 1581241)) (node (lf 1826911) (lf 1153052356423565332) (lf 1826911) (lf 1826911)) (lf 3522863)) (node (node (lf 12148056197) (lf 819738703521300504) (lf 12148056197) (lf 12148056197)) (node (lf 869299194305118384) (lf 137999849668640) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449944167) (lf 13288128544) (lf 7449944167) (lf 7449944167)) (lf 3162467))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 8265006119719660945432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 16846028832) (lf 1597507) (lf 1597507)) (node (lf 7986798663) (lf 140750776483872) (lf 7986798663) (lf 7986798663))) (node (node (lf 4899020805) (lf 810737553593761820) (lf 4899020805) (lf 4899020805)) (node (lf 103915728511117) (lf 954848891365916700) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772262603) (lf 1062924286098145288) (lf 15772262603) (lf 15772262603)) (node (lf 24696963176) (lf 1099008063262589036) (lf 24696963176) (lf 24696963176))) (node (node (lf 15944596496389) (lf 918833285130903604) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702859493557) (lf 900815591442022446) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002017000365523092) (lf 1153049057351761932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17248821441)) (node (node (lf 10330428900450345582600) (lf 963886879429279828) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 499739) (lf 7896161332227578953792) (lf 499739) (lf 499739)) (node (lf 8523604055) (lf 10066591766) (lf 8523604055) (lf 8523604055)) (lf 3211577))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 12416508069) (lf 6641602571436743295004) (lf 12416508069) (lf 12416508069)) (node (lf 125908377215173) (lf 101166881374235) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908967) (lf 1099008059235991584) (lf 1908967) (lf 1908967))) (node (node (lf 909820592747806859) (lf 963856087936163868) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11142328850567594852366) (lf 7822230229749414133804) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724033677) (lf 108860778528776) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852433461) (lf 1153052358839484472) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525703317) (lf 864791188510081078) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633159703) (lf 7527136372163099492404) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951430) (lf 936849887092736014) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260681)) (node (node (lf 33537319477261) (lf 123158389571680) (lf 33537319477261) (lf 33537319477261)) (node (lf 2056363) (lf 963882478899740748) (lf 2056363) (lf 2056363)) (node (lf 140752589668572) (lf 1153052356557783062) (lf 140752589668572) (lf 140752589668572)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 828759099600830600) (lf 8264925057125391384604) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821732469624815622) (lf 1703963) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893005) (lf 1062946280223637542) (lf 893005) (lf 893005))) (node (node (lf 774704907278172292) (lf 918841537910636588) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702701) (lf 8265042159511796252716) (lf 11879702701) (lf 11879702701)) (node (lf 12322920488879004368910) (lf 738667307118886924) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577880247) (lf 129755660517446) (lf 16577880247) (lf 16577880247))) (node (node (lf 47832447000599) (lf 918839888039215168) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 8265105214304626065460) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 882786895388737556) (lf 1810643) (lf 1810643)) (lf 3440925)) (node (node (lf 14899724438) (lf 7379472332187444281368) (lf 14899724438) (lf 14899724438)) (node (lf 12685058221) (lf 1130531058946473992) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 1044926379994693664) (lf 1925283) (lf 1925283)) (lf 3408207))) (node (node (node (lf 2617434119) (lf 918823944382414872) (lf 2617434119) (lf 2617434119)) (node (lf 15772016811) (lf 7379562406379015110684) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 8707493781512778776584) (lf 110514274869385) (lf 110514274869385)) (node (lf 909415) (lf 140749837828152) (lf 909415) (lf 909415))) (node (node (lf 149534520999944) (lf 878307492130979886) (lf 149534520999944) (lf 149534520999944)) (node (lf 31339638579221) (lf 7822230230848925761582) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 1062946278478807052) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753999134904) (lf 134155988795496) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 7896026202252887867526) (lf 918844288233209928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 918834387998048310) (lf 12953526455) (lf 12953526455)) (node (lf 761941) (lf 13959856148) (lf 761941) (lf 761941)) (lf 3309867)) (node (node (lf 1351843) (lf 7379508360984463310872) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 1130538755930636302) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 114361557778464) (lf 16443580645) (lf 16443580645)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 900803496814116888) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 680003) (lf 138004547862560) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 130855843250208) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370119) (lf 819740898585133084) (lf 110511187370119) (lf 110511187370119)) (node (lf 6936768500368374268044) (lf 6641611587432091074604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 91268592222216) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896979) (lf 107764488110136) (lf 7986896979) (lf 7986896979))) (node (node (lf 29139004465157) (lf 954870335466537012) (lf 29139004465157) (lf 29139004465157)) (node (lf 6936804533563976614036) (lf 918829989951537198) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 738668406630514702) (lf 65426780905495) (lf 65426780905495)) (lf 3285391)) (node (node (lf 101715094446217) (lf 1008922877850550356) (lf 101715094446217) (lf 101715094446217)) (node (lf 417835) (lf 963875881829974080) (lf 417835) (lf 417835)) (node (lf 1827031) (lf 11812388886) (lf 1827031) (lf 1827031)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815463) (lf 7527046286976412385308) (lf 15637815463) (lf 15637815463)) (node (lf 125907840311429) (lf 138004548419692) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742795) (lf 828759099465728036) (lf 7315742795) (lf 7315742795))) (node (node (lf 3020136461) (lf 89620667678748) (lf 3020136461) (lf 3020136461)) (node (lf 97318524477583) (lf 7084369473998944649260) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 1071971069651173384) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443547861) (lf 127556503011396) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339626117) (lf 954863187500105782) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 864790092957876276) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 8781541969884674048014) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293453)) (node (node (lf 85837127663781805736280076) (lf 6715317487938654404632) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575917) (lf 1008922873220038740) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 891802890870751264) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 702645109250031640) (lf 10000375941) (lf 10000375941)) (node (lf 1044936280432230536) (lf 7379508363183486566428) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1035937878814244998) (lf 16846225512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315497005) (lf 1153022670817132582) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828892453707908) (lf 963864889196724268) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105564995961004) (lf 8265060173910305767468) (lf 105564995961004) (lf 105564995961004)) (node (lf 15034097868) (lf 114358604791820) (lf 15034097868) (lf 15034097868)) (node (lf 1112522164304265398) (lf 17181491270) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118207768879251) (lf 954868679756505152) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542169) (lf 7527136373262611120182) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 140747420729364) (lf 1827019) (lf 1827019)) (lf 3178789)) (node (node (lf 35736342732825) (lf 8264916047727113371672) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 1130484879725854732) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 107763951239200) (lf 1876069) (lf 1876069)) (lf 3375445))) (node (node (node (lf 11208302727) (lf 1008889885857439768) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 8265006121918684200988) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 666607513789169672) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735147) (lf 13288996934) (lf 8523735147) (lf 8523735147))) (node (node (lf 1543675923) (lf 95668451393582) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 7084369475098456277038) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544200348022960848916) (lf 107761535320076) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056435) (lf 17181802604) (lf 2056435) (lf 2056435))) (node (node (lf 31337759301653) (lf 1008916280780783688) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526453) (lf 8265105215404137693238) (lf 12953526453) (lf 12953526453)) (node (lf 761885) (lf 129752305074196) (lf 761885) (lf 761885)) (lf 3457325)) (node (node (lf 1351717) (lf 8264952076524132401176) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568160) (lf 1130504671472320532) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 1071957873766367264) (lf 15906676933) (lf 15906676933)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 918817895323631640) (lf 12282355879) (lf 12282355879)) (node (lf 1728707) (lf 16845668388) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 15838576672) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004101) (lf 878307490923020316) (lf 13490004101) (lf 13490004101)) (node (lf 8707709974640019669132) (lf 7822203208151649861676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 1071953477465128968) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880275) (lf 13960151096) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840616371656237060) (lf 1008905283517022260) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857884217955877012) (lf 963865986225324078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419007622332438) (lf 891790796242812942) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3350935)) (node (node (lf 828746454143238280) (lf 1008923970718318627) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548467) (lf 954873080621727816) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348640) (lf 107762206408726) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 774704906270769180) (lf 11879620745) (lf 11879620745)) (node (lf 8412670170696942895236) (lf 1130537659237564472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726059) (lf 1153022670682914852) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017453136196747268) (lf 810742501865848876) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 96218744414351) (lf 8264961094718503436332) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 130851011411976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 135253084520516) (lf 2023543) (lf 2023543))) (node (node (lf 6641530511650192507012) (lf 1008913531129298998) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 900818889976905780) (lf 101717107859607) (lf 101717107859607)) (node (lf 761883) (lf 129751902421006) (lf 761883) (lf 761883)) (lf 3490065)) (node (node (lf 120956816359564) (lf 7822122132363240767512) (lf 120956816359564) (lf 120956816359564)) (node (lf 4094074909) (lf 1130493675550572552) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 1098968476816801824) (lf 1876163) (lf 1876163)) (lf 3457353))) (node (node (node (lf 13221666949) (lf 783715955561054232) (lf 13221666949) (lf 13221666949)) (node (lf 7181017131) (lf 8264952078723155656732) (lf 7181017131) (lf 7181017131)) (node (lf 57729259987013) (lf 16846340214) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233580) (lf 127554489745446) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745222795) (lf 1008900880973979692) (lf 11745222795) (lf 11745222795)) (node (lf 12282405043) (lf 954857687458938924) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1098955282677235724) (lf 5839167571) (lf 5839167571)) (node (lf 17249001657) (lf 16376266868) (lf 17249001657) (lf 17249001657))) (node (node (lf 100615582834823) (lf 963875879145463872) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405158271937331224) (lf 864791192469504054) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2056395) (lf 1098975076034707476) (lf 2056395) (lf 2056395)) (lf 3309861)) (node (node (lf 53330676293661) (lf 7084333434206809341976) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228309039) (lf 1130533258238197772) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 127555160834080) (lf 7047258149) (lf 7047258149)) (lf 3359063))) (node (node (node (lf 13355835527) (lf 83571339714584) (lf 13355835527) (lf 13355835527)) (node (lf 11068532857727317475340) (lf 8265042150715703230492) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044949476249747652) (lf 8781325793804024987656) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407344877742) (lf 17181573296) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013723795) (lf 878301994975412276) (lf 12013723795) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 819750798149206062) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319253) (lf 1071971069919608844) (lf 134704470319253) (lf 134704470319253)) (lf 208914994659388)) (node (node (lf 18143619751945) (lf 954875276826345539) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515701) (lf 7822320312737077985344) (lf 1515701) (lf 1515701)) (node (lf 14832804045) (lf 9003074038853966594068) (lf 14832804045) (lf 14832804045)) (lf 3408175)) (node (node (lf 12148121765) (lf 7527091320773662916632) (lf 12148121765) (lf 12148121765)) (node (lf 141300197728441) (lf 10066550806) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 13153894432) (lf 15369543845) (lf 15369543845)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3162487) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 8265105198911463276568) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 16845684774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 2097184) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 918820090991370268) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 6715425585324827770924) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323595) (lf 8707691939896383438856) (lf 130306155323595) (lf 130306155323595)) (node (lf 7852679253) (lf 130854232637496) (lf 7852679253) (lf 7852679253))) (node (node (lf 99516339626131) (lf 98966986276916) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 7896026217641687826484) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 1071934784021987342) (lf 118211661586583) (lf 118211661586583)) (lf 3514795)) (node (node (lf 221203) (lf 117660831432790) (lf 221203) (lf 221203)) (node (lf 1564843) (lf 7896161338824648720460) (lf 1564843) (lf 1564843)) (node (lf 141302345490641) (lf 127553416003606) (lf 141302345490641) (lf 141302345490641)) (lf 3473729))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 12416589961) (lf 7379481341585722294300) (lf 12416589961) (lf 12416589961)) (node (lf 6912811079) (lf 1130534361507938372) (lf 6912811079) (lf 6912811079)) (node (lf 893035) (lf 127554355527716) (lf 893035) (lf 893035))) (node (node (lf 95118293049477) (lf 864785697394393132) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781442908838841073806) (lf 7822284272944942678060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1504253957554880526) (lf 8781713103371979554824) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 69826975031351) (lf 1153051260133146692) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822230220957683957892) (lf 900825483422728227) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 918833288486420532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 1153052356020912142) (lf 680011) (lf 680011)) (lf 3408153)) (node (node (lf 12819030159) (lf 6420241640352802766872) (lf 12819030159) (lf 12819030159)) (node (lf 499741) (lf 1130511267736879112) (lf 499741) (lf 499741)) (node (lf 1892547) (lf 882796790993436704) (lf 1892547) (lf 1892547)) (lf 3457357))) (node (node (node (lf 1006706695) (lf 864780748853870616) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 7822239228152575868956) (lf 11745468587) (lf 11745468587)) (node (lf 1477220814650114056) (lf 1130534364192292972) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 130307430383788) (lf 12349472824) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 2214715405) (lf 107213927465004) (lf 2214715405) (lf 2214715405)) (node (lf 16308953267) (lf 6715425586424339398702) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 91268860657676) (lf 16309215443) (lf 16309215443)) (node (lf 16443580601) (lf 140753461969006) (lf 16443580601) (lf 16443580601))) (node (node (lf 14429642899) (lf 1008913531800387648) (lf 14429642899) (lf 14429642899)) (node (lf 101717107974297) (lf 900819989488533558) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321741) (lf 8707691946493453205524) (lf 6510321741) (lf 6510321741)) (lf 3260711)) (node (node (lf 6510092321) (lf 8264925054926368129048) (lf 6510092321) (lf 6510092321)) (node (lf 12953575599) (lf 140746883817484) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 135251742343200) (lf 7852564549) (lf 7852564549)) (lf 3490135))) (node (node (node (lf 1122313) (lf 774708756574732316) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 8265060165114212745244) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044949476249731208) (lf 828737101985218568) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407344877742) (lf 16376004724) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 878307492533633076) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 7896071250339426730030) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364932) (lf 130851279847436) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1720444884563640382)) (node (node (lf 84626873552489231146975240) (lf 1008918473160097859) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953526425) (lf 7822338327135587500096) (lf 12953526425) (lf 12953526425)) (node (lf 6510338135) (lf 1153055654958497812) (lf 6510338135) (lf 6510338135)) (lf 3391797)) (node (node (lf 15369412773) (lf 7379562404179991855128) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620231151800) (lf 16845766688) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 1044943972181000224) (lf 7986815079) (lf 7986815079)) (lf 3195235))))) (node (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 864774699795087384) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 262171) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 1703968) (lf 7986798631) (lf 7986798631))) (node (node (lf 4899151881) (lf 810733699330375708) (lf 4899151881) (lf 4899151881)) (node (lf 130304812916909) (lf 8265105201110486532124) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 1071931485487104008) (lf 13758980235) (lf 13758980235)) (node (lf 24696946792) (lf 140753327489132) (lf 24696946792) (lf 24696946792))) (node (node (lf 29139004497941) (lf 918841538447507508) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 7822338317239982850094) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653250196) (lf 1153051256375050252) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17248813248)) (node (node (lf 84122774184073) (lf 963886874261880899) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 8265096213702441074752) (lf 516147) (lf 516147)) (node (lf 1040479) (lf 1071939182068498454) (lf 1040479) (lf 1040479)) (lf 3277113))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 11208532105) (lf 6715389547731715719196) (lf 11208532105) (lf 11208532105)) (node (lf 117111478853765) (lf 138001998282822) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241481) (lf 140753326932000) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 1008895937198424092) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594819598) (lf 7896017206044386557996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323533) (lf 1153030365385375752) (lf 130306155323533) (lf 130306155323533)) (node (lf 13724904574675183108148) (lf 108864805060676) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516071190661) (lf 878307492667850806) (lf 99516071190661) (lf 99516071190661)) (node (lf 93694038668630720082395158) (lf 7822284277342989189172) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917328870719638) (lf 1153022669206519822) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293449)) (node (node (lf 51129505521677) (lf 6346382606463792283672) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126004373065187498) (lf 1008918475173527628) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1153045214564942032) (lf 96768029392928) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 116561319460899) (lf 10000343173) (lf 10000343173)) (node (lf 1044936280432230564) (lf 783712105525526556) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 118210990497927) (lf 2056400) (lf 118210990497927) (lf 118210990497927)) (node (lf 892973) (lf 1107982276497424422) (lf 892973) (lf 892973))) (node (node (lf 918820095354028164) (lf 954857689941966892) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 106114751783085) (lf 900814491930394668) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556937) (lf 747674506507845644) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781975) (lf 130855172161606) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546404981246148614) (lf 918839882200670272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 963869284760207412) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 9932374036) (lf 1810635) (lf 1810635)) (lf 3473693)) (node (node (lf 14899724430) (lf 7527046284777389129752) (lf 14899724430) (lf 14899724430)) (node (lf 12685058205) (lf 1130534357481406472) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 1071947978161569824) (lf 1990851) (lf 1990851)) (lf 3457359))) (node (node (node (lf 4765048839) (lf 918841536568459288) (lf 4765048839) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 7527136358968959959068) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 8781280757807751200776) (lf 128107132035271) (lf 128107132035271)) (node (lf 1040495) (lf 13154779204) (lf 1040495) (lf 1040495))) (node (node (lf 149535728975884) (lf 954858784151855150) (lf 149535728975884) (lf 149535728975884)) (node (lf 64325255864371) (lf 7896017207143898185774) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158293) (lf 101164465455116) (lf 64327135158293) (lf 64327135158293)) (node (lf 135256306679992) (lf 135255500439656) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1253401) (lf 954873085252239432) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 7896161326730020814902) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 1062963871201722388) (lf 6241820701) (lf 6241820701)) (lf 3326251)) (node (node (lf 1368227) (lf 7527082313574408159256) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 137998641659924) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 12348489760) (lf 15638241477) (lf 15638241477)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109418018) (lf 7822338305145354944536) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1614019) (lf 138005084799008) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 134154378182688) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004103) (lf 878301993364799516) (lf 13490004103) (lf 13490004103)) (node (lf 8707709976289488486564) (lf 6715398563727063498796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285601153092) (lf 114361021562888) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577896691) (lf 1153029269094957112) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 963869287243235380) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 8265096203806836424750) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672326) (lf 747675606019473422) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293443)) (node (node (lf 828746454143238280) (lf 116559172321364) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 352283) (lf 1008911878103760960) (lf 352283) (lf 352283)) (node (lf 1843297) (lf 1071953478404653078) (lf 1843297) (lf 1843297)) (lf 3473723))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 7822194192156302082076) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172896167502018) (lf 130853695766555) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315742763) (lf 11812503588) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167620109) (lf 85770363232284) (lf 5167620109) (lf 5167620109)) (node (lf 131403519221927) (lf 7527091331768779194412) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 1098992667415445512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443547829) (lf 129755526299716) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525670533) (lf 954870335600754742) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 7822320306140008218676) (lf 101717107957927) (lf 101717107957927)) (node (lf 778333) (lf 1062963870799069198) (lf 778333) (lf 778333)) (lf 3375377)) (node (node (lf 85837127663780156267462668) (lf 7084252369413516525592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 1008923972731666518) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 114360215437344) (lf 1892581) (lf 1892581)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 878287699444989976) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432214152) (lf 7527082315773431414812) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8486466154191170060422) (lf 16846258284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307900154029) (lf 107763280150566) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 963864884029186092) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 918828890439909420) (lf 1466419) (lf 1466419)) (node (lf 15034097864) (lf 9395503116) (lf 15034097864) (lf 15034097864)) (node (lf 17249001717) (lf 15570960488) (lf 17249001717) (lf 17249001717))) (node (node (lf 10268893319) (lf 954870336271843392) (lf 10268893319) (lf 10268893319)) (node (lf 1405158271937331252) (lf 7822284278442500816950) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2056415) (lf 1153011674492731412) (lf 2056415) (lf 2056415)) (lf 3195173)) (node (node (lf 53328528777241) (lf 774702707247513624) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592311) (lf 1130494775330652172) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 108863462883360) (lf 7315726437) (lf 7315726437)) (lf 3391829))) (node (node (node (lf 13355786375) (lf 1008895936929988632) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 864776898818342940) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 81372987424776) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735143) (lf 1704112) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 95665967882286) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 7527091332868290822190) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879316) (lf 108861046964236) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056427) (lf 17181868148) (lf 2056427) (lf 2056427))) (node (node (lf 18143619768329) (lf 109959619084355) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288703129) (lf 963870384271835190) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 130851816718356) (lf 15101305045) (lf 15101305045)) (lf 3506477)) (node (node (lf 10773348927599370608674) (lf 810731504266543128) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1441187619047702560) (lf 16845537300) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15906676901) (lf 1098979471933243424) (lf 15906676901) (lf 15906676901)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 7896161310237346398232) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 1130537657895387172) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 15972810784) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490135177) (lf 900805692213452828) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488437388) (lf 7895990184446622285868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 140749300629512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16309182643) (lf 1071971072872398904) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657363) (lf 1008905279020490804) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 1008901982499110958) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248573974) (lf 114358739009550) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3416479)) (node (node (lf 101165338640520) (lf 1008923970718318659) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548459) (lf 8265105225299742343240) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348640) (lf 8707745990788493377558) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 15637815461) (lf 6641611578635998052380) (lf 15637815461) (lf 15637815461)) (node (lf 8412670172895966150788) (lf 13153894427) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943819) (lf 107763145932836) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049483) (lf 810742495423397932) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 819749698637578284) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449698375) (lf 134149546344456) (lf 7449698375) (lf 7449698375)) (node (lf 69826975260727) (lf 17181474884) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7822122132367603810436) (lf 100066497904694) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 7822338320538517733428) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 130851414065166) (lf 778323) (lf 778323)) (lf 3522833)) (node (node (lf 120958896808084) (lf 7895909108658213191704) (lf 120958896808084) (lf 120958896808084)) (node (lf 499765) (lf 1130494775062216712) (lf 499765) (lf 499765)) (node (lf 1876131) (lf 140748494503968) (lf 1876131) (lf 1876131)) (lf 3375437))) (node (node (node (lf 13221798021) (lf 878297595049787416) (lf 13221798021) (lf 13221798021)) (node (lf 3154468875) (lf 810733703289798684) (lf 3154468875) (lf 3154468875)) (node (lf 40136939708425) (lf 2097403) (lf 40136939708425) (lf 40136939708425)) (node (lf 1067481769849749676) (lf 129753513033766) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222791) (lf 1008913530458210348) (lf 11745222791) (lf 11745222791)) (node (lf 12148170899) (lf 8265105209906579554348) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 140746883858444) (lf 14430150867) (lf 14430150867)) (node (lf 16577798329) (lf 2097360) (lf 16577798329) (lf 16577798329))) (node (node (lf 118207768879239) (lf 963877535526600768) (lf 118207768879239) (lf 118207768879239)) (node (lf 1405158271937314840) (lf 7527172402059630149686) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1126021967398977738) (lf 140749300727828) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3326245)) (node (node (lf 4362346521) (lf 7527055291976643887128) (lf 4362346521) (lf 4362346521)) (node (lf 8523341879) (lf 1130534357749841932) (lf 8523341879) (lf 8523341879)) (node (lf 7852630117) (lf 129754184122400) (lf 7852630117) (lf 7852630117)) (lf 3408215))) (node (node (node (lf 11208417415) (lf 89620399243288) (lf 11208417415) (lf 11208417415)) (node (lf 11068532865973856059404) (lf 900805695837372444) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 936859236700815496) (lf 738665108095631368) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407344877742) (lf 15570698344) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161207443) (lf 864790088797028387) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 7379562416274619760686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 1098992667683880972) (lf 134705007206597) (lf 134705007206597)) (lf 208914457788476)) (node (node (lf 31338296188949) (lf 954875284275494988) (lf 31338296188949) (lf 31338296188949)) (node (lf 12416622745) (lf 7896107289032050409536) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 1153051256911921172) (lf 14832803997) (lf 14832803997)) (lf 3457327)) (node (node (lf 11611185285) (lf 7822239225953552613400) (lf 11611185285) (lf 11611185285)) (node (lf 141300197728433) (lf 16845553686) (lf 141300197728433) (lf 141300197728433)) (node (lf 9003074085041038983332) (lf 140750642249760) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3211639) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 963853891597418520) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 1130533259983028262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 1071984262045827104) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 954852741669879836) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 7084360466799689891884) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 8781478916191355863048) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852679221) (lf 17181376568) (lf 7852679221) (lf 7852679221))) (node (node (lf 117108525670547) (lf 98964502765620) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 8264961099116549947444) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 11812323342) (lf 135804116164759) (lf 135804116164759)) (lf 3547567)) (node (node (lf 221195) (lf 123153758814243) (lf 221195) (lf 221195)) (node (lf 2056383) (lf 8265096220299510841420) (lf 2056383) (lf 2056383)) (node (lf 141302345474257) (lf 129752439291926) (lf 141302345474257) (lf 141302345474257)) (lf 3506497))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 15637881009) (lf 7527055294175667142684) (lf 15637881009) (lf 15637881009)) (node (lf 6912925767) (lf 1130538759554515012) (lf 6912925767) (lf 6912925767)) (node (lf 7315742765) (lf 17181212708) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479093893) (lf 864785690951942188) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715651726) (lf 7896071249239915102252) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1504262753647902734) (lf 1153052355618258952) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 13798732086116386390102) (lf 13960265798) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7822230220957885309060) (lf 900825489529700416) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076626847213796245654) (lf 7896161325630509187124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 614427) (lf 82473304375316) (lf 614427) (lf 614427)) (lf 3424537)) (node (node (lf 14966513807) (lf 6641602569237720039448) (lf 14966513807) (lf 14966513807)) (node (lf 12953559221) (lf 1130512367248523272) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 891803990382395424) (lf 1892515) (lf 1892515)) (lf 3490125))) (node (node (node (lf 1543577607) (lf 864774695835664408) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 7896026204447548293148) (lf 11611234443) (lf 11611234443)) (node (lf 1477237857281671176) (lf 1130537662727225452) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1957999) (lf 1062950678941237304) (lf 1957999) (lf 1957999))) (node (node (lf 2214715401) (lf 810743601377476654) (lf 2214715401) (lf 2214715401)) (node (lf 8929043885775664726162) (lf 7084360467899201519662) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 1153012773467504652) (lf 14430134419) (lf 14430134419)) (node (lf 17248886969) (lf 140753864622196) (lf 17248886969) (lf 17248886969))) (node (node (lf 12282159239) (lf 105564056043584) (lf 12282159239) (lf 12282159239)) (node (lf 12416639157) (lf 7822338321638029361206) (lf 12416639157) (lf 12416639157)) (node (lf 794717) (lf 1153022669609173012) (lf 794717) (lf 794717)) (lf 3309863)) (node (node (lf 303139) (lf 783709906502271000) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 1130494775464869902) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 17181311008) (lf 7852564517) (lf 7852564517)) (lf 3359067))) (node (node (node (lf 1677795335) (lf 878296495806578716) (lf 1677795335) (lf 1677795335)) (node (lf 103915728511141) (lf 918820094346887196) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 891787497707929608) (lf 1663051) (lf 1663051)) (node (lf 7449976937) (lf 16510222454) (lf 7449976937) (lf 7449976937))) (node (node (lf 15944596496403) (lf 900818892459933748) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973740181) (lf 8265006131814288850990) (lf 101716973740181) (lf 101716973740181)) (node (lf 990909030104334484) (lf 134149814779916) (lf 990909030104334484) (lf 990909030104334484)) (lf 1720444884563509310)) (node (node (lf 10330320810210796666888) (lf 1008918479804039244) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1515673) (lf 7896125303430559924288) (lf 1515673) (lf 1515673)) (node (lf 794719) (lf 747680004065984534) (lf 794719) (lf 794719)) (lf 3424565)) (node (node (lf 99517413499013) (lf 7527136356769936703512) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151792) (lf 138001863180320) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274567) (lf 1062958370958917664) (lf 7047274567) (lf 7047274567)) (lf 3228003))))) (node (node (node (node (node (lf 286727) (lf 3260777) (lf 286727) (lf 286727)) (node (lf 30239724199943) (lf 7822320290746845429784) (lf 30239724199943) (lf 30239724199943)) (node (lf 581699) (lf 2056224) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 127557308317728) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205143286557491204) (lf 878300893853155356) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304007577741) (lf 963856090620674076) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053954476615417994) (lf 1098953083653980168) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986913395) (lf 140753461706862) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190542357) (lf 954862087988478004) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 7896125293534955274286) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1153052355886694412) (lf 1761367) (lf 1761367)) (lf 3187075)) (node (node (lf 101715094462613) (lf 1008922875703066708) (lf 101715094462613) (lf 101715094462613)) (node (lf 516139) (lf 954868682575216704) (lf 516139) (lf 516139)) (node (lf 15101321431) (lf 792724803948953622) (lf 15101321431) (lf 15101321431)) (lf 3326265))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 12416589991) (lf 7084324429206577840156) (lf 12416589991) (lf 12416589991)) (node (lf 125908377247941) (lf 16846028976) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908965) (lf 1108016358136594464) (lf 1908965) (lf 1908965))) (node (node (lf 1946263563) (lf 1008892084880957468) (lf 1946263563) (lf 1946263563)) (node (lf 97318524510351) (lf 8264952087519248678956) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 13959757832) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662549) (lf 13960249412) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108257235077) (lf 900827140072210486) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 7896071253637961613364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 107761669537806) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195149)) (node (node (lf 85835946946058649289785356) (lf 6420169582758764707864) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 8265105231896812109908) (lf 1548349) (lf 1548349)) (node (lf 140752589668560) (lf 828752495148040224) (lf 140752589668560) (lf 140752589668560)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 13087260707) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881714614408) (lf 6715425576528734748700) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1035945575462789314) (lf 130855843250203) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315497005) (lf 140749300875302) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 954857684640227372) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953460911) (lf 7822338316140471222316) (lf 12953460911) (lf 12953460911)) (node (lf 123159329734856) (lf 96766418747404) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577781943) (lf 134153707094086) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893331) (lf 918841539252813888) (lf 10268893331) (lf 10268893331)) (node (lf 31339772813337) (lf 1008905281033994292) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 1062930883167911956) (lf 2056413) (lf 2056413)) (lf 3490077)) (node (node (lf 122058542596238) (lf 7822194189957278826520) (lf 122058542596238) (lf 122058542596238)) (node (lf 12684992669) (lf 1130537656016338952) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 140748628738080) (lf 1990819) (lf 1990819)) (lf 3490127))) (node (node (node (lf 9597689991) (lf 954852741401444376) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 7822284264148849655836) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 1152998479547695112) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735087) (lf 140750643134532) (lf 8523735087) (lf 8523735087))) (node (node (lf 149535728975880) (lf 1008901980485607470) (lf 149535728975880) (lf 149535728975880)) (node (lf 64324987412517) (lf 8264952088618760306734) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 8707691942095406694412) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753999036600) (lf 17181769832) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 18143619768341) (lf 963880284506996808) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515703) (lf 8265096208204882935862) (lf 1515703) (lf 1515703)) (node (lf 761933) (lf 1098992668220751892) (lf 761933) (lf 761933)) (lf 3375405)) (node (node (lf 1400995) (lf 7822230218754297856024) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568160) (lf 1130493676355878932) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241445) (lf 1044936275599491104) (lf 15638241445) (lf 15638241445)) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 7896125281440327368728) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630403) (lf 17181925408) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 17181573152) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268778629) (lf 864780749122306076) (lf 10268778629) (lf 10268778629)) (node (lf 8707655931444491223180) (lf 7084333445201925619756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249052438445024641036) (lf 11812274184) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443662547) (lf 108863999754296) (lf 16443662547) (lf 16443662547))) (node (node (lf 83417800140907063963435012) (lf 963869282075697204) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 954858786970566702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12617996332616565440534) (lf 96766552965134) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3318163)) (node (node (lf 84122707067016) (lf 116556688949315) (lf 84122707067016) (lf 84122707067016)) (node (lf 11584834534455200006170) (lf 918844283602698312) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 193520556818524) (lf 1107982275423682582) (lf 193520556818524) (lf 193520556818524)) (lf 3506491))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 15637733513) (lf 7895981168451274506268) (lf 15637733513) (lf 15637733513)) (node (lf 7822338331541218279556) (lf 138005219508342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040960235) (lf 1062946280089419812) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167751181) (lf 107212853723164) (lf 5167751181) (lf 5167751181)) (node (lf 105015240155279) (lf 7822239236948668891180) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 127552476479496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443416757) (lf 130855037943876) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136348821) (lf 1008906383028650038) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 7896107282434980642868) (lf 101717107957911) (lf 101717107957911)) (node (lf 761939) (lf 1098992667818098702) (lf 761939) (lf 761939)) (lf 3408145)) (node (node (lf 103914386137229) (lf 7379400274593406222360) (lf 103914386137229) (lf 103914386137229)) (node (lf 532541) (lf 137999849668635) (lf 532541) (lf 532541)) (node (lf 1925349) (lf 11006148640) (lf 1925349) (lf 1925349)) (lf 3375433))) (node (node (node (lf 13221601413) (lf 774708756306296856) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 7822230220953321111580) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 16846274670) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307497500845) (lf 8707745999584586399782) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 122887) (lf 1008900880973791267) (lf 122887) (lf 122887)) (node (lf 3691421747) (lf 7896161321232462676012) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734856) (lf 1044912086343483404) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896681) (lf 15839395948) (lf 16577896681) (lf 16577896681))) (node (node (lf 12282175639) (lf 963875879145439267) (lf 12282175639) (lf 12282175639)) (node (lf 11511056563710617616408) (lf 7896071254737473241142) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1728715) (lf 114361021661204) (lf 1728715) (lf 1728715)) (lf 3227941)) (node (node (lf 4362346525) (lf 6641611576436974796824) (lf 4362346525) (lf 4362346525)) (node (lf 4362592303) (lf 1130511268005314572) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 13960085536) (lf 7852597349) (lf 7852597349)) (lf 3424597))) (node (node (node (lf 10134610055) (lf 1008889885857701912) (lf 10134610055) (lf 10134610055)) (node (lf 11068316684945203691532) (lf 7822320292945868685340) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595131529) (lf 8707529810309797806088) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735087) (lf 129756332163180) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 107214061682734) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 7822239238048180518958) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 1153030365653811212) (lf 134704470319301) (lf 134704470319301)) (node (lf 208914994790492) (lf 17181884534) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 31338296188951) (lf 109964250038344) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953526453) (lf 1008906380545622070) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 134150351650836) (lf 15101305037) (lf 15101305037)) (lf 3522861)) (node (node (lf 10773348923200854310916) (lf 7084369463003828371480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047669792) (lf 1130537656821645332) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16443547845) (lf 140749836845088) (lf 16443547845) (lf 16443547845)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 12282290311) (lf 8265096191712208519192) (lf 12282290311) (lf 12282290311)) (node (lf 46734412161093) (lf 1130511269750145062) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 16375513120) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803497552822404) (lf 900827138327379996) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 8264925065921484406828) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601103884) (lf 936849886690082824) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9224480056519836713138) (lf 140751448506424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190675) (lf 1008913530995081268) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 7084369478396991160372) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 9529720846) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3449251)) (node (node (lf 101165338624136) (lf 1008923977362178134) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056381) (lf 963880279876485192) (lf 2056381) (lf 2056381)) (node (lf 193520556818464) (lf 108861718052886) (lf 193520556818464) (lf 193520556818464)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 12416491657) (lf 6715398554930970476572) (lf 12416491657) (lf 12416491657)) (node (lf 1630279) (lf 16845930564) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 108862657576996) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093899) (lf 878300894926897196) (lf 112710479093899) (lf 112710479093899)) (node (lf 7010555477762724118670) (lf 7379562415175108132908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7449665551) (lf 135249057988616) (lf 7449665551) (lf 7449665551)) (node (lf 69826975162455) (lf 8707908145663846449220) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7822230220957885309074) (lf 100064014393398) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7010591510958326464662) (lf 7896125296833490157620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 17181032462) (lf 778315) (lf 778315)) (lf 3277077)) (node (node (lf 120958896808076) (lf 8264843990133075312664) (lf 120958896808076) (lf 120958896808076)) (node (lf 4094009373) (lf 138000521560072) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 96768163627040) (lf 1925351) (lf 1925351)) (lf 3391821))) (node (node (node (lf 7231862348606289805445) (lf 810737553325326360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 7084369465202851627036) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 1130533264412213352) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307833036972) (lf 17181229094) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 95667109314694) (lf 94568939765804) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308936883) (lf 963864886713696300) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 90169349013516) (lf 16309199059) (lf 16309199059)) (node (lf 17248985321) (lf 1071986467645800556) (lf 17248985321) (lf 17248985321))) (node (node (lf 118209782161559) (lf 1008911880586788928) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719541) (lf 7822320307239519846454) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 936849887495389204) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 6509830169) (lf 7822203197156533583896) (lf 6509830169) (lf 6509830169)) (node (lf 8523341871) (lf 1130537656284774412) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 130853695766560) (lf 7315693637) (lf 7315693637)) (lf 3424599))) (node (node (node (lf 13355901063) (lf 83571339976728) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856010252) (lf 7822338307344378200092) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044945627757707400) (lf 747672307484590088) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040935598) (lf 15839133804) (lf 16040935598) (lf 16040935598))) (node (node (lf 14161436819) (lf 864790095440904244) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 7527136368864564609070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 127552744914956) (lf 121510330671253) (lf 121510330671253)) (lf 1711431637323710524)) (node (node (lf 31337759285257) (lf 963882476215304259) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 8265042170506912530496) (lf 12953526425) (lf 12953526425)) (node (lf 14832738461) (lf 9003083046053221351444) (lf 14832738461) (lf 14832738461)) (lf 3506479)) (node (node (lf 15369347237) (lf 8264961083723387158552) (lf 15369347237) (lf 15369347237)) (node (lf 141300197695665) (lf 137999715434528) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 114362497417248) (lf 1892455) (lf 1892455)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1008889887871205400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 1130537658029604902) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621353597059760200) (lf 140753058463776) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11476787339) (lf 954848888547205148) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 7379508371979579588652) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510062301381) (lf 1153022668803866632) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852564565) (lf 1153049060304551992) (lf 7852564565) (lf 7852564565))) (node (node (lf 86321931657349) (lf 107214464335924) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 819754096684089396) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 1071953477867782158) (lf 135804653068487) (lf 135804653068487)) (lf 3383707)) (node (node (lf 1286173) (lf 123156242088032) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 954875279644983372) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942032) (lf 130851950936086) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 15637815433) (lf 7822203199355556839452) (lf 15637815433) (lf 15637815433)) (node (lf 5839052807) (lf 13288128539) (lf 5839052807) (lf 5839052807)) (node (lf 893029) (lf 828759099599945766) (lf 893029) (lf 893029))) (node (node (lf 112711552835717) (lf 878307491996762156) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715618958) (lf 8265006130714777223212) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1504262754990112782) (lf 8781289767206029213708) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 13798700558169410289718) (lf 1071971073811923014) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1237015) (lf 900825483422752832) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8265096207105371308084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955020955674) (lf 96766955618324) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3375389)) (node (node (lf 12751913102) (lf 6715389545532692463640) (lf 12751913102) (lf 12751913102)) (node (lf 12953559213) (lf 9127026696) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 114360349671456) (lf 1990891) (lf 1990891)) (lf 3539277))) (node (node (node (lf 2617319431) (lf 878307490654584856) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 8264961085922410414108) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 140754334613612) (lf 114912455614661) (lf 114912455614661)) (node (lf 909419) (lf 1071957878195994680) (lf 909419) (lf 909419))) (node (node (lf 2214699017) (lf 819750800632234030) (lf 2214699017) (lf 2214699017)) (node (lf 1482805) (lf 7379508373079091216430) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 114361021595660) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753999134952) (lf 129757942218856) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 14429642887) (lf 105561572532288) (lf 14429642887) (lf 14429642887)) (node (lf 12953526455) (lf 7896125297933001785398) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 107762072190996) (lf 6510321693) (lf 6510321693)) (lf 3326247)) (node (node (lf 319523) (lf 6715425574329711493144) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 1130511268139532302) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 882806686598234144) (lf 6778560549) (lf 6778560549)) (lf 3391835))) (node (node (node (lf 4899020807) (lf 783712101566103580) (lf 4899020807) (lf 4899020807)) (node (lf 97318390243469) (lf 7896161312436369653788) (lf 97318390243469) (lf 97318390243469)) (node (lf 630859) (lf 114358336356360) (lf 630859) (lf 630859)) (node (lf 202317522370664) (lf 2097328) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 29139004465171) (lf 900827139937992756) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 864786794422992942) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 135249326424076) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1720444884026638398)) (node (node (lf 10330428900450345598996) (lf 112158642372675) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516157) (lf 8265060184905422045248) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 96767089836054) (lf 8523620447) (lf 8523620447)) (lf 3359031)) (node (node (lf 125906229502117) (lf 7822284261949826400280) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119024) (lf 138001997414432) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274535) (lf 1071965570347876384) (lf 7047274535) (lf 7047274535)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p32667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bac34785549b870bac2e9803d03e136f607681349b5b070c1f18676819705442c581c68193032400880ca9b570f847a04d818ae6107c2554d7d879e3fe268cc3b90c961bd2689c3af0aba15ec688c1db1a1f16541f684978fe61fd43ce4491892214c424b4d0d8ab2163a685c5670c863c9a684c5410389100620089b7039e280a200c1c903aa29aa09ec6651db504de09b801302790ffe200839107fd1e16029842e8eab18d4243474d813a1274063407f80ee01fa39ec5950dfe1c2e78e87ea889f0b147c143538fde0cce411873c80ff103c2908615089d01f62f2842c800f017402f806100b601fc03e80df1be20ccc6898d811b9a36f415583530bee001a384c5d303dd001e1158dfb000e000411082271b561c246f0435380b208ac6fd81e5000e0004113821f1bc2088419a8dab1c02174c2fd83528667037c02e805f00b6016420783331a1235f46bf82ab0c32113c7df858b09eb0f840e143338666037c02f805b00b213d4685870b1a1a0ac46e2470b855a0aac68d44f59a1e36dc6eb82b50ea90cce6f880df00fa01fc02f805b00b2001c00084f51b9e34546df82ab04563efc7038333044217e46f18dad0e13174c1a9c61f100a201c384870b0e9a1e140f7835304ce0f9416544f581be017c02d80591fde13d468c8d110ea934667f08dc29a230aac1158d1889eb037c02f84f51a17370402c87559f7e18642078161089d13d67f780df00fe017c02d8dc10556186402c8fdd08be34443aa82211a1513be27784f50aa9002600480011f493ffe2b984ae9ffb0b4c19c4ffb80a604e27fcc3af07d91e0e7f187829fef20944014ff584ce0b2a7f8c0ed02c53fa61d58f0c9faf20343c24df19fae0c5c06f807f00be018402d8059000e00046fb8d131b9a36f415581e5043e16b42db85f70c2618341108dff1bf636ac2e987550c3e37c440287090e9a07bc133826d1fd237f27ebcfd700be037c6e04fd7862e037c02d80591f7e3f5c6e782ab1a293f5e02c83171f7e186406f805f00b63fc47eb8ff388be3f727f8c31700b23efc06f807f00b63fbc15682ab0456088468d8d190eaa342a7f7c0df1ba13fb620681e300aa00aa7f5c4d50aa93fa625086549fcf128426448199fce187a387c70f10313f9e7f188049fcb17cc02a84309fc7209c3a64fe188ca3ef63058fdc901703bc1d247558bf2174400380011f7a187c057880b03de1c4e38987549f4b174430f8fa508353f7e2aa83970371112620784489fbb103c2254fdb8c22186415c4fd5881e3f5279bc1f500550ace15983a48f8b3cdc3e24fd98c5e19c27ebcd111b960aac6dd4fd58c32112a6f8cdf11f7e36ea7e9c1e5043d3f4626285a09f9f15c47824fcd878e0fc23e0c7c110721faa7e5c12d023a00aa7e4c119024e00aa1f8c57507e13f1e2b984fc9f8b103c2274fc38fb616527e0c40f0c32113a7dfc1e50c32087a394c81f0e513ef62fc8fa69f7720e43e04737901a1cda7dcc56f09551e9641387a49f6f1fac3e9c8390fa53ed63a087ec8e331c643e24fb3905a1da23edcf230fd91f5e3fa87da8e2f1c5c3eb4fb18aee3ebe1e081b69f5b0efc7bc4f078aee3c1a7d5c77d10461d0a7d4c37d032d3e9e00480010ba2106430f8fa58f4a209c4024fa387a20f5c57a4fa18c5e194a7cfc2c71f0120de41b86809f3b1df4411882e9f37183c3384f9984b60ae22dcc5b90b7e19c27cbc5ad0b5e19c27cacf0110653e4e05286391ef13e463328f851f1f1a0c41bc8371072203a7c6c6651f1504c609884290a093e2e7ac86451f1320c434088138e32204a7acc3b71eb13e1e78e88289f0b161433286f89f070efc1fc4f8186ee0fe27bfc36d1e213df605e81b69ef7079c0f483a49ef3096c1484f77819a0712786c6651e193dd624285549ee720ac1f54f718f2e1d0641687409edf20ac1f447338f3a039438dc71b0e653db61e1825b058607cc7b584a505193dae0f983c305153da606a81c49ecf03d40e1477b905a1dea7b2c411082615527b1c3b90ad63bfa7b0c4d30a213d7e05f81fd05253c9679286849ebb03ec34c84fe9eb7191413a4f598ad6191437a4f5785a63d5612d83c307493c560cc856b035120ae79187968e3f13442aa471587721914340880f10221c7c38a87c110561bd42968f149ea70f147a8c12103693d3e1e18f4d83e60a4a7a5c1d5039e26ba7a4c1b703660f1409c4f4786ca06527a2c56b0de53d0e09481969e83053c0e14f3f8bde10ca79ec74b0cf320943ab46778cee16dc33c4f3b90861e7e1f4871d8e3a1e7a3bcc71d0ef11fe62c286fe8e0f1c1c3fc85aa9e733cc437f4f37902a20fa79ac15303293cce1518f31907e1dd640a87749e5f0a8c407877190721dc2796c0ed00553cae05f82909e53135427f4f278d021bd4792c8111e4720b44154f2184b602fc16181f5051d3c7e3968f1d907220da78dc0a505213c661fc839306713c5e41b883f0e3e1c6441487c50dea3c5629884be9e270dac788c3bd07f13c3e1e1828c9e1b0f442c286ff1e170fb4784c83710721e52783c0c11e0b0f1c0db4f03875a06641f680ab0f3a06ac780c71b0e8d3bfe0cc80ab03563bf60728efb8e8220b43974ef98afa16521f8c12303690fbe1f8837f07dd3bde0cc855f075a074c0d44ef5812a065a2ccc6690d05165e2cc852d0b2d3bce1a483cd07dd) (ReplayFast.packedGroup 6 0x1942869c3dd07f9434635784fa8b7316e4365432f865e058a410c0631041433e3088fc4a19b15b427e50cb8bb6106a864c5e50861431e1e081b4a18b0b5407c50c385b203e2860c577036542fe2b990bb89fa153c25550b98a961682857c3690679426e2c481c0a10f13e479f507580da11227bec06d08993da624280a29eb717ac2184eff87be0ce2643c83b1e463d6241cc3e120b120b638183fe904f15c40d9444d8c161132411c55f0b25207e7b290ae8e43017c390481588ae421a400c3b71dfd1ffe2ff90b88ffb0ee483a47f587723d6a3f9c40d21751fa6032909a85fb03bc17e470983ba1c223f3c179190d04c62b98130835306640d447e58aee3df20f6c1dd03d907c60ee81f0835706640d541ad833206b20d3c199034d1076202841c8417077c1054443880e110a107c1df041d08360ef820c8f430f8c7b447498f421d2239ac7a10e691e2e3fa878a8f8f1fd43f947bd8fea1f1a3c9c7f50f791c363c9870c8e231e4c38847878f261e1a006c7e900191cae3f4872a8f7720543dd47b3902a1eca398c8150e611df6411877c8ecb20b43b24763905a1d8a3dbc82d0f6d1e3641c878c8eff20e43bf4761903e1d82393c8270e4d16ae40085aa8fc71ffc2d547e18ffa16aa29fc7e70a7d1f7e3f0853e8fbb1f8c29f478d8fba14fa3c5c7e50a7d1d963ef853e871f1e341c747638f160e3a12cc76304b11d863b082588e1b1d9412c400d8e1a0032388c711001942f62df865285070194141433f881e0cfa18ac40f0629087e0f2821ea0cf078c83346978dd61a5a0f7c5d903dd1d5620887548f0b10343c2444f87b6113a03ec40d00f909960f38264890f1044243420383c6080a217c40d085d10d620684348c6f1bb431b444d881e113216ec1e905b9137e20984de9e8b0eec7a24431881a10c2216c40d0859148630a85209f7f01e47df4fe5881a3f9285dc4a3086142de1cf839b06713fde26a85229eaf051c01542958ba208462ff81df216e0842147c28f072a0a5240dc4631fb91eae3088fdc8eaf17f43ab8ff720d91e3e1ef8f568e8f1d1c1c787f50f1d1d5e0ef84070eae1eac1088443062e141c0b1432d865a0e92157c2af10350d561f283548e7b15fc39e50b9828a42de807861e8cb715dc32d50b58fda1f3641687cca167079412450b19ee20f9a857cdf10aaa03d426f50ad8556411a7e0c0791f814196078855489ef13dc832441b880a106a855c1df042120860ef85ff104140e603a81e5066a40e2854c09d0aa9429e27587cd105a1fb42c746318c621552852c62f0ca1146628f85188a43103c03b85210899428e2b984fe8897103c036844aa143176c27386a48f1320e43c4838ea13f189c2e4509d87ba06fa84dc31b050542660228096a12f18a404b47fb881e182c234844a8ebf1afc3fd875e8a0b1b2419e45018a02150c28250958d9214a2219c40d0865424e2ba81b2a0330f040d8482587b20cdc1c983f890430c6c108481b854e0e920a2c1df203103ae07581448a3314642aa47fb8f2620823d3c8270ff616aa387c70f0f4d205e40b8825103542460ef805f2033181480c508f880a00d420d4ff1830e3fc2846c2630749422e0ef860506460842141c1df0c0e084213dc28304f60e9233dc5cd0c3d14ae30786cb0b7e19ea294c5290a9214aa7eac0791fa9422626a85269e7f103479f480d86462032843d06d00c2202404387258fd21c9219fc61500da113219ec33d07320cfa842c0432089370e0ee8dc2901b077c406472183be083c3908086901b17fc0318210888f103c2234739901a1ce218ac07308950c4618a83930621420e2b690818b0e168283fc1510b16149a40ec4c520ed1af62d586bd0ff6209c40e507d9bca321e0bb8d4498d731ac64382f118e941ee6a28de502d6360a83cc0ed026541de2b685a08cb7008405b8f488caf196c2d78656a0eb159c0578d190c9609d4839c8310ed720543b55071836603b47a4476f8f421dba837c0d3059541b62fe861ea0d71b3427f506984a20a8a833c5f3040541962788554a0c7157482950618cca1c5282fc6691f15417604d80c2a0b70e4482cc5890389415e2b7901e843f0f841f1821ea0ab15c480f50538c8a3c9a828c3b90ac619143328f26a09f0f7c19b504d8b5a16bc339503d8f6e20b43e14f399e720a8a3b4d03d0ed107be0ee803904da07ba825c3dd1e26070c824c0ed0271411e04d80d6a08b026c06350438cca3a1a820c54d074940fe16483bf07ba408a81ec82d10753d9e7b38554a04b0474812503b83ca40e630b821ea06f1c0c2d350358cd2342a819c6671a1540c606b825d01360a4a817c3b51a1516a61ee83f88b4f16a42a085a6a05b210c3c8c38f0f421e42815c58b0a4540a61949027907a1e064118780a04b15d40da502386f20fe2200c4012043076c0eb81d11359407e2c485a0a03b026c062469789ae1a5a17ec2fd0265406e0f3825d0055406618e8210a02f00742e45015880e0194221501385a60e92808c1e50c261722390c6790e41403e33c88029867096c15b4bef98660bac5f7500d89d220bc3e7c8230f9d402e34a83a4a013172437586930aa9401e1dd8f26a00b0f3c1f450038fda164a800c3af0de1106620284189ff320943d54fef83ba07ba7d2c069012d3e0e122824d042a025a7a0c0df19bd38061da86f09be3)) (q (ReplayFast.packedGroup 6 0x4a862bd882297a32f442aa529f9e3a1bfc37d853906421e2294ec1d90b2d4a6e2c9870b0df944e61ef9138a5330f448be519f8a821524357919ea52f053c1f08336a52b0e7c1c981f3051945fe15c82bd013645fa8b0c3c306e607cc8b0918aa52715ac0d5529194c602b45b8528f80a613dc8d8528d815a06aa945c6191f8a162c10fc21f03854a262c084d3248b491428744b380be12ca86bc05321ad4a1e03480ed030a058a942c6110ce14a0e17881f0a503003c7ee527f8942195a93ec0410bbe3fba80bc01f202d49ee32880bf0ca549e67e186f4a4ef12847f250a1850e1294064470f8e1e428293acf3d1fdd49ce2b583bb0de9499e2f5804908da499a938c4971df149be1ae830ea4a70144929526d80a641e2935c62f202149a62fd861ea4cf1284218526585da0c7447852638b6e1962930c7130b5503ae24584590831017602e816901d511862318461048d02c605881aaa4bf17ac2f484faa4bb162c36481610a4d18d637686350aa9496e2ba80a1013615541cb81b6a4b3157c8b2525782b6057c01552558afe06642af8764a4a70c2415f525184a2034491f524f87c2162c0b081c2a49b15ec2bf8b8aa497157c0e89230a4930f840a781bea48f162c0a881c0a48b12ec921c7190fb149062c58151038548fe1eb866f1e7148f61f0815d037d48ee2be92398abe074491892379f6a165291ac59701ca1cd639a87f6a46702f40dc42778a9e152c293427384ee0e041395231876e02ac0d5522f83a2223a916c4cd0959085e10b833c89db134c276522b82420c42914c5e90ca6489e2df86b0857f17c410142bb857e0e6c15d52258246424a8ffc3c523fd34662ad91791a31488e269878ca443084c19e521fa35e1bd290ec12309f9486e0aa8194a43315c47a95217907a1bf290acf090df9124e05284929e6719bc7998700a42702940d8521184a21ff2907c6a305ed483616683a49f3f0f6c7cf520b8ade1322904c7032291481e1bd870307f5481616383f8a4071c0c2d15201877a0db41fd51cba39620ba78bc6651e2d47fe09081b0a3fb190c41b477985461de425f518581f646128fdc5670de9448e1289122a3f303c48fbc69309bd47d61de83faa3e71e243b38270a3e30dbc1fd51ef9f2a06b28f6c56d229147ae1e080fb036147a619c91e78d663e128f2c2130571478e7ac88291e3a47861ea9194a3bf1dc415151dd84a209d28edc64b0ace1bda8ecc64523a1475e2b38d18a3ab1b4c29451d388fe124a8e8c3d1239f19942c28836a39b471441451cb8f9e13b28e4c3e9238f1e548e2cf1d2329470e10d904ea38300343f151bf8d323d128dec3d10df946562c29194a1b70f6486d482d86f620b28ddc0d11a7546e61da86a30de546de3eb8510a2ef20dc340853722ee20428dac41509f546ce169830ea36317ac21951af8f1620ca8d6cf6f0de546ae16791a0a35320ac37a51a78cca20da8d2c6f523471e4c24643298652409e81386fca3431a8c7ce519f825213fa8cec5711f9e06d402580b5022a00aa8cdc2cf1f3b0ed47ce86f2a33315c40da519789b203e28cac6650dfd464e1bb8089032946461df837b07f5463e1dd856b0c721bd28c6c121061d462e0f9830ca313204c3415155877e0b148aa518789aa14928c2c699061d460e23f84bea30303ec188517f80e200aa8bec667106d44ee2d8913aa2f713242d34f179e2e1bfa8bcc8330f8e163a41bc8370dfd45de3db84928b73183c2dc517587b20d8c1fc51738b1236aa8abc6bb059e455a8b8c3d906c60fea8b7c615088d45b62c2916b88fe458a8b4c66f0dfd459e78e86fca2cb04140d44f9d9f3a0bda8b1c6ff0f8a12fa8b0c39f0519457e26a84faa2bb02940d6515b825e06d28acc78b1081455e8168700a2ab0f6c1fe515387b60af28a8c58508721aec269850ca29f15c4863514d8d761bf28a5c703227d45262c385a2a28f04340d6513f8ada168a3bcc7790f9105ee89f817a8faf1f5c42051458c2a112a8a1c6b30df91e4e3c98832a28320c43dd8492a27f1d0439d513d80a63d6a896c051225944ee2df86509e230f641ab8f10a273084c15b51378ae206da89ac077089144ce1ec836107f53df62348f7c8f0744041768782a263150c279881e9e5b01bc796512f81de0b7286fc07121bd44b60788132a257001c043512987620b3c1e98251224f1d8c3b982a2a197139c86547dd8e321f72892c5ff0c3d448e3c4876704e944863c488290de1443e2f9910ea23f162c0e246918d220b7288ec04b081a13e40158435016e04ea88dc7d50a194466027842ea22f17cc02a8434a22b09941d25113806a021a888c0f109bd443e02a8432a21b12642aa510b853a12ca3f9c5e508d61fca843c053210d1fce02787f2a213124c883c7bb0fb944061769100a20b01dc7de51038bbe106287dc60b21f544062ee81f08c6f120c31b50ff85a60cea87ec1f10f071e0c1a846db8db6140287dc465062943e6020845321de07c287bc5410a4d43d62d68fdca1e70f0c7bc50f187b63c4a877cfe3100a41b2876c047051d43ae1cd8290a1d340b437d50e79b86174c40c47fb80da1fea872c121078a438e2bb81b4a1c30ac482344b38bfe083a256c4ad0a8a12ca86fc2b521bb184c7e950db86c20fe21c7c76b071d43662c987650fd91a5e16d8696a1af13e421a50d58b6e) (ReplayFast.packedGroup 6 0x4c827a6cf4d259b1c149664f4d86e63d329d2c7971af94e8e16a80ed06154e8650f92c1010a2e629cfc0cd05454e761d786f2a7374a349188acaa733160c95d53978cce4e5633b8e2885370a6c37d539387324d22967c2d30f1e0f7c37692cea72305440c8538f8d5e04a4188538d8d5a07ec188538b8156331a9c4c1f906154e1e0fc8310834f03ec09481a9034e15940558ad0a70b02941495383815a3bf29c0c39b05254dfe092830aa6fb0eb49464d0986ea34228b4c58522d14dce6078f7aa6d7013c27e529f80ce01bc0c7517f8d661b8a684d17f26e64a7c0908d09011e065a8bfd17f05a64a7c1099296a2ff0ebc7869373075e45fc7a883cd07da1e5c3a0936aa2ff4dcc56c4f51a5a2297a684c3c507c643948ff8f51208a3422089c155088a14a2088c399073e45fa001c113000604429bdc5430a9e12c29bcc26f03d60c429bbc1e926514dce9b69372a6eb0f0c1f191ff1ea202d405d85410a8e1e849ac802aa28716148a1537387864a7c16f92c10e0a4dcc0909323099e0b0c73953738e0a0ebc544937316de0f341f68797058643ca9b9cc0f0f1d4dc605286f525f73e5494950f39e461d042b592930dea029431c90f2a53f1c1494f92faa6df3c8c3a08f151e8a03ec34c932aa53f4a7c9b6c3af1e194a7e1e183af162a35f43cb8f2323f62e947a6812126453d3658a8d7d0f2e3c8c3a083c3075e2a242b5918525261bd41cf80a50c723d3212fc6ed04bd07fe1e181ff0d5a0c3214fd29f053d4dae56c92d715111c6e38d80e69eaf05347ab5369952e4b4452153678c8a0944138532381824c8a9b2ca9725ae290a9a7d34f15654d8e0a39196a6c310e425d4d2b887234aa7ffc0a51ffd4d7e2b586f485370e2c14d8326a6bb3c8c37a535b8c3a1a0a9acc2d51ea94d5e2b583bb26a606a299cc0d526714d560fe812506211e4e8eb879325e548ce09592329ec703447b153539f2a3d129a8c76b0e894d3e96b8a5ea69b290c9468b08a69702ec0155349838a026c9835347823604ac0155325815a4c929a2cf7107d94bce2b3864b25e54d0e92b81c2a6831214983533f9e0e4cf212fc25f07494cf61d792f506922d8299dc39f072a0c3299cc0d300554cde23c84a108ed4cd606a821505814cce0e18f6702c51c3e38790caa6630b4c1098338a65f2acc1a489caa65b1914565532b83e60c42994c2d500554c9e8c4879a85af0f0c7aa8f7b05ae172296ec573083e4b7427d53258f76474a991c57703714c8634c8312a63f04a496a515b8aee0f148ad87e5036a1e8432d931d823600aa38dc71b0f394c6e241848504c94c5e0da9317036d4c461e79310a63301cc23b53178096031a98ac1b7036a012c82253139ee20fba988c3cd15e14c3e04d8f6aa61b4b24189530b874a3dec12f85c885f70f0c17d530984ba035a983c1c3038a01bc06b530580ce40c2981c02102c54c0634985c8a5ff190c71252fd899639ca97dc2cb1bb90bee14682fb07494be63228dd4a5ef0ebc8fd52f5a3f62842956c57525594bce05791d2a5e31a6437252c38c964b0a31bc25f0c6d4bbe07d869925a93dce1e68f72a5db1c741f552eb9e8a03ec34c8500a5d33cf485552e38cd21a02969c3c701820a42966c2c31bb94b065a392cd25824b8c5c6870525a54b9e9688a88a59b4b0497192cc8ffb0ebc8eb87fd106a0e1c972c71d07d94b365c68705259a155c2a383af07864b941f687970e823c8c8fd8ba50aee2a240d59185014a0e7c7a652e38aae2e341d792e30f2e1d0479186f525ce190c5d252e78aee15cc5448bab25520dd450f52e5879e0f3458a878f16dd4b8e1a183eea5c30f148ad52df8c863c948fd52dd8a9e12a296dc3c3025e03040dc51fb8c8647ea96cc1290a014b5e2b59230884310842fa52d5883e1402960c70506e64b02969c99f25894b467ac856b1f2a48c24cfc3af1346267c35786ad0d521b1c5d58833106a3c0438e8d7d07da2c541e583cd16de0b4c96786ed0c661e3c1d28ad9078a4a9454452cf8b921b0c10e8338a59b2b64965c6451c494b261cf8292a58f0bfc14952c1a5824b1631486e8a5832e341d786990d5e1b1c5d5882f106220cc41a85630f9e1dac780871d1afa0fb458a8387079a2dbc16992c102c2053c5d68a1f09da4aa407d8a89078a06e418580a503e61fd456c52c185a6413a363c6990d5e4b0437946c38d861b1c2e452c3815e09d2960c56317554afe1e281b4a57b0f5c8be51318a9e44c288ec5ef223943e62ef90f88cb7004432d526f8d5e49ba95dc3d722d14a2e2bd8f6080f301e494552698b9e49a2941c5dd250549660e69258a31b1614928518b878a46328b2c3b322c944ae017912aa2170f0c8c5432f80be442a12cc0f3065d07860f082588e1b0784386476183c21d82058c3b7016145361ea914ca5270eec94950ad80e242b2881c041220546e62b191b8a19700fc86551db8772476a8adc57522b54ae61ee9058a56f3dbc70052b587820fc286bc5ef21ad419e02a9066a5670f7492052b18372421c91640b18ad202c2957c5890b45469e2bf91a6a55b06d40db809b1f954aae09681b8a4df0b4c097926ea30b0eec2b587411e4606a48c28f44a553158c08383bb0351413e109904ea29b160c8a652a787560f9a952c56524614a362b4928ca54715fc2c9519d878e46728bfc2d522fd))) (q (q (ReplayFast.packedGroup 6 0xf4c1dd81ed01fa0c4407d91c51e2903f60888ab307a60eec4e588cf11a606640f693db059a0bfc9ee8f15252643cc9cd810301fa029c5688573232a20ec41e8f230ec61e0438b86f51e8a095c31f8f2915aa160c35d81430656082410385110e221a242d553dd95660f4c8e2d1c50e7d4f6e1e99185107646529d7c2350dd14de635993aea6a304449b441a78222069c3b3cafd1ec62afa0d3c3bd033207b408893690ece04449b483dd077a0fe495981ed15b22b541dd939910761d040d383110466065a3b3c3b704a24d4416682d3279a1e2405583b702221cfc3b381a726f14d4605583b702220c3418781eb26a2069a9ecc82b07d94f5e16593d58e0a37729e9c82b1e894eae518936581a219a438a4f8987ba07120f6c69902224d945188a8903da0ee43228f890de14d969b28f630d32044456c83d727554f4629686fea3b70ee48ed907325854f3e2c58161038d4eae7a293ab10514d9634c811126c94f361e983d716dd4f2e7808840a79320a478e9398a78f1d143b587f4a6a74d4c96b5351a6a209ba9e1c3dd1efd4eee7a88ab2a75b02ac9e1536594864d4c9b253a3951202ac56c474783321d1a9cac5510a8e13f29b8c13f02fd4d2e35986e4a61f1cc4984c0d101c945de1eb866722ed3bee77d80e8a1e7159487951638b0a458a8b0c565075a43ce08381a8a1df019c03582b6a023132c6e7415382a6470a7e9c5bb0b8219c2377c3dd07f5184e309867282bf162c0af81c683db199c521411183da0f8c08843198ac61bba17dc54b016a028a10ac3bb251904460888215272a2e3216bc3bb1e2908561ee81ed842a0d7410a9309202207b412d82d70c260bec33842d7a1de04445c690ef022207b4984825b057a2d441ea90f2842b43bc088895712b607b4967930903da096c8778111171a2d441ea90f3057a4044309895712b6096c1e181f3063208541468a6b0c5e3f4c0ff82d6a1e74c2487781ed02221994879501183da096c9848f992022044487782fb12b6255c7cc825b056e19745c6867121e6183c8b083d526722d4416a81590681404608890ef12b6255c0f693091f32096c15b865d171a3e5c87983d516a20b4c19c860f202143ce2c280cd12ae256c1e1919522c620ec23f90f316fe29ac991812b02364ce2984c2c303d949ee3328e2885f71bb431782faa0231e3c37586ed0b910b5e16b9010a2c316dc2d683c324f543be1b790eea1e70eec87950ef889e07b281dc2d3066d07b61b981ec9fa70e7c16a903a9c4f02949dd4d8d838601bc0e2499f878604ac05d81b0903320a478e914c8c1b411c0df431983e60f0c1dd831922160c2c34c80fb1e8a3e5478a43198ad60eec1cf92951ed618e49b8429986320a62304c31b1b1907b6088934b0c120f0c08883f912ae256c0f6460983e6182440c824d0c1a3f4c03890ee90330f0c1fc860912ae256c0358819133e06fc82393091ed5267e71381f307864e8c99e858b133e0712713c1f30786011402193ac933f495c80d930e903318241e183f91032267c5a88afd24822e345c486bb0cde389a346c071247918261e183f912ae256c0f9824522c22d4416983392216182434685e304be172299dc043012d45860f982450c5237246db8dcf063a133c6ed86cf22c24cec2528f6aa5b715d496d53c580ce411a9e1d2931df603829e0c6651bd505ee1dd817b1e294efe333939f8c8620dc68586810af20e0440781c50ee24e7a874c2ff07490a661e9831d053243a29dcc3d70cde4ee29ded3a91e6245a29ddcf0125254ee637d883f0eea4ea29d0ce9d1b4205c465c534b85924d2c088939595fa4dbe333870527294d2e08882c917194cfe3148248a67b01a40b152f587764dba960c73101cd49ee0fe828d24f60a2a39dc7cd0e754ac60098162a1df01d40df50dd85923c4a16bc6eb05ad40ee7b580b526953e0e16483dd1e253d3e73c8e750cfa39da7a6c4510c3d07b6169910b078607fc35481ec9c970934122899f80d640ea40cc06b21b91b1e022831083db097c2e486c304320ce2088c3e526da0dcc68482df258207b412d8f4d078607cc161828d1ed6030405d8f830bc219442e085c30c5e04444cf910a83db0dcc1d786c707a20fb43cb8f230f2a3c747a683c303e607b4169910b06161a6409786f30a5a158c37f8667161907b66848f4d075e1b1c1e883ed0f2e3c8c38281f325ea1e5478e81ed069247ec578933d257603042968f4e83db07cc1d783d107da1e6c39887971e461e5478e819f04ce0b7c719881903da02148b48b0083db398c64f823f1d3e174c0f6874f0e5247ec07480e70072026405948199c661144314881904923a7c7df85d31d2243bc0f6481988a2398c11f82291d3e392c2e985ff103207b2363cf4d07860b7c96081f30d8e0b4c1ac910b061604bc1d792b1106a1c746be8b14a5631a6437986f10aae159c2b18639173a030495846c79a120ebc7a693110d8e0fb43cb8f2323f64cfa363c6c706e63722363c37326220ebc1f387971e46342416f93a10e0a1b1c64f93b7847e1ba297ad2f5018215dc96d8a170ac63d3e37a86f30c721a6499d8f4e9eab0f8c7aa53b581760a2a9d9c13f038d4ea633793a8a7631b249d7c16106754eb67b5839f06154eae78e9168a753034415252cf85a607fc3c786eb259d3d369b68f4ca74f0eb4786532181f6) (ReplayFast.packedGroup 6 0x294c1dd91c4a87b4f1c7b1943d287e29aca20c3b51e1950fe388883b22d14e9638893a4a87b4f1c38283670cce19dc751543381f60bc4a15ce330466064a9cbd3c701fa37bc9cb8ae713b60d2c57e541f8cca19a458a540783ea02fc14753cf808603129e6c5ad0ce54f1e81f81029f030f747c0539b828640a29b4c2d906754d3e1e683d116dd1cce39983eea5cf0d9c19c51e9971a0d2c50f51c59e1a2ca28e0c60b0b9146861be8dc8a2af19a425f438f87260cea171c3e1279d09be17582e3071e09ba193c3b1064d3d8e1e783d717193d4633392bb054615e47bb4f19a79a2bc41ea8b149a8318a412548cf8d323ca2412c3671bdd1e065598345157d1c461dd943e8d730b64827410382061ae4a2083b514d63c3454444d789b2135c16e46b987764b9ca0f82070f2e1d0496b9406864f1cfc3a287890ed61c42081c103064e0de407e86b90f0247045218645058e084c3a386d1048a092c02382030bda39da3c0d2d1064d1d1e10982c707ba3c6235cc37927761ae49cd471187160b8413746b982060c9c96b87450ed602ac9b486b584a21fd2193c37901fa2a9c5188ad9064e0b1c10986b528661cfc78e83dd07f20e4c8f446b5829e2092193cad901fa2a9c54b83d7238a199c6d585790cee4aec7b18dea82070de407e8f510e8e28c45598aa7119e234c54b819907660b3c1e98ad9064e2b542c592b3139650cc38881050e7e1d0c08191a1285635043c4877d0d661ae435a8ad10d42095c179870709aa1d2c2938fef005a41e2193c66707a60b3c1d981992732160c35d883b107a3c748ab87411e461e04a21825504ae4a4c78a8f45064e02a407f943c9ec73c74a2147479ea23d8c7a8934f0e8e4e6e8e08a428e8f0b3c3a39368a69f2bc452f934f04a202ac9e34f5186f203f41638f5114622acc5538ad907aa465478e939aa38b4714a194325840a0c927a8cf51282a4b9aa05c645239d40a61ea86bb205245329ddc2c707fd1c46a0583472775042e07f810b0e214c969928830a73720a48dc873f076a03f42b592d128863c54949939b1e8a1bd456880fb014a1a6417886390222419c7155443877603f439f882925ae3c547a282ef154d0a963338ea285430a941c382a0a88303f452992d1154d50fe3a08f231e2a0bbc7a2543d8d3a1a840f6543b884e17d2907c10d241d50ce2b59432a8730bc47a254378766159408681a8a34315ac08691a0a86b1e5ca074f93877615ac3a08f231f2550ce8b292d7139550c60228132a85f08547ca91fa9f274a4c7c986f4a85b1d0c3be82f2a85715ac4e581051f391d1e12883b925ae0f4c3a34f6381fa294c5738f63154d50a603380d6a84b1aac2e4541d80460054062541b8826103427d541796a2504c5c6538987a24652958d1c32562031a13ac3ab04e94dfe0078134a387006400780c6a2cf009400b80c29a1307e49bf40fd86e603f2154c08501cd04462b984b10a9e140a07ec111284a03f468482d32386493c1f1870527aa303c109904f067205643599407282e459c1e293891ef60e9413082a9005638a4a0cc6651345459e9739419283a0f442c19166a82f0444a03879325a250a45355407a80e2b62997c4cd1bc53426a1287051bde3424997941b16dd4cbe088932f07723c34a0b8b509a13044407e83e3248234245c48abf16a22e342c183d50cca191441b542992b6255c8288b7ea84f0ef49025425877a03f4902c3e32409508e2a081c5284342140cb541fa5a22afaa0ec3b90e7e1e5496b820714d5506e5c68349143d506654292d115a9505e0888abf282b1914a09c3d5239d504613080b71ed1503e1e683e6a81b09ac37851818d324602a05c9cb25a226daa04c4a50cad4b9e9738ad8a80f4db455f540589aa500e20f8fc6a38705748e154018e0a398a9ffc5e90ca54ff60f381e505714fee1dc86450fea4fe683986f0a7ef17b432953f58d761c02846c6ed21194fce26a93f18ae6107c27d53ef8b6e194a9f6c15d02b200aa07ec37301f93fae2b98feaa7bb003c06b53b3819a4eca919c577078a48ca9c4c3c502564e22997d32f157d4c7618f817ca61f0eac1f65051a5c20f142bb90e50fca196c98e40fda7ba03f4382905126ca4c3a98ed31d257d4c3e1ee811115b20f5c9df8acb1f6202948ca930f107d414607e92e102222a5c58a905116194fae34c80fb09d94ec61f093b092f325e44be802aa7d3160c35d914d09a6050c8db53e79eca15dc4be53db8d5e15d49ed53e587c20ce29f0c66727c2413474353e387ae0344337858508fe1de29f0c6450cce3a147d08e86a7bf0ee413a90730ded4f7608893d701fa0f1437753db825e3ca2799c5851e654f46057864b04e54c6e98d83a4a75709448ed5387808a04d29bcc569015a45da8e0ca310c8a0ee41288a8907ae199c1ee91c105461dcc3ba8f23107e4d469e886f4a383199c1dc8251019a1d9c78e829f2732297c9e78a848ecf1914344c80f0d010a7e1eb8771053d03f607e8a4302224eaa14dc125270d03f607e83e502224f5a103c3d107d903f608880fd0ecd07b610482072381040e1e98f1d0efe0a6c3c440fda6a20ef40f6811101fa0b4c186830f03d603ec1ec83bb1e2a1cfc3a28f1d0ed6040c05581a784a209ba081cad907ae199c9cc86fb26f22b5207ed3511ec604440d39351077a15ac56c81111566)) (q (ReplayFast.packedGroup 6 0x8f6081823d04de3a849248dab019a034c2a08f31039e3d448909043072633a498b5043a4924a5c12982b5208533a60f48ce8a243476446a4f51a3b228c2798d061157d08f613782cb04791e06322932d0f0243945534ea19d4233726a6c3d51a4b1614332916a99bb040c13784011a4a3c1c6a68f510c86159c7988f190cce3372750c10304de10046928f071a9a0f847508f5185864bf2750cea11e632bf40ea89da9d433d8c9df4d4d96fe07545084d25820609bc6a68abf1a4a191433283870d021c5440880db1f661fd26a6c1d523b2272a692d40b157d340e1d78345237220ac8024ce987260b643f2933899bb45dc685868101b60e04797426f84de0ff61df83dd05920ff264fc6651a151a260529176854b3cc4150426f993e0dec1ee83fb0782337464f9201256609bc58e8b43154e0a94529426f87fe0f741fd83c1074e337464f92b3058e09bc5188a9715aa199c9cc883b107e3c8c4098f450d324d6c374426f84de1a245218b11054b20647ac426f8c8a3c6452f8af1015615ac128826f0549337664f8361029e44cc1ff8393252e08a40ca4c9f87ba040c64f8ce9154e33741dc83c121a61bbc163835f15ce1a2458e4ce986d647d266ec9eb0392294a64fd461193d1a26333864504a20a7c3444c9f8206340c64f8379020633a432283b507fe0b1c66e8667054a09441a3829f136e20a47ac4d03820633a432283dd06be4eec66e83d704a20a949b3883b0ee63d42152c2a51f423a82674c9cb039228c266eca430392276a64fca5f039227da633c15500ce06525edc58b26850c9e021818c84df0664193826f035926761e39322904b3c1c59c47a7a8761a642a790a28ecf15d41e380bb25551cae1ea934c85ef0414a224257876209a417682e12241094e94b82ab249108f633b904282071d9c08191c5047a0f949ea83e501fa2d1c8f483a904a60f1c1618b151afa1e5c79191fb23722e94a338baa84a70f9407e8b47068a2dbc8f483a905962b643fe8645174a15dc1298831106a1dac38e83ed070e1fd4052945b072606da129c34323721bc45d5869905de0bb409193af1a9908f66ee80fd238a2d1c4128b6f059e1d9c9a783e507de1e5c79183a923f62e943bd8795020608f464f82c315b2191437a86f10a661a8434e8789049e094c3b383ef0f36204c39889a1133a0f8c6f7837d143e1a1434085f90cba1e9c1608805019a0aa430f423d859e26844ce8b150596099c1e380c1264603ec17982f70bba1a745ed878904aa095c3958ce90476089c11e8c6719ba340c019820924c21c225edc3c7264603ec17980c1033a1cac5ed4c9f85860ab41558227045608a47518d251d3e327c06c867d1d2e33a4a048ea0a8f702f40d9547985b251b28e2c76707ca03f4a3c83af238951e6a208766a8ef053c0c84753875e1bd2395c039078e099c0cf8489264602cc07d872b05ee1d4c2ee8feea8eb470c99d50098c2a40229a0c54b268151ce08484eca7c709449f150d38782434aa38c66f23051bde1da86f6a8df494c124546d86ce413aa35c0fb05ed1d9e3b38102a8d30f1c1da91fb23722dfc5c2946782464c8a9e6cf2323f50b9e7d9876305ce09c29b3c64507723c8c9b385330de93e867d0862f27994d9e12883b91f661d8c17093668ecf51843b38b8d0cca3c1c5bf84cb0c863b6ca32ced91f2e4292a31cdf10d611d9ea308abf0c8a03f459483b5171a505c2c291cf0cca0d9c1c387150d021d9c4088f1d1f663c8c37c87f504e21bc435980d90d320bb43708c9f047e50029f0cabf171a2bf416593e0a8c30f041ee837907f54cb6321932ca8bf0d2c9899164a8bb50bc4be545b842651661b29296a8730284a1d4f159b4e50e478a54518c3a1a641be86e8a87715cc2589451095d07de0fb86ab2875515e145862f0bda194226bc4d707495156010801b01ad514e11f8194a8a3107c266453985461de43b985390ec5513e31c828ea85b0ecc082942d22c950be1dd942ea41f012c0994fab876650dc7d5920ea89b0b6c19c544b859e0bd2a24c2c304260f7c7cc544788ce025a9e3c4fd09fe1aac2185397899a383a966c3e30b7a170c33893fca12f425c1214e3387c60b0c12d821322720b649cb8f9882074f1c71992cd02054fd62de85c30ce14e96010801301894e5e7e993389f3b1a8c2b181091f394dbe32e86f8a0470f6c1df82c320454d362c193f49c674f1c07e93971e3238cc5218ae7162a2bc457e83ad068a0fac3ca87971e3a1d04791914d269a50dc5888b0d0ae6233e78a8f4501f6233a719d3971e324f1c07e936f15122dbc5a38b8d075a0d141f387970e8215ac8b28a1f0e0a0df41d68f1907ce1e5c3a08f151e464e947a2869905e21ba411a8e32a88b04245405443876a47ea9b7d3c726dd50fea1b8f95237150ae2c59088a72f0d9c9e380fd272e50ac5448b15168e2e349d2d3a5280150ae9e38705285550f61a590b122c950ae9cb836728554bb638892eca867078c0f28244a8574f1c07e942b14862b9c57e83b3040e50043888796a857199c33b8e86a72f0d9c9e380fd0e0a4e5c5448b15168e2e341da856b1afa1e5c3a08f230e223c548b28f4501f6287c178814f28554e5e9e3870506ce4e5c9e3870506ce03f40a7943d14862b9c57e83b307a20fb43cb87411e461c4478a94331e8950f69e380fd287a) (q (ReplayFast.packedGroup 6 0xf740e154898da25224a53822b1cad527ea4f8ecaa9131b4436790152946114475a8eed2952527c65c8ecb006a52242908da1063639fc3c182351c7952a611f8e7ea947528c3688ed48a3f147c8b754a3a94608fca53c6d11cfd528ea5186d10fe6340436894a581be386aa51c6d1197152861158e7e9af70bac1768d7aa93f32e422a8eb4a93b019c04b50158da21b5474e46078c0e4052a4dc4391945355e1788d56a68b3bdc0e99344a9331d04a4bc7ed1df148561e88583242a081aa4ac56f0b45524e2b984b0a80350048de54918ada13ea78cc3c11e31523e2a7854509f552362a4859ea9170eec0e8923703553b762b984fa9d2f38e476e82ed1d2d4dfe00d937ea91311540b88ecb0a42368285ac56d22bd13b62ac857b09da42d42c84bdb87ba2f6a95bc3a90c8a4adaa43c56d1e514c361e181f326191f6e2b5858f0fb63d1292fc011001e02448214631a4be19443768630a7370b3c9cd5485875e19148d4930ea907199477c94818d02204c3f8547f8c16111a816c251205a4aea8e5d1b90d46472aa3ec3b3035151ee1eb929aa8e31c741f7474786be1d1aa35c37d258948762ba921c8d730d9435c429b86e20a6a9b1c11926c545a61eb9168a4df0f1493752838ada4aba01ec03d250549661d992588eaf01943ab54698aba49e2a33c3d515d550961d69424a8a30f441e783cd15e5347668e91afa35e3902a27c3b90de542560ab9094a88b1b2c372538f86ea4e3aa12d0b103553c6e8c29293073e3c6aa0bc6190b914e8e9c68ca1274632baa05c54f0a8a13faa04c521038150068e28840a7c30e641c8830ca7bb15fc1e88d0ea7b3165c9eac49707dd140e357850281e303c409a53b583c64ed242fc1db10bd4efe27c84aa830302140c053bd88b23a9a9a3d34703694ede1d681aaa71b4e3475584551d814ed60f3828ca75f4e3465093a388a6328a9c6c45708b23a929bcc55b0ab22dea103c3af040d178e2f185e70619409e2f2843286570f54813832aa6cf29b40568b80a6bf0f448c8535b8fb61bca9a7c55f0ab6156453b51f580aa47d294dc57f253532366468dcea69b0f149bb830f061a078c9a353438aee12a2859c1e321654ca61b881291de94c8e1e68d0e843f185c81c821ea5fb078c97e52638b5a498a985caf7251a28e2982c1db03a2298a981c3c326154c061cc80f8a5fb079412152ab9d7a3b3422b8ca6a4c3369c1368de88bd717ac21652278af6164a90fc185038547d61e1804f00a64c3281dc06f00e240ea8f7c0ad144d47a61e28f7b26520e928e2c7c70b2946fe41583eea35f0a7473c5191875e4f649ce4ce199c209b4716445b810a116a8b5c71b07dd451e2bd850ca2670ee4547512180324c0a42fc1d710bd42de35394248ed347743b492baa0873f240cb4fa187761d04791929326be0294a274f97a5763d8e7c391fa9ea33e1c37a4f418d3251aa798c5e9244e194278cc575036d3b6e1af836b05b93a8e1b38213216e44e2750c5ed040539ce83382030bda12a2719c373271938060fa93b49b4715d427e4d798176047c0d84c8d9e8232326a9c8a5039e255a66cc01127b931267b293010aa91db617682eb1aa508f666c82ed05d647bc37b4103847a040c3b68b8d039e07541d78a89143e35e47838fcd174a2eac2b386431a1619a458a83e32482132c5d6847f0b023124269921e9af308f4081876d171a075450f81cf15120ebc4d18ad90c8a35e43c98ba521ca2d1c64a8b6f269e0d141f487970f363c8c4098e0128a21a126bccad90c8a2c541658e851f4219a4743476da8c208f40818a890392287c1ee9191047a040c54481c9143e4e8c3b6837b27751db656c86450ad60eec58a91dd04a21db49ef8f010d3206b407d837b032e4edc1ff4d3b8b0a0344a384ce9876615948a34cdd821a35e2137c3ab239108f611e83431b463374137858519d23a8469d90431e6203349244cdd847a0d0c66e8da387a234861d791c899bb09bc11e8afd1ec64f846748f0716fe4efc1f0837d19b933a6081826f047a0df42004c95a49233a4a2d479f8bd21ac211ec23d1d4209bc3cf8c950206073c16192cd28024bf478388a91a42297c73983451eda294a64ac79f1d42161411e826f192a34ee1f192411712255c4ad8f071f9a4dd45bf84cb170a2ca42b3847f1892134c8d79468992b1e7c11e826f020619944ab895b1d4232545354d218586053ca24945b04260cf47cb8e330d8618bca034c958ad60eec16192fd1ce63c9c2668639012a501c64a80dd1a42034c7ab81948f3f08f4081879f1e32368c0e786770cca44843328ea31486297c1a280d1239e4ef45298d3b1db618e410283c303e64c1499f84cc9b473a841378afd0cce368c5bf85670c86342c8bb9379076a029453591ff1651368e137879f15fa199c78c823d1e0e29ac33b91951db620ec2668f23237e4b123cfc23d1d42040c0a79249249e36ac06685790cee19946d1879f039e3d44890cf0709963b6a7a8c3d10dfe20fc40987190eea0c5c5218a852752473c260859900c618fc21c82108f3f09bc750814f1b5619dc3328da30af20c5c57e8f632576473c9de883f1db618fc0318813099a1a0c22882108f0315dc08f947a8d73052435c423d84de3a84081823d2086073c7a883af07a246548e788430f021e7a79dcf3b2299410e55f8645282d) (ReplayFast.packedGroup 6 0x1ea62a081b48f471c1470d47258e1e1144207840d08a6531420684cd094e3ad2391c40f081a5314625470f881e1c3c75e4721863a1e0a387c40f1882114476586bd894e133233fcea708a63b3233dc029002e1034209867f0271100e0199100806b10342078403271a00d435e8403081e103474784551d1500d6206840f08064e3401a84550e1e3acc390822b046a393471a909100661d647f191010cf63ac2390c403006a11542068e648e1f100c206840f29124e3201ac40d081e100c9c69489081a103c201938d006a19ec7634035881e3b24201840d1d4a00d49c68e6b045608d47288e370be6424235ec6dd293d19fe27d85750265100e207840d08064ebc33d8cae8cc7190c4be4403881e526c201465f83a2033a201c5bb081e32d465186630b8219fc65b867119661a1c30185db08061994423865f0d7919fe206840f275e5224657467b8dae527a331c40d19410a1e2528287018d18be96087f08bef199470545f18b121552253c4110826166c2ce8554819f129c06785f10bee114c70845f7881e37e22f8c40f1bf217c470d45f39e7a44022f8c4a708aa522436b86dd1902385c70c8de50c0608e41178daf1b820104032831d25d24402295c5f305ad12d66be89608337204c33f40cf819e066c245898b287e17ea245c48b1c0a167470d448b980e14aa0cdc4b5033511061f181c28337066c067945c833710342098fc709f218ba067c56b1df2122c2fb84a7080610343f587ed1f761d0479185f105ae4a4c7a2927301f602940cd86990c721e8c3d48111108a4b4431d80a70afa2324067869d261a242a067c5db0e1e1c1c0858663019e1104260448b894e19ec3f687411e464a4c24592728cf715ac77c45f78ad619ec253840d0fda17c42fb89748cf716542bf89808c5f15cca0d461b881e1034314809508ed184e07d82d68bfb0f441f545fb81fa245a2fbc7411e464bac16b45f39f2a49ca2f8c7411e460b5c2738f448bcf258c2e085b30ca2175e3218e128a5716247b244b5881a104c2b684b509fa13e634c80fb26ad12d620684132921129e2068df28887029420dd2fb24e5000e0d0817500050cc673e850b1b150cb6198832c86ab18bc31982bc8313062499e433581ba3742184c3b90c8a157437a42ad858a52b20cdc5d703350a06020841a83f71684382419da79645a20cdc03b299903ae25a878c810f1bb4156861280c31bb4375840f282d00c601882211851016e3758617066a1b2a018c031046230a2018c05b0062312a02dc62303c6179c02a823500b61bb437594bd0b9230942a6839d0742154461b845500c20ce4617862912de249c35d852312cd01863688c5480b700c4a608bc3046a2eda02ac6ed0dd6103c8e04031a9a200c4a60861d049630c4a61813f00aa101c2fe806108ae016c01a85d1296a20544028803101205e43d286791ff2423c20c84430ac2134c23f8581010e1f7c38b851121222fe2043c19b033a2ebc0ef800c80b7115c2fe8c17010e30f402d845700c217f440188090cf23fe4392820f2156110c14b83170a0e14ac61d84b717be01bc8238bcf17fa05e48954087a122403c04340558062015461b40878bfe016e33d93f71871015661894c30ba2116402d80550f4a201430f9125183201fc610405588b2174402a87251012449460d40559862015422c808701d6307c8658be881d7017ca6a9112810f174422c908f09c2530c618805b03c601440768c1b00be444c0b28179027207ec5ff86ed0aa615342a3840f2012314a02dc4590ba217ec30f88030cf2424460d405588b2174401a86ed0dd617c402a85fb0c3e201440188090f4a19e4392908f0832424427084890d6207e40f983090cb22fa460e817701d6021c5e6805b208a2f7202ac5f108b2174437685530dd615342a381e31882103c2e490090bee187c40288090f4a1c94847805509c20c24358405598422fc402f8177222500c661894c10c3a092ca6594d100aa530c01880ed18360a041aa85cd0b9e4fdc62e4355805e115c40a81650eae03640378be080ab00c427c8054850330c4a60861d049653441aa828102f2301a1aad4bd0b9a173c5eb8c5d04fe129c93142819862530430e824b2996534460d845700c210dca5e85f729861ffc89288030cf2083c14b80d10be6183c1aa828104fe2f4c33e8bd486ab44944038fd720ce0b7c1aa45f38c362f645f1806f21c100c660d94d5297a17dc2f9803117d917ce22b88150e42173433482970cee4fdc62d405588ae018421b94bd0bee17cc02a861d29821bac21a910f0d6211e416f81f30612128c5e58c1b0e4653560bb8bec8e47021c3908723052e3f5c1aac3550595534e2e68814979700bc0188bcaa9a353045e054cba982187412593f7082a532c33e8c4ca99f199458140eb805e173407554cd891610629fbc6ed27ed4a163769284a997310461b8c4f0c2252f29fbc28127ed444e22c9112a993312c22b8bc0a98f2f046208455186d53166208453186d530e2a6839d038553061198c28a97f2ffc0328bf8a97b1bb437581e3081a17cc2e44c198bfa17fc60c54bb989a499c6225117a21e131488b54b98bde521a900c135240204eaa5bc64328d152d62e8845320d952ce0e7928ca963199c39e54af87721914a3454ad877e3e4a411c7c7104552ae08381cd05ae3ed495054a38b12))))) (q (q (q (ReplayFast.packedGroup 6 0xc41d18397058a0a3233fc2c50cfd23562e085b3081a459c32984ac91530f041fc487186ce4882400d3cd0f2d1f063dd87f08cf71f042c74503892e0faa097c12f0a05122e2af81d1100109967da9258802f122c4ad82651152005c95a898b0b8216cc2e2867b12fa3ec48728f07014a245c35888d50ca61a8c32293fb1d0609444a0467b8916256c13288a9002e4ad44c585c10b66103424486430ca219ec2288417099e3aa233dc947002d198e23f9140802f005c43889170916256c13288a9078224442e085b3081a19ec28081b5131615dc35186510cc635ca438c48b12b621c400b826511520f042d985c50d321ac42ba81b7014a0b2416388d511d209449fd4871802e245c438848b12b6099445483c1081a104c8ba8933059e0d1c4b18f9d131615d427d49638916256c13288a921a6122c4ad826511520f0436c85a8802f122c4ad826511524b844c58563002e3c1c46a83b90c8a506479340178916256c1b7826511520f041ee83f90052007c00b802512f2122c4ad82c9058e235490888e8925b0f840a790fe8ed31abc96c448b92c6122a2fdc6691e4d122e24581d510e1122e24583b50bf5122e49688d50b8216cc014801f002e009432987690c8a122c4bc4769819e22a42bb8489125a23542d981030b8210442068653096219140528dd518164f9c2bc89a30e0a1da44a0c2c711d124b606788a90b8216cc78386510cc616ee2658e08876f132c70542698396517a132c56b04d223a4132891707662444208840d019e268c0e4866710e2342c959897d132e4e6441d87411e4606b437a91b9014a18e4a49898a84d3268c0818265122e0ecc0cc89110b8216cc00b82c7076e24cc16783d506f2113c32988d5040615ac7ac8645105220cc3c48f01035a09a471743b7858e0f6c2d9801706be084c1fc844f0726080c19c86d1048909961de82df033e06642e08025125a21c47cf83dd1f024acc164899711aa459c13283b7015616ec2e088e9134619cc33383d70b062f54906902c9223258c4388941021224444c54941928222a44b1887101f6245c2fd89650aee259c0ea895a92cf005c01283c103623e0c0634911928224444544503881a104c2ba8502922303ec488496592c621c407d81d5036a0f044ad494192c621c4082892d839217ea488c40d0826368a457c3bd115d12468fd864310621eec248490b875e46b2482c3b51ede46e247fc82b237123ce94a910a916f3dc40d448af85a60d5c187489785a60d5c1ec8336911b0f748f8488786e64caa2f3cfb50b2d00d64438475006a256c2ae85e7081a104c0678893243a25348dc88330f8e3be44ad40358c3600d2404c0cf115d00d62f382df006a16cc2e28809256a259435886a31c2d202601a88088bcf00d430d8809006a186c47f90e5006a179a443c90b075e11d4208840d112e245c2ae80cf111a221c488857b0b2a1fb479186f50c7252dc3228905116e15dc06084b0912f186c23a8035081a104c4b580cf111a225c90e855d11e62594493c7ed1e4646e2485c90b019e00d430d889692170dd400b83c50242249c48586992456462c1cc81b521ca47fc2a081c503e64112493c2df08ea17ea485c88d006a15749ce88330f8e186c479d22712cd22361d780cf081e4254493893907a20fb4207909508261034446921d125a1e5c4858f23237223ca493c03512de250449348db86ea236a4b7c47512c700d44a3c61b12d5250601a8941128e0d1430d88fe928f15fc2ae83af281e47143ce4941819e0dd401a861b11b6225a493c61b12dd242e207909506ea223446dc121272123262bf91bc91871c2c2c7486190c211d44ad85770cbe224a430c4750b8216cc4a386510c861c147754845908a319406e8cbe908b037c06d8c688fff324406f8ce2894f036c06e8c6289270b147d6448b818e02bc6684475891617042d988450ca211d42dd86710ffe00d42498017004a15c42ce84a70cca3bc4321896308e232f406280df1a0d129e2b8861d1302230c45744938b1217042d988450ca211d42dd86710822104c0128555073a21844c08643260e1e4c2498c2b11b60b1425348618cca313a422c4750b8216ec33880350822104c2b784c512de19942c48c4f0aa911d682a901f081e103442284750ffe15bc81b861d10c2251c44988c387764b7a430c48b039e230c45748458b4e00d480f8703091615c44a081cf112d202606788968fff00d44648809128216ec2d9801f0b8a122c0ea81cf108a1624430889722e648642b890551eca1ffc1ce83f1036a070c92086b11fe25112464c8090b8216cc207840d08ee11cc26286511192251c32184a78b8216ec33889610cca3bc462d84a69193131424988c3891607541d786651a160254432449393020ebc24585670c8611fc8fd8793039e20c446d88af0f76124c7e748478c864742422c035039e16240a2889690130de42d985c50e0616241ee85a307f615b41de86b10dd1201e321864511851ffe1cb84a686630cc473547258b0e1492391c3dd223d1c3e0688d1e8d7b0e6c145467f87b630ca2f9c489083908be2c481458ae2168a01ac40d006a1c3c0a2867f047e39b20a2c145006a52a435e4145806a1af4120822f047208fc387840d0dae1b447328e5b1c5a390473d8e7d008201942f981448d7b1c9439184510d7a3b9a3efc3e32481) (ReplayFast.packedGroup 6 0x1d0479188ce97eb03ec3a082d697e313fc93684fa97df16243d04beb87a22fa60e583a90ad650f2000c80510063f8c33c8fef000242aa5f3c58920b2005c0e14be38e823c8c16b8f5d0de5017e019805f24ea42aa18fc31f063639125f0cd8f063a361a045c091011600aa5efc09b0096005a5eec1c5072206da5edd31324612f66039844897af37c427786b097ab15642c94bd389a615ec2874bd18b0e3fda00bc0171e592f3e00b8bda979b005c92f4bcb802e4d1a5e4c01726992f1e00b9302978b005c9bb4bc3802e32525dec01720852eee00b91e89773005c85b4bb7802e4fb25dac0171ead2ece00b90509763005c8ad499b802e4ce24c8c01726e9258600b92ce92ab005c956494d802e4672361c0170d8524e600b9256924b005c7e4491f802e3f2a47dc0172035172600b85c88057005c01548ef9fba16dc24348e380d2019c0e0481b80da206a45fc35d1ff9217e2ae857f24f117a67a589fb0392298a23ac56323950a06024842e810f0b1c3824065976e20a201ec281010e019423a803d0062304c61885d3117e310483688051fc6370c5f6908718a244040198bc1045230a2140c08700ca11d401e8c371faa00c460985d30dd6310487c906d05be217c40287a51fc60a04881927d09c21ac42f48647189922fe7ea8064810f019423a88bf08ea01947ea861d18825324a5d867d189e021c61448bf9faa5312032c4750c3a00f40188065049121e61a2940e869b4514292406588ea00f462a806510c2530c2098c3118362fb46e182eb0ea23f5c1a6831d0d9a314a1a6cc3106a20d340ea8c0680cb00c4609803d08ea530c30e85470aa230c460d885f0bfe1b942908c4100ca43e461b80491f4a061427f8bed2362370c626874b0cf2083c33e82970cee313a23acc4b185208fc23a485f98620bb462845cf8c8a190c550447598963154614803d08ea08ac2e786d7178d173e5da803117662ee437686eb072e0e741d0869905da0c340fd86d1179107ee00b86b3063a0ce447881fa88eb00c46098c4b1852315401e822b08ea173c3688c530da231441d0839d067200c41cb830d1862306c176831d1631173e62586d718a911d66258475298e31143f985530a9a151c2a88c0701be2f4223acc4b0c4e1bac30586ed08e912ce01884b3182230541778be689672fbc17682f117d50cbe53a8b33287e2e4a0fdc623213d00f601e885f1895061e036837d267500f66148c5503f621842e783f70db21b4c43c803d030e08ec5e041878bfe00c41cb805f08ae00cc22c8c53188230dc9428c4f030e0cbc107880d17c20a5c5fa806f05963f9c81841878eb23f8c7f7867d04ce49fc626403d802e17fc2a6839d0c3e20144018fe30cf212cc0e281c300de08ec5e3803d176203b40c38757177a4a1418a8bc50b7a17b44048bbb00a64ce2259c03309661c24449c2971fe921e61138c1a90c300c460945cf8db200c42e985cf182907ee6138c550a9a151c1fb81fa8be713842f9485f8dba3152426c6690cca2c4a404c669299d17b602087a51fc60a0435181f088eb405c7ee4413808a01a40c28096881b0e440da412f802e0a44146809b1e6d00d600b85ed24d5007e2858df8802f005c01a812e802f11d400b81db003d033e3e787b8803f033c00f812f081a104c4b0847510c2005c7a9921d0afe23ec4a684b58ab2249c2c740eb8b06134c2ac858f0fd63c743e986fd0df214341c480ea819f007c44980cf03a22132097c12f1099033e00f80cf112504be097801f10bd04be00f812f10c204bc00f855d1df21fac78e89610afe1634a5792bb0e0a22fc47184b5181e162c7b244b5803e25847e98955229a5124492412f8b8a007c43c88090aba0ebc77c87eb0fee1f4c38e84b51de60fbc1f688ef12720d0c1a583cb123e04bc1698213132251b49d88ffd027e266c359928a976f3c748b444978abe4a8c24b8410975f0ea41a583ea932f1b2443849818afe219646192ba90ab1c1493d45c58aba17061e886650e7916ce2ae859488230eb42fe43b7877606b2014c541260d007e01484750b8216cc1db801f0ca226042dd401f803e3c1c40443b7876e007c7838029003e408c20843b78cca00a423a8fd3076d00a64cb801f08ea005c2e281d71e0e21e423a80170afe219400f83bf0b8216cc3288643257a00a442a49a3877e0b247c0441188ea005c2ae880910fa10424cbc01f077e3e04164801e9303190c4c040298052113a440c57f257521f61eb94b08cbf0f6c1628f988823197c440401f803e104423a80170b8a033c43e898b8afa52ba2e2c1d70b89214616388a8881f0dbca13402583ae48d200fc3c110a20de4902801f004a035c2074851882211d400b83dd06f20fe416381d710a221e48c68854881f3f4c2078e151bf212dc68b438f85560e3a30dc3d72059104630d841108ea13324bec57f257922361de888c91ab3c8c1844655a2f20c22208c6550b8216cc208840d11aa194c9a14979819a48d21c7c38f21b5201e1e085a88cab17042d98655100e3b3a4bac26d1cdd25be1eb866f01a2458a499c3a3126525ae2b184d30212472a4b3c0310515213623a80168b8b197c426402987ba00a42e288e904b63b6c1d249658f8e34324b1c361089d256e1ea873c928f0f3c1f64941a902165a499c0310519245e892900f041924461bf91fa91d3)) (q (ReplayFast.packedGroup 6 0x31ec8b980c503c60ebc23481cf105a3e843cb8d7d11be23741a28bf8905b031423481cf0ad60ebc8b9837d0b7a171c41683cd07da46443cb86990e820b5c07d8197032208fc0a89444905b03140e783af1e1a24d2234c0c5075e0c8463d9173105a2ff47838fcd08d2237c4949033126911a6a2883af181a11a41f4834511ba40cc4804bfd875e222444183cd068a0fa43ca8f1d17f919ce2e185b51e0e0f1c32893b4864303141be85c30b6a078c3298c09286631a40e7858922e60c8447888b9111219140a28e5d1c5e1b5c1768e828643170c2da8653075e16f41908345259a246c46e88b30ce6199c3228e8086430f342e185bd03ca078c80a8e5d1c5638fc1f48c231cc21e5419092cd0f1219cc1358e5f11ae199c4584c6986fa3024a198c6583ca078c0008ddd1b9236dc6d286d70da237649328dda98130314416837d03ca078c1658c650492025401e807b075e079c0f4858922e60f8c61983a52482070c06683c9250e15c40d980a501c61cb43988f1d0f3611a41e883e918120d148ec88b898cb20b41658c65018a0ebc1be81e703d208fc31486d1032e00f463483e3074a0f240918c77181a11a648d8469126a0f341f44c7787a230341f491d911660d1445c4c6983ca07a477f4c6586fa31a411f8c6498d30df42da85c718ed031641688f718d20df463d88e1047a250c2b38643018a3f3c648c0a518fb45dc4ae423d91c2170c2de801d004615bc80f80d70cea131492380d10cd224f47ee8d2b12a10316447856b076a170c2da801503c6008c3288943018a02b411e8ce698f70b0c9664c69917645cc490864528262572416c37d0b6a171c381882d18d208fc63bc6e925061ac263ac64510f531a61be870318cb065c9578015004e15b42b8813a981b1e543cb8f1d1e4630348dc8c08981b24ac8f0898c98134e2448d4bfda71222aa5fccfa128692fde0f28015003a078c84b943297d722745f5898c922f16f400e8ff291970b3c7d5434183ca07a41f081610d920d02415d1b910562eba384c2ed26ad1ad642b943f1091176608381091105174e164828a8b3f13142cf446992ba0d1449a415782ae1412194c84123290b6e1d981cb28790a5629185250d6604fc194428385060d1c1a2885a8507215c1a488f6835f0f741d240e1802a009c0f481e3061a0c2c3578134801313142d3400183ca005400e81e903c6008c18b800106ce002434c81af07c20cdc070830d17920c441de80c3030a330c66280970bba1144663823f0596333c14b85ff122d03861f08283035e01ec000829505b603843978fb311661ad446e42db86ce0a0c0f481e5035e4a5c00a801d012e0b6ca1984711b9d0b6e45982c711ee0eac160cf0d12350a560f281e7019a034446e93f505810a0e00a802303c600041b38009052a030c1418699018e0b6c20192c5010e4b32201c4c520a90b6e1f08699003a008c06b930720b2153416d870525890a5666182ed19910a0e0d78367052908460618cc8835f00241b3800103c60794121824903d20c5c31481af05960f7c82783390a4237946e08df903c60a0c3ac8fe31b5e100c64041af83ca00540f4802307b20ce43689171078206ba004c3e10011082e00a80230186438c06340098416000400a8023001206be0618ccc801307941b381e9066e0ce400085b5002a079c00e85c700460c5c36790b304222eec1d286b10aea06bc0d980c7052a07940f18e110012370214ac1e503d2005400e9297012d00262ff84e108a2107c2348009052911a66ef8da921ce350a0d7c1af199908460f28015003a078c0118547072e2fdc5fc8c09036a4c5c2e985ff030a122404b845104223e9ca5f846317f9082e6ec8023002a0d9c00e800119a6030c5e48c0d05b637b416581e31b6630342e185b503ce07a41ef83a50ca606bc7118d4905d61914459403992ba46344704001800217642e185b503c6194c1b3926080030d9c1f0820b03ca17646dc81e31b4e170c2da81e9062e0ce419b80390e9619e41418de10a42194c000403980723fbc38485dd1bce1b3c6f6420b83c617646d381e51b72170c2da81e9062e0a5c1ef904f0672082c3ac8fe303de194c6f4420b850608341058de10bfe001c2908de708d231ea2eccc63068607940f492970bb1230604a933e8bb331941a181e5002a00740f18317109e176404b88c1049202146418c7518ee07bc3a58679050631f4927844c8bb30d0c0f281e927ca31944658c69000322c422885c30b7a07940f183170c52235c33986671c4236c46e28e1d0bb217fc000861e98d30d0c16386292865232e35988bb0d92235c90a88ca98cb318c3228e1298c7170c2da865298bb2404351897085b70f641e08f7a857b029415e8fb110c50af642480ab109d00d61ef825b057a0f1c1d282d905b600d405a80bb0055315605780ad14650ab615687ec98a7039c39a8594989f0af49fe899a988b006400780c4987b073c2b480ad284930ee8a586b0986f158c3b24c3387c64162617c581184f10e42604c2587c62f9a610c4eb01f64afa032c0652371305e1e08571226e305c0da4955838a36344aa4c1f8af62f52428c37910a1307626e815b0a4d3066010801b1791300623f8c0121b1305ea518bdf257130561d791a907d9304e2bf85591f8646e201ac25b056e3de401a828a98230eb445b841097ff) (q (ReplayFast.packedGroup 6 0x11aa2f6c3d10bd921260f481e301f6041c18986af131917b61d681e903c615ac4599321182111ae013801d07ca031c235816301c20e442f647579166460460845ed8b12070a235c1e506ba11ac19e446188c221240ea83af1e1a22aa230c5ed08c20f942de85c703c61d5c45280c706ea162444186cd27c2490436548838b8616d42d1856f113219443218eea8eaf17b444484610eae22742b183cd075e076c415d27107d91d5e35983cd075e0f940f1938f018e220c452834507d21e5478e88c9115511862f6888908c20f940f1938f018e22941d783cd11060d141f4855d0f3a1f1c0ed8ef888c317b444483af0b7a16d42e3889d0ac622ac23086990d621bcc1ba88291e3a453445087570dae42cc04a8151248e0c542944757915611842da85c70d620dd437385ed11120ebc44e85630d321bcc4148f1d229a22842da85c70d620dd416f8165002a18a4219815128a61d5a230c89d0bda2224230882b11060dd4371482b879a0d144824461913a17b444483cd08c20d0c1ba8905110511861f28461018e1c12230c5ed03d2078c18693e107864904230480d83b60fb22f6c1e503d25162230c889114222742b185ed08c220a22f6cc750ea5118678e914d11550c7e2da81e5002a00740f481e3004611840b2837d28664bf431485ed05be4e3c219875717924f841888185066e2034a53831e901b005401180c3111220ac9c588b88eaf07940f186d70d9e391c7188e631d12399c18e85df008243f22f6c1fb08c20df4a1980c70bda1d5c40645ed8da217b2406c1fb018e11841be943325fa07944068185067a0c7c49781db18c920360fd80c708c20df4a1986290e0a203242bc88303a6244a415c1cf1111203642b86e28eaf1b5c2f6cddd03b6040a230c46106e62fda230c1e5002a007401381e311fa20ac5fb8ddd1b6e37646d286d30dba17746ed82471ba6025c2289269100a200c2f686791b9620342308d7f0eae3732436c55d24e120ae0fd80c703aa21b21c2c82b070a3e72483c2cf1f3921b60ed886c91fb2fdc36c8e7e91bb15749ce48b3a7a60faa43dc3ad21624582384ccb91b4205a46b845d981f6521a0d7c5d9035e219a2ecc5d90e12241a42bc1e3202a522447e8d7b1c610a0e14188f112420d2c42c431f90ae0c7c5f08d88863f0c8c18f8e3e90af398418f8d8e8fff1574a2741fb87ba0de40fd839707f107ee1bc83f9074e0ef41e081fb11660ffc43d81e30e06234446b81d10afe15ac190900283f719140fd85c30b6a194c6ea41fb9ef60f0400a802301860ef40628c630ffe39bc0fd885706f250ca42bc471245a133a0fdc1e51c86078c71785c3002a00742e381e908da025c1bb8e5d07fe50cc36b8e8305da1b440fd8ee890a7079c0f483bf074919663518d6e857b0b3c81441af90ae043442440c5818a031c2da85c70cb21ac446e81af10ae219c351856306f24bf416382c910a6213c128864523b60af49ef48dd8e06005400e8379258a025a0d7c0c5018e06bc2da85c70cb21ac400a802702721c0c1bc83ff0dd208fc3f3c7e7193205d463647e78fce05cc6ac471f8e3e05b40b98d3c8e3f31b40b38c708cb3031c252c589229506be01380c5002a031c0d783c10266129438185c30b6a171c2c48c3b2296168c2b7865911ba215c4248867021a1c7a46ec8dd120e2274082871e835f031c0f381e91252151c0d74929818e245e38192ae894b031c3818bf9018e1c0c1df81e703c6169c48b82c9276a129414549178b8616d40f381e3283a1944149471f9a8e35243518c5d0c962312384c105113911ae0f2801d004e07a49f2816284eb20c441a876b0e3a09d41c383e885830e5c0da40c7818a170c2da80230b12031c160846b03aa237c4ae857108061944431870927ea121c2b38643106619942c2847f18b6316438f878a88d7215c42d88750752073c4248403193e218a160c0c5018e0b0442d8875039e212482a84c91e0e476442742c1818a005400e80970d6a031c2e185b503aa237c47b895d127a15c482a83b5010a0b04859861d25be250c78393f50ca622ec332864519750b064ae83430da61b641b3892127360b3c4a88f9d12922f4448b915e818f162435a85bd003a11ac2d080c7007a30342648fdd058213548868c08858311ac06380c5002a007404b8bfd0b6a009c2e381e30d6204e44948f49036a02941d3905b019a0394160873118d61e6c3f3808507de24f2606c0c50b1200540f3801d004e008c9fa8c0c818f162435a80c5002a079c00e802700464fd40638c0d981a058c1f08001260e0b0c6274c0d8b120074011909b03860f8c06b40c788d61624063446b8ada15c449440c78b42131423580c722be302436c86d708ce42ca063c0c5002a009c011813912523d240da83c7018d30268af86cd17a111ae2d084c50b6a005448b846d08d610d45e886d321652ff642b885b288221d2431c94303aa218a35ac6b517f316242b89149018a005401385c7227e169409c8f4909be06d41cb83c717d71d342aa46b5818a1ad4416c8df105a216a46fc1d50392223a35ac589227e0314013801502661ad446f85d91a950b0616088f69253009c062801502661ad446e88df92922fac48348dd8bb2351235ac0c50d6a219a416c1cf10911c2647b9443128511a66da8def05d61c22190c7411e461c4478a40c58642) (ReplayFast.packedGroup 6 0x3861eb855d2961008e1df9206800320040008023035e038438280c5018e223c1b988fc81c306bc00088010b8616d41e38f070ca203844a1864318163dec1e5828281c3200400080230e0a3c1c1e381af03d2078c1d780e1060603141f692e106e61e5c1868f230d3247ec8c8856312e1082e321856707a230520d7c023000220040d781cf08c23c1c38281cf08c20754062921910c6190c1a041af800220042e185b501c223840d78f070ca2250c4c686430ace32420d7c80101c22384424882d047a223c2b589430c8602b463e40e185860002011c0011002170c2de85b50b8e07a410580e1018e06bc00e83e312ba19c444e866518c22f1a00ec5c30b7a19d4470801d00460bc406b91ba81c3040c42480e1035f0b0c0d782f11c5106be2e185bd0ce903860f18db5181e07946e385bd0b6a171c0f484611106219c7bd827b178e0a1466a80e11c4a07bc23481af0e960d0c1e6867907de08343cd85ff0c024622105c8010002170c2da83c71e0e194411781030416076c441886726e5082e08189430c86317c40d8f7a8003200416585ed1162000410588bb0c8a20aa105c297002a079c00e80231056191435a820b109e07544338c0f177520ae2da85c30ca6317c35a801503ce007401183e31775000645888010b6a170c32981030aba22e41d781db00023894322882a917322ec1dc86451e4e19944ae48b190020b2c45880869057234445c855d03b620aa458c5ed0ae2079400a801d03c6008c0628373078a2f2410593170dae092420180968bdb200416580150046030c2f68087018e22ec447864501563d64418876b0fea0e1c14148a191764b4444745ed91420ebc06385ec914316d42e186531176223c32280ab1a0917b62da85c30ca6040c42480011c4a33543228c750bda22ea400c8a107ea0b1c1df83c10b6a170c32980150046030c00e80d720b6040c2ae88011762191463a88b103a221f25d8cd391a0a036c71248a187ba3dec2a682c71141082e1e28121041647fa4c6c1e703c60f1c14949878aea247c79441fd83fa2f124c1c0d501a600ac5db947892eb092c02382448f531ea40e1496188a244923aac09d093a1d52371c6e329121ba24a8c013001e058a49ad2591f6a24d2331c5670c86198c37a4949a93250da49ec97519bd24d60e692a090a30f6c428418788ce061a499c347273524be2a4913082af0da40ab492b8b16307248dc0131831244e0e59160921b0eb4a594637872e24ca030c1e500c10b9e326863684db0ec4173425784da095a14cc29d053107b60ef81ec9203363499948f7a1ca2ec2478c5851e2d23ae89092b091af0f145e548cf8b024d82462c3b9258522ce1eb93a891570d744b048a587ae3cca3e4c3711a111de61e7852d0a6212fc3bc87c907024b92281c5030b252276062884891130294060841b111d220e14b85c30b7a19d43348e2890cf220c1f1886691074fd470a487592ae0dcc06248678cca23aa429c85303f5206e1f1881a8bdb157c2f6882b879a20aa42cc55f10af0eb49ee48499aa6076c917481b92ba25f4470448b81a2122a400c8d7247622aa2f6c889015622e2235c3b325190d068e8887486070f441e788ea86034e0c9be42f191c2199c4ae4283a39e2572108cd151b7e0a7470541af877615749a282f12321038607088f683271a8434e85aa81c30384063846110ae244c0c981af0fd61fdc78e871d068224342bd83e1123607940f491bd08221acc1a18338835f064c95083411219064e2af83ad07ca23c41e681af06860a0c8c883ed268a1a643cb879d01f61d0479187c7032608420d7c3ad281e1e5c3ce87c7035e24042b98bff04234a8448641af875a2004a074193919e15042de81510326140440d918681c3118407081af03a6171448d41af83a650fc108855f03a606bc4338ef705b61d041e687ed12564a841a089828423074ca1f81e503d20df41088345060108460e9943f075a07940f48211281e0c0694b892a8423074c1d681e306421e5a070c0c708c2244c4c381cf287d031e230821103960f94063830108d603841e181e30606220c46b430388c22274108c3e5018e0c0423580e10786084423081cf0ad622941e6924f10b10c06235821108c20f94063835d060621641e681cf06860eb4459869906010c0e235821108c2072c1f280c706860c0434c830326ae17b4424430187ca031c1ae83008bb31a642ec43018ad60d0c0f381e3125e0c0449a8929079a235c60a9425078618e49c2430186860f442f6841110f60f0c1808797290e3c8c7ac88c4925f15ac42c8875079a17b41e188a4925346fc7ac47578ad60eb41f68757232111ae490821108c20f94063837524820e442354921839e118247ec3c308d52296a42884e9143008c983489986b24cc2108c89904211d5e34c879717ea0c42108c3e5018e08441a1875701c20f0c230887511ae22760e592d08eaf08442308899039e45cc1a183e5018e24d41e6856b290a1d5c235489988c208441a181cf07ca031c0f1888391061a6418880fb05ae1d043cb8206910715ac9af446b83d2078c18684f9061508462308211039e11aa3abc3c311ad11ae1f280c706ea3792108c3e5018e11842de80150b8e008c23586cb06ba03841e181cf0eae235c05582108eaf0f94063846103c60f441d6856b0ead11ae1f280c706e6)))) (q (q (ReplayFast.packedGroup 6 0xca43ab840b080e254c2b4885d12be160c8b98923127f0f5435d850d0e2e485a433c13f019a4a222b4c7570652254c2b48891033212442b28107080a102c27587cb081216043c647d5881610242c1878c8ad31244202840b0ad2219c3ea87cd124b158c275486786521d5c4a9895f0b06102c203850f027e050c2c488668ad315c4248875701f6042495f88f8892315a43ab849112bd15a62528568913f102c20389908ad3263c248c5690eae227c4a588910eae4b8447c8589124a21741f8922509220e4482d809b128a070c3c0831e924b1624194875712a6160c2058407081224cc49183e10386416409f80cd2489227e2b487030b12171c89f889e91bf159c4b847b18b8e228a2b4c7b10b120ca4381914b255e26142b785830ad225ca433c4f512451ec6194875712a6160c063893f0332102c204856b0eca261c3d8892322e6116c42e45618b0625c2067c561091e033c27545698ad2237a248c6430922219c4488fcd1179237e202840b08120664056892490cf101420485672346475a194c99b0b0e0ca42b885a1018e1322261c0a5091d0ca64cd832912fe124445643298b0e266c46f83290712219a194c6650b0a101c204888306521f0c1e58f770985266e2c387571336493c491895f07aa219a4cdc56f240525c6205840712e11766791874105ae17647a2496d83ca00ac21484fc91db00f42aa47afa486145a3abc89b018e1d5c2c488ed10ee24dc4b6924f07c226642c087ae91db1d5c063887712da0754042834911da45aa3abc5891b56212c0638409113625fc49b896d079a0ebc3ab891d068a24141f4898f0f2a266c7dd8999119e23b606680d1186623b23abc3cd21ca0dd445681cf25a21d5c0f988d88f5f102c203840908b61ebc7dd87d309764ecc2874bb5888e11242d6800f0861205e21890b48d4b205c352499ba48e054484484d513352ece30a83149307102c20489828c030f1c7e780b5036a02ec3004bb1885e10b400790f4965b101420591b90d464032503c4c920a9278e83f899b8a4a1b1418a49919106446a22dc405080e116a4c6c04900da025a4c3c40b0812160c8ac914c8653102c2048585065124861d6943c90f70ebc81a47dd839621ea063c7dd1136031c262897f10961f7247bc571078e3f3c32881b490970ebc2b3884a818f031c47b87dd039e4db247bc0c720ae23da3c5c2d32761031e3c580c691370f44433d1950f8a25323c5c56d203d031e4c3878b018e1f742c383af1242212e20284090c8646923c5d0550fba0ebc45688a30b121e2c4259173111623848a68f6311351e2e45685830fba0754621878a8887107c433869925ba523c31c84431b01261e2b585670ac625cc201889e930745a42c2915892e3220c3ea850e92bb475c32588310f7612524abc7d50f9a13aa3eec7dd206e1f744af895720aa22424abc585033215ac4aac8830f8625362c284070812250e33284b88b4b16242b885a48fbb1314202840708121f744af894d12891f7620584070812250c4bf85c70b0a199444d84b9033215ac3ee4943880a101c20492b9128603342b480ad091e1ed43df8fbb0e9212ec2c0858513324acc10a81c910ed25362b386430cca1614246903d0971250e2e389430cca22b24a1c405080e102495c80cd0ace190c25e903d091924e63329162924b441c247492191c2226a48fc56711fb190c60a459f8ade167a47bc97f09230eec20280ad092123862b78fd091bf15ac2b3889a91af190c93948d18d324fca3c5c40b081214fc38e820686531e2c19448bb8b16461a45cc3bd20251de606883cf03b615f43bc8d0f1df20e048ef87ea91630a0c0e348ab97562a24a1f8b46914312648328ffa913b206c447cfb508d522268b488430e3a3bca441c40908161d9243ac3bb28d1219e2b993571e8a03ec4198e272175218e8dc8475106614d43e38bd490b70ebc7b9939c90a70b0c89c484f8b120d040e14849894217aa416c3d9058e413c9108213073e1acc9b782b89057179c954481b8ab64a8a408c3ab27b9200607e8b308d873b142858d9e8337066c41846b5901e204478e8f2326a119d67c791948ce719cc33a89af021a281a33ac105021229ba339ca4b13c6041c59640018002261a338c001130519460008bde811700040454601800230922f6c00117cd00d600080348b9300044aa45c78002305a097c001025d005e00080168b8700045e745bd80022f3202ac00100a916d600088d68b530004624446980022ef2230c00117710d060008bb6863f00045da430380022eca178c00111ed0a0e000899a84f700044c8420d800222aa0fdc0010d85079e000893883cb000449241e38002247a0d7c00112990316000911c80c700042e4402b800200aa01cc063211500762a081c2802b0ea49ee4001800206bc00e4001803a000433980c51176031400a8038804f0f5c79c40158002079400a81e7004e0f8c15b8c4f019a197438a41af800219cc18f40c78ae24202062c0010ce607ea00ec001003a03145fd83dd10a5031600e80c50e0a00046ee40c5818e0314447800103ce078c0d7942f1ed63c3c4a1863911110076490801d06f2248400e800103f60efc2d4401d800207940f188df245e216c4ab8589041a091412180c5047a1b5c966801c847b4f8490f8310841b48bc43a41e98ad609a20d7c0c71141) (ReplayFast.packedGroup 6 0x24541a387d512622624378c4d524b909ae063858b04d603ec378895925660f742b0886f0386262409f84910e7605fa378c3d104d603ec2c580c7075e0fac3ca87970f323c743e6833309222624091886f02fe04fc8a1908889231014205892484d7031c13582f59312158c596849084d7162c063826b0ac22562135c4d50aea031c1e88f2927b61a6492e8915075e24c41f5885b059e1e5c29988c70ec61dec791899d05ea1bc413588d28f7302948f545918ca2070a274d3491f61123606784bb133216444bf80c713421574202840b08121234052848f0f721edc3dd87cf0fda20c4287895f07821f2c4c784eb09d203ec34c86a3123a0dbc188830f07320fe413f91d711b1123606389a1091a03ec0d89019078e257c46c81db0ff9123606389a10aba101420584090c8612343dc87bb0f9e20c4275898f0f961d4c4af4591819e266425d87c127b6247426a80c713421f2c4af81db24ba24dc1a2857d0b211f2e2c585608f8315dc06389a10aba1014205898f0f961a8c48e87c1105e1f3c610411b89ba056c08d90c48f97263c06389a10aba101420584e90f9e20bc3e0c0c713420c2478388d8897722b406788a3129a1c6441f924f23c2222a203c4070812116e2be84ba819f033c45680cf101a22441ee845b0f96031c453840710ce1f0444586b306f6053c924833d067601e41c990db055621fc61f8982901b1f2c06380cf114e22b4406879d03b61f1c951480d819e1f2c06388a708b622b41e887c110ce1acc445814f06d20f8487f8885075220323e5c0cf018e1574453450f83b6165a067c45b0f96033c287884b0af6231c202840911be25142c78d190fda22f43db83c72426123a46fc57b116b102c20489089097143c063897b10962562433c5830816101c49f450f819e231c063840508124064052850f12f6123c06392b51312101420587b50f723c743e784e90d321a8c48a89a1115e4534498450f819e406495a88c70a1e431c2a0840708121d5c1ee88670389143e2bd80a5080a102c203840912e6123c3da87d30a1e04fc3ab40cf918e101420480fb024622d446f80a5019e15ec47284c312e52396067857b118e2392067c0c71312033c4bd48b58242048c06388b5024603ec463840b081215ec481894b1213076c2e449038af62396202840b214d237e090812311be25cc3ea890291bf048409180c711be22d645a898891bf3ebc2a0857b018e0f740e1813f11be132c62148c7818e15742b3897a916b1f5448a489f880a10244ae4883863e1d5a3e5c45b0f9621de09183f10f0221da3e5c8830af615dc3e590e51e0e1e0448488c7076a227c4a590c71f5e045405b831f10e2263c8c688e4913f1574205840903b643641c48d0e8f97220c2ae857b0aee1014205840708123c1c8728781113e1f543e588f8913f1574205840903b616cc59690d90fee22d41c4871d261d22560ed93228f97431c7d780fb016e13ac18f87cb213a3eec06684ba9107031c8728781122a1f544c4812307e221de9128393016e4d8c18f802b07224a7c0df487187c60a0c0df47d58ac62cb222dc0c708b621bc2ae87d48fb315ec2c747d590ee031c437857b018e21bc20384090cca19ec25c47c18af6102c2039147113e1c5c1c492168b2315741d7859088b7116c2bd855d03ae1ec620584090b93301486c459188161024281838921b1130e2c787c1091d116e22d80c7114e262426189a08ad3078c84944c78e0a040a261c0c725c224542638959126624c41a583d109863c1c46985830816101c0ea92a7242a1e5435987d30a1e04fc8c6887111cd131e26185751f5e431c05b81e3098e1f6438c894c898f160c063840b080e143c286813f02861acc84e893100e20d8c19e44c3818e4b8448a8575080a10244bd8567098e130c4ac8faf014a123c3da8c350fa9131e063897b0ace4b8448a85830aea101420584070812130c4ac8faf014a123c3da87d30faa143c6028c43187e05b42c884c68987159c063840508120f440ea87fd175e234c3cb8f050f6e130a2b0c3c107ba172222dc0c70816101c2b085830ad2229c44a85631286248c2a0888303aa25641ee81c3027e143c4b887d90f621ecc22d89689287031c2b185830a0e101420584071246220c0ea8959218e03ec27587cb0fa61f5428787b1027e42745ec8c3e9247031c202840b180a03f43ea89150f96042427548958ac222542b18583080a102c3ea89710f9613ac0b38df2919f0d049434895880a30d2441c4050816101c0b6817312ae143a3d8cc3f0b23118c5df45698ab215842c18405081616443d887d512e21f2c2b447b1880a30d462184070f62117c61f47b18b2215842ac85830a0e10142058407187e429c0b3913517e516462b085590b0616443f58c050fa91d5e1ee801d218d158606389a103ae15822b4c16709d5158606389a10af6158c2058407165a158460f891d0d661fac3e9850f027e050c49b83e106ba43fa2b0c40b080e451c7db8c1e89232454194c0c701f9033e202840b0812033a063c0c7065226642b48491080e102495c88672945031e2488757018e06642b28569294604fc2b040c78eae160c44180c7112a15a420487b125721f640668719119d220e2e385688f6315a420584070a1e04fca5147578ad20ca43d88491080e10240cc85650b0a220c3e189428ad3)) (q (ReplayFast.packedGroup 6 0x3d1459380fb088523360e4942e8f6b190c2b391d30f6a1eec78e883112224652463c2c90f61120613284810b8e30cc2c483e3038623dc55e80cd20c22e2a45ec3c50f81120613285c715f6171c24088ada6ca2af2240c5c70ae23c1c7828b7d014a159c3219177171509961328481098d17062b5916484db0ebc1e783e70f2e52143228251256e14cc136448184ca17042408a01075e076c3bc89d90afa52bca5b94691392283c31c872784b61c9a437cd7d040e2c4a240c48110de143e18488330f8e143a437c4810b8221bc1d781d70aba1714187857d0b2e343c3fb83cd0e3a22f41f7820d114f0d2c5a2486f90de1de454a48a38b2e0d2c9ea486f90de3c1c3bc8b0690df075c2ae86430b8a30543d6c3cf162512062e0826503ae12044378abd0b2e1fac78e8b8b04b615f48ca837f28d252dc31c8b7d0e4f0b0c96946038cda1be430184b88c0f0a0ca0844818afa075c0cf8afb01a2165c3f587f11f761cc4437930901ce00bc04286690ee2460c25f84c10c0e12043d6872701651de633487788b830994200855d0b8228041d793dd143921fe3f687f70e2251c22e0c2650b81215e9ac878f02c517062ae84010e0a21fc6078857115a229c45184090fda1fdc3a0871d24b23bcc45e878f0b822d1245ec5c116d922b643f855d14d22af49268b8b115a199492c895b164e1e3c5a748578aba229c45a88bd10ae2c4a45ecd7d0f3a1f1c20448b5971621f457d48ad8aba48da453c55d14d2170454348a38776157455e93dd15ad21762be8590855b0724968426584ca286c5d682ad10ba227e4288a8490bb0f742b583bb03924b4407e8ad516860efc12d82c522ca1d2441a86f50c723de4474828d009a0e940f582cd285a0d1c5b5867122710ab613283dd16220f5c1568667231a2b54783939f17410b5669d87c522d10ab650d8a850ad6072407e8b43033a4592132c26505aa28742bf82ad136a199426189c91e0e0e0c507902f13d1130e1dc9062855b15740e892d10b2a0ab44e442d584ca214416a430f93162b5a16ac2d5058a0efc0eb830f03ae3e4c3f68408861f0e0c162825b077e15741ee8a8714a215fc3328ef9076a52dca34895b0fd629e431c8a5d1e3a3de447483631f0a02e405f83a50d660d0416c885d06790b5643f81d70aba0f745178ad7285e15fc204882b159221d43f68acf0c721d04791925925260b5c7a28aa5014a03ec34c83bd06de130c088830f156210a41cf82d512b60b1c32e8c4e91373ec43f29025016e0d04438488ba4762b3a433c0a528751f5623e84be8ee3165c06887eb0ee20a82132c55d04ca276450e83d70afe21f433392bd03a21f5432289b5141e3c1c4e4426590ce222c1328f0711362d145d183b5109a342a44dc1d70afe03845728b0711230ed4a5b426583ae15744488a87168a099420448918afe16543f6874110fa290492c8ae49117075c2ae8885931621a243fc1d7295e15fc9688a8690cf075c2ae886710de21a4783887f10fa2c1c321948290ff075c5d18643109a2502437c1d71315219e0eb886710de10243f687411e464a4c16b8f4524e6029407d86990c724c32437c1d70aba4b44434cad710fa2a52433c1d70aba290443e8a8690bb086c015485b9f261fb2425c2d3230920365588b1b16be2d9435191da84a70b4c12947d58afe47f23e8c66f04d51f2e1f18c330386051c14147c18ae244dc0da804b0f7109be1e8826e82570f1489b8571257e04ac3dc931511d6426a3dcc3e1109e026c82c47b787aa469a3d8c3d906be22a239dc3d11e164aea35cc70322a915d607985748b9321c405b831e8b230f3c687457580ea058a221c69926190e0e16290f0819f131422140c7819e031c2af81990afa0e0c06781d1018d130e35788ae89771b143608062892b0efc8ba40c7819e15ac06389a1019e06644aa80c70b0a2682248c3dd0b161644391448d811e1ae4044802a888b03448b541c78b16079c0e3440b8d5e4c7a204c1d70b2d101e05b80bd005510161be8ef48707102c20490d886530fc41c8924085eb162c97084d50aea0bd479481b509fa06cc3558391072e10945eb81c3013a079a17ac58b09aa047409682f524b6079c015844511750bd62c584d50aea07040e28bdd03ce0e74854426b84a2009a067c0cf0976123413582f506520e0c2ae857f080a217439180cd0b1e1fac7dd8406880b15fc45a43838aba15fc2058409256649041c883f112121574202840912961f5447c91ff21ca029426189448653075c2ae857f0f610bd62bf82f512ee0ca448787d5076a2614a5b838303ae21a21c1c55d1f9a0e0c91243298afe0bd44bb832925c226142ae8405081212542c787ed0f6e1f3424787b9092112560ed89528707029444f88cc865315fc17a89770aba102c20490d9070652da17ac55d0816102417a886903ae172217ad0e5121e1f5443b898484d71234063826b11362562135c0c709761234067899504d60bd4959886e85eb031c202840903aa25641e082f511a6162c39183dd0ac2070c4c48563065206d480c8577014a25744bd43298ac6031c202840901f619442488fb10fa225ec3dd864b015e125217ac0c703aa2564063858b0e460f742b081c31312056c78388c7018e10245968915133e0a0c4b788e684d7031c4ca826b10de0bd406392b50f4509ae063826b0652) (q (ReplayFast.packedGroup 6 0xfbc30182ef0f1e2d123c8c2cd019e1e4409542cd898e22bc16647ad87a21eb2457c1db10da21ba456c3c71af11d4e1e08752914f19248e7489f95ae1e4c5d147e386f647fc7a9812128451e465c481d114d22e243f18abd0f22130a3f1cb890aba3c1c13d8b7d164e190c1da8f270f2319945c545bb82560b343c88b110b762a143f1905f15a9222e7ac8885a0e61fd22ddcb110b762b548c68bac8b772c440678f07174216ec5a183b520662eb23c8c1d10f221f8c51781d1148219144be8a868fc7268c06747918f221f8a3a9cdab0ea64922441c4071f611f8e06787e310d315dc7d88781218e02dc08a831f2326101a3f1c657099619dc42686491dad1f86321897c8f23033c78385bb256a1e445838b9b17462cdc44087a79f0e46e23c8c84d0f220b548178ae48f232c4c068884e8b77110c8ff8121016a220a166c12b17122bec0e88a69115a3c1c5be864312fa2e2a095c12b059a033c2dd853d15aa4b4444f4761801a1f8a2ddc0cf0a7a16ec352855d06f63be43f687411e461d841dd924b25260b5c9398f45014a03ec31c86990f222a94a1f83211116419c08847918aba3be43f58f1d115e0c3c8f08ab08ec315f4a578a2e8d4b15dc7d88781218e02dc08a8661863e21c229ec3bf09030b147c042cd8a7a0b3409541e1801a0782166cb89059a262c55e42cd971215740678f0714d20b341ba8b270afa3be4a1f88750fda2e0c31c87411e464a4c16b8f45014a03ec3d342cd9e0e29a45c4855d0e0a2e2c92685950fda1d04791929305ae3d1405380fb0d320b3459391b917064b543718b74859b15742ca87ed1e463d143f58f1d10ea18ec31f87f707760664133894f052e08341e18b4f230a0f544ad82cd0dfa1e443308687090114f60958b7d171250bc53480cf099615f435294b704f60ed4593427d8e823c6a105c53d224d04ae105827d025512063b087e084fb033c13e84808ff318e4a1d448181fa2d0c588837b175a199c33b8deb22d2463441d8ad50e223c1c542427d8aba19dc4268ef91bae1fb43a0848104fa492c164886889031574783888484fb1204543427984f209f41d2478d83e6092436b83108ea7150498a46bf8d7e02bc0568a2e8d7f2b240558a788d4b195c3248e088b77195c2dd86498c861914564420b8996082a240ca8510fa2902105c6770415110e08f80bb2031082e4268e0a82572e242ae88b4819f099406784430256283c10581cf136a3c1c4e48a1d231a276420dcc33019a4182105c0cf08864db450e412b8256073c4da8793139218044ec82d5143904ae3fe89c902562764300942f136904ae2b383cf11f9033e132812b019e120422181d50836082c32487950f2e3c743a092d709c519260ea8207055a2a1a105c58905e21e8461980cd01a60754105879b0e621e5c79180e5014a15a41d78645122a158c3a9441b95ae0f448e381d5040d04ae067844304ca075432483d1025624242b58f0308362b22324cba30ffa2b5a095c12b03aa082c3cb8f23075e47ec7868ba284170fbc10388a68327058c47580ed104d033e13284430902082c3248f07075e064c0ea856b04d2033c1e8820d1689033e2b58269075e0fb43cb874112260ebc48a80cf007a1e3c7868b44832707540c9468b8ff22a1a324c44304ca12041058603075e07541f687970e821e5478e83e31e0e138c4898603075e0fb43cb8f231e8a1a643a082d701f616242b78915019e00f4a0589008c070f441e68b6c89c74e24543441b8b0a15ac16d819903aa24340568c3d08fe1cfc3a2874908360d2478e8fbb0f1a1eec41a86490c0646f4345848f1e8a1afc27186a4841709942408601088607541058903a6da240a300c5710c01082e53c820b150d1206240844307ca0b2c0ea8677109a375a240c481088609940ea83af121e3c34589490f9e0e243c2b583cf03aa0ebc6be8c1523221e5c3cd86390d321d0439893b712260b5c05280fb1222033c48acf0d1751244698681d5079e248459780d10551243e0ea83af03273c3454340c7818e064a085c0c7021507b606381ec8fc3031c3f047e3818e1f8a2d5c0c70b551c1e0638706801b031c006490994f21ff4517448188860f9413284810cae0b2c0ea83af10de1e5c79191fb25f22b2247cc3c70f8112060ea83af09023c3448144818902290453c88e781a22226334884e89030f1c3e0884d03aa0ebc6858b0716be22245d1444384ca110c50084810e064ae40669155143a41844e444818886099450085c70e0626d42c4888d229627a433b884d142a04dc66e44438902110c47388f904c9240ea178ba291f307242c48703111a44fc09b8d4b020a041c59e48e784ca162495c80cd150e199438a8a2f0d720efc2c283dd14824c1c9a492bd013e18e4472c2c90521237e53c92b9019a2a1c46cc665119b161423f918312721f0c1bf93cc90af199c427c6431a161a041c0837f1e5d110e132848114d223345be81c908860ab455e8b8b11b216241f181c3027e41640698bef039215ac5ba803d010a215c593810522ca05ec3a48347106a2d3c939884f058618e4a0348d9819e2e0c954943f0e7e2c9c78e820d23c22d3a221ca69119a2df40e48afb17160f5c1568abd01a2473c49c88d30c7211f4052844291a73bf494944438ade07242b584af098a2dd404280e70e5e1d04791916505ae) (ReplayFast.packedGroup 6 0x4342453c8a71c3d25ce7da821480cb01943d14823904621024b8cbd51f6a4aa24b4c3c31ebd25962c6939692bf13542918077211125764938ef892b31e5c4a34957a7e613e4a0248a788a6380a362d42b0d8a229a4aac57f2801254e6a884e71cc9253e0a8858b13c5253631c887492971c14707404d809a40724a2c42508ed250e0248f5a91970d14465489f913e02e4015493f8752164214ec29d1b8124de1e381b49263025c63f49258142121a0abd0951faa055a3c5c35d0f15248e2be85028f4716343d149218a8643da327c39f258d1936327864d00c5227e44f802a923b096c161828a922b1334255928f095d24460688afe8f1b0dcc3c6462f8c5e165a487c03121d124361e883d728cd222605a8888921323f44fc834513d9241e0fa8056920b3fec02284768c4b1884312806291630f8c458490389b6149a47ec34906962c7a431c10910c5237e2cb873501d122d64778554915f0ed437946358c6a0b9a453c4d508c212ec2138edc913f23ec7b448898176079a426c25b0586213243cc3d513dd21be1b38242909b0f1c7004155875221e20a5c15502951a4e05a86928d6b156435a4847886e14a240dc06d288d20365bd91b916451ede06680248f230e6c6c688fa8ea7162c1f181c50386056c14146b58ab62e7a089c02b02261b4c35a414b829600aa35ac02b0116486a17fcfbb0d6901962c5924f0ea60f1c783806507c6096c0e281c301a6079c05d899f03623c14028854705260e9489d912e80cb075c3a9879100ca1c8c06692b31e0e27744448a1280cb075c3c887530afe162c1ee81c302b6363439192b3078e493c032899f11f64d247d790190a8e0e9417f90310c724af43db89d080cb4acc783806513ca1f844e740658e4603349598f07249e0ed403289d113aa0f5432188f080cb162c2b092b31e0e01943f08a0c900702d405185451e091f8e1a389068f231e440eb81db13a61d4c78389fd05aa28123d6c2d513f91e463c887528f5301cc0154791915a491c0a8858b06fa4e440ca8c67022a0254015809b1e0a150c29291450a4d1d4e927858b0b1a1d4c1f1825b248207140e1840101a60efc16281e7070607440eb89ab137226a41ea8665076a342c8e789b10c723caa3a9d03f0ea51c4e38985aa8ea740840a881db03a229b451c857f06fa065404a88810ea621044b28a668ea705442c59187228a4222152c66f054a45a2386c6b30e8d1c1e00d800f027103be01080ef22291bbe69a80dd19651afe38388028aeb15d415b4693817600aa26fd411068103d634980f509bd1ad62be80d10cd2460a345c3df23c9185e30b86ca8cdb074410a8fb510350bee1f1825b078e22b4335887105060c7c17d81c48cd7051c08a87a88cc30ecc0d546498b6242f2301c56f0b36131447642e98092065a095c63926f5033e09580cf0ade245c174429f8cce094414f882889af027c26b8554819f0ba409586030e06033c1bd819f0dde0efc06486bf0cae1924682460382560ba420d85c711bd106e2b7891685d3033c09582e9083619840e783af0b120f8c8b981c50c0603341f687970f361d0439882d701ce03ec03d8fa88cc319841d7858907c645cc0e281c30c060334069831f0f022a1c47891d90c723c8451746618cc2073c48146618cc22a1c4238a788cc316241f181c5019a45cc30183af0c02227c32488f088372e2c330841b14d20eec2b586651f163c9c55e86390ade16241f19173038a070c5a780cd01a60c7c1ea8939017e11f4258804900a63ea220dcf0708362af2330d173169e0f545be847f0b120f8c0e280cd127117261dd856b0c864c948fd45bb87224d22174c12b019e0ba42dd85c9039e0ebc5438a410cce342c53c917314ba16243d688e10cee1a2c538883b107e210c068858522c619d479187750e321c7415084c10a62401418d84570de60df41a28d9f1cf232cc34c8a51082608cc18845c98b7621bc3cd88130f2a3c743cb87ad05d2033c79187410cee213434586831bae1a0494982d71e8a18741658639014a03ec34c837d261a37ac37287110d663e145a245bb85d204ac0678afb171629a433383bb1a162df42dd9173169e162457d8b8b07ae199c4708b750cee03448b485850cea20fc39887750e3222cc260837d08ae3a6c0718cb3063606846cf84131ad916ee57d8b8b0cce138e33b8e1485d304ac0678207059619dc4268e7884f71ad434042078ae23c1c0d780190036407c0a684c901160df40ca412b819e081c1f285bb025609ec5428bad0cca0dec7c5844f15a904ae10383e50b7604ac06781d104f60ba454342ef824e0642174c53d145e0b3633284c284f7033c10383e50b761a9495a83db0a7a227c3a987e3114e0e1c1ea880c840f0bbc3c882cd019e2eb41e88207039e2a1413d8ad50f262e84872878116860ba44828ba707e248941c980b726c61982174d0e516860d145e18b6a84f722b413d8fcd16862e9c482834516d619c4924420787a2264c1d7829701fa081c5a187950f2e161478e87411e461bfc8dc866d0cd62e9c2718a85033215ac781929305ae3d1405382e9018e1c343c444e39f9a0fc49128ad507261ff49b18ba10f021722187c8710a92045486142ef859a1e440ed855d075e1c1460793dd1df2383c18787eb0fda1fdc265857d1e3a1d04791871d1e0e343c27182d711ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159e2e489a687f7129438180cf0dee160c2e383dd111a159c321876f0f823e5c1df9155134e45c41fd87bf139e27441a1810d23551bde38185c7111a159c3218a19137227b405686a30dee3e54674487ba2aa1f0632b80c9174e34123dfcbbb13ad1dbe1da83bb13510e3623f85670c9602bc97991090f7e0e343b788c48d7b073c4d2468989aa15b42c487a11866034c3a981e326d615a213aca1107fa09d434489fd039e26c42b886011f9e0f1c0da87c113aa02d405d8a7913e617b41cc8a13075e4e244b7883b108614c4791871d0de60fa434c8343068a442c4f24689942209d435e8a050ace190c2e4868913591af61fe8a1104ea21ec47b83e30d7923de2c49059038623dc5df83d10cca4164066916c8d0b16049114663875e198a13aca1104ea2ab44fe427584ea271432291d1142509d63218bbd075e47ec41888130ed61cc432192110d7a30cc06686850c3a02bc9e8827501c607ac1a1807b04920aac12646bd8c861af25dfc1cf13712ef64e691d11381267e2c5899e9423284426385c9136e239c42889da9777159c321885701b645da5dcc9d10d7627625dbc3df04260d9c0fd944c975f0eec5f146118c22111a5d6d24f13a12ea606886771a3525ee95e852d22ed22a61a289aa8c232f6430847fd935a27fc08689e08c2318447ea82ba8d7b274c8e889dc87fb1ff41fe8a110c861af432b89cb1baa484416389da8d7b0ff450887fd175203f44f583b5143e1af4162903313b51af607e89eb288620bc3be88291e3a0efc2b3917513ee453450d86bd017625ea35ec2cf076a0efc0d88f1901f6285c351919b05f20d0c0f586bd11512ea61fe8a11285e26da1fec7fd07fa195c5d48703259627125d4c7fd07fa195c38192fe974f02bc05689a487fb1c0c1fe4a77815a03344694a038f2627f23feca771406287c5028a13075e47ec41a871d1afa277430087fd1399280e53b936d140627f42b38643155a1a262b886011e0a1a244e94aad8f26270253bca77142650bc4dc4a77a6da27f4a1789ac949b191451547618ec229340848a768ec304140838b34887b10f421f87608a5f15fc1ea86bb155a14bc94d4ba38cca1a02556d14d02862ab2425c35d10952e860a186bb1ec12e6e351947297171abc3744b8983ae16342658e0496fb02942b44b6d9e46510a5b5c8fd07dd2d961d583a915512d7e169835903e60c2c9f5910a92cf0f0c12d89671ea90bfe17f87ea8c3f1afc30f46e196f218a43704b4f85a60d74885484d909a19c44294b45901604e2436c3dd059221b25a1c2c907f12cf63f6874125252c1e9318fd8955b1aec8db45f78cee17da148c291051e0e7c12e81f506820cea436c37911511d9632192e28a1311fc3328f85232a12e428483890ec9175e35d80ea83b3175c33d81d913fa019428789c483b3175c58381d900ca0ebc9278aad069221b4a074aad8a1e2ab2583c67b0bae01940eb8b06966f0f343ee4b0793162ae233dc5d70cf601944e2858b1f1203348308a128cf7075c2eb867b142615fc03294af138919ee03285d70cf6262c566467b8cf6175c428857f0aba16543f687410fd63c7403294af160e1e2c8f08aac965f48ec5664b07960e28aa2ebc5d70b1619ec1f181c5019a1e4c9278065137e11fc4e683d512712cb60578cca964f076c4e045d783ae175a4cbc161132d2bee8f08aaa905b0d7c4164ac980a2091a33fc669098519ee564867b15f619fc0eb89d495f719ec56481d7142519fe33d8ac900ca075c8c689c48cf72b2457d867b03ae277233dc67f0e4603342bf855b0cca19ec8c14afb8cfe2c9c39180cd10ae019457d4b2783ae2b2258dc1d113512c4e0e889b8962307444d24afba422273237cc57f11861be2564c5d715922bec5854b07a2ca2a82564c58d09962b2257dc5d7160e1574332895b15f52c1e2bf867f07ae19bc37f883f0e3221f42988723019a12fa57dd24f15d9175e03286570bad2b5e0689234959319dc3348e0a853b345c14e8e14930702b40578a2092e3199433489dc839b07344b8482b839a20aa44ec1d111390e161a58384921f1f9c4c14307860e243a327c3c30c9d22e61ec88b8957b0744a17498d80ca033a231c4631319214e12d885291330f7c44c492f8aa224ba14ac3d505290c861dd83208bdf17bc5eb4ab187762ffa13ac3ab04e92a560e78bda950f073c781449783a6125a53cc3cf079a2bb252ec3cf07a22c2a4f1c34913c529462af855b147929068eb8aaa86270c4c31c92c88c5f02143174a15878609f24f4c3cf261d278e1d6940e9343041c592499f83ce070a4cdc1e7038119fe032867f03ae076c4e089fd2422274a33fc0650b1a0b2c8084637958248445c0424b848a092c02380968a4f1b4c29343538cca256a13ecf2304f90cb609b8d4a84fb463c13e421d84b6087431b832c83030d4c0c0421b85da355a01ac2c50cfe086c01a404d858a096c1df804c9333086c33f417182e236624cad37b1db9264e26a84fd1326025a051c25d014513f6024804509f9264e034806d230d264616483bf0b161c8c6c681c302b6336447d812e851b128c147404d89260134146495392a639ea31bc6eb0c9a18da4c7c19721ae11da4c4c0d11149261e8828522930b01c4033824a930741f4640497f8b5a4352032d03f00c925ee05a85c290070974401497789aa) (ReplayFast.packedGroup 6 0x1f82077c55d10fa2cca05bc0370a0618dc1bc8037016e1dc45e186770fc203bc112821108a212b4049829d048a122c2fc84731f823efc2c586c905c6058492e86e520ba4224914937a8bf3114401b841f026e38e47688e931d9a358c2fc90e6891711b42cb87eb0fda3c743a08f230e1620ac09582d7091603ec7e3470ba2d2295214ec2291b5e384470a8de5053a17e4a2a90e702663512256c249121e04dc20f847700f23f040b08fbe842315743b88bc30cee1634266870b0b2e1fb4791897d0f5a0844122806b012e4cec02484ad0c721bd493983b914450846114821092fb09247038c7f1faa115c6fb4225816e00dc3b88bc301de157433b87e112fa243c03d8233008e089415f86e50d6646bca3d8aa9275a29524bed067026e494c8968edc8917293c2458aa28f5b3364a4e40ef806e1dc42c68629099a381205bc0370a0618dc1bc8503006e18dc1e0867b0fc23ec43f280b70aee431c46780cf01de201c3d68249215a427403a80ed0682058a467c8cf11b74f1484e47e1971227943f089ec81df419c01883c107ba3ec42bb87e52692431c10182bf0a9216bc07784fb02711eb62c6861d0c52188c26684470f5a27b41eb866f0ce91eb638584391d791dc60eb8b1a8e172f6c599463796562f6c4f044e78ff249ca205d2f520050dae3f68c1e82574a4c93980a502550c464c589a48537027c015422188fa50ea0f6c67f15a505f661b87ec806f140c0be836b0e16268c0e8863707ba4acc067857b1efe0ef41ba855f081648e42ca8ad30fda0eec43a874110961f6c0d4863b0c7e2ad434d80fb020206ac34c803709ce0c442028e33014e0a6c110843303da36ea385c17d0a061c2c1b5816524762b04032924d03a2157c2ca87f110261cc43f58fbb12224c243348c53098202a434194d30d011c2e1b5863783a203821b5c36b2566033c0908637134615742bd8655146518de95983f1819e45a438583f088174e3c1198f4287e315ec2ae858e82430db47a990e5024247fc0c6854128423e221b5c36b14da0fc4032892d14d2295c8a6883f0e32102c69d8a64881724b452b914d107e1c6435d866f01a203ac6178a670816298a1f8d18d144d0dae1ba90e5031a18dc46d924d21ca0dd40c688db019e048495f85411b560dac1e283f121ca4de42c7436b8fd61fb478e8f23229a29045a5417d86d6140c0be42658c7225f20bec26502fa26b450287ad1e0e46344e0417d97b62e241328a6d03ae05f403286e193162b020bec58d0e0a15740eb80cf249a489ca5787eb0fda1fbc56087d30f9a0ccc4ce92db01f62e1c27684d30d3213ac5a78b5302863d845e9817d02fe1acc22a83430dc109963b882650afe21962ae88648ecb12c42a4934884cb0ef42c689b90aba1d943ec82648ecb1fb43f88f2310260c244e68f070eca284a3b8cbdb17120ef43b8806517ae4d94519477197121dc47d880a503ae2b5a3b8c0cf0af60dbc0eb855d244e1fac3f88fbb0e6203443348715184e039c3b88a3314ea01ec10282c91a810996132867b97ae19ea1abc3dd06ae2f7e81d923c97b7075c0704bd78aee431c24881b697ab154c98d4bbda29a27ba4b9c30913810dae281836b1712157c0e880e11df225cc509436b83a2157c77c87f110261fb479187410fd63eec068857d06d60eec94986f50c7e19a40548c53097f130440a868286d707442af8ef90fe21cc43f68f230e821fac7dd80e101a2122c2be858d177a26343349235097e2504052847d0c7250ec1b54bbd83a2157c1dd81cd11a60b5c37a86f305522b4c05280fb0c721a64562841f0221285604280e886d74a843f68741033e4aa45de8b8705920dac50a4bcf8d5e2d3a5e6d14d13a12f2e4c589ba9793262c54949c98c72217a058c0b11391069e1d581a684bb09747b44bc58cfe28ca5e1c0e113d92efe66c9044977b2b4c96b8a8291bb0344399450383b6140a3bcc6bb25351646519914d1449140e28185910ef21714574459186ea2ef4496818d075e15744c6857b1a2216542c883cd0fda28dc3a08f231dee237407d8699110d2bce2af83ad1a2124b61e1837507c20b4c49681ff04be07ea0c6c12123fe4afc05d80b50a820c7c0e094290319140e0ed85030ef217144ee4503875e15749ee8779177a2634281929d0fda3c8c46e869915e62d3c5744bbd8b1a0f949eb45038af60f341d7855d0692140a5d0c57315612ab64fb8a1f0d76286a1d8c2cf07621e5c556877b289525b62b9896c955b1e543cb87891e465032170c56b290909c6128864504e20b8412b912285cb18e47ff4271a3e60b949fc827081f30e4c07c4a79993637a40b98d5a9423014c21847d791ee1f5c39549b19b7a070a4cdc95120f12646007813291ef160c5d048f185b204648cb48c58b16266a43dc87b02f205bc639487b993a05b46c847c1a79647823dfc4d517e1098e1318f9a8f0f065437bc07f0dc916ae4a792468acf11fc34243fd8f0e16aa1fdc3d11e7509d608b8196824b014c00b4117822e0494015404d87fa284413a92b9019a0fec92783dd0b8e159c4d889f314260f541dd906111e2271431c804d1321159e95c80cd0b8e1bdc381864310ae21ec2b346f78b8e17244dc43fb894a0fec0678a0d0dee160c2e389b10e0622344f291b9105220cc78e8f01257633a44ea80ab22aa271237bc3fb1425)) (q (ReplayFast.packedGroup 6 0x3ac08d8a2d15060d949598a6707a24c3c3ca879d1e3a3eec3e388c90d661f840a883e30196033477c8531108e116a1b2c0eb150628b453f836514ce1f8408d859707ba1fac78e914d14b6053c92491e7071d0d960758a7f150628b408b8a4f02360f443ff930f14b61e5478e88c90fc2053c359836481d7046c2ac848d10fa2524420857f004a0f8c44288810bae053c924838f0d6603ac0674885822e4acc91d8a9c8baf045c2eb923b1549175e2bf81172472175c54d4881822e48e454e487d891a046c2f188418ab2045ca4c9437254a2aa2246c48d004a156408d895c8fb31f64536482b879e0f44522436586ca4882246c7df019e15642be811b0b261fb479187eb1e3a1234415438f86c20e3c19e448da492034c0a7848d1e8d20ae08b91b91005208e536914d14ad200e52a914d148d1ffe8a68f0902a91f868c68a3e8fb3289c8c68a388d8f0d141fd4509a2d2142451e411b8aba074408d467f8cca1be2319c57f0969046e08d8a83145a0c26332862e82370c2495980cf06120f7408b857b0c6649241b0814f0b1e1fac78e867f01d61acc19e833b0726436c8b482ab023519fe25a8a548c670c24959863286131c2c2bf858f0fda3c8c0ed8309144d046e08d80248a0719fc560411b8afa12d451f41178aba1b1c08b84eb02362e2459381db1405046e81092e105be0094281811b01aa48f406781db03ae28144f785d713fd1dc68f08b488c6f2bec5604117822e43948ff8f530a820dd416f802507c618dc0e2411789d60b7c01283e32482045c319470b83a2076c53646c785be103c012469583ae2c4a31bd08502a518ce0678633019e0c2441987c70fb118ce2bd88c30c2d18be1dc90528c2f07442c845f98c4a1b922f1c57f0bb70f4457944eda476295a13ac69926b5054e06980d504e9045e169814f06b6054c92480d3022e0642130c1c504c24102043c24d0492021c2764575812a18a40ca86f7266d060e98e8182853b0f3449140b183b20a7405889b48a0715dc32d85b4873f0e7c1d244eb89d6386a276c6170dcd13ae16f80250b1a103c38244b7937e45344e644ad977a2812245c665170d07e60fc86c6873f0e7c2ba435586aa4ffa0e3c2611ed1046e1f1811b24660a0ca0881c688e715ec461939888a316c42d686ca883318cc329440b8c520932204d4af13810d762b98ab1292d0c0e128888506110a765c48a0e8537178c37242919712280213ec55f0ab228fa0bed4af151900dea578a98804b009401b850302fa2b749598ae50af609f451a855f03a20dec57485950fd61fb478e8741229a0b5c56d80fb28ed09f601b8503004a05f456e827d1e0e110c5708ae9019a236213ec503006e00940be8a8b04fa48ec51a427d806e140c012817d053a2b720bec17d04fa4acc0678121052224b414d855d0af607442ca87eb0fda3c743a08303229a08545764303957a2c2a14dc121052224b451e8a37148a190ca0942918522020213ec17d15ee156c57f837504fa0194496818d019e2bac4868a390d76074494d427d951e2bfc2bf817d1a322bda0bec17d04fa268c148d2b3019e0ef40e8855f0af648e42ca8a990fda208c425914d151909f687289a301010896a2a829a82fb0dd48728a3903a2157c0be898d0af6102a0bed23b151d020652282cd1441009601b8025139e2e2401b8025139e075c11283dd15d215fc2ae94af0b2a2a2c3f687f1077e3c1c4c687410f6628d4a55852f10ea1f6c16b929315c62b6c31c869901f602941b192d502222b7c20a808508ba19f416486f90d660a42012c225006e163401281d9171227644ee89d50af6156c55e89a725c2275c33b84cb0cca163c269847f188e05f2012c3bd004a27742ae857f0102269c0e892d10b2a26ec3f587ed131a3c744258bcc81030ef433d8303019e2ee42284025804a075c1b783bd0102263420487ed0f9a0d74164827c86bb075c522852f0aba28dc5a786af16be28fa040c1d706ae165c3f6884b0fd61fb478e874124962a648f08a8c804b075c24483bd25c23c1c2bb867b019e2f248638fb10af6156460f84d301f602943f587ed0fe213b401288df0fa61f3440980cd010a0204275909d0bb6106409f87a51ec22f4c4029269096e1a0a1abc98b1441089601b850315ba274c57f8b890afe075c1ab80cf0a5e165c57587ed06ba089451c923925ea2a3a112c1d706ae033c2cb87ed1e461f342978aeb078a49bc57c855916be08921abc57f00ca52bc547430386ae0c0a228d2e101d6275a10cc219117d08961ae82d307c215742bf8a8f226648e43ff885f14721a6431c83c50aee49bc48d91b317aa2be407d84d309d610542588bdf080d02de46d8194806f02dc1128503006e01944d18b2b249a2204228884114921f1c2af81d10b29110e2218803063e4272228cf0705aa2c8a171c69505b9089605b8225256600dc067857b053a0b8c0e88a23231a2952171c2110abe48e443e8aa8853b0f742c683c110d2195c2e7829d0a82431c7d793150996470c3068d2d1c12061406e8ca8853b0f740e1858d09964d247048cf12032037c0c28ca8844b00dc2818b2b231a2a72110c63904410846a578a2281df4124383860c816f00dc05b8211131a1f843b88bc30aba489c3f587ed1e3a1d04791870b05ae4aa47a280fb0d3203840688b4125aa18bc07742119e0e) (q (ReplayFast.packedGroup 6 0x49e1328081019e032c19481270afa086c519412784ca020406780cb065248ec09342658196020406782618ae6162c0a884d50a4a422436286ed0906146210dc55f022e2b3455481d1038f223c2ca41bd8222419c19040dd8aba15ec37182750b1d031639880e28103032c2c68081018a4ad432b87050996383c76c81db01ba063e3218ab881bb191476c40c581021634265857b022e03742ae837b0cae03140e885951bc638243f687110b9d031604080dd0196049c1bd81bd018a053c6d592490a921504066818f20c228ac42b8a20837b049c193914d10763c8c46a94431455049e519879314f90376040858d099603242bd80dd03a248e466580ad165e216455c40dd8102163426580c901ba049c0ed894a831f065427e8118824f29945138647015e19946788b0719e50376064870b14662cb453e4081819621dc0404087a95e28ca040c0870102157c06585730b1a3be43f68b3d1e462ebc05292730a9e1fe2043c1d1010303740438081031e053c065858d06d2049c08c93d6831f29845128fe914ad021e04380dd86f6032c040858d024e03140a7924902320334187855d20c2260451040c594c20b3451240878102032c2c681db14ae1f640a78369024e0462040c3170196045c2c6808706f6049c06280dd057e020420f80950c5209247df84768103037404383dd018a4d04012858d01960dec09380810abe15cc08b84cd038e063c84e819120ba4efa0c7c37b024e0afc2668e39007a1aac1d9831f031e02940d682eb1d25063e2b9818f095606f427740dd818a009404383dd26821634065837b024e0c5c08b821b213a070c0ca945520ba15242a6806712da50ec76e809f0c923a8493382dd074a3a5c1fa80dc84370314012808707ba4d042c680cb06f6049c040855f063e09947c0839704364b5407d81c703a251f210dc3b30abe15cc08b858d099a39cc71c81c704c206f404d89150436359c70681a119e909962c680cb010e0dec093831f07ba03149a08025010215cc132841f0aea1d9427d426587660f742af83170ae6045c2c6803d099a39cc74b83f5038e09840de84d684c307142a490a31dba03ec21381ad014a063a0e3c55f0af61d0480183170e7e1d2478e88351eb2185a062c58d0196021c1bd81270102157c2bd8119028e0c7c14181c7014a522a043c0810b1a1c1404382cb0189021e06583e3010e06fc06a80d303ca181a043c1170196021c1e4858d062e09841be812681bb16349a081c3037e152482e8edd2876128473640c583a23772043c58d0e0a51ac1be89650dc64c12040c0cb0b1a0c9c0438081018a0f741bd9341178a049c8a6883b1e4609940e2854906aa427434c831f2146061406e43558aba22ba132c58d20ba0994a1d40dd8ae616340e2854909f60374213818fa87610647b440c585961f641a283a90d8e1c2c8d0408781960c9c18b8507022e16340c7837b024e0464043845b057e031208cc87102320642062c3e30b1a051c9438283038a1524a0184cd1c720b1c6a782eb1cb1021e2c680cb031e0dec09383e3064e0c5c2b98507022e06540cb814d028e0c7c14181c7090a07142a480dd0d4e0afc062835509521334314808686ab0b1c1aa40dd822e3b7483384a31c72175c1768d23192e03746f145d79c1a32b406e8d2e824f00440078127085216f423484cd008642fa0c7c0cb062e045c0c783c90bae098443881190c0f0df40c8426187c6051c18f82830d2209822ebc11701960f2435583e30ae616340088013001e049c214896d0d22153c846865309521014266418f81960c5c283838d031e116e22d887102321364851445b87c6051c9438283214615240e2418f81960e3422d88710232063a22dc0cb071a0f8c19382cf022e04fc0a3831f0506071c0e2837d0a923b7483384a31c72116c814870b1bc5116e1768ed2871b049c2148500864f045c52a941514450c3e5e28a4483db13542d541b387521b1a065c0cb03660c3c19381ed15261e4c582432795a62e7c9088b0e83db0b548c68ac6819707b406581b3061e21a419381db08b6157440841ed83660c3c0f68b0e864f2be48c68aba83670c3c06580f90fbe033c08b855d064e0e341da81b30bae15f42ca81db0c0e18cc8a68b6d107518ce3c98aae8c0f03e45bd85db87823e7a2ebc7eb0fda3c74791914d0dea2d743258aae871b2a8c3c98b34864f2b4c3c98b9e861f175c1c6857f0ab212d42ed41b39b56053c1b4830f0a82047c19381b28bb715fc08b858f0fe2204c2e78ba28baf032c1c680f90c66009207cc78101f2051c303831e81f30f8c43881c3022a19ac2a480f8871b175c2ed838d25661f7c5c08ac124222bfa1c6c5d7071a033a2edc11716ca176c06792410fbe0f2c01281db11fe0fb22edc5d7071b134c2bd84b5022e2aa41c68b3a8baf032c08b857d0bae1a942be85da8d4b1a9425a8b2a8baf15f43c085d7061e176e25a80248baf156425a811716ca225458f430f9b56053c187448d87522c3c3638aee871f1e9c8a6411ba95e28b2075c927183d032e08d92b3019603ac1b285e3091906a6a2a8cd90276064208dc38f019603ac08d848d06ca157c08b923b1df22b3c55187eb0fda0ecc78e8741229a06a455780fb029e0d840c8448da4762aea1c7c38f019d116e0708a92871f15ec06580eb0bb60d9691d8ad28197) (ReplayFast.packedGroup 6 0x4bdc4f240e186ce19c426f922081bb022c06e8f071316273206ec08b09d61e744f6408b806e0bec0404037804a022c28180e1006e157401283b50b2e1fb479186f30d321fac78e808b10c628fc52280dd07ba2e242c6867706ae19947c291e1131a019417386b3146e1a5c1b185f9099a28ec21c84491d7d03be34c8bf0806f037411080cf004a022c01b893317120f7427485791e0e03840be808b01ba2e2401282df02ca03bc1e090250aee3ebc20380a512f248f201bc08b01ba2e241ee84e90af23c1c070803681bb19dc2c68855011603840128aff069612a2045c0e10116032c4ec80dd0442269c2af89dd0cca256c5d640dd804a038404584d701972634040408b8712032c2bd80e1004a163433b808b13ba269c06e86650abe0ecc371895b0b2a27441b187ed0e823c8c38886f328fa3a5434c80fb25aa1332045c38901960f742bd80250b1a0b3413e837b08d64d04045855f0b2a1fb43a08f230cc20294273408b86f6020433b80e1004a1634332855d076a51a4705895b0c72133451b86c90b7a0524045446b81c215ec012858d14a2132c2d98de30fd61fb478e8fbb0e22142213ec0cb07ba0e2416686770af60384012827d06f6165436d87ed0cca1c446f542cd8af60384012858d148a0b342af85950fda1d04330846b014a2c2c9a0894d28750e26070858d0cee0e243328e0b09963c1c3244389819615ec070858d13ba4ad43488b0f0d6a132c58584d31801032e1c480e10a72032c4d385e313a5032e29c85c50a720e240654539871215ec070802515fe181c522438981c200941c4868509af135c4ee4425864e2be21c4c0e1004a0e24212869109af51044e944258712163426585f6871315ec070802513ba2bfc58780811e0e0ea42ac8c1f1a1e2c2c1c487ea859b03840128b0f06d6291206ec0e1004a269c1b589d681971634166842501c21c1401283b50afe28e42ae859510ea1fac3f686391e3a1d04065914d0d560372212c0e114a21092166c0e104fa15fc01285950fda1d0416681c78afe071a212c57f01c200942ca87ed0e8219ec0e3c3d10d8d038607081c687d72dec44e8a6686cb053c8574221a566135a0e3c025038e218c1da822107d626340678365084a140e2f39258884b15745c485970fda1fc40688f230e620aa437988d114e90d961b28a8287d7218c49a83eb150508860e38b8904423ec40528ad6844300941da855d0442263442e85028443071c0128863084a0ed42ae8b890b1a15ec913893f0fd624442818fbb22ae51a40608220884b2e1c1e7850f15a6344c4c643eb971216342bd859701a219a43f5923512823eec05286390ca503be1ee857707823ec486387e501dd071e39a84251372071c4c6923b1399071e2bd8425038e1cd44dc83eb140a0094a1f8a19076a15742c685950fda1d04791871105ae1bcc07d869925aa0de499743eb838e10940128735137250fc50c85730aba0f3c2d883eb0a7216521f5c025076a0b7c26a8ab10f2e497448483ea884b02044d18025084a0ed43e344258e6a00942128a6c838f00941da855d0e6a19d40e380cf0af6156c42e87808ab7268c040436b86d650da0e3c55b0cea26e45098539038d156e2af855b14f91e0653693670abe48dc3304735804a15741da87810d0a1e9c39a87c78aba217239aca051f62029477c873526111e9e3c08685004a1e7633a8a130a7222423c0c0250f021a4450c80eb2372287441a84d70e3a28144f48f0713991e060128675019e1d962bd80eb11222e7a385c55f0ab22a0a371cb89004a275444e89a68db700940758a3e8d8f0ea468844bf879a16c2212c3b50aba1094040898d0af6163425f85730d8d12fe040898d0af6224425f8af6884b02044c6857b084a12fe2cb80d10cd251a43f587f111a6314c31f8fbb102602a425f46078aba181a364c25d013650e2363cef928d21fb431c8741175e19842a788668d570da457546a78af603aca5789c68d0b3f34040438988fe0e2434246a5971222444fe46919e0e02021b5c74106d5032e51c8af50abe51f4330841f01f60294065467b94720ecc985467583b20194040466b8102270491c89ac822f020408b898b1379194ea1d86690fa919260408bca8c6747bc55c45398af615fc50e418183023be2105c0d104a2082c29c46178ffa04244d04449889244d403981be821304140848a668a7712ac5a642cd859a28e225cc53b0971181e43f8594861326ec18489dc884b0094a1f8af883cb079423484250db625122ebc90d15fe0f4c5a941d383a616c61d987ed25da1fda1adcb8715f2215c5bd425386b6094a148c1d9052115d638f8d4489db158c8d542758ab609d226bc3c10cf509e60188278896b16c45db41cb8396278a255c563173512a60ed93d8893f0f045eb445b8aba0132171c02515cd03de07b82e284bb02e412e4419893e228209cc90502710fd6332867486ab19a45224329927a38e2045c08b1e6a00aa193c57d09690c866708e76861f393475588211b2506e61c981b885bb2e1ca1f8b2a859b0094a1b8af88293052447842bfa372296a13ac57d0b1d0996832813a824f292c9258a9e81974dec7e340818102086c0658081019e162c0a890890652049c13a855d0d661b24132427581960204067832903a2076c3ef87d884cb255494d83d509da2aaa10dd2b3019d)))) (q (q (ReplayFast.packedGroup 6 0x8444c685950fd63c7440185c514920efc16290db13522e24080c11d0cbe197438686f881d7178c59240dd8bc62c5a058c0150116163448c8b4114aa1c2c9688aa9131a15ec95084d310ea08743ed87eb0fda18fc31d8b2b0e0a1a6434d87d30e8212a49db82d7068602a40538101087a45fc286408786d2046200ac015010e0374075857f0236157c2c987eb0fda3c743a09259025a08740be80cf174202c20bed24b096d04b62bf855f0b261fb43a092590fd63c740458711092e19ac256898c823703ac2bf8015010e03740458037023615741da885f0b2618e43f687411e461bcc34c812d131a033c05884d50ae63ca476e8bf120ce014c0998021018605f41ea929b0d6650aa0beca25058e0c82096c015010e03ac2ae83b50afe164c3f68f230de61a643f887310fd63c7442f811b01ba022c8a689ab025a23542c8412d971218e401b83db0116096c1df88e9074a03dc09693f114b104b631c80370926029450a411b8afe03740458037076a15742c987eb0fda1fdc78e8f230e3a1bcc34c811b1046033c14884d50ea610a476e411b8116074c2fe40eb802a021c06e812d0236157c10e80eb019e0d740ec411b81ba022c4dc8a61068e0ed408d855d1712022c91381430fda1fbc0c08f23066629d437992ef02fd04b600a808701ba05f42af81b9131a033c37081d909aa24242b98baf152a1e5c09689cc837324d495089f9097e28120bec08b076a26e4536834b0aba05f206ec0cb01ba4a843f6871106fa379206ec0dd02ab02041df8481006d037606e80cb0af6022c2ae85930fd63c740e3882281bb032c2bd8081011600dc530855d0b261fac3fb8f1d0e3a055429e8822810f005404587a301ba021c2af83b306c606e42bf85930fda1d0479192590cc251f405280fb043a217c7a28ba70c721a6491c81bd138906e600a87a301ba021c10e80eb0371087601b827d1319021e00a808703731bc406740878f4603741da8015010e06e42ae857f0b261fb4791821d171215cc37986990fd61f4c78e857f006e022c3a3882d0d6604fc28884d117e10876045831083730d8c2278036823b0efc162821d089d021e0458087023726344c58a32810f0d8c04580370af6113c04340dd81ba1e8a08cc14f05de0462075c57b126a48e44e64015806e157400a80eb0afe164c3f587ed0fee3c743a0871d02360ecc0dc92590cc250dc8a680a513ea020442f87110c7210442498b4c8237022c2ae80eb0afe164c3f68f230fd63c7400a82bf229a2634609811a802b022c2ae803701d615fc2c987ed0fee1d0438e801507664964330947d286e029408e885f0e224b5c31c8411138e124c3fe411d81ba1574075857f0b261fb400a871106d2045e2c687051d390056045855d01d6047400a81370afe164c3f68f23022e00dc6098a67076a217c37986390d320d8c259811b053b0f7c12d83bf09260e9405f80b905b20a0c4cc802a823b157401b8081023a0f4439e865d28910476040808b006e304c4b18a6681d703ac08e80cb053a15ec30382dc823b03ac08e857d03710a7607580370102032c13ec2c5077e216c95040eb81162a0c43180eb019626e20e9c34b115106e64c680cb0abe164c3f6874124b250dc91c89c682fb022c14e8a60823b24d41b58a18822f022c01b8675269e033c2bd85930fd61fb478e8f230eca453408e8081022e0f4439e865d2892074c15f4117806e19d40678765023a020429e8116823b19d40678b89011603ac4d9889d1419045e33a80cf0eca022c07583ea81632e2404580cb131a02c206ec03712c60202045c08b0b8a06e2045c1b90afe0374275808b131a033c110827c811705f40458b89006e04742cb87ef06660b1c08b411d811606e4297857f01ba13ac58b811d04fb52bc54e411d82fa06e404585970fd63c7401b8b8902921634060899d0ece04741a088b1232a152c1bf89c9287506e606e808b09d62e24783898b155105f60dc85c502f906e60be80370116037427584a911fa21342878aa882fb022c275803707c62e242bb816502fa0f048638fb10fca02948248979037d05f604584eb01ba00dc1f1817d0afe52bc54e898d0a5e213458b417d971215dc0b28b2b0782431c0db87e5014a41243db81be8293034ca0840dd8116228c06e412d89d62daa08bc3c10aee431c40387e5204a03ec1a1937110e1037613e80dc81c350147a093f281bb03742bf808b006e2e241da885f0c7215742c981170e4e1fac78e80e1295e18da070c55d01162e2401b867f0d66038208bc0dd0afe15742c987ed0f9a0ed442f86390116218c2758b8902ca00dca578abb131a0f1c12d80c1133a0a4c499853b00a200c41ef8b4481c30f7c2bb821301c24b9c05e812d0371037613e80dd131a1b8206ec55d01162e242bd86551e0e2b02045c149022e03742bf808b0aba52bc1a989be8293045c06e808b09d626340a489df0aba0f543bc4149931a03740458f070afe116c2ca87eb1e3a453444889f2822f03742e2817d022e022c06e857f02fa10240a48037059a0f0444d42cd811603742bf817d08120b3411080ce859b022c353817d9e0e052606e857f011613ac22d85950fda3c8c0a4808b08b603742bf85950fda3c8c0be897304fb214401b417d811613ac01b827d02fa278213ec037011603742bf86a502fb0b143d84149838e) (ReplayFast.packedGroup 6 0xcee00a8aa6864f005459c4321802a27aa188c015167d0c2600a8b28860700545a342ff802a21aa17dc01514350bbe00a89f685bb005450f42cd802a26da15fc01514110aa600a8ab2853b00545654291802a2b42144c015146109f600a8a6a84eb00545444251802a29ca110c01514f5087600a8a52843700545404211802a2c220edc0151485076600a8ba483af005458a41d3802a2b620e8c0151731073600a8b30838f005458041bd802a2b0a0dcc067263106ce0698340831b0634161885304260d9c314818f92ea19c20c6c18f28920b0c0c6839328b6096c161818f099206cc1ef8c8d21de025a0d9d449031e0b0c0fa828f042642942f0836712e9063e42688530586084c0c7828910de06be04d93ce831f0b0ca2488530426096c04d8c45274a40749e7812f03ea42942f08246831b096ca2b8f7883031bac376806282fb0e448754155802a2acc35d8ad4827b005456a8a9727322b62096c01514e650fc5c8401f803e3862090c081019e161c2bb85a3248e054492087df28aa0e4409091368247020406780b70b0e15c42d180f9248e054492087df28aa0e4489b93150243101c03991d518cd047e00a8aa723722b4208bc4a32231044e65393bd1d9903e607c80810435040e1e388fb0d260a2a07cc081019e22b478380b70ae242040d780190036161c2d181130991020604080f9020504462b1948482070df40818a07020602040888091022b16243e541118102040c0cb811f022a0a0c61941038102176c05b40cb802a0ed45598ad115b21a8c2b18118816f005426340b1876a0fa448585330761020604085c70102486405880b715ba2ba410391d9151502de04085c70102486405880b70b0645cc10380cb020621dc201858325764a6441e86450e2e2a8c54d9151153d040e1eb85cf22f9032e1eb8a9d0c8a45f205bc081243202c410393651551020600a80b101020b8c1ba90e51ea62c242a085571b5604840c68af115fa2a5c58a86bb26220ebc32585831ea21bf2040c0150162020405b92b502422c7459f8b470196158c8a68aa710760ee4322935c816f020405b837521ca47fc0c68f530a82155c08181110d324e4c8c54111875e045c088811990321bca081c01521ca040c5c640cb802a3c1c16a8b38816f00540588081168e2c741e980b7002a2a9c8c68b46816f00547838b3901a23492040c081002a02c46d580cb0a821acc7a98b29079e00545a3858301a219bc380883f0eea1c648348d3b104a2a9a058c0b722e6171c058812d0236048c2468af8816302dc8b98119016204f408d812302aa06cc8ec8aae82ab4d94569413d8162046405b91732372340c4148f1d27324d9455a40b1823202dc2e3812d0236048c5c38583016104b605b84d3023603ec23a4127a136070c1c89314823715c42c488270b7606d208cc207016f00542638015016e4ad45868b1501020e3c5784117802a2e949d58ad8819736ac2a083692492053c1f080ca822300545b0921115650376128898881970d9419d868d0726411c0db40b7802a0ed426392b5010203740888583229a20ec79191b901963c1c06880b682230054088936515b1044600a84c71e0e110c5d2941f019a213a06ec01516de03745b3410396fe4f8c55f41018cee1c3a075c645031d03769e491b8816f005405b8baa819700545d58f97173902de00a87d115a1019612888a4804b040c00ac01503b600540e88065004a02dc06581d70029032e06580150d2a199426190231621032e00a81d7137215fc43289a6816f00940329021002900960128851002a075c0328a050cca157405b8f070c5e270205bc0650b1a1c1450289fd0996190ca32813c804b019405b801503ae08842ae80251e0e3ec405280cb07e20c22065c9dd06062732012c025076a0c9c06580dd13aa275c78c80a50f69037611080cf0af6005406e8f19014a0c0c5dd886d138903767cb8a0c819727744738a12816f019406e80eb004a0ed400a80b71e0e075c06540eb802a075c50240dd802a075c4e940cb80ca00548c68b26816f15fc0328b8913fa3e5c4e940b19576494457c40658ab60192040c14f06c236ac2a080b71f5d01962ae80b114da19fc058808100ca033c53680cb0cca163438286b30d76295c924836505560ad474340cb816229b40408065019e15742398a388163020417d80811e0e02c47e68065019e009406580d10849032e2c684cb0cee4de42bf835b0b1e11cc3f58af70cca311c2b340b1802a075c502808105f61a4457f8b8105fe09d2045c25b0786259c0fe828a802b13ac00a403791d20a7200ac10101ba03ac336857f01961e8c2ae80b1002a022c01b92d10b2a21d44de8aa10fda1fc431c87411e461cc43d982d725263d1407d80a50d32044420a841f024e021422e867d058e0aa437c895b019a1acc7518a9a820303ac10e87a281d703742bf80cb0f46157400a808b006e08444d4898d171214bc0808a4681bb1e8c00a808b14aa4b4410e8aa8819705543d140b1823202c42bf8015019608740409239154607344de40cb823202c42bf801501d6073406585c513c1032e08c855d016215fc2c987ed0e820eec42f82d71e463d1400a80eb09ca495431585d50fd63c74065914d01ba03ac34d857f039a15742f188f506d219fc08b86b707fa0d3a08cc55d016215fc00a808b006e)) (q (ReplayFast.packedGroup 6 0x1d603a837707e63e2412c82b2825f261409744c7875a4e7493986990c72221c88580fb22ba193a1e0c56b075a0fb48c887970d321d043098886875315c441381b52676019c82d427d84fa0c241d6821c84fb0ea41d9827c815f0f04057829c8987005c10e448f88fe123a25fcfdb1fb90aee3238a4c84c70adc13182ba815f02bc0558220895312a440b44b782ce3572256c3c10c6602ac53241098c2e042452444a9a16a014ca43449fa67643b224bc1d522d5124e1e0876089230d241a58408891b50fc166841f8fc610421f3c10706210f0605680af01b90a7e322829f0de90e7e5bd80ad14cd0e06184827d287e0daa1acc3ad039e22dc4a34313a29a199c7c7430b883e11da0cdc19b24e50bce1e19191182a1a6418942d59d3605bc6cf42a793c21a8c4ff427987224e020b4c71f02d107f60fe827882d315d464081691b050a263328669161509ae332866915fd097e2a290b88433248484041ffa4824e4427c93e082a70454619808f02a5075e1a09369005506c61ac82d307c20f0c5a7825f03fe1aa40fd8219178d05de332827482bb150c80f413d96e2235c53140f387a224e206ec2890b1204f451380f3134a03748a58703145a168c4b587e30a8628bc92e8a24827b03cc4d280dd14660f441d4834b239103ce09e92b3144e0a248b98a2501ba0d141d48a3307aa0fa478480f2827b28bc144917301ba164441d883f10863c8c38c871d237228b4252813d144d037606e8a2701e620ec41f88431e461c6438e813da5ee28ac5138a33075e0f44144858911c228a43328f0d03aa0fa44d2813d145e30bc06680d11866288209ec28922e6289451986650fbe05449238a210cee0b2c0668609054903ce9c48a3281bb288c14480c18e06223205dc3cd069207541f340719e4a49ca032c2c70592019422181d7002e076c05582ad1eb210f4414883125663c743b580cf0fea160c1c384810dfd019603282c9058e005c51087030b92017c54840658e060b2416384a50b124ae400b83dd2692515466c920100ca525432b40658c8a38946828d751306068451e805f8ade4aba014c5ad27dd00761d080310615005e2e3802907ba005c2c5801d2566127c0268561249e0f7c1ae87e321ba0c0a014c017093e00742e38029006b076490881d2805300d400b85c7093e1c8c03285c300524acc026845d0cae132c7048d6502e632a201ac0170b8e127c39180650b8600a4248802788ba195c038401d802e162c2b08723093e4acc2e383c1003a009c01485c3013606c482582c900c9009e00b92b3093e01342e38035004e017c22e865701821244038c4cb1952382406f8cf080cb034c10887930885017e1fb8024806b005c1ee858b0386127c2e38889006a132c6464035803a005c39180cd093e493c2e382c5084a35341084029808a010c80c401d852e005c39180cd07ba162c0e18561093e4acc2e383c10b0a19bc66c93490362412413582d521ba0a7200bc5c7019e020400b8851003a00a421e82dd002a037422d402980ca0f7442880cf0102005c02f9121260e15e409f85c7006a00a4212403580ca007400b80cf0b8e19bc8c682a912661f5c19d92e1006901962e38851003a0e7c0e9405f804e4274066801d10a2005c06780810b8e01c402f843d05ba0054032845a80e3007442880170b8e0f7c212918d0551017e1ee8851038615047d788db019e171c0a1946107ee19dc240887b1b0900d68c6829080531aec499914d05c620f497087171ec20d9200ec3dd07822d0c783885101e60f041ee8017003a214401a8651005100d61e083dd002e00742e38f890a82431c0768034803b06dc00e85411b19009e1bc8806802f171c06780810176427406683dd038615e40ae8f07002e12040bb85411f5e026c06b8071112e02943ab80fb062e0a9c19d81d3088604f41eb8027054a20ec41f92bd07ea0e041c5877b0e6217342ff80e501c605e402f82f2873f4d940eb42a78176427400b85c70902033438a4177887a0b74135845a802f02ec84e83dd038615047d7809b0eae012c1e08283002e0a9c8ba415d817642741ee81c30a820f04463931481e7171c1ee81c3078242742a093151f5e515401a40c194f20304641817518dd03060bb81791a8d02ee46385c702b2057444180bb0cae117476740bb82ba056444185c7099500760d881b71fe20072014c0b507ba00a4863401787ba0f0405d8f89038603cc00b83a50a8e431a05dc3dd078215042a6880b218d00d60608025016a0f7405d899f019e020402683c10d2636342a0854d218e132c2468493092e0fdc254825b01aa00d41cf8870895319dc2408e70892f113c33b84811d29124e1ee899f068605e422786770902233c655448d8182132c2498343089e1232249c0c1099600946f183f71b9d123633b84811c15073631c8f26825b04b40e641e183c21e22238c471099111be23780490865005600a8aac85ef005417b4481802a507a026c015009911ce00a88aa88d70054400445d802a4cb207ec01501f9116e00a89ca8887005454b443d802a276a212c01515e1104600a8a5e8813005458e43fd802a2d821f8c01516b10fae00a8b5087bf00545b743b1802a2e721c7c015142d0e2600a8b6686d700545c24365802a2c321aec01517550d6e00a8ad486af00545ca4353802a2a121a7c01516ed) (q (ReplayFast.packedGroup 6 0x4162011c1bd004605240de812d01760d3c088825125a22adc2c4917307c227ec2e081050e7e14ac78e8639232a3e8c0e190590586501c0d941498b0a0444128856b033a1a6405d812d069e02b42b6819916e24a4410a847f0e8a1d2429f87bb09a246d42474023829205fc05680bb025a008c1ea811104a22dd435d81bd1c3216141a786fd10764a0c38885b90da64f020dec11104a20ecc0ce8699017604b41a780ad127606642f4917303da008c5ba83d5229a0b3c41d883f0ec63c8c3ba86a10d3a49cc3168149071a04543328af501a20c4c15091250bfe1afa0cec0bb025a0d3c0888251077615ac0a4817f16ea06742f491730232008a0cec12d017605240bf8b750b060444128856b07763d1408c9353105220cc0118ab71e3a3c0405d812d069e0444128917313f6170495d8b21041a2bd20bfc0ad017604b41a7811104a2135492e82610bd2176441d8770829302ec088812d16e2172412840ad825a02ec1a7811104a22dcc2b280ad16ea0eec0a491730046046409680bb02920d3c5b986a316420dd434c817f156e4d5408a8af50d3e1a6c0568b7522e6008c35d83d51276504c9dc83f50c76082430f417f817604b41a7814922e605fc01141498222094409680bb077602b45ba8b730bd227ec879873f0fa623dc011811104a204b405d8b73020e02b45ba896b26ae4b445908699169e2ada056c12d0176052455b80ad02ff04448f18250829304b405d8b73022209440a485e924821f7c1cc8af522d220ec79191b91e8a2c8434c8375221505260888251025a02ec1dd8b7302920f8c92089fb21e61cfc78e943f16421e2c3b84149825a02ec57a811104a20eec5b9943f164205240ce89fa82930444128837503e607fa096c11104a20524096817f02921c0c0de805f009906f6096811107e105fe0e482be825b06f4096870302920444252817f065906f6060812c83634e94907412d82920afc088825101fa11ac082812d05ae4b4439f81bd1e3a07440d8849500ca1bc49cc8356836347840114149836240dc0a4920b255d06c601281498e06044412892b30292008c0d883571eb220a478e914d03a106c64d181bc8293055c38189a3037a0444128835703a23d644148f1d2732071c03290db0726516a088c017017604440a480bb16f20d3c8308645019a473c1e5905882933c1c55b4111822202ec00b834e8223044438180bb16e205244738af4829302ec5b880bb0c021e4c55b41118992169205dc0bb039607a45818d7d079e247c5c78797029206c49b28ac51e0e09442ec83c1065d02ee05d81e9039606c40a4826d04a21a249278b9306ee0442136c1e902920f8c9208a0b017609b41a48997004509b60e58928817709b4159825107c607a40a49241141607a40a4803d075a072c0d8856b04d22ccc3c7802306ee0d2405d87dd0f2e17645c942b383d22b12136c1b103d2180456241e9875e072c786419d833a43ca0e5c1b1039607a42d5815d099204841f941e983d2075450541e983960f942f4924f06ee008c0f483491a41072e1f28149039617a40ea81e9809a3c1c8ec89c283970fec06741b187ca0acc0e781b1024609420d8c1d5057d05fe07d914f0ce505260d8825102fe05249708b32829307440d8825102fe106c1f48a0b076a16242528b7906960fbc3cb8f2323f62e3c7838ac504da2c0c1f1814917de3ddc2b480a50e6505fe1f48a0b172e2e4c0bf896b166505fe5cb83e91416106c0d8825103962de40e888bd078a0ebc0e885710046050c1a481b501f605fc1998799281d072e0d8801704a106c620d83e914162e5c0e881b116f2072c0608b32839707442e087430f9e12ac2528b928363106c1f4856b03620ddc54381cb158906c650581e9166600f40d892d11589072e01e856b141609a459984cb0f2e072c0d880228997282c2b5826916660f0c42583770781106e1f48a0b03aa2de400b83f1839209421f4cb9707d22de41f883fb81020fce0e7825087e32de40e883af22e60ddc0b2808104a2247c2b582e107da30548c88b8f158a1e543cb879b0c72175434c8fbb0e821cc440992930b0202a41f88b031012166406884c1102a039a1f8c1d1022a096c1c68969065d0fa60e890372416245a1f3c54329190436181835d021a09d217bc2f7059a0c84086838e85ef0bdc1f3821c84a30fa4531825107e20fa4531825107e629c453a841b135e45cc011914d10763c8c8dc83fa88370fa4531825107e629c44b583fa87e70fa45318251249e008c95989af07e60fee2528a6e87e70fa453182510fc60fc60608a4a87d30f941d783f107e617a492792470fbe4904011837714ea253c51d8399231a45a426a8a291076210c5378f230e3a158c681939d07d2292c34c834322150fce9b68a7487e329c453a936d14ea0f942f482510b1236ac01183af229a1aec41f877507e20d0c1a28a4b02a628ec8c6896f11663e445148531040a18740f9811904921a6411e43f187ca17a412885891b560fec01140ada49e008e1f883f31692106c1f98b4907e2132c00b8a59039227c41ee802307e62d2400b8a5916aa190c05686570192132467844cb87e62d24265801714b1132e1f98b4907e203042528b19287e2d5a1f9c3f326da2d6a1f9c3e503aa073c4f8812314b10f4621894b9085d0dde1e683d116b50ace0e8944108d5) (ReplayFast.packedGroup 6 0x9203ac703226a133400386651d7e19dc14b80651cd101c624c84f6800f013416e8071140a162403a800707c2020c0e781c3249e36344dc8159143a3c1c45e8407139a27b486080fb26ca277406985690151020e04189ed000e0f8403a82dd0b12013405389b91e0e27340e1924f1b1a4d940ac8a1d13ba101c06990c10ad203ec054ca1909a611d2053c071140a020c4f68075019a013416e856f287e4b4450c89cd014e1e543cb879b1f761d047918711015a0e3440984c509b204ac8b584290506069a053c071140a001c0268d7d13ba027e16183a4810701c450282dd000e22f44dc83ad0106273410683c313ba212c4ac408385ba001c45e92d11371001e03a808301aa034c1f18071140a27e41e682dd0b1201342b78007039e26e478382f1139a27b448480b10d461a6450c868903c615a4a0580c2800f01d40418071140a035406989f9079a033416e8589009a001c4dc8f0705e227344f6890901621a8c3998b7d1431001e03a808300e2281406a80d3052e27e41e680cd10e606641d682e10ad6234c1f689cd182a029405480a70f2a1e5c3cd863b0e821cc416b80e701f6001c04f89ed059e03fc0f0409f87c6022c0fe82f2810727e403a80cd00e228144ee809f010626e40e781010f2a1e6c7dd87311026039c0d3c9dd00ea03344b8859907de0d3a080c0711afa2812041c09f00e228144ee83cd00ea0334439804d1e0e1eb44b88677139a0b2c8348c93075630b46eb87730eee082c06f808322523ecc3de82d123ba069c1a786410c7a07c41b88712813f0b7402684c500e228144b886771ce20b2c78389b9039e382a03ac071140a013403a89cd1e0e26e40e782dd186627744b88ba880eb01c413382dd186627741658971020101c616e804d0ade482404f84b504b201c403a425985ba1ae404f407185ba005c4dc927310621dac39888290efe4ae4a51813f019a0f744e680290156222c7ec80e304e601c41278387071601ec0f5861d058e093434582b906860c944fc407585ba005c4dc92b9013e12d4038861d077615ac793865d24e620c43b58731019a0f742c48d8d294609644e680ab1116038c139824f00f607ac163824d18560ae403a8e84896b0b741ee85891b1a528c31c8645139a096622788e904b20b8a04fc2dd002e26e41dd856b07ba16246c692b913ba25c49a480d726ca3c9c04f89cd0c720efc47243a586ce214c1d282130ce2501c4ba86230c9912be64783e91cc912ae73a8e6507b639aa1f5c1ab07d60d1c18444959a4e34a41ed8d30892306f4067448f99ee11fe67583db19d9020604080ce88df0274237447b809e128c80e4027a1ca009a23ccee507b63aca088c56d09aa461c088855485d3105c02982e888df1274243446b86fa013222cc09b0ea6035a22bc5871fd50f9e1f3872488ab00e4191875e820701140768069030a040c0994453a31a09d221dc0bb098510e68b48364803f007c0674417882e384220dc1bd1bf1105e6fc83db1be50fee2a18921228a1c921f9c5870a4a47542a185a287e315b49e3434d8b0e05741a682188047116401140838106008a1f7c45700450fa622a802287b7114c01143718876008a0ebc3e103ad05b60b68e1482a70dc40a943cf82121ff21e0c37d11810ee6a2885d6874b16fc25a40f58a3a03d200ec39700390e662f2846e84e30ee4138438d8ad62eba0c0c1810b510dde2b88827008a3d221b7d07528fe044a1abc5e514210d5600d8990869f130429b84bc835712440d543459e0e013214dc6ad05350cbe84484d5130d0cb69938d7c864f11ec86b86f685cb1b04481401f803e360a171c25b077e0f6c1d2428f8ade0a3c88b84ae858315bc2f842bf80ce06bc262933a85670754135426d991605e4724426181da1c0c3148261030a0de400b943117164e1a130c26104da09f623b819d098a435a136c70300fe1b9c1bd836f002e129409b42618e061ba41bd836306de005c09b899b0ada1efa128c66506a902160428022844b30bc0114027804e020406791ff248e1f7c5df4027842a032404a8026842b02bc064865708ba133c67841ff90724cf20f4c197121e01320e8c173196505b66cf816d1965041e0838a6c82e305c46534113822611ec0114107820e2e1a0e5c0311fca443c24c8fea838f008c4538df4837b10e401140bb83a2071c0e581bd039203f405d83d7060502ee1df80ba83a3072c0e480fd08120f5418141cb839203f40b281cb05c60c0c07e942f064e199c0cf919501a2473c4699163107618e4052847d0e8250ec17b82d68397072407e81bd052e01940e383bf1f2620ec8ca8302838f072407e92d1067506f60e480fd0612067c13e8f0d0605057e1f18fdb097e184418a815e8213059408441b3820a041c55140c3838a070c48080c30ca20b02061d12112a2030a0d5c2ef068a0c820cec4792556008a0bfc077219d05269d18022827b40ec112413180ca4f0a096c417004504a628a85350a25044605087a8817701948ba40ad8ae615ac1dd87411e462ebc0d592730a9e0b92011c12d01762de409680bb00462c840ce8699015a0444128813d156e04c457a916910761d0444380fb025217a416b413d8cca04447c58250826304b405d8111007a008c590878f0ee220ec791813d017604b40118b21007a0f8c9ac819d0d320d3c05681310506))))) (q (q (q (ReplayFast.packedGroup 6 0x257c34c809f27e212fa0c6c0fd002e10ec070883b0e82170205dc015016e005c07080bb03924b440e982a90f82170209ec18d06d6048c5339173169a15ac5c383d50b0a06a42b7848b23c620dc8f08abb0c7220ec41f87410e3204f407d82d7076e029406d8939044a11f45c184b104e2490209ec36b031a45cc5a68b8706fa065c9c88213027a2e0a0d4cb8702462dec1cf87b4831b0dac0918a670b1223842e48b7a829f3bec949413d81062be207fceb11d8e0f6c77140c7814a02ac7d88100815301a4106409f802a0ff2043ce9f1d1a0f6c7484037813e063200ac0b7010e0b2405b808701521bc4067813d002e03fca1789a3002a2f3c21d85c10e7e3c74095852b0c7200dc063802506c6501c33b86c905ce0d040a781fb0da207da063c2112732076201bc0370319021e05b8087018e0092043c0b7002e03fc09e92d10886074c05486f106b6160c05b801701fe15ac09e92bb01fa20ec19d874122ca021c004414f842e075a043c13d0152021c33b84811c2904f605486f107c204f40a78369010e49246d58195019a152c03380810c1a040405b89a309020eec2b58d0b0e2a3c9c3fc829c82c31c540e9413d81521bc408e8101027a0724004413d8802047600b80b68153009438283e1002e03fc05481c9249e00246d583612492153408e82d31e220ef445c82530f9204f208ec0a9002e03fc0e4924f001249241b0814f004a06a4063c29700ca031a054c01701fe03f405489a3023a4b44148411da5a250fc19d40a9802e03fc1b182a502c2141408e80a9002e03fc152816106c6141414f811d81fa0bdca1792d105ae0ec4148873f023a3c7414a42a581fa005c23982f701fe002406782a5285e4b4429582d707620a4431c873f006e3c749cc8364854b005c07f829f81fa50fc21d429588720d7213ac1bd1d8109ce0de8e6a84e3443c13c426385aa385212cc4f32221095e9c486651f1d056e3698330824f15c41ce83970bda06d2061c5710b12049a05ec5710b1202f4203849d0f7203b40ad840d0185095624c805309ee409a110ce5b02f2323a10ec3e3266904ae0958100843707240ea8a648427023c08a420d8ada025c4c9895084173ab476f83db1d8508266408df307d237e2100c0a1013612c20fecc991d160fa474741eb87d23b2a0f1ceb11d8e0fa465a41e18c0a11520edcea7194e0fa475e41cd895e39aa0d9c51922dd06b62ce88ec8357284427b815f8b5a057c00c8fdc834f3b7c76183ef1961063e0c78ca300463a920c7c3ef07b632820bdccb102ef3ab40118ede82e332c475683e91d85057e2d78427090d056615d80dc825f06cc06e412b820a02ea094c1bd025104660178814820302dc070c0e103b604041648119068609d407f841101c2076c1e983dd07f23c4c1d383bf043a03741388533053d046613a83dd1e260f7410e83b501fe104416780e103b60de41fc83bf01ba308c30d852d053d038620780e08217019487840e181fe104413a80e1282a0372070c0ff08220f5410e83b5052e019416789a304b60b34053834712660d4c2c584d50b0a465414a883b02be1dec79180e123f6088207fc0ff00ca0b24080c45301b903fe13a858506be00940bb80c703b619dc068936507ae4af468f923f01ba0fd431c9455049e0efc30e812e818f0d7c1ec82130e8e098c368818e8163029c06a81c9018e0214082817b0ae6050c0678f2909f60d5402980b0818f072408280a707d60d1c9ab82ad285e14ac388869905520ff431c883b059215cca0380c709aa3ca44ab8bf106aa025c2668170818f0ab415483eb07be0d0c0679399089e1092058d3f3099a021449840a78162029c063810101fe072410d41018392087207fc1c9083d031e17b8007059a0bbc1c7832107aa06642b583b3059e13b435191b9105220bc41987890efa3c0412782f9035a07ac12b80a508b60efc2e940a7818e0b34053838e818f031c06ac0bb0439031e246821b07120c442e0873f1e3a478423940b188020e040d580b1018e086c1c48311079a2fa2063c38508122cdc10e40b1859a0bbc1c788cb064102b64ca86510a0102a607e80a7a87e0c82004c0750012528a03ac07505de005422d8017059a478c0034075800e005422d8075107e204c3228ba280eb45a421e82fb0b020024416401587ba0054789807500c9005617d82dd002e0b342b583dd009a0c841da80090cca00541b180a7039a00da053c2dd0cca00941908581009a10f433b916907ae034495e82e7054a0fd441d883f0c72081430e8f230e320cdc19e91b9044a0b6436681fb071e4b5409982010841005617d82dd06420ed400b82cd0ad60f7417f804d05de00548f0811910761a6435086a30d3a3c8c1c792730c76029c21e808327720c4c10486bf1e99029e79192730c7215cc1df82c511d20b8c7bc80f7017e0fe417e84fe810719bc068872b0f8a089203ac017059a417c7c1845a8013033c0048703002e0b3416e866500ea3e2c22d407580ea0b7409f838306420efc14b8065089e45d41a182bd05dd01d621e807526ca116a03ac43d0cd2034400b82cd05fe160402683bb0ad63c9c31c863b05ba4e6491f83d712de0a941fa883b107e095423e85ff0e823c8c38c8f45069e10fc7c183212372031c1c7810b22ba50ea004c075009a00240124075809a06f403a805f80be) (ReplayFast.packedGroup 6 0x158c1d785fa8543033403d8e1501ce09ac3978f232001005e07480b1019208cc11d9391002e054409d86cd0a510a7e3fd815104e314a413886d10a86050a14ec1430162132214dc09502ba16aa14ccd611abe0f6c6b4429785da2c5a14ac3db1dcd09860718261002222d2149c0b11ee9097e532935f14f9062e26a825e827706140c580e9008a1d4c0e0823d28aa04ea05ecea71d7a0f6c7664015817a00520d6c1ad0029030e06180148427084c00a419383260052054c0a900290a461fd8014851f0fcc00a427d87ce0052138c725002909861f8801484bf433400a425388ae0052088c1110029093e47c8014845f098400a422784fa005210ec377002907fe0ff801484330b0400a4217851e005210ac34d002908467dc8014841b167c00a420787a200520fdc4a9002907de1d4801483b3086400a41d7894a0052060c0c1002905760ae801483a7097c00a415382a60052090c1210029046e08d8014822b045400a41bf8c0600520a2c145002906de3dc8014836b238400a41b197a200520d4cbef0029067e61980148333100c00a418d845e00520bcd0b5002905cea51801482c3445c00a4159a57200520aad0810029052689b80148287452400a4131a3da0052095d13f0029049e8bd8014823f45cc00a411da1360052086c8270029042e82a80148213420c00a4105903a0052080d01f002903f683b801481df40dc00a40e98b0e0052071c56d002903862c480148197169c00a40c98b460052063c5a1002903162ce80148177166c00a40b78ae20052058c56f0029029e7328023191d0186332800680b73eec1a740338056267c0f3930080631c0c00a40218b5a10ca00ec0150a9a151c2d185530aa2180c010801d262a0e7482c4021802a151c00e81b5036e012c05a8126803b00741be8015003a15342a985510a8e168c0d6860300421bac37686250062151c2a880950782065401984fb0dca108c25d805a8067263c30c84608043005400e854d0aa615442a385a3035a180c01886ed0dd60e843128021032a00cc03b807f0dca029c14d80610781029e375839d0d6216b49208fc48067065c0ca80ed00ca263c029830d0275008600a854d0aa615442a385a3035a025400ec54d073a008401980a7003a01144d8803107421abc18640af83920562053c373004100ce5e080150aa615442a685470b46180c0268021180e029c5f682df035a21840bc803318620c1462885dd0dba312c0f88fe3100a258460d82271851008600a85530aa215342a385a30c06013401883a30042029c5f681b1026e18c41498c070392056462640a7980e05cc5e04021802a154c2a8854d0a8e168c301804d035a00c41d186eb08da00849ca80a701621e7c057828b180e00542a685470b4607540e480b709661c0c52440b7802a15342a385a307ee04245f640af802a0e7405740b1802a00c41d1839d052602be15f9058814f195c62685cf02b207240828be4804300541ce9431008a00842f6409f8d2600d2041c015040e0d1203ac015078e4662032c477029100d67e78014804f180400a402580da01a48ea401782a2461a00ac0b70162009c03a8017004a0b7c00a80a709aa01342b982ef0b160b748f0883b1e4600d422d8635002a029c26a804d0ae60b347a280ef0d8900d60588027002a0bbc8f080b7002e321c1664027802a02dc4d1811d0202009c03280352566033c82f81d301a2020c04a80ba804f027c05b837b023a040401389a3004a0b7c1fc8395015e01ec19a80c503a615ac7ac8161018e20cc32e84811e0208748a983b701a611a408640c5815e01ec83080bb823a040401380b71346009416f82a907aa478433283f5107620fc30e92b31e461c64067811f069e089421b830a815f04740808027016e268c01292b3019e02bc05d906102aa0aa40658f8507aa504c41f89390c721cc423e943b014a038a05dc027016e268c0e98f59018e031441840af816e4acc067837b013e0fe41ca811d0202268c01280cd038a06fc2bc813f015e074c7c5865d22a61202057c0af1f1a0aa2057c0cd0766066416790290d764534195883b040a0a6479182b71eb2110a04fc3dd016d00d682f82a8804f02dc4d1845d0cae00940cc819f042a02bc0648ce300ca334401a897b012a129c333809f22520a72012c0b7004a02c401380bb021610f205dc027016202ec22d905f002e040205dcf830049009e01289a3004e0404098905f002a4acc15480cf01c220fc05d40e1804a04c495980cf0e32038404a80d10cd20892070c8130e321dd401289a3004e0404098905f002a0aa41e992b3019e0f741b680d10cd2089434182a105461874102824f04920c1c20240bba29a074a012c02501620c2419089a3067603840808f59002a4acc4148409019e3c7405d40e1804a005c1844025804a0f9438240d5810a03a205dd14d060502c605b80b1017603f400b812b01c2035408080cf26ae1704a1786990e7e3eec07e8165025634fc09b801507ba266c0e1909d1afe15240668143013e0f7c33293f10449038603280bb01fa005c06a81010162033c2e092d10e7e3c749cc82c903a502c605880bb8392047408040b1816e03f405d858b002a05941ee801701c204ac05384d5031a06a41ef9357285e1a640ec93f1016106a626a91e122d23e1421280650d664d5ca17825b0a46)) (q (ReplayFast.packedGroup 6 0x1ac02c8e3b1d823aac6cd8e5303ba177c02087e90eb21d743d28fe324fa07c413382df0e0e138420e8489009a51d40a0848f01320032001c0cf000609d2002c0b90991000e0c2800900ca12ac05e815709223a940c88e371b860bac3a5874f0ea219e439487371fae068c6cb8069034a39442ff841700063b2c23f933b0102428410580bd018a02ec1a8867d062e0c7476282a90c1e1b343aa86cb0bea16fc0c04003807e0684001810f025a0014005820f112602ca0d2c4ab045201920d1c67900ca20841148e50832307b4032418580ca12ac11d81850275055e6af83db1ac1002603284ab01de002411d813b02ae061620b817582ea0a620abc065082605ca0aac0b102a9054e9bf9098824302540a9812120ea09cc0674153899239b207cc185002d007e24c855500e247e200bc0e1088203bc00f82cb002e048406781b5023a019c0e1839d023e049c83a8cd928aa035c19882930da21b4c725845123ee054c101401f802e048407081b50162047403381c307360e44220907501ae02e400f817d051608e406392670955007e0708441047e005c0908081019e06d4058811d019a070c09380890c72031c83a8fe7003e123c07780f9039e06940d1826b1e4d03e61288681101e3eec1124017823a03840e18391002e02dc07c9314811303bc0ab4017823a06bc04a812701de038422081c303b2005c067808902af0b2c11982788113049c0ec837d0322047403380e10882070c08f817d02ae3efc10f8330802f005c04441578a0e055c3688f7d0661055e1be80ef048a3f949298265067e1b92093c05f012a049a077c0ef02ae025409884c881b7125420b80db091d055e1bd8031056e0aec9598156856f0dec15b42bb86f60aec098c03100bd005e00b843701d2038c26a81311fee22ec0c2906a857703bc2648471056f065c117819482a74ca40718769056e0dd48cf938f1e86031c119927702a60aea15ec1bd0b021ebc1a742bb8cee3d3a14fc29f1c210ade1ba8f4304724e3a159c17308820aca15ac04503fd04be32b8cf9015e04bc66041f783ee011420981ffa93a047200dc0e1293a025c0e0801b03fd00761cb801c8563441487d811c855b02dc7ef4261822609840ce42ab8162032214ac6e50a422ecc08e41fb83f619da12ac0931591055e37386e922de055c032424d9d960a5475a41db83b6044c0ca80770899062e0c588bb08260192121c37d012a18a4202819d064e0652080c2430502038c080424381620402103c1d5079d07ee158819e80c30acc03041e18352058a0d9c0ed00a200aa0d5c0e109e905ee12682b1048505de155819e82e307040e183e319b1013e0278053021904be322812e814f0b2c053414b8dde385208bcecf00ab01540d3811700aa05c208bc7f3196233e406f8e12821304ac0a580c880bb09541ab405580ba015420a817a80bb182c18a91050239015602e8edf02ee045c02e805528fe3ef4007902704a61264084417780ba3adc30591051b2a51fc2838fd51c9e045c058805502ee146477481e10d0e3ae436b8eba82ef03a417284830c4e018a08bc05d00aa045c2648ea8822f2ed40748117040e00440078fdd11de16b421684ef03f5015662b8c390bca015202ec05d1961057e28f815f0c2a45bc08b8fdd001e081a0afc0b1093206ca02ec05d02ed045e0d5878480bb3b3c02e8bb517b2128c69980d919f101767678c4d01d2017407184d50aaa12640af84310022003c477405d97623f5472a811719f203a42838c4d016212642aa85190a363ba46ce832300721d6c39c805d01b235ac69980530043008418a41778c3a05da154c4791d910a9624d88ee81e3135407842a381c625da126c2b50ced091e123824d06ce437a10ec6a303c5008e65c8ee700463ad210acec5042a3aba0f5ceb503d632e2009c81b2676004c10e42919cea323c1f78e6a84e332dc77283ef1d91099616584aa827704ec74740a7814e39d200fc4170da209c400f41e98392075451c41d9899207644bf844b03b205744a180bd0da240ac14841d992fe09940f4913d0992044c0ed86d1088e44140ec42658dba13240ce811304ca17aa150cc811c22008c6f9429f99020fbc6fc41d183a235b2148c291019d098603e8bb5007a135407480e30aaa057c2188a11001e098203ec07d085a0a0421785ad2502067214dc0e901c6264a148c1bd1d7909960848bb506dd08561f48cb2836300c409e80ee82af421c0cb414b816210b209ec05f0991048600b843701d202c40da808909aa13f445d81b1007a04f2044c151042a132409080888277055c74c408982a2005c21b814b23aa064404485290da21b3409d81ed846612aa0abc3db1d15052e14e80ca81130df40248281221e3cfc0588155093200f4044813d032202c4074814b024209920a5c0e9047904f6074814b0a3a0a4a044c0491e7e0e64372405b9bf619f46ff40178112005c04a808f01d2054492085ab248e08541c884d508b2072c79f814902760df49c84017812a0224047829b053e4904923839108b20524264805b228a005c255405ba48e03a404787530112035c04a815105220a6c26482010c7236b4920839108b20524959815703da0df414f86e50d3203341dc82a100b64734800405b827a09ac18c805b10510a8615082a3027a09ac5368563200d0a8e0e78a83148a) (q (ReplayFast.packedGroup 6 0x860ce8101000500665c0811f16960f548ca883f10261c64070801915ee199c01080e301fa0074341861d099203444b7834f08fa10dc2aa837d1dea02542788476804300640918a650ad60eec08f8b4b07aa465441d8f230de61a6437a80eb101a0fd41ba8af70c3a1b9435980e1277208140f9823d049100660918a650ad60eec08f8b4b07aa465441d8f230de61a6437a80eb0c7220fc38c819f022a1f7c0d480cd01a6033c33283f5069e089430e84370122079423b91f5101900460ea805e80173364a2a81110041002627b8434800300240658045000200240ce837d0016033c05e8049012e01a411d815a801701140008009033a0df405e8049012e01a4012827c80130df4005819f00020114008801909920194004802981c200ea00cc001008a0044032847b0012002c1bc837306ce13240588499094200641c880330052015405d83c9280e3d9c1414029872a0e44250849906ce0dcc1bc83c9042e00a412982230b720ae202ac0650992126405886df01c217ba019c37306f20b0c1e4401980121324032849900660abc00c403381ee086200cc06508f6006448e824724fe3d3a00cd2771ef2419a008c00b000201141be823b033e527402484aa8017002c008837d0f590046000804500ca00241be80e1099204c4008837300310046022800100160df42648cd900ca0044219904d0b96128c14f806119663b1467d8ee103a20462008c00b099200040228065093202c41be80e10012075c7f580cf06ce0a7c06489010cee018436981bb0d8609c2005c00b06fa00040228159053e018433b8cb31d8a0fbc770400b801608ec11686771a39002e008800b06fa08ec33b89711cf1002e0088001008a01941be804d0942128c33b8971034e33ec00580d91a6900460ac80110002011401980e301620314140824c80670114000801106e608ec11b86770066000c20b8265051e07a408189368067499c7a7402989420a32008c001008a00240328165053e07a400880bb00761322008c18d03d10006000800f97b244d408e400181d20df4000800f002208ec231823700da057499d821121320ab4065804d2676025c0ec849f1b9e0ca40e480dc80230004022826100020552007c00103a5003624f809680030dcc1be84c9053a1b4c36c803d0002003c09b8029002200342a784850936127413b807700aa241c01940558476127c40d400d808a0de41be829d0da600f41b984c90db200040078029002204dc074800d0c72015440d81ad0a3605c202ac0e9054206b428d81690386110400383cb00c21dbc13d400d86fa0a74369803d06e6132436c80010052004405880e9096202fc05c81e70019004626480e90942128c24c8161042e09e41618d8d01d23f742d6843300224c1a014c00f09920a7401e80b101d2015428d8029221a0dcc1be84c90da61b6401e8001026e0de407480450542029c0d68753033e11f424e8057019a08c402c402980aa01dc3d5804506f20df414e837309921b4c36c803d000200a411d8f4e80b304dc02c8d5080bf07245334059879e081c079800680ab01141bc837d053a0dcc26486d30db200f4000800f005204dc07480550a4d00a6424802908960c540cf80a680ab13241be837906860154231818726f501560b48117000e016413786bd26d9003e1be837309920a7436986d9007a000432d8055001e01cc46240598c8a270202ac29d007a1324074837d00763c1c1b986d30db200041b38379008a3f7401480130a4e1374203937a8027004c2648f071fba00a408b80e90f5602c428d81ad08fa12745ee80cd00aa001c079887912710156042800a800302c407484d52856257c149800117e1011636e813d019500fe155804c807303840e6829100ba39b2017c093011a00aa011c03f0072032c01780231b42059402a823b008a37740b38d54808b011440d800301d20a6c0a2815280ab059401c80cb005e008c6d08055008a206c043816f038d015602a8da08073008c6d08039007e090402ac05502d605bc6a54055896e37ba01fc023002e017c0264039804603e415a402f8046049c011804903fd008e76a803d1b4200bc0118cb91dce0fbc765803f1dde132424c84a109463f5402a8d011cae00e43ac8fe303de036471e8d3702c2094c5ec403f99720fbc765803d02bd00be02c843703d600bc38493a100a6409c45d80cf007e1b54777402f80b210dc0f587f31b4201ac067803f1dde1b3c80a8eed005e38f411a8e7e805f32e4680802f0f060c6c033406b8bca03a4084405980b2003c7f08eca80cf528472b405980b21fcc0338ca5294a33ba033d0c9204e126401e825328fd016626481eb0162050ca3f404181f2044a01fc50b1b4100ee2518149021a0f1400cc0710831003608e844100e6080406b400b996619f4657400998962f041f78c40800702f42558065019e08ec09d80030466019407c909900d6104c11d813b001200340058821061e0f6c728400d9b2e0f6c6c9400b8eb23f8c032823b0276104c00480f921320064022800b08fe0a1c10581bd0b9a019407c9099008a3a9471b804124fa44040f88ecb04ce03fc16f94750e9a1c1c27981be80171d647f187a50eba019407c909900ce12540358059013206f47528e511c6e174401d81df03e2003416f81410e0e17cc026400980ca03e484c8067092a) (ReplayFast.packedGroup 6 0x494c124840b02ee0b2a00cc1c903aa00c400ac21b007e29b2009c0e1039200c40ea816500ee02c40da80c9018e00f47ea91351f7a493c28d8293037e079c152849d04960064165819f019a004c06e906114d9004e07081b5007a44d428d829300ee3ef405880c7019200c42b48012801f002c070807700fe003c02a80830216013400a8fe1036a04343728fd503ee51ba007c0e100ee01fc018802b009a0264007817f1f8a02542db8621032e1e1c37390d7125e010400e80c50aaa2494237819f0077211412881cf04d500ae0708077006202c40da80c7007a3f5489a8fbd02a2146c00382930aaa079c23e82a5093a092c00c82cb033e03340798023a0c2270200cc0e1058607d413c9306801703840188017003205c40e081c3088201e4022945500e60e74026802b036a008c2428293001e0c54a4e8fbd04a6136c14a80f1001616b4053878d0d6100660708017006202dc063801d00323c1c0da803b038211040fb90fb014d01160708dad0566098a00cc0e1016e031c264846508be030c0e08441006a02d40dc80d6801b0064006403781c2015405b81790a362fac0364019806e00c400c80450cca00fc0408715157200d412780a51696039478f91e0808b4db401bc0550062001c00c801b01c200dc0228acd26ca2c2c0cf87a101a6033402f8b3b06960e143998b7d173d011601a824f004e02945b18b0b0692237201bc6630c86029401a86571c25006e5c0879311ce2b040138afe8033038405b80c700aa015c0cc803b015d00360708031001a00dc022942f170202c40da80c7000200640b280990152033c0078121037a07ec11f805b1bfa1284001401981c200c4022942f170206d402b8007003201ac70c8b53003601f407081b50536422419780e2803702145c38107003501160188a6c806f03840068045075e00dc003811f14c20f3448f8a7d016206d4000807b015100de070803714fa06d4042806b14c20d2424b8445019a067c522406ba49e0f840434037923e198c62a80c1079a00dc5304045801a02ac0708089036a0eb4018806b01460b2c0608a5d0ad60fb416d879716761d04791804480d7038404481b5017e067c3d080cd01a601ac2b592d111a609a456680a501162cea055c00d0112001c0558dd0817f19dc06082891bad02ae07081b501560df477a80fb018202fc58540ab81c206d4051c19f019a01ac96882c3159902261d680010112001c05480cb00f70384090807b000202640078017023e00c406384c9047e105c17484a30932045418f82cb28a2028c1f680cd0e3502a60708099001e015c0128197053e0824058805d018d02260428c8101c202140b280890882067c1f180cd092e039c1a4872f0e82244c054924f010d02a607080a916d10226070808502ca0eb43d681c503820f2c1f080a907da1e5c3cd87410e62244c07380d1161d006e95487430666060a00cc0e1016203240da86d100322ecca04401981c202c406381b5053e105c24c80490aaa527400d851d038100360708019274e00c400681b50b9219949688ab90156138a040c0cd01a2067c57b400d81c24e9c02b80310002003403d8085004a02c40638089010202640cb800f00e20822040c08525a2270404080ab85863742044c0e1004a02c4063808913fe1994968943f138227847b684e28113026403ec0cf001e106a012c0e1009a132404c80fd00fa076a006c001274e00c400680d509923812006c0e1029e029400680cd01a207140cf83cb0cca274c33b91cf1bae321431c8088801b053c05580a501ce1cb43978f1d1f763c8c8b492730c72003404c8024801b270400689d281ab053c05280010ad600c40b280d501ce1cbc3a08f2325520b5c8b28f4524e603ec34c8639121e41ec0348097009207e44ca8b2481ab03340cf80818cca138a00cd36d006200644d680d514ae493c0d580cf027e020206ac0e1135a4784a09883f0c721914321873101ba29940da808501aa039c05280d1001a28e2040c0e10cca141c04083e1038a021c06681b5119a2992040c0e114ae208ca0993e90d7620f43218a670e2e29940828128803303842c280310cca047c52b91e1282620f441f86430e2e1c6400c81b50002005c04c813f0102033a071c0e10162031c01e829f0542146c8864087810e033a06cc0b70162086c00c804c8197386c0628e048183038448f83cb105629dc0e2400d8586096c63c817d21de003205fc031017e2e0453e856b06b102fe018866707ae02fc53283af1afa1cec19687950a5a187478e825f0df61a649a540bf87ae199c2b583bb05ae1cfc3a287491e3a204c41a86fb0d061bcc359861d25e102f60c5800281770b2c0e640b981c202c42aa8499018d02ce0708441033e034c3d080b1018e21dc00a8568815f07dc15082b10411008e070820d004502660a88016812306f49c48665107e1c641a740878892106a040c6bb037a12e428b404586e60112036c0b720e101ae0e7830080cf02c4100405f816e16d202cc68f04b1015e00e8c0280ab03bc09140458ad6131a01fc6650c86473c1bf8d0a8067239c51c403186f20384018812b00624eec070803f008a00c437481b1041a00cc0a283dd01820ffc9a48f31059204bc2498d4b015e35d2022c1b1045e05ca01fc629036100ce070803101de00fa012c0cf0cca089200bc0170329)))) (q (q (ReplayFast.packedGroup 5 0x6d406480c7007a002409a813300e202f410a82a30da219dc44c81e08013014c02882150cee05ec0cf4005801600c4004804d000a07540e4810b14da00fc532400981c2004c01880b1036a03240fb80972132012400781d50392002436b850103f2004410386591491003e04b8047009242640188007001e08fc36b81f90a02396c4a98e2d0eda279a009c0e111c5003e99d80970092036c0668cd909560b0c01181cf23b20372004c04500d2104c04b804902ea04ea002c0e1006213240268093011a011400480050026005405b806d17ba15a4069800e802b072410d879301b9004e02681c903aa00c401a8014800b01340228031000a1d4c007c67700c239e2004c04d0012003c002875311120b2a007c0e1016e01b45ee8569006a41ba004c1c903aa086c019879305860372002c1b711d6058c94380752749000e000800d001600c400b80990012048404a80030086084c11f831f05960014010400381c2025401e81210132005c005800f047e008400186e70dca1324062849909de207a007c0e10d6600c404a803d024202640678017028e04fc02a800b0426023c11f82cb063e00840018791099202e47b484d1019a003c13582bc801f073c12882bc801303840008099002e047c02a800d001600c40cb800f036a090c314801d131e0194372805308a216e408a831f00120274050803a801f03840cb8017028e053404c8165006200f401280390162032406381fb0026003c0258651022a227c165401381c202c4368801f0005003e07080b1018e032401e8197002e051c04c8031001e045418f82cb052609743c882e700b206ec372805d0c46189c0338063050a402a007c165005a014c028806504561b5c0f1800f1932322c6448721196d003e06f8ce519fa336c66b872119fd00260708008800300341be8001001600c40078013031a0d9c1b986290da6006433b8061023603b409c82f51fe20624037814a803303840da8027033e1e840c980d312561d4c017804f00c9004e0708001036a0064026400f81c200040da804d03aa00c40e08dad03861104159945507220e6c0b6823b005e08dc04d828b19f60524256400b81c200c40058001036a003c0e081c3088201cc06b8391013605241be804d03aa0724019821a801f03840058001036a11ac0708077001600040da8437006205940ea8019016e042c0c683670c52007436c801b001e009c0cf8193019a4c5428d83a70aaa11f40ea8665069e458c3e1838707aa3ecc5a592c31555003e22f801d00ee046c7df80ed1fe2027c01b82cb04a9002e018800b00fe01dc00780130032042c7f084c90dca119c3f380ed013e) (ReplayFast.packedGroup 3 0xa0c214842b12d203d4a3186e4802303840cf80cd0122095c067861d031e072c14881770491003e070804d036a00f405880c7000e00a40e681fb0cca004a004c005001600c402287e7001e0024085801d0022018433b80130c52089c37290391a820924165827f0069004e08584c900520852008c0e1031a01143f381d50062067c1f187a101a6194402f81250366052403283930c521b4436b8085196e078c110822b04da07f46448339063a0a5a007c0e103920754005803114da042c0c6801b003a06d478380290176019417880b30dae2cac10e8b868013038401881d5000a01143f380ed001600fc332821b01b2)) (q (ReplayFast.packedGroup 2 0x6d4220819f019a00444d680230026187436b819b0c72005410a81e3015a07ec47982a6802b038402680b101921b5c018819f019a001c011825b01a61e841f181b5007a031c02e84991ece0a0c7f6842912d205ec15383cf1aed004e070825b07c6067c22081b5007a02c406380c900ca128424c81bf1ece) (q (ReplayFast.packedGroup 1 0x19dc10a84a3108a033400989a7039e274a009c66507ae45a41fa883f0e320d3c1f78cb28023038400480070062002c002800f0cca013405880c70192) (ReplayFast.packedGroup 0 0x384006800b0062000400180050012013400380b1036a031c00786650022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32667 : (runProg 6 (evenMask 217) (s32667,get4 s32667 0) p32667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h39 h44 h56 h62 h64 h72 h79 h80 h84 h103 h108 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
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
  have good : Claims4 f s32667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z928,Z5006,Z928,Z928⟩,⟨(R Z1658 u80 80),(R (R Z6317 u40 40) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2588 49),(R Z7459 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z152 8),Z4136,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1134,Z5173,Z1134,Z1134⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z7678 u24 24),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z466,Z4434,Z466,Z466⟩,⟨Z1345,Z5546,Z1345,Z1345⟩,⟨(R Z2186 u108 108),(R (R (R Z7021 u44 44) u64 64) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z590 u44 44),(R Z4620 u127 127),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u29 Z1470 29),(R Z5724 u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7298 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3857,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1016 84),Z5088,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1750,Z6444,Z1750,Z1750⟩,⟨(R u124 Z2662 124),(R Z7479 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4166,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1171 u24 24),Z5434,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1962,(R (R Z6841 u44 44) u108 108),Z1962,Z1962⟩,⟨(R u62 Z2964 62),(R Z7726 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z497,Z4470,Z497,Z497⟩,⟨Z1375,Z5598,Z1375,Z1375⟩,⟨Z2235,(R (R Z7117 u24 24) u64 64),Z2235,Z2235⟩,Z3351⟩,⟨⟨Z682,(R Z4707 u127 127),Z682,Z682⟩,⟨(R u93 Z1495 93),Z5802,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z7382 u44 44) u64 64) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1035 84),Z5109,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u39 Z1784 39),(R (R Z6576 u44 44) u108 108),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u56 Z2747 56),(R (R (R Z7571 u24 24) u44 44) u108 108),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z293,Z4330,Z293,Z293⟩,⟨Z1200,(R Z5463 u127 127),Z1200,Z1200⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z6902 u80 80),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u124 Z3028 124),(R (R Z7776 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z516,Z4516,Z516,Z516⟩,⟨Z1412,(R Z5637 u127 127),Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R Z7191 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3452⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4955,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z6004 u44 44) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4084,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R Z5137 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R Z6700 u64 64),Z1847,Z1847⟩,⟨(R u56 Z2792 56),(R Z7641 u24 24),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R u8 Z374 8) u24 24),Z4378,(R (R u8 Z374 8) u24 24),(R (R u8 Z374 8) u24 24)⟩,⟨Z1309,Z5512,Z1309,Z1309⟩,⟨Z2136,(R (R (R Z6975 u24 24) u44 44) u108 108),Z2136,Z2136⟩,⟨(R u124 Z3100 124),(R (R Z7819 u44 44) u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4552 u127 127),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1445,Z5675,Z1445,Z1445⟩,⟨(R u45 Z2334 45),(R (R Z7258 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4980,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z6144 u44 44) u108 108),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2549 113),(R Z7435 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z954,Z5016,Z954,Z954⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6328 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7463 u40 40) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4142,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1138,(R Z5186 u127 127),Z1138,Z1138⟩,⟨Z1924,(R (R Z6799 u44 44) u108 108),Z1924,Z1924⟩,⟨(R u49 Z2901 49),(R (R Z7687 u24 24) u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z475,Z4443,Z475,Z475⟩,⟨Z1353,Z5554,Z1353,Z1353⟩,⟨Z2203,(R Z7053 u80 80),Z2203,Z2203⟩,Z3320⟩,⟨⟨Z599,Z4655,Z599,Z599⟩,⟨(R u29 Z1475 29),Z5738,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z7332 u24 24),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1021 84),Z5092,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1756,(R (R (R Z6468 u24 24) u44 44) u108 108),Z1756,Z1756⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7485 u64 64) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u8 Z258 8),Z4172,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1178,(R Z5442 u127 127),Z1178,Z1178⟩,⟨Z1971,(R Z6858 u40 40),Z1971,Z1971⟩,⟨(R u124 Z2976 124),(R Z7743 u40 40),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z501,Z4478,Z501,Z501⟩,⟨Z1383,Z5603,Z1383,Z1383⟩,⟨(R Z2239 u108 108),(R (R Z7138 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3375⟩,⟨⟨Z694,Z4908,Z694,Z694⟩,⟨(R u29 Z1501 29),(R Z5842 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7401 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4050,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1039 84),Z5116,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1813 u103 103),(R (R Z6625 u40 40) u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u62 Z2751 62),(R (R Z7581 u44 44) u108 108),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z297 u72 72),Z4344,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u84 Z1238 84),Z5475,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6935 u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3035 124),(R (R Z7780 u44 44) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z541,Z4526,Z541,Z541⟩,⟨Z1419,Z5653,Z1419,Z1419⟩,⟨(R u109 Z2318 109),(R Z7199 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3458⟩,⟨⟨(R u8 Z788 8),Z4960,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R Z1552 u126 126),Z6024,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2521 113),(R (R Z7423 u24 24) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4099,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1101,Z5142,Z1101,Z1101⟩,⟨Z1854,Z6744,Z1854,Z1854⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7652 u24 24) u40 40),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),Z4404,(R (R (R u8 Z379 8) u24 24) u40 40),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨Z1317,(R Z5520 u127 127),Z1317,Z1317⟩,⟨(R Z2157 u44 44),(R Z6991 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7825 u44 44) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z567,Z4571,Z567,Z567⟩,⟨(R u124 Z1449 124),(R Z5692 u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2338 45),(R (R Z7272 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4985,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6184,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7439 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z960 u20 20),Z5024,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6360,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z182,Z4147,Z182,Z182⟩,⟨Z1145,Z5422,Z1145,Z1145⟩,⟨(R Z1947 u40 40),(R Z6824 u24 24),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2928 113),(R Z7704 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z482,Z4448,Z482,Z482⟩,⟨Z1357,Z5572,Z1357,Z1357⟩,⟨(R Z2212 u44 44),(R Z7072 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3327⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4672 u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z5769,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2457 u40 40) u44 44),Z7349,(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1026 84),Z5097,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1761,(R (R Z6508 u44 44) u108 108),Z1761,Z1761⟩,⟨(R u113 Z2713 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z267,Z4314,Z267,Z267⟩,⟨Z1184,Z5448,Z1184,Z1184⟩,⟨Z1975,(R (R Z6864 u44 44) u108 108),Z1975,Z1975⟩,⟨(R Z2997 u126 126),(R (R Z7751 u44 44) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z505,Z4495,Z505,Z505⟩,⟨Z1391,Z5612,Z1391,Z1391⟩,⟨(R u45 Z2299 45),(R (R Z7152 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3395⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4912,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),Z5964,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),(R Z7407 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z5121,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,(R (R Z6644 u44 44) u108 108),Z1818,Z1818⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7598 u44 44) u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4350,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u29 Z1267 29),Z5489,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,(R Z6941 u80 80),Z2083,Z2083⟩,⟨(R u124 Z3083 124),(R (R (R Z7799 u40 40) u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u79 Z545 79),Z4530,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5658,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),(R (R (R Z7231 u24 24) u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3493⟩,⟨⟨(R u8 Z792 8),Z4967,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u29 Z1557 29),(R (R Z6076 u44 44) u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2525 49),(R (R (R (R Z7427 u24 24) u44 44) u80 80) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1117 u24 24),Z5151,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1863,(R (R Z6772 u44 44) u108 108),Z1863,Z1863⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7663 u24 24) u40 40),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4422,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,Z5527,Z1327,Z1327⟩,⟨Z2171,(R Z7011 u40 40),Z2171,Z2171⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7845 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z573,Z4594,Z573,Z573⟩,⟨(R u84 Z1453 84),Z5708,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2359 109),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3536⟩,⟨⟨(R Z907 u20 20),Z4992,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1632 u24 24) u64 64),Z6228,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2557 113),(R Z7444 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z971 84),(R Z5041 u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1735,Z6416,Z1735,Z1735⟩,⟨(R u113 Z2617 113),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4154,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1160,(R Z5430 u127 127),Z1160,Z1160⟩,⟨Z1951,(R (R Z6832 u44 44) u108 108),Z1951,Z1951⟩,⟨Z2946,(R (R Z7712 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z489,(R Z4465 u127 127),Z489,Z489⟩,⟨Z1362,Z5588,Z1362,Z1362⟩,⟨Z2229,(R Z7076 u80 80),Z2229,Z2229⟩,Z3335⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4691 u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5782 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z7370 u40 40) u44 44) u108 108),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1031 84),Z5104,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u39 Z1770 39),Z6552,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2734,(R (R (R Z7539 u40 40) u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z283,Z4322,Z283,Z283⟩,⟨Z1196,Z5455,Z1196,Z1196⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R (R Z6868 u44 44) u64 64) u108 108),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z3017,Z7760,Z3017,Z3017⟩⟩,⟨⟨Z509,(R Z4512 u127 127),Z509,Z509⟩,⟨Z1408,Z5620,Z1408,Z1408⟩,⟨(R u45 Z2305 45),(R Z7166 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3427⟩,⟨⟨(R Z722 u77 77),(R Z4920 u127 127),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5988,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2512 113),(R Z7412 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3674⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,⟨Z1065,Z5128,Z1065,Z1065⟩,⟨Z1834,Z6673,Z1834,Z1834⟩,⟨(R Z2785 u126 126),(R (R Z7635 u24 24) u40 40),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4367 u127 127),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1292 93),(R Z5502 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z6954,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3091 124),(R (R Z7811 u40 40) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4535,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1441 84),Z5667,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2330 45),(R (R Z7241 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3500⟩,⟨⟨Z796,Z4973,Z796,Z796⟩,⟨(R u93 Z1580 93),Z6096,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),(R (R Z7431 u24 24) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4120 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1122,Z5159,Z1122,Z1122⟩,⟨(R Z1869 u108 108),(R (R Z6781 u24 24) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z7669 u24 24) u44 44) u108 108),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z455 u77 77),Z4427,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1332,Z5535,Z1332,Z1332⟩,⟨Z2182,(R (R Z7017 u44 44) u108 108),Z2182,Z2182⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z582,Z4602,Z582,Z582⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5716 u127 127),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2382,(R Z7289 u64 64),Z2382,Z2382⟩,Z3543⟩,⟨⟨(R u84 Z923 84),(R Z5001 u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1653 u80 80),(R Z6300 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2576 49),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,Z5007,Z934,Z934⟩,⟨Z1659,(R (R Z6320 u40 40) u80 80),Z1659,Z1659⟩,⟨(R u49 Z2589 49),(R (R Z7460 u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z154 8),Z4138,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1135,(R Z5177 u127 127),Z1135,Z1135⟩,⟨(R u109 Z1905 109),(R Z6788 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z7679 u24 24),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z470,Z4435,Z470,Z470⟩,⟨Z1346,(R Z5550 u127 127),Z1346,Z1346⟩,⟨Z2187,(R Z7026 u64 64),Z2187,Z2187⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z591 u44 44),Z4650,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1471 29),Z5732,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1017 84),Z5089,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1752,(R Z6449 u24 24),Z1752,Z1752⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7480 u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z244 u77 77),Z4167,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1172 u24 24),Z5436,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1963,(R (R Z6849 u44 44) u108 108),Z1963,Z1963⟩,⟨(R u62 Z2965 62),(R Z7729 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z498,Z4471,Z498,Z498⟩,⟨Z1380,Z5599,Z1380,Z1380⟩,⟨(R Z2236 u108 108),(R Z7120 u40 40),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3355⟩,⟨⟨Z685,(R Z4708 u127 127),Z685,Z685⟩,⟨(R u93 Z1497 93),(R Z5806 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7394 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1036 84),Z5110,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1789,(R (R (R Z6601 u40 40) u44 44) u108 108),Z1789,Z1789⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7573 u24 24),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z294 u72 72),Z4336,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u84 Z1228 84),Z5468,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z2003 39),(R Z6932 u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z3029 124),(R (R Z7777 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z522,Z4518,Z522,Z522⟩,⟨Z1413,Z5638,Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R Z7192 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3454⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4956,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1531 93),Z6008,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R Z7417 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4086,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),Z5138,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z6726,Z1848,Z1848⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z7642 u24 24) u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z4380,(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1310,Z5514,Z1310,Z1310⟩,⟨Z2144,(R Z6977 u24 24),Z2144,Z2144⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7820 u44 44) u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z562,Z4556,Z562,Z562⟩,⟨(R u124 Z1446 124),(R Z5679 u127 127),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z7265 u40 40) u44 44) u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3524⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4981,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6164,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2550 113),(R (R Z7436 u40 40) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z957 u20 20),(R Z5020 u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6332 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7464 u40 40) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z176,Z4143,Z176,Z176⟩,⟨Z1142,Z5418,Z1142,Z1142⟩,⟨Z1943,(R (R Z6811 u44 44) u108 108),Z1943,Z1943⟩,⟨(R u49 Z2907 49),(R (R Z7690 u44 44) u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z476,Z4444,Z476,Z476⟩,⟨Z1354,(R Z5558 u127 127),Z1354,Z1354⟩,⟨Z2209,(R Z7068 u80 80),Z2209,Z2209⟩,Z3324⟩,⟨⟨Z605,Z4656,Z605,Z605⟩,⟨(R u29 Z1477 29),(R Z5742 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1022 84),Z5093,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1757,(R Z6476 u24 24),Z1757,Z1757⟩,⟨(R u49 Z2687 49),(R Z7501 u24 24),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4186 u127 127),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1180,Z5443,Z1180,Z1180⟩,⟨Z1972,(R Z6859 u40 40),Z1972,Z1972⟩,⟨(R u124 Z2986 124),(R (R Z7748 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z502,Z4486,Z502,Z502⟩,⟨Z1386,(R Z5607 u127 127),Z1386,Z1386⟩,⟨(R Z2240 u108 108),Z7141,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3378⟩,⟨⟨Z695,Z4909,Z695,Z695⟩,⟨(R u29 Z1502 29),(R Z5846 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),(R Z7402 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4051,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1040 84),Z5117,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1814 u103 103),(R (R Z6632 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u62 Z2754 62),(R Z7587 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z299 u72 72),Z4346,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5476,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6938 u40 40) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z3051 u127 127),(R (R (R Z7781 u44 44) u64 64) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z542,Z4527,Z542,Z542⟩,⟨Z1425,Z5654,Z1425,Z1425⟩,⟨(R u109 Z2319 109),(R (R Z7201 u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3488⟩,⟨⟨Z789,Z4961,Z789,Z789⟩,⟨Z1553,Z6036,Z1553,Z1553⟩,⟨Z2522,(R (R Z7424 u24 24) u80 80),Z2522,Z2522⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4101,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,Z5143,Z1102,Z1102⟩,⟨Z1856,(R Z6749 u80 80),Z1856,Z1856⟩,⟨(R u39 Z2801 39),(R (R (R Z7653 u24 24) u44 44) u108 108),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4418 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,Z5521,Z1321,Z1321⟩,⟨(R Z2158 u44 44),(R (R Z6994 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z568,Z4572,Z568,Z568⟩,⟨(R u84 Z1450 84),Z5693,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7273 u44 44) u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3531⟩,⟨⟨Z883,Z4986,Z883,Z883⟩,⟨(R Z1629 u64 64),Z6192,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2554 113),(R Z7440 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z967 84),(R Z5028 u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6376 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4148,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1146,Z5424,Z1146,Z1146⟩,⟨(R Z1948 u40 40),(R Z6825 u24 24),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2933 113),(R (R (R Z7705 u40 40) u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z485,Z4450,Z485,Z485⟩,⟨Z1358,(R Z5576 u127 127),Z1358,Z1358⟩,⟨(R Z2213 u44 44),(R Z7073 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3328⟩,⟨⟨(R Z615 u108 108),Z4673,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1485 93),(R Z5773 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z7355 u44 44) u108 108),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1027 84),(R Z5101 u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1762,Z6524,Z1762,Z1762⟩,⟨(R u113 Z2714 113),(R Z7521 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z272,Z4318,Z272,Z272⟩,⟨Z1186,Z5449,Z1186,Z1186⟩,⟨Z1976,(R (R Z6865 u44 44) u108 108),Z1976,Z1976⟩,⟨Z2999,(R (R Z7752 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z506,Z4496,Z506,Z506⟩,⟨Z1394,(R Z5616 u127 127),Z1394,Z1394⟩,⟨(R u45 Z2301 45),(R (R Z7153 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3397⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4914,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),Z5976,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2509 113),(R Z7408 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4066,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1051 29),Z5122,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1821,(R (R Z6648 u44 44) u108 108),Z1821,Z1821⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7612 u44 44) u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),Z4351,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1281 93),(R Z5493 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R Z6943 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3085 124),(R (R (R Z7800 u40 40) u44 44) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z546,Z4531,Z546,Z546⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5662 u127 127),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2325 109),(R Z7235 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3495⟩,⟨⟨Z793,Z4968,Z793,Z793⟩,⟨(R u29 Z1564 29),Z6084,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),(R (R Z7428 u24 24) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4117 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1118 u24 24),Z5152,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1865 u108 108),Z6775,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R (R Z7666 u24 24) u40 40) u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4424,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1328,(R Z5531 u127 127),Z1328,Z1328⟩,⟨Z2172,(R Z7012 u40 40),Z2172,Z2172⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z576,Z4595,Z576,Z576⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5710,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2360 109),Z7284,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3538⟩,⟨⟨(R u84 Z920 84),Z4993,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1645,(R (R Z6265 u44 44) u108 108),Z1645,Z1645⟩,⟨(R u113 Z2558 113),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z5042,Z979,Z979⟩,⟨Z1736,(R (R Z6424 u44 44) u108 108),Z1736,Z1736⟩,⟨Z2626,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z4155,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1161,Z5431,Z1161,Z1161⟩,⟨Z1953,Z6834,Z1953,Z1953⟩,⟨(R u62 Z2952 62),(R (R Z7714 u44 44) u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z491,(R Z4466 u127 127),Z491,Z491⟩,⟨Z1368,Z5592,Z1368,Z1368⟩,⟨Z2230,(R Z7078 u80 80),Z2230,Z2230⟩,Z3337⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4692 u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1490 93),Z5796,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2469,(R (R Z7377 u44 44) u108 108),Z2469,Z2469⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1032 84),Z5105,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u39 Z1771 39),Z6556,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7546 u44 44) u108 108),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z290,Z4326,Z290,Z290⟩,⟨Z1197,Z5457,Z1197,Z1197⟩,⟨(R (R u39 Z1999 39) u40 40),Z6874,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z3018,(R Z7762 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z510,Z4513,Z510,Z510⟩,⟨Z1409,(R Z5624 u127 127),Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R Z7169 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3433⟩,⟨⟨(R u79 Z767 79),Z4952,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5992,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2513 113),(R Z7413 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4078,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z5131,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6676,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z7636 u24 24) u44 44) u108 108),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z355 8),(R Z4368 u127 127),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u93 Z1293 93),Z5509,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R (R Z6964 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3093 124),(R (R Z7814 u40 40) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4536,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1442,(R Z5671 u127 127),Z1442,Z1442⟩,⟨(R u45 Z2331 45),Z7243,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3503⟩,⟨⟨(R u8 Z797 8),Z4974,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u93 Z1581 93),(R Z6097 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R (R Z7432 u24 24) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3722⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,⟨Z1124,Z5160,Z1124,Z1124⟩,⟨(R Z1870 u108 108),(R Z6782 u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7670 u24 24) u44 44) u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z459,Z4428,Z459,Z459⟩,⟨Z1335,Z5536,Z1335,Z1335⟩,⟨(R Z2183 u108 108),(R (R Z7018 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z586,Z4603,Z586,Z586⟩,⟨(R u124 Z1458 124),Z5718,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2383 45),(R Z7291 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3564⟩,⟨⟨(R u84 Z924 84),Z5002,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1655 u80 80),(R (R Z6304 u24 24) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),(R Z7455 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,(R Z5011 u127 127),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),(R (R (R (R Z7461 u40 40) u44 44) u80 80) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z159 8),Z4139,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1136,Z5178,Z1136,Z1136⟩,⟨(R u109 Z1906 109),(R Z6789 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R Z7681 u24 24) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z471,Z4436,Z471,Z471⟩,⟨Z1349,Z5552,Z1349,Z1349⟩,⟨(R Z2188 u108 108),(R Z7030 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R (R Z3314 u120 120) u126 126) u127 127)⟩,⟨⟨Z593,Z4651,Z593,Z593⟩,⟨(R u29 Z1473 29),Z5733,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7303 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1018 84),Z5090,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1753,(R Z6460 u24 24),Z1753,Z1753⟩,⟨(R u124 Z2668 124),(R (R Z7482 u64 64) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z247,Z4170,Z247,Z247⟩,⟨(R Z1173 u24 24),Z5437,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1966,(R Z6855 u64 64),Z1966,Z1966⟩,⟨(R Z2970 u60 60),(R (R Z7734 u44 44) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z499,Z4472,Z499,Z499⟩,⟨Z1381,Z5601,Z1381,Z1381⟩,⟨(R Z2237 u108 108),(R Z7127 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3357⟩,⟨⟨Z686,Z4906,Z686,Z686⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5810 u127 127),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R Z2485 u80 80),(R (R Z7399 u24 24) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3946,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1037 84),(R Z5114 u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1800,(R (R (R Z6604 u40 40) u44 44) u108 108),Z1800,Z1800⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7576 u24 24),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z295 u72 72),Z4342,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1229,(R Z5472 u127 127),Z1229,Z1229⟩,⟨Z2067,(R Z6933 u80 80),Z2067,Z2067⟩,⟨(R u124 Z3033 124),(R (R Z7778 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z536,Z4519,Z536,Z536⟩,⟨Z1414,(R Z5642 u127 127),Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3455⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4957,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1532 93),Z6016,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2518 113),(R Z7419 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4088,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1091,Z5139,Z1091,Z1091⟩,⟨Z1850,Z6727,Z1850,Z1850⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R (R Z7645 u24 24) u44 44) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z4395,(R (R (R u8 Z377 8) u24 24) u40 40),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨Z1311,Z5515,Z1311,Z1311⟩,⟨Z2146,(R (R Z6985 u44 44) u108 108),Z2146,Z2146⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7821 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z565,Z4564,Z565,Z565⟩,⟨(R u84 Z1447 84),Z5687,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2336 45),(R Z7267 u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3525⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4982,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R Z6176 u80 80),Z1606,Z1606⟩,⟨(R u113 Z2551 113),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z958 u20 20),Z5022,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6340 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7465 u40 40) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4144,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1143,Z5419,Z1143,Z1143⟩,⟨(R Z1945 u40 40),(R (R Z6821 u24 24) u40 40),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2921 113),(R Z7696 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,Z4446,Z478,Z478⟩,⟨Z1355,Z5567,Z1355,Z1355⟩,⟨(R Z2210 u44 44),(R Z7069 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3325⟩,⟨⟨(R Z612 u80 80),(R Z4670 u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1480 29),(R Z5746 u127 127),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2435,(R Z7339 u24 24),Z2435,Z2435⟩,Z3594⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u84 Z1023 84),Z5095,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1759,(R Z6477 u24 24),Z1759,Z1759⟩,⟨(R u49 Z2688 49),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4187 u127 127),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1181,Z5445,Z1181,Z1181⟩,⟨Z1973,(R Z6860 u40 40),Z1973,Z1973⟩,⟨(R u124 Z2987 124),(R (R Z7749 u44 44) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z503,Z4488,Z503,Z503⟩,⟨Z1388,Z5610,Z1388,Z1388⟩,⟨(R u45 Z2297 45),(R Z7147 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3392⟩,⟨⟨Z696,Z4910,Z696,Z696⟩,⟨(R u29 Z1503 29),(R Z5856 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2506 113),(R (R Z7403 u40 40) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4052,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1041 84),Z5118,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1815,(R (R Z6636 u44 44) u108 108),Z1815,Z1815⟩,⟨Z2770,(R (R Z7590 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z300,Z4347,Z300,Z300⟩,⟨Z1254,(R Z5480 u127 127),Z1254,Z1254⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z6939 u44 44) u80 80) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3079 124),(R (R (R Z7797 u40 40) u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u79 Z543 79),Z4528,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5656,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2320 109),(R Z7214 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3489⟩,⟨⟨Z790,(R Z4965 u127 127),Z790,Z790⟩,⟨(R u29 Z1554 29),Z6052,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),(R (R Z7425 u24 24) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4102,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R Z5147 u127 127),Z1114,Z1114⟩,⟨Z1857,(R (R Z6757 u44 44) u108 108),Z1857,Z1857⟩,⟨(R u39 Z2804 39),(R (R (R (R Z7660 u24 24) u40 40) u44 44) u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4419 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,Z5523,Z1322,Z1322⟩,⟨(R Z2159 u44 44),(R (R Z7002 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z570,(R Z4587 u127 127),Z570,Z570⟩,⟨Z1451,(R Z5697 u127 127),Z1451,Z1451⟩,⟨(R u109 Z2356 109),(R (R Z7274 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3533⟩,⟨⟨(R Z905 u20 20),(R Z4990 u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z6208 u44 44) u108 108),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R Z7441 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z968 84),Z5036,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1712,Z6392,Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4151,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1147,Z5425,Z1147,Z1147⟩,⟨Z1949,(R (R Z6828 u24 24) u64 64),Z1949,Z1949⟩,⟨(R u113 Z2939 113),(R Z7708 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z486,Z4451,Z486,Z486⟩,⟨Z1359,(R Z5580 u127 127),Z1359,Z1359⟩,⟨(R Z2214 u44 44),(R (R Z7074 u40 40) u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3331⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4675,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),Z5774,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u40 40) u64 64),Z7357,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1028 84),Z5102,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1763,(R (R Z6541 u44 44) u108 108),Z1763,Z1763⟩,⟨(R u113 Z2719 113),(R (R Z7524 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z281,Z4319,Z281,Z281⟩,⟨Z1193,(R Z5453 u127 127),Z1193,Z1193⟩,⟨(R u39 Z1989 39),(R (R Z6866 u44 44) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z3012,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z507,(R Z4510 u127 127),Z507,Z507⟩,⟨Z1406,Z5618,Z1406,Z1406⟩,⟨(R u45 Z2302 45),(R (R Z7154 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3399⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4915,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5980,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2510 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1056 29),(R Z5126 u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1822,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1822,Z1822⟩,⟨(R Z2783 u120 120),(R (R Z7613 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4352,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1286 93),Z5494,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R (R Z6945 u64 64) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3087 124),(R (R (R (R Z7802 u40 40) u44 44) u64 64) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z547,Z4532,Z547,Z547⟩,⟨(R (R Z1439 u20 20) u60 60),Z5663,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z7237 u24 24) u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3496⟩,⟨⟨(R u8 Z794 8),Z4970,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u29 Z1566 29),Z6088,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2527 49),(R (R Z7429 u24 24) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4118 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1119 u24 24),(R Z5156 u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1866 u108 108),(R Z6779 u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7667 u24 24) u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4425,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1329,Z5532,Z1329,Z1329⟩,⟨Z2179,(R Z7013 u40 40),Z2179,Z2179⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z577,Z4596,Z577,Z577⟩,⟨(R u124 Z1455 124),Z5711,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2362 109),(R Z7286 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3540⟩,⟨⟨(R u84 Z921 84),Z4995,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1647,(R (R Z6268 u44 44) u108 108),Z1647,Z1647⟩,⟨Z2574,(R (R Z7452 u64 64) u80 80),Z2574,Z2574⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3852,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,(R Z5046 u127 127),Z980,Z980⟩,⟨Z1737,Z6432,Z1737,Z1737⟩,⟨Z2628,(R Z7475 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z4162,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z5432,Z1167,Z1167⟩,⟨Z1954,Z6835,Z1954,Z1954⟩,⟨(R u62 Z2953 62),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z492,(R Z4467 u127 127),Z492,Z492⟩,⟨Z1369,Z5593,Z1369,Z1369⟩,⟨Z2231,(R (R (R Z7111 u24 24) u44 44) u108 108),Z2231,Z2231⟩,Z3339⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4705 u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1492 93),Z5797,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2475,(R (R Z7378 u44 44) u108 108),Z2475,Z2475⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1033 84),Z5106,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u39 Z1782 39),Z6564,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u56 Z2738 56),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z291,Z4327,Z291,Z291⟩,⟨Z1198,Z5458,Z1198,Z1198⟩,⟨(R (R u39 Z2000 39) u40 40),(R Z6880 u64 64),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R Z3020 u60 60),(R (R (R Z7769 u40 40) u44 44) u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z511,Z4514,Z511,Z511⟩,⟨Z1410,Z5632,Z1410,Z1410⟩,⟨(R u45 Z2310 45),(R (R Z7181 u44 44) u108 108),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3434⟩,⟨⟨(R u79 Z768 79),Z4953,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 Z1527 93),Z5996,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),(R Z7414 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4079,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z5132,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6680,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2787,(R Z7638 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z358 8),Z4370,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1304,Z5510,Z1304,Z1304⟩,⟨(R u109 Z2122 109),(R Z6970 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3096 124),(R (R Z7816 u40 40) u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4550 u127 127),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u124 Z1443 124),Z5673,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7247 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4978 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6120,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4132,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1132,(R Z5164 u127 127),Z1132,Z1132⟩,⟨Z1871,(R Z6784 u80 80),Z1871,Z1871⟩,⟨(R u56 Z2841 56),(R (R (R Z7671 u24 24) u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z460,Z4430,Z460,Z460⟩,⟨Z1336,Z5537,Z1336,Z1336⟩,⟨(R Z2184 u108 108),(R (R Z7019 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z587 u44 44),Z4604,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5719,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7294 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3566⟩,⟨⟨Z926,Z5003,Z926,Z926⟩,⟨(R Z1656 u80 80),(R Z6312 u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2578 49),(R Z7456 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3797,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z953,Z5014,Z953,Z953⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z7462 u40 40) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z165 u20 20),Z4140,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1137,(R Z5182 u127 127),Z1137,Z1137⟩,⟨(R Z1920 u103 103),(R Z6790 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2895 49),(R (R Z7684 u24 24) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z472,Z4442,Z472,Z472⟩,⟨Z1350,Z5553,Z1350,Z1350⟩,⟨Z2189,(R Z7033 u64 64),Z2189,Z2189⟩,Z3318⟩,⟨⟨Z594,Z4654,Z594,Z594⟩,⟨(R u29 Z1474 29),(R Z5737 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2409 109),(R Z7320 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1020 84),Z5091,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1755,(R (R Z6464 u24 24) u40 40),Z1755,Z1755⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7484 u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u8 Z249 8),Z4171,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1177,Z5438,Z1177,Z1177⟩,⟨Z1969,(R (R (R Z6856 u40 40) u44 44) u108 108),Z1969,Z1969⟩,⟨(R u124 Z2975 124),(R (R (R Z7741 u40 40) u44 44) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z500,Z4476,Z500,Z500⟩,⟨Z1382,Z5602,Z1382,Z1382⟩,⟨(R Z2238 u108 108),(R (R Z7130 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3373⟩,⟨⟨Z692,Z4907,Z692,Z692⟩,⟨Z1500,Z5838,Z1500,Z1500⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7400 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3970 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1038 84),Z5115,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1812 u103 103),(R Z6613 u40 40),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2750 56),(R (R Z7577 u24 24) u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z296 u72 72),Z4343,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u84 Z1232 84),Z5474,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6934 u24 24) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u124 Z3034 124),(R (R Z7779 u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u79 Z539 79),Z4520,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1416,(R Z5646 u127 127),Z1416,Z1416⟩,⟨(R u109 Z2316 109),(R Z7197 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3456⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4959,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1534 93),Z6020,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4094,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z5141,Z1095,Z1095⟩,⟨Z1851,(R Z6730 u64 64),Z1851,Z1851⟩,⟨(R u56 Z2796 56),(R (R Z7651 u24 24) u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),Z4403,(R (R (R u8 Z378 8) u24 24) u40 40),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨Z1316,Z5516,Z1316,Z1316⟩,⟨Z2156,Z6987,Z2156,Z2156⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z566,Z4568,Z566,Z566⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5688,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7269 u40 40),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3527⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4984,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1627 u24 24),Z6180,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2552 113),(R Z7438 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z959 u20 20),Z5023,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6348 u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R (R (R Z7467 u40 40) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4146,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1144,Z5420,Z1144,Z1144⟩,⟨(R Z1946 u40 40),(R (R (R Z6822 u24 24) u44 44) u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2927 113),(R (R Z7698 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z480,Z4447,Z480,Z480⟩,⟨Z1356,(R Z5571 u127 127),Z1356,Z1356⟩,⟨(R Z2211 u44 44),(R (R Z7070 u24 24) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3326⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4671 u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5760 u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z7341 u24 24),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1025 84),Z5096,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1760,(R Z6488 u24 24),Z1760,Z1760⟩,⟨(R u113 Z2708 113),(R Z7507 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4188 u127 127),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1182,Z5447,Z1182,Z1182⟩,⟨Z1974,(R (R Z6863 u44 44) u108 108),Z1974,Z1974⟩,⟨(R u124 Z2988 124),(R (R Z7750 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z504,Z4494,Z504,Z504⟩,⟨Z1389,Z5611,Z1389,Z1389⟩,⟨(R u45 Z2298 45),(R Z7149 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3393⟩,⟨⟨Z714,Z4911,Z714,Z714⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5902,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2507 113),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4062,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,Z5120,Z1042,Z1042⟩,⟨(R Z1817 u103 103),(R (R Z6640 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2779,Z7592,Z2779,Z2779⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z4349,(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨(R u29 Z1255 29),Z5488,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6940 u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3080 124),(R (R (R Z7798 u40 40) u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u79 Z544 79),Z4529,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1436 u60 60),Z5657,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2322 109),(R (R Z7230 u24 24) u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩,⟨⟨(R u8 Z791 8),Z4966,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u29 Z1555 29),Z6064,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4103,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1116 u24 24),Z5150,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1860,Z6759,Z1860,Z1860⟩,⟨(R u39 Z2807 39),(R (R Z7662 u24 24) u40 40),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4420 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,Z5525,Z1323,Z1323⟩,⟨Z2170,(R Z7008 u64 64),Z2170,Z2170⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R (R Z7832 u44 44) u64 64) u108 108),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z571,(R Z4588 u127 127),Z571,Z571⟩,⟨(R u124 Z1452 124),(R Z5701 u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2357 109),(R (R Z7275 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3534⟩,⟨⟨(R Z906 u20 20),Z4991,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1631 u24 24) u64 64),Z6224,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z970 84),Z5037,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1723,Z6412,Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4152,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1148,Z5426,Z1148,Z1148⟩,⟨(R Z1950 u40 40),(R Z6831 u40 40),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2942,(R (R Z7711 u40 40) u64 64),Z2942,Z2942⟩⟩,⟨⟨Z488,Z4452,Z488,Z488⟩,⟨Z1360,Z5587,Z1360,Z1360⟩,⟨Z2215,(R (R (R Z7075 u44 44) u80 80) u108 108),Z2215,Z2215⟩,Z3333⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4676,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),(R Z5778 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R Z7363 u44 44) u108 108),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1029 84),Z5103,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1765,(R (R Z6544 u44 44) u108 108),Z1765,Z1765⟩,⟨Z2731,(R (R Z7532 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z282,Z4320,Z282,Z282⟩,⟨Z1195,Z5454,Z1195,Z1195⟩,⟨(R u39 Z1996 39),(R (R Z6867 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z3016,Z7754,Z3016,Z3016⟩⟩,⟨⟨Z508,(R Z4511 u127 127),Z508,Z508⟩,⟨Z1407,Z5619,Z1407,Z1407⟩,⟨(R u45 Z2303 45),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3417⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4916,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),(R Z5984 u24 24),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),(R (R Z7411 u24 24) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3672⟩⟩,⟨⟨⟨Z87,Z4070,Z87,Z87⟩,⟨(R u29 Z1057 29),Z5127,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,Z6656,Z1828,Z1828⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R (R Z7617 u44 44) u64 64) u108 108),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4366 u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R Z5498 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),(R (R Z6952 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3089 124),(R Z7808 u40 40),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z548,Z4534,Z548,Z548⟩,⟨Z1440,Z5665,Z1440,Z1440⟩,⟨Z2329,(R Z7240 u40 40),Z2329,Z2329⟩,Z3498⟩,⟨⟨(R u8 Z795 8),Z4972,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u29 Z1568 29),Z6092,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2528 49),(R (R Z7430 u24 24) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4119 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1121 u24 24),Z5158,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1868 u108 108),(R Z6780 u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z7668 u24 24) u44 44) u108 108),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4426,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1330,Z5533,Z1330,Z1330⟩,⟨Z2180,(R (R Z7016 u44 44) u108 108),Z2180,Z2180⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z579,Z4599,Z579,Z579⟩,⟨(R u84 Z1456 84),Z5712,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2364 109),Z7287,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3542⟩,⟨⟨(R u84 Z922 84),Z4997,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1650,(R Z6296 u80 80),Z1650,Z1650⟩,⟨Z2575,(R (R Z7453 u40 40) u80 80),Z2575,Z2575⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,(R Z5050 u127 127),Z988,Z988⟩,⟨Z1749,Z6440,Z1749,Z1749⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7478 u64 64) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4163,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1170 u24 24),Z5433,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1961,(R Z6838 u64 64),Z1961,Z1961⟩,⟨(R u62 Z2963 62),(R Z7722 u64 64),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z496,(R Z4468 u127 127),Z496,Z496⟩,⟨Z1370,(R Z5597 u127 127),Z1370,Z1370⟩,⟨Z2232,(R Z7114 u24 24),Z2232,Z2232⟩,Z3341⟩,⟨⟨Z671,(R Z4706 u127 127),Z671,Z671⟩,⟨(R u93 Z1493 93),(R Z5801 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2482 u108 108),(R (R Z7379 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1034 84),Z5108,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u39 Z1783 39),(R (R Z6573 u44 44) u108 108),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7567 u24 24),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z292,Z4328,Z292,Z292⟩,⟨Z1199,Z5459,Z1199,Z1199⟩,⟨(R (R u39 Z2001 39) u40 40),Z6897,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R Z3023 u60 60),(R Z7772 u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z512,Z4515,Z512,Z512⟩,⟨Z1411,Z5633,Z1411,Z1411⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7190 u24 24) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3451⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4954,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z6001 u44 44) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),(R (R Z7415 u40 40) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4080,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z5133,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,(R Z6688 u64 64),Z1845,Z1845⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7639 u24 24),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u8 Z364 8),Z4374,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1307,Z5511,Z1307,Z1307⟩,⟨Z2133,(R (R Z6974 u24 24) u40 40),Z2133,Z2133⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7818 u44 44) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4551 u127 127),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1444 84),Z5674,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2333 45),(R (R Z7250 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4979,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z6132,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R Z7434 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4135,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1133,Z5172,Z1133,Z1133⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6785 u40 40) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z465,Z4432,Z465,Z465⟩,⟨Z1341,(R Z5541 u127 127),Z1341,Z1341⟩,⟨(R Z2185 u108 108),(R (R Z7020 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z588 u44 44),(R Z4619 u127 127),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1468 29),Z5720,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),(R (R Z7295 u24 24) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3572⟩,⟨⟨Z927,Z5005,Z927,Z927⟩,⟨(R Z1657 u80 80),(R Z6316 u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2579 49),(R Z7457 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32667 ok32667)
