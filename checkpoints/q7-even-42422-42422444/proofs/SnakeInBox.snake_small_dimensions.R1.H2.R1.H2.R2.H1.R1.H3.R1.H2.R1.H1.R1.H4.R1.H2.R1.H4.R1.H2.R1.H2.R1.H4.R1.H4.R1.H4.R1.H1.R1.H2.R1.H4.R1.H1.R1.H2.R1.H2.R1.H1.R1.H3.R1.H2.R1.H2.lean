import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s25176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100062672109592) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 7896161326730020814902) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948557) (lf 7969849215037097885734) (lf 16174948557) (lf 16174948557)) (lf 3318163)) (node (node (lf 1663115) (lf 7896026204447548293148) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 9150611998930776129622) (lf 12282388643) (lf 12282388643)) (lf 190221015138330) (lf 3342663)) (node (node (lf 46732801122323) (lf 131953878499386) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009373) (lf 1103473178237517846) (lf 4094009373) (lf 4094009373)) (lf 13355929156955920744490) (lf 3506557)) (node (node (lf 4228112411) (lf 963864885371519020) (lf 4228112411) (lf 4228112411)) (node (lf 14564237449) (lf 1130514570432561222) (lf 14564237449) (lf 14564237449)) (lf 2056371) (lf 918836587893719098))) (node (node (node (lf 1335431) (lf 1026937269984591896) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 1116992771199942710) (lf 130303739076749) (lf 130303739076749)) (lf 1744981) (lf 3326223)) (node (node (lf 7527046280383705464964) (lf 8855392004271011168284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098977826827436180) (lf 138000118751274) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7181492323) (lf 3473755)) (node (node (lf 954862087049461892) (lf 126458199326806) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5033746499) (lf 1130511268944838682) (lf 5033746499) (lf 5033746499)) (lf 15906676941) (lf 9329000472)) (node (node (lf 11476983971) (lf 819754095341912116) (lf 11476983971) (lf 11476983971)) (node (lf 113263389532298) (lf 7453115184498247565320) (lf 113263389532298) (lf 113263389532298)) (lf 8121147479) (lf 10469212184))) (node (node (node (lf 4630618117) (lf 136347495776280) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 954875278302806092) (lf 7449600047) (lf 7449600047)) (lf 122610110881943) (lf 3260711)) (node (node (lf 1433735) (lf 116559775957036) (lf 1433735) (lf 1433735)) (node (lf 855784546461073558) (lf 1130522262853320712) (lf 855784546461073558) (lf 855784546461073558)) (lf 9003074083391570215076) (lf 3359079)) (node (node (lf 48929945346069) (lf 7527082324569524437036) (lf 48929945346069) (lf 48929945346069)) (node (lf 125908377182403) (lf 1130500274633703462) (lf 125908377182403) (lf 125908377182403)) (lf 131407076245678) (lf 14362402902)) (node (node (lf 1026915284114751620) (lf 7896161325630509187124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 7674521151578461880332) (lf 114912724033677) (lf 114912724033677)) (lf 1693419988264583256) (lf 14227767320))) (node (node (node (lf 1368199) (lf 7527046286976412385308) (lf 1368199) (lf 1368199)) (node (lf 11879702701) (lf 8486466160781729382484) (lf 11879702701) (lf 11879702701)) (lf 8120901719) (lf 3359035)) (node (node (lf 11879456905) (lf 136351522422836) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 1071933684980760588) (lf 34638576050203) (lf 34638576050203)) (lf 1974503) (lf 3424627)) (node (node (lf 85772310036618) (lf 8412553061706957799468) (lf 85772310036618) (lf 85772310036618)) (node (lf 98531217821735768159698950) (lf 138003608846378) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974931) (lf 1116987274648551468)) (node (node (lf 58827831877675) (lf 8855473082258443518004) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 7674701301061115166742) (lf 14027448519) (lf 14027448519)) (lf 1153058959936815324) (lf 1116987273641295896)))) (node (node (node (node (lf 286731) (lf 963872580610506776) (lf 286731) (lf 286731)) (node (lf 33538124898341) (lf 8855392018564662329398) (lf 33538124898341) (lf 33538124898341)) (node (lf 1080978823360118928) (lf 999913479773749318) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3178761)) (node (node (lf 42334217805837) (lf 8855256896282189807644) (lf 42334217805837) (lf 42334217805837)) (node (lf 6863008549520194945170) (lf 1080981565830152278) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 121510263619740) (lf 3375445)) (node (node (lf 46732801187861) (lf 125358016593996) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 1130507970141470742) (lf 4228341791) (lf 4228341791)) (lf 7315742821) (lf 3408255)) (node (node (lf 1335331) (lf 9150611975841031946284) (lf 1335331) (lf 1335331)) (node (lf 1712265) (lf 1130517869235929162) (lf 1712265) (lf 1712265)) (lf 9224480056518695862450) (lf 112159515033676))) (node (node (node (lf 1597579) (lf 1117009263874179096) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 8855392020763685584954) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12544308436063486509076) (lf 3211543)) (node (node (lf 647185) (lf 1026906484061798428) (lf 647185) (lf 647185)) (node (lf 3691405335) (lf 1130480481410842632) (lf 3691405335) (lf 3691405335)) (lf 15504007363) (lf 3375457)) (node (node (lf 47832446984211) (lf 126459138850916) (lf 47832446984211) (lf 47832446984211)) (node (lf 15235326147) (lf 1130522264061280282) (lf 15235326147) (lf 15235326147)) (lf 1957999) (lf 11543085063)) (node (node (lf 15235113123) (lf 7822257255745224917044) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 7010510420318724866056) (lf 44535388921925) (lf 44535388921925)) (lf 974903) (lf 837755296490422296))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 8486466156383682871372) (lf 16040468655) (lf 16040468655)) (lf 118211661586583) (lf 3244331)) (node (node (lf 1187857) (lf 11543593004) (lf 1187857) (lf 1187857)) (node (lf 1107989974220062870) (lf 1130485979237498892) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 61029808136231) (lf 3441003)) (node (node (lf 48929945329673) (lf 8486313016404165951532) (lf 48929945329673) (lf 48929945329673)) (node (lf 14295801989) (lf 1130517866820010022) (lf 14295801989) (lf 14295801989)) (lf 1657386792662171728) (lf 15436144742)) (node (node (lf 10846928735012479320070) (lf 8855392017465150701620) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707800064226900869260) (lf 7010438369321756573716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056379) (lf 868376))) (node (node (node (lf 9739988966106397196292) (lf 8855211860285916020764) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 132503030833297) (lf 1026937270387376212) (lf 132503030833297) (lf 132503030833297)) (lf 5973385241) (lf 3506491)) (node (node (lf 1204243) (lf 117659958689846) (lf 1204243) (lf 1204243)) (node (lf 11584834534455803985946) (lf 1130493676355878932) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 2040037) (lf 3408249)) (node (node (lf 1286173) (lf 9150422824656682041388) (lf 1286173) (lf 1286173)) (node (lf 118211393151171) (lf 1130512369932877872) (lf 118211393151171) (lf 118211393151171)) (lf 13651122103079349665842) (lf 963869285632622644)) (node (node (lf 90068884532267570048622602) (lf 9150666023434607001652) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 7674728322658879438870) (lf 14966972619) (lf 14966972619)) (lf 25636552766) (lf 963869282075574296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994970222805016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238057828838834188) (lf 8855401025763917086774) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 712787) (lf 3178765)) (node (node (lf 95118293082253) (lf 837755299711893532) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538661834789) (lf 1117018059967381604) (lf 33538661834789) (lf 33538661834789)) (lf 14967029966) (lf 3490133)) (node (node (lf 117110136283283) (lf 136353133035596) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292335) (lf 1130522263792844822) (lf 12819292335) (lf 12819292335)) (lf 7584194637) (lf 1105944)) (node (node (lf 3422871587) (lf 1080958476085968940) (lf 3422871587) (lf 3422871587)) (node (lf 5167996995) (lf 1130522267685158992) (lf 5167996995) (lf 5167996995)) (lf 958517) (lf 1117009265149542484))) (node (node (node (lf 7158066364012550996100) (lf 1080981565829988376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719399) (lf 8855464078357723643962) (lf 3288719399) (lf 3288719399)) (lf 9003002017000365523092) (lf 3195163)) (node (node (lf 385055) (lf 8855473069064303984668) (lf 385055) (lf 385055)) (node (lf 34638307680295) (lf 1130493675550572552) (lf 34638307680295) (lf 34638307680295)) (lf 13134604257418382426180) (lf 3490145)) (node (node (lf 84023517546408279781031942) (lf 15435907174) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8338874188302428700867) (lf 1130496975964553252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7449960551) (lf 12080734260)) (node (node (lf 125905692565667) (lf 8855274923874838855732) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 7674728314962298044424) (lf 44535388872717) (lf 44535388872717)) (lf 16712130791) (lf 1035913683047514136))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 8855464088253328293964) (lf 12819226791) (lf 12819226791)) (lf 9076798002144061571222) (lf 3178801)) (node (node (lf 3288473609) (lf 102266661453876) (lf 3288473609) (lf 3288473609)) (node (lf 8120623129) (lf 1130496974353940492) (lf 8120623129) (lf 8120623129)) (lf 16040911047) (lf 3375473)) (node (node (lf 2080612379) (lf 6863008545114027376684) (lf 2080612379) (lf 2080612379)) (node (lf 125907840311429) (lf 1130534359494672422) (lf 125907840311429) (lf 125907840311429)) (lf 16175194289) (lf 1138794)) (node (node (lf 127005875298467) (lf 963869283418030132) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 1071978767037874196) (lf 1695823) (lf 1695823)) (lf 2105595) (lf 819749693805658136))) (node (node (node (lf 79174032212100) (lf 7527082315773431414812) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959857203) (lf 8855473099850629562452) (lf 3959857203) (lf 3959857203)) (lf 136903762043093) (lf 3277119)) (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078618) (lf 1130507970007253012) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 61030211084363) (lf 3506553)) (node (node (lf 10537361557) (lf 918828889097732140) (lf 10537361557) (lf 10537361557)) (node (lf 1630405) (lf 138003608895536) (lf 1630405) (lf 1630405)) (lf 2007251) (lf 1116991672695062580)) (node (node (lf 102815948431523) (lf 837769593363054646) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 999917874599100438) (lf 16040845519) (lf 16040845519)) (lf 2105585) (lf 1080962874132037656)))) (node (node (node (node (lf 1335429) (lf 112157300195352) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 1035927976967716918) (lf 130303739125925) (lf 130303739125925)) (lf 14295916691) (lf 3211535)) (node (node (lf 112711552835717) (lf 918820093004709916) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538661720085) (lf 9150666050922397696102) (lf 33538661720085) (lf 33538661720085)) (lf 2883664) (lf 3490135)) (node (node (lf 117110136283269) (lf 14227947604) (lf 117110136283269) (lf 117110136283269)) (node (lf 2105535) (lf 1130494776270176282) (lf 2105535) (lf 2105535)) (lf 7315497005) (lf 100064886702104)) (node (node (lf 11208532131) (lf 7527091336166825705524) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 138003609223256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007221) (lf 131950724382826))) (node (node (node (lf 2483101701) (lf 126450951569432) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 1080966172667363386) (lf 4228243499) (lf 4228243499)) (lf 47834326425623) (lf 3440925)) (node (node (lf 1433745) (lf 98967589650476) (lf 1433745) (lf 1433745)) (node (lf 105015642841255) (lf 1130507969201946632) (lf 105015642841255) (lf 105015642841255)) (lf 15369789637) (lf 3424613)) (node (node (lf 963870385950048390) (lf 16643981418) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042021381) (lf 1130514568150859812) (lf 55531042021381) (lf 55531042021381)) (lf 131957436235950) (lf 13691314252)) (node (node (lf 125905692565637) (lf 8486421107193269551156) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301387) (lf 1071978766232567816) (lf 121510062301387) (lf 121510062301387)) (lf 16577781943) (lf 12080021528))) (node (node (node (lf 319495) (lf 136349911810076) (lf 319495) (lf 319495)) (node (lf 1369121227842879504) (lf 9150621000632472748108) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1777753) (lf 3424565)) (node (node (lf 1187981) (lf 125356405981236) (lf 1187981) (lf 1187981)) (node (lf 1531963) (lf 1130514566540247052) (lf 1531963) (lf 1531963)) (lf 16175128805) (lf 3482023)) (node (node (lf 3959676955) (lf 819749697295401004) (lf 3959676955) (lf 3959676955)) (node (lf 12027664488512300269574) (lf 1130512369530224682) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9445818464107209818288) (lf 16644137080)) (node (node (lf 1035927981531652230) (lf 1026919678201331764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 7969741119849947774998) (lf 5302214727) (lf 5302214727)) (lf 2105581) (lf 963864884028997656))) (node (node (node (lf 614411) (lf 810733701947621404) (lf 614411) (lf 614411)) (node (lf 12550840499) (lf 9150666041026793046100) (lf 12550840499) (lf 12550840499)) (lf 5570650139) (lf 3211591)) (node (node (lf 14161207443) (lf 117660227125306) (lf 14161207443) (lf 14161207443)) (node (lf 4094124077) (lf 138003608666132) (lf 4094124077) (lf 4094124077)) (lf 58830516477995) (lf 3391869)) (node (node (lf 14832345237) (lf 954857686116761644) (lf 14832345237) (lf 14832345237)) (node (lf 1777863) (lf 1130517868430622782) (lf 1777863) (lf 1777863)) (lf 2023635) (lf 837769595577647158)) (node (node (lf 837765199746654346) (lf 8486421108292781178934) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12396716465226540220432) (lf 999906880422182948) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3219847) (lf 954863182198259736))))) (node (node (node (node (node (lf 286725) (lf 1080963973643681816) (lf 286725) (lf 286725)) (node (lf 33538393350187) (lf 8412670160794827784246) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027432081) (lf 999903582021468198) (lf 14027432081) (lf 14027432081)) (lf 3350935)) (node (node (lf 1155085) (lf 8412535038512355262492) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 1035945569153761366) (lf 12282388627) (lf 12282388627)) (lf 14832804045) (lf 3195211)) (node (node (lf 29139004497941) (lf 136351925076026) (lf 29139004497941) (lf 29139004497941)) (node (lf 11658617006051033448476) (lf 1130494776001740822) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 13355938164155175485482) (lf 3539325)) (node (node (lf 4228112407) (lf 9150548925446248644652) (lf 4228112407) (lf 4228112407)) (node (lf 1613961) (lf 1130517868967493702) (lf 1613961) (lf 1613961)) (lf 1859795) (lf 1035930177937129530))) (node (node (node (lf 1597575) (lf 1035944469373550616) (lf 1597575) (lf 1597575)) (node (lf 792728653582860428) (lf 8486421110491804434490) (lf 792728653582860428) (lf 792728653582860428)) (lf 12544308436063486623812) (lf 3195157)) (node (node (lf 7527046286980775231620) (lf 9150539909450900865052) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134152566636692) (lf 138001460928574) (lf 134152566636692) (lf 134152566636692)) (lf 15504023779) (lf 3490139)) (node (node (lf 954862087519248516) (lf 14362165334) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 5570617411) (lf 1130512368456482842) (lf 5570617411) (lf 5570617411)) (lf 15906676909) (lf 131950455947288)) (node (node (lf 12013854883) (lf 8855256909476329340980) (lf 12013854883) (lf 12013854883)) (node (lf 112163810721930) (lf 7674476113383164837896) (lf 112163810721930) (lf 112163810721930)) (lf 8121147447) (lf 774704900767711256))) (node (node (node (lf 9463472261) (lf 1117024657037197336) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 8855392030659290234956) (lf 11879702699) (lf 11879702699)) (lf 119311441649815) (lf 3309863)) (node (node (lf 1695879) (lf 117659287601196) (lf 1695879) (lf 1695879)) (node (lf 1107989974220161190) (lf 138003608567816) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1892455) (lf 3424615)) (node (node (lf 1677910025) (lf 7822230229749414133804) (lf 1677910025) (lf 1677910025)) (node (lf 14295867589) (lf 1130507971215212582) (lf 14295867589) (lf 14295867589)) (lf 1974385) (lf 14362435670)) (node (node (lf 1026919682161262724) (lf 8412670159695316156468) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 7453178237092054122508) (lf 130305886822541) (lf 130305886822541)) (lf 16712130777) (lf 14362001432))) (node (node (node (lf 1630343) (lf 7822194192156302082076) (lf 1630343) (lf 1630343)) (node (lf 16174686383) (lf 963886875604074580) (lf 16174686383) (lf 16174686383)) (lf 5973401625) (lf 3391803)) (node (node (lf 1450129) (lf 102266795671606) (lf 1450129) (lf 1450129)) (node (lf 32439015923739) (lf 1130534357749841932) (lf 32439015923739) (lf 32439015923739)) (lf 2040039) (lf 3506547)) (node (node (lf 102265051635850) (lf 8486340038001930223660) (lf 102265051635850) (lf 102265051635850)) (node (lf 14430036163) (lf 1130534359763107882) (lf 14430036163) (lf 14430036163)) (lf 811091) (lf 1116987274916986924)) (node (node (lf 58827831894059) (lf 9150620987438333214772) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966989007) (lf 999903580947726358) (lf 14966989007) (lf 14966989007)) (lf 7986864191) (lf 837768490630152216)))) (node (node (node (node (lf 286739) (lf 1026922976333217816) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 8412679167994082541622) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 999917877820325958) (lf 1728595) (lf 1728595)) (lf 3211529)) (node (node (lf 80999653353768227677749252) (lf 7822257242551085383708) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 1117010363385987158) (lf 1482805) (lf 1482805)) (lf 14967029966) (lf 3391829)) (node (node (lf 83417800140907063963435012) (lf 126457528238156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11732412989545260630046) (lf 1130512368188047382) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 7315742797) (lf 3441023)) (node (node (lf 2617548835) (lf 1035922479409578028) (lf 2617548835) (lf 2617548835)) (node (lf 1777801) (lf 1130522267282505802) (lf 1777801) (lf 1777801)) (lf 991349) (lf 963886877550231636))) (node (node (node (lf 1335443) (lf 1026938369496236056) (lf 1335443) (lf 1335443)) (node (lf 1062946280693858444) (lf 9150539925943575281722) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 9003002018649834406084) (lf 3227927)) (node (node (lf 253963) (lf 8855464061865049227292) (lf 253963) (lf 253963)) (node (lf 4228309031) (lf 1130484879457419272) (lf 4228309031) (lf 4228309031)) (lf 15504007331) (lf 3408225)) (node (node (lf 84022336846697872777953286) (lf 15301689444) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624729795) (lf 138003608715290) (lf 13624729795) (lf 13624729795)) (lf 62129856929895) (lf 11543085067)) (node (node (lf 1351717) (lf 8412553066105004310580) (lf 1351717) (lf 1351717)) (node (lf 59928820162635) (lf 999890385868472328) (lf 59928820162635) (lf 59928820162635)) (lf 7986798679) (lf 954848888546885656))) (node (node (node (lf 10000375941) (lf 102265050841116) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 963882477557563468) (lf 11745452199) (lf 11745452199)) (lf 122609976533143) (lf 3260715)) (node (node (lf 1140957193) (lf 131952938975276) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 1130488178260787212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13208400242012121219110) (lf 3457387)) (node (node (lf 5972893717) (lf 810742498040643628) (lf 5972893717) (lf 5972893717)) (node (lf 15369543813) (lf 1130522264866586662) (lf 15369543813) (lf 15369543813)) (lf 1657386792662171696) (lf 15435874315)) (node (node (lf 10847144907794593103878) (lf 9150539922645040398388) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132620) (lf 999895884231999508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 958525) (lf 16107044888))) (node (node (node (lf 1188959098322862084) (lf 9150359765465805717532) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1080961229026328720) (lf 8855464092651374805076) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 66526426865689) (lf 3522875)) (node (node (lf 1812111379) (lf 125356540198966) (lf 1812111379) (lf 1812111379)) (node (lf 11584825526706189451290) (lf 1130494775867523092) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 2040049) (lf 3424633)) (node (node (lf 15944730714125) (lf 7822338316140471222316) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023044291) (lf 1130514568956166192) (lf 127008023044291) (lf 127008023044291)) (lf 2023669) (lf 1026919680147488820)) (node (node (lf 90068884532267569981440010) (lf 7527109351664846848054) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 7674755344256643710998) (lf 16040714443) (lf 16040714443)) (lf 25636487230) (lf 1026919677798285336)))) (node (node (node (node (lf 1106053) (lf 963882476215304216) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 9150548930943806783542) (lf 97318390292645) (lf 97318390292645)) (lf 679955) (lf 3195149)) (node (node (lf 112711552868493) (lf 8855274910680699322396) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094074917) (lf 9150666049822886068324) (lf 4094074917) (lf 4094074917)) (lf 14967029966) (lf 3359063)) (node (node (lf 99516339626117) (lf 117661971955796) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015844192430) (lf 138003608682518) (lf 105015844192430) (lf 105015844192430)) (lf 7584194605) (lf 1138712)) (node (node (lf 6644097059) (lf 1116987273641803820) (lf 6644097059) (lf 6644097059)) (node (lf 7181279307) (lf 138003609157712) (lf 7181279307) (lf 7181279307)) (lf 2040053) (lf 117657073172566))) (node (node (node (lf 1089541) (lf 1117010363385823256) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 9150611983537613340730) (lf 4228259887) (lf 4228259887)) (lf 9003002018649834291348) (lf 3244315)) (node (node (lf 647199) (lf 1080949679992946716) (lf 647199) (lf 647199)) (node (lf 34638307680279) (lf 1130494775062216712) (lf 34638307680279) (lf 34638307680279)) (lf 13134604257418382426148) (lf 3514795)) (node (node (lf 118209782145171) (lf 131956831289446) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 1130500274499485732) (lf 1613893) (lf 1613893)) (lf 7449960527) (lf 12214919222)) (node (node (lf 125906229436579) (lf 7822338320538517733428) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531386380) (lf 7674755336560062316552) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16712130775) (lf 85769020735512))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 9150611993433217990732) (lf 16040452263) (lf 16040452263)) (lf 9076770979996205891734) (lf 3211569)) (node (node (lf 5435957257) (lf 112162266251316) (lf 5435957257) (lf 5435957257)) (node (lf 8120606745) (lf 1130500272888872972) (lf 8120606745) (lf 8120606745)) (lf 16040911015) (lf 3408241)) (node (node (lf 1946378259) (lf 7527091331768779194412) (lf 1946378259) (lf 1946378259)) (node (lf 125908377182341) (lf 1130500274902138922) (lf 125908377182341) (lf 125908377182341)) (lf 132507191877809) (lf 16107233392)) (node (node (lf 819750800901554310) (lf 8855401024664405458996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 999883789738131478) (lf 5436465227) (lf 5436465227)) (lf 2056429) (lf 837764092583575576))) (node (node (node (lf 106507) (lf 7822230220953321111580) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 9150621005030519259220) (lf 3959873587) (lf 3959873587)) (lf 16711885015) (lf 3309887)) (node (node (lf 12013707411) (lf 136351656640566) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998013082) (lf 1130512368053829652) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 61030211084331) (lf 3187075)) (node (node (lf 10537361549) (lf 8855355984270085161004) (lf 10537361549) (lf 10537361549)) (node (lf 13356277897) (lf 1130534360165761072) (lf 13356277897) (lf 13356277897)) (lf 2007219) (lf 1116991671687872523)) (node (node (lf 102816082649251) (lf 7822338321638029361206) (lf 102816082649251) (lf 102816082649251)) (node (lf 8781650092566125297862) (lf 1071978767172091926) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3162371) (lf 1116991671687872536)))) (node (node (node (node (lf 1597573) (lf 1080976068271767576) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 8855473083357955145782) (lf 97318390243469) (lf 97318390243469)) (lf 14430134467) (lf 3244303)) (node (node (lf 112711552966797) (lf 8412670146501176623132) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025196665124454420) (lf 1117024657037197418) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 23623041104) (lf 3359067)) (node (node (lf 810733704834072708) (lf 131955623329876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2105521) (lf 1130496975293464602) (lf 2105521) (lf 2105521)) (lf 16175177957) (lf 117657073008664)) (node (node (lf 11476967587) (lf 7822239241346715402292) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 1071975466422616152) (lf 113813212455107) (lf 113813212455107)) (lf 2023543) (lf 136347495776263))) (node (node (node (lf 4630585349) (lf 1080990361923141656) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 1116994970223198266) (lf 7449468971) (lf 7449468971)) (lf 12618104419557713788950) (lf 3490077)) (node (node (lf 1695889) (lf 100067101294636) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 1130512367248523272) (lf 105015642841239) (lf 105015642841239)) (lf 15369789605) (lf 3457381)) (node (node (lf 117659959222406) (lf 136355548954736) (lf 117659959222406) (lf 117659959222406)) (node (lf 14295802051) (lf 138003608797220) (lf 14295802051) (lf 14295802051)) (lf 1080995317645164718) (lf 13691347020)) (node (node (lf 125906229436549) (lf 918833287144243252) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724082829) (lf 7010438364923710062604) (lf 114912724082829) (lf 114912724082829)) (lf 16577650871) (lf 12214255640))) (node (node (node (lf 581639) (lf 6641602571436743295004) (lf 581639) (lf 581639)) (node (lf 11216124826914795126800) (lf 1080976068272013388) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5973401685) (lf 3473717)) (node (node (lf 11879456909) (lf 126455917625396) (lf 11879456909) (lf 11879456909)) (node (lf 34638710399003) (lf 936825696159399948) (lf 34638710399003) (lf 34638710399003)) (lf 16711999717) (lf 3506545)) (node (node (lf 3959644179) (lf 8855256905078282829868) (lf 3959644179) (lf 3959644179)) (node (lf 12027736546106338197510) (lf 1130514568553513002) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 958563) (lf 963864887586111532)) (node (node (lf 8486322024707295297670) (lf 8855464075059188760628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 999890386807996438) (lf 7449731147) (lf 7449731147)) (lf 2105565) (lf 1026915279751708696))) (node (node (node (lf 1155211) (lf 8855247889082935050268) (lf 1155211) (lf 1155211)) (node (lf 12148170915) (lf 8486529212276024311894) (lf 12148170915) (lf 12148170915)) (lf 23220338762) (lf 3227975)) (node (node (lf 14161240211) (lf 125356808634426) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 1130534358286712852) (lf 4094124061) (lf 4094124061)) (lf 13355938164705535475786) (lf 3416479)) (node (node (lf 14832345229) (lf 8855392013067104190508) (lf 14832345229) (lf 14832345229)) (node (lf 1630345) (lf 138003609010238) (lf 1630345) (lf 1630345)) (lf 2023603) (lf 918834388870463542)) (node (node (lf 837764100167843978) (lf 918834386655871030) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448525) (lf 999910178957115428) (lf 14027448525) (lf 14027448525)) (lf 3227907) (lf 963870381587218456))))) (node (node (node (node (node (lf 548869) (lf 1116992771199516696) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 8486457137089800208438) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178579089) (lf 8781505954281794551846) (lf 132505178579089) (lf 132505178579089)) (lf 3482023)) (node (node (lf 24740152582149) (lf 8486322014807327686684) (lf 24740152582149) (lf 24740152582149)) (node (lf 12550824099) (lf 8855473100950141190230) (lf 12550824099) (lf 12550824099)) (lf 14832803997) (lf 3490125)) (node (node (lf 46731190542357) (lf 116561923440716) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 1130496975025029142) (lf 1564735) (lf 1564735)) (lf 1941613) (lf 3359103)) (node (node (lf 1286289) (lf 1026915280154820652) (lf 1286289) (lf 1286289)) (node (lf 1777873) (lf 138003609075782) (lf 1777873) (lf 1777873)) (lf 1859763) (lf 102263910383674))) (node (node (node (lf 1204363) (lf 116555346771992) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907620) (lf 918836585679126586) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 12544308436063486623764) (lf 3277077)) (node (node (lf 253969) (lf 8486466129995403804700) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 138002266234954) (lf 1499191) (lf 1499191)) (lf 15369789635) (lf 3539291)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 1130514567479771162) (lf 13624713411) (lf 13624713411)) (lf 15906480301) (lf 819740903416971292)) (node (node (lf 15235080355) (lf 9150404814656219037748) (lf 15235080355) (lf 15235080355)) (node (lf 113263322349706) (lf 7010429355525432049672) (lf 113263322349706) (lf 113263322349706)) (lf 974951) (lf 810733698323546136))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 10000343173) (lf 10000343173)) (node (lf 11879702695) (lf 9150539935839179931724) (lf 11879702695) (lf 11879702695)) (lf 135804250415255) (lf 3162411)) (node (node (lf 1695919) (lf 125355869110316) (lf 1695919) (lf 1695919)) (node (lf 1107989974220161174) (lf 1130534357481406472) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 61029808365639) (lf 3359083)) (node (node (lf 48929945346057) (lf 7896017206044386557996) (lf 48929945346057) (lf 48929945346057)) (node (lf 15369609413) (lf 1130512369261789222) (lf 15369609413) (lf 15369609413)) (lf 62129856946225) (lf 15301927012)) (node (node (lf 8412526040113556504708) (lf 8486457135990288580660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898132676) (lf 999889286625263628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17249018073) (lf 15301640216))) (node (node (node (lf 1122313) (lf 8486276978811053899804) (lf 1122313) (lf 1122313)) (node (lf 11879686289) (lf 8855401042256591503444) (lf 11879686289) (lf 11879686289)) (lf 66526426882073) (lf 3440955)) (node (node (lf 1712273) (lf 112162400469046) (lf 1712273) (lf 1712273)) (node (lf 11584834534455804051498) (lf 1130485979774369812) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 16712081637) (lf 3252619)) (node (node (lf 837755303000948874) (lf 837764095804915756) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15503843527) (lf 1130507971886301232) (lf 15503843527) (lf 15503843527)) (lf 811059) (lf 819754097556504628)) (node (node (lf 90067113590792198824411146) (lf 1080962874132480052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 8781505945485701529622) (lf 16040730831) (lf 16040730831)) (lf 25636552814) (lf 918833285130780696)))) (node (node (node (node (lf 548883) (lf 1035930175722176536) (lf 548883) (lf 548883)) (node (lf 33538393350181) (lf 8486466144289054965814) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 1071978771064406096) (lf 5839167571) (lf 5839167571)) (lf 3227913)) (node (node (lf 81000833945388945089052676) (lf 8412553052910864777244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187621) (lf 9150621013826612281444) (lf 3557187621) (lf 3557187621)) (lf 1827030) (lf 3424597)) (node (node (lf 99516339626131) (lf 13691076684) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819325111) (lf 1130514567211335702) (lf 12819325111) (lf 12819325111)) (lf 7315742765) (lf 3473791)) (node (node (lf 2885984291) (lf 8855473077860397006892) (lf 2885984291) (lf 2885984291)) (node (lf 972891882010476680) (lf 138003609108554) (lf 972891882010476680) (lf 972891882010476680)) (lf 958565) (lf 963886877818667092))) (node (node (node (lf 1597587) (lf 1035945568885194776) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 9150548933142830039098) (lf 1433647) (lf 1433647)) (lf 9003002018649834406036) (lf 3277079)) (node (node (lf 385035) (lf 9150611967044938924060) (lf 385035) (lf 385035)) (node (lf 4228309015) (lf 1130485978969063432) (lf 4228309015) (lf 4228309015)) (lf 1035953273856082082) (lf 3440993)) (node (node (lf 84023517438318590189256710) (lf 131956697071716) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161633475) (lf 1130534358689366042) (lf 14161633475) (lf 14161633475)) (lf 7584211051) (lf 11543863340)) (node (node (lf 55528894341157) (lf 8486340042399976734772) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 8781505937789120135176) (lf 44535388921869) (lf 44535388921869)) (lf 7986798647) (lf 963856087935844376))) (node (node (node (lf 11074117765) (lf 112160655638556) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 8855401037858544992332) (lf 12819226795) (lf 12819226795)) (lf 9076798002144061571270) (lf 3457325)) (node (node (lf 3288473613) (lf 136350985551916) (lf 3288473613) (lf 3288473613)) (node (lf 3691421721) (lf 1130493675819008012) (lf 3691421721) (lf 3691421721)) (lf 15504007335) (lf 3506539)) (node (node (lf 5972893705) (lf 8855247897879028072492) (lf 5972893705) (lf 5972893705)) (node (lf 125908377247941) (lf 134705073930278) (lf 125908377247941) (lf 125908377247941)) (lf 1657386792527724592) (lf 15436177510)) (node (node (lf 10847144912193109417990) (lf 8412679166894570913844) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854107422429315212) (lf 999913476418306068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 892989) (lf 16643981336))) (node (node (node (lf 1188963496369373188) (lf 6715425576528734748700) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466419) (lf 9150611997831264501844) (lf 1466419) (lf 1466419)) (lf 8120901657) (lf 3309885)) (node (node (lf 1812127763) (lf 126456051843126) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 1130496974890811412) (lf 105015911276715) (lf 105015911276715)) (lf 136355549855972) (lf 3449251)) (node (node (lf 1279055281468424212) (lf 7896125292435443646508) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8486466157489704943750) (lf 1130517867491098672) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056437) (lf 98965107064884)) (node (node (lf 96218878664867) (lf 7896044233139708969014) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972615) (lf 999910178017591318) (lf 14966972615) (lf 14966972615)) (lf 17249018097) (lf 1035926877187244056)))) (node (node (node (node (lf 1138821) (lf 1026932871938015256) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 1026920777712959542) (lf 97318390292621) (lf 97318390292621)) (lf 14430150867) (lf 3244301)) (node (node (lf 95118293049477) (lf 9150422815860589019164) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094074901) (lf 1080990361923174502) (lf 4094074901) (lf 4094074901)) (lf 23623041104) (lf 3408215)) (node (node (lf 117108525670533) (lf 125358553464916) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564849) (lf 1130534358420930582) (lf 1564849) (lf 1564849)) (lf 7315693645) (lf 98965106622488)) (node (node (lf 3422904355) (lf 9150666019036560490540) (lf 3422904355) (lf 3422904355)) (node (lf 7181295691) (lf 1130534362313244752) (lf 7181295691) (lf 7181295691)) (lf 2007269) (lf 1117010364661170262))) (node (node (node (lf 872488965) (lf 125351439925272) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 1035930175990972474) (lf 7449485359) (lf 7449485359)) (lf 1761367) (lf 3293467)) (node (node (lf 81605370723245044590002182) (lf 1116978477548781596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 1130496974085505032) (lf 34638307581975) (lf 34638307581975)) (lf 107598678076771388835266596) (lf 3375461)) (node (node (lf 100065692762246) (lf 136354877866086) (lf 100065692762246) (lf 100065692762246)) (node (lf 55531042021443) (lf 1130507971080994852) (lf 55531042021443) (lf 55531042021443)) (lf 7449927759) (lf 12214951990)) (node (node (lf 99517413499013) (lf 7896125296833490157620) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124496039062568972) (lf 999913475612999688) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16712130743) (lf 1116978477548142616))) (node (node (node (lf 73735) (lf 10469851164) (lf 73735) (lf 73735)) (node (lf 16040583343) (lf 1035940071595622476) (lf 16040583343) (lf 16040583343)) (lf 9076798002144061472918) (lf 3244337)) (node (node (lf 5436219409) (lf 116560312827956) (lf 5436219409) (lf 5436219409)) (node (lf 171527438237720) (lf 1130507969470382092) (lf 171527438237720) (lf 171527438237720)) (lf 131407143297191) (lf 3441009)) (node (node (lf 3959660571) (lf 7822239236948668891180) (lf 3959660571) (lf 3959660571)) (node (lf 8412670172895966150788) (lf 1130507971483648042) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175177937) (lf 16107266160)) (node (node (lf 1035923583015338118) (lf 9150548929844295155764) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 999889287296352278) (lf 5436465223) (lf 5436465223)) (lf 2056413) (lf 918828887084204056))) (node (node (node (lf 221195) (lf 8412526031313100505116) (lf 221195) (lf 221195)) (node (lf 3691405347) (lf 1080980466318524500) (lf 3691405347) (lf 3691405347)) (lf 16711885013) (lf 3547567)) (node (node (lf 14161191059) (lf 112162668904506) (lf 14161191059) (lf 14161191059)) (node (lf 1126002723126591642) (lf 1130514567077117972) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 61030076801099) (lf 3219847)) (node (node (lf 86322065875085) (lf 9150503889449974857772) (lf 86322065875085) (lf 86322065875085)) (node (lf 1712327) (lf 1130512370872401982) (lf 1712327) (lf 1712327)) (lf 2056439) (lf 1116991672963498036)) (node (node (lf 6862972516324592599178) (lf 7896125297933001785398) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 999890387076431898) (lf 1712209) (lf 1712209)) (lf 3187075) (lf 837769590141796376)))) (node (node (node (node (lf 1138823) (lf 1117004865827602456) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 9150620988537844842550) (lf 130304007577765) (lf 130304007577765)) (lf 14430134419) (lf 3260687)) (node (node (lf 6346382602072256233604) (lf 8486457122796149047324) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134152566751396) (lf 137998105485324) (lf 134152566751396) (lf 134152566751396)) (lf 6913040483) (lf 3391835)) (node (node (lf 954848892909928580) (lf 136353669906516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17181425840) (lf 1130500273828397082) (lf 17181425840) (lf 17181425840)) (lf 16175177933) (lf 126452897726488)) (node (node (lf 12013838499) (lf 7896026217641687826484) (lf 12013838499) (lf 12013838499)) (node (lf 927853687049044106) (lf 138004683014254) (lf 927853687049044106) (lf 927853687049044106)) (lf 991351) (lf 136348502524010))) (node (node (node (lf 1409392645) (lf 1117019159478976536) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 9150666026733141884986) (lf 4228243495) (lf 4228243495)) (lf 119311441748119) (lf 3162407)) (node (node (lf 1433739) (lf 102266124582956) (lf 1433739) (lf 1433739)) (node (lf 105015642742935) (lf 1130514566271811592) (lf 105015642742935) (lf 105015642742935)) (lf 15906676901) (lf 3506533)) (node (node (lf 13745439023113) (lf 6715425585324827770924) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369543875) (lf 1130534359360454692) (lf 15369543875) (lf 15369543875)) (lf 131957436039342) (lf 14228185172)) (node (node (lf 810742502000967812) (lf 8855355988668131672116) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121509793849541) (lf 7231799293808627335180) (lf 121509793849541) (lf 121509793849541)) (lf 1117028512710705334) (lf 12482723864))) (node (node (node (lf 1122439) (lf 6715389547731715719196) (lf 1122439) (lf 1122439)) (node (lf 11216124826914795126800) (lf 1117004865827848268) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 66526426882133) (lf 3522869)) (node (node (lf 14026940557) (lf 12080463924) (lf 14026940557) (lf 14026940557)) (node (lf 33539064422427) (lf 1130517865075179532) (lf 33539064422427) (lf 33539064422427)) (lf 1892581) (lf 3359091)) (node (node (lf 85231410240267290920763402) (lf 9150404810258172526636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736550504384708614) (lf 1130517867088445482) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 958547) (lf 94567328989228)) (node (node (lf 1400875) (lf 9150611980239078457396) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 999895884366217238) (lf 7449731143) (lf 7449731143)) (lf 2007261) (lf 94565113888792))) (node (node (node (lf 1269899) (lf 9150395794262824747036) (lf 1269899) (lf 1269899)) (node (lf 12148170899) (lf 1026938369899003990) (lf 12148170899) (lf 12148170899)) (lf 23220338714) (lf 3260743)) (node (node (lf 7748434236364146507923) (lf 126456320278586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 1130488178931875862) (lf 4094074925) (lf 4094074925)) (lf 13355938164705535475754) (lf 3441021)) (node (node (lf 990878240020267148) (lf 9150539918246993887276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1712325) (lf 1130534361105285182) (lf 1712325) (lf 1712325)) (lf 2056419) (lf 954863185889493046)) (node (node (lf 837765199679471754) (lf 8855355989767643299894) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132505178595533) (lf 999913477492047908) (lf 132505178595533) (lf 132505178595533)) (lf 3252619) (lf 1026920777309929496))))) (node (node (node (node (node (lf 286727) (lf 954865381221548056) (lf 286727) (lf 286727)) (node (lf 59926672416811) (lf 954863183674900534) (lf 59926672416811) (lf 59926672416811)) (node (lf 16174948497) (lf 999913477894701098) (lf 16174948497) (lf 16174948497)) (lf 3514795)) (node (node (lf 42334217707533) (lf 819740901202378780) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550824083) (lf 9150621006130030886998) (lf 12550824083) (lf 12550824083)) (lf 14832738461) (lf 3178833)) (node (node (lf 46732801155093) (lf 117661435084876) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341815) (lf 1130500273559961622) (lf 4228341815) (lf 4228341815)) (lf 7584194667) (lf 3383707)) (node (node (lf 1278096) (lf 8855464070661142249516) (lf 1278096) (lf 1278096)) (node (lf 14564335753) (lf 1130534361642156102) (lf 14564335753) (lf 14564335753)) (lf 1728691) (lf 1116994971498381370))) (node (node (node (lf 1335435) (lf 1080980466318344216) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907596) (lf 954865382698156090) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 12544308434414017740820) (lf 3162391)) (node (node (lf 385041) (lf 9150548916650155622428) (lf 385041) (lf 385041)) (node (lf 3691405351) (lf 16846143605) (lf 3691405351) (lf 3691405351)) (lf 15369789603) (lf 3318163)) (node (node (lf 47832447000599) (lf 136353804124246) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161584323) (lf 1130517866014703642) (lf 14161584323) (lf 14161584323)) (lf 1080994217999302828) (lf 963856091493089308)) (node (node (lf 12013887651) (lf 7527109350565335220276) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 7010438362724686807048) (lf 1679437) (lf 1679437)) (lf 974935) (lf 819740897712504856))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 8412679180088710447180) (lf 12819243183) (lf 12819243183)) (lf 122609976631447) (lf 3195179)) (node (node (lf 927837190414745734) (lf 126455380754476) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1107986125593821334) (lf 1130484879725854732) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 65428391780423) (lf 3391851)) (node (node (lf 1677893641) (lf 8412526040109193527340) (lf 1677893641) (lf 1677893641)) (node (lf 15369674949) (lf 1130514568285077542) (lf 15369674949) (lf 15369674949)) (lf 62129856716849) (lf 15301959780)) (node (node (lf 1026919682631049348) (lf 954862084163272756) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8117504253868195217548) (lf 999917873928011788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1153058410315284696) (lf 15435874328))) (node (node (node (lf 9739988966106397196292) (lf 774704904928591900) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16174686381) (lf 9150548947436481200212) (lf 16174686381) (lf 16174686381)) (lf 8120901717) (lf 3473723)) (node (node (lf 14027202705) (lf 116560447045686) (lf 14027202705) (lf 14027202705)) (node (lf 11584834534455804051482) (lf 1130488178797658132) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1974501) (lf 3375481)) (node (node (lf 102264984453258) (lf 8855274919476792344620) (lf 102264984453258) (lf 102264984453258)) (node (lf 15503909063) (lf 1130511270421233712) (lf 15503909063) (lf 15503909063)) (lf 679987) (lf 954862086109429812)) (node (node (lf 90068884478223274941366282) (lf 1116991671688314932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 7453367393773962166294) (lf 13893198023) (lf 13893198023)) (lf 210014640652350) (lf 954862082686615576)))) (node (node (node (node (lf 548899) (lf 102261695397912) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 963870382929657910) (lf 26941055082509) (lf 26941055082509)) (node (lf 696403) (lf 1071978771601277016) (lf 696403) (lf 696403)) (lf 3293449)) (node (node (lf 81000834017446539126980612) (lf 8486340029205837201436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187605) (lf 1080989262411546724) (lf 3557187605) (lf 3557187605)) (lf 1827022) (lf 3473749)) (node (node (lf 117108525670547) (lf 131955086458956) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819325103) (lf 1130517865746268182) (lf 12819325103) (lf 12819325103)) (lf 7584194661) (lf 3506559)) (node (node (lf 2886000675) (lf 9150620983040286703660) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1130534361910591562) (lf 1663051) (lf 1663051)) (lf 958549) (lf 1117009264881107028))) (node (node (node (lf 1597603) (lf 117654858416152) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 1026922976736215098) (lf 3288719403) (lf 3288719403)) (lf 9002984002601856041108) (lf 3293463)) (node (node (lf 253959) (lf 1035913683316555804) (lf 253959) (lf 253959)) (node (lf 3691307031) (lf 1130488177992351752) (lf 3691307031) (lf 3691307031)) (lf 1876069) (lf 3473761)) (node (node (lf 84023517546408279848181766) (lf 136354743648356) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15235375299) (lf 1130494776941264932) (lf 15235375299) (lf 15235375299)) (lf 7584211047) (lf 12080701492)) (node (node (lf 99517413499043) (lf 837768493851426868) (lf 99517413499043) (lf 99517413499043)) (node (lf 42336231399437) (lf 7453367386077380771848) (lf 42336231399437) (lf 42336231399437)) (lf 7986667575) (lf 1026906483658555416))) (node (node (node (lf 13221601413) (lf 116558702215196) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 1026932872340865100) (lf 16040452267) (lf 16040452267)) (lf 8191327264458147414166) (lf 3522861)) (node (node (lf 5435957261) (lf 100067638165556) (lf 5435957261) (lf 5435957261)) (node (lf 8120623157) (lf 1130494775330652172) (lf 8120623157) (lf 8120623157)) (lf 16577847527) (lf 3285391)) (node (node (lf 1269787) (lf 9150395803058917769260) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 138003608813606) (lf 117111747289221) (lf 117111747289221)) (lf 16175194321) (lf 1106026)) (node (node (lf 88859811120685952352403462) (lf 8486466143189543338036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898083468) (lf 999917874464882708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 208914994790460) (lf 810742494416699416))) (node (node (node (lf 1188963496839159814) (lf 6862999529118679597084) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3691421747) (lf 1035944469642133588) (lf 3691421747) (lf 3691421747)) (lf 14564384981) (lf 3211583)) (node (node (lf 10134659219) (lf 12214681654) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078634) (lf 1130500273425743892) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 61030211084387) (lf 3473785)) (node (node (lf 1279055281468375052) (lf 8412634126500250615852) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 14027382981) (lf 1130522265537675312) (lf 14027382981) (lf 14027382981)) (lf 2007267) (lf 1116991671687872519)) (node (node (lf 102816082665643) (lf 8486340043499488362550) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 999913476552523798) (lf 16040714439) (lf 16040714439)) (lf 2105593) (lf 98963160465432)))) (node (node (node (node (lf 1204357) (lf 1035940071326973976) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 9150611981338590085174) (lf 95119232770189) (lf 95119232770189)) (lf 14295916739) (lf 3162383)) (node (node (lf 112710479093893) (lf 8486421093999130017820) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557072917) (lf 1117019159479009382) (lf 3557072917) (lf 3557072917)) (lf 2883672) (lf 3424599)) (node (node (lf 117110136348821) (lf 126458065109076) (lf 117110136348821) (lf 117110136348821)) (node (lf 17248542897) (lf 1130493676758532122) (lf 17248542897) (lf 17248542897)) (lf 7315693613) (lf 98965375057944)) (node (node (lf 6644129827) (lf 6863008549512073887796) (lf 6644129827) (lf 6644129827)) (node (lf 7181262915) (lf 134705074339928) (lf 7181262915) (lf 7181262915)) (lf 2007253) (lf 1117019160754192486))) (node (node (node (lf 1409359877) (lf 1117018059967332376) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 8855473085556978401338) (lf 3154468903) (lf 3154468903)) (lf 48934106488855) (lf 3391773)) (node (node (lf 1187979) (lf 9150666010240467468316) (lf 1187979) (lf 1187979)) (node (lf 65425170161703) (lf 1130500272620437512) (lf 65425170161703) (lf 65425170161703)) (lf 13134604257418382180388) (lf 3391845)) (node (node (lf 117657878806662) (lf 16107044970) (lf 117657878806662) (lf 117657878806662)) (node (lf 55531042086981) (lf 1130512369127571492) (lf 55531042086981) (lf 55531042086981)) (lf 131957436235982) (lf 12483387450)) (node (node (lf 125906229502117) (lf 8412634130898297126964) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082885) (lf 999917873659576328) (lf 114912724082885) (lf 114912724082885)) (lf 16577781975) (lf 11543085080))) (node (node (node (lf 188423) (lf 131951865233436) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 8855473095452583051340) (lf 1450033) (lf 1450033)) (lf 9076798001593970114710) (lf 3309873)) (node (node (lf 9731940489) (lf 117659824472116) (lf 9731940489) (lf 9731940489)) (node (lf 171531867439128) (lf 1130512367516958732) (lf 171531867439128) (lf 171531867439128)) (lf 9076870067985174806694) (lf 3457393)) (node (node (lf 2080595987) (lf 8412535047308448284716) (lf 2080595987) (lf 2080595987)) (node (lf 1630279) (lf 1130511270018580522) (lf 1630279) (lf 1630279)) (lf 17248952529) (lf 16644104312)) (node (node (lf 1035927981061849222) (lf 8486529193584326639668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 7010510428015306260502) (lf 7449747535) (lf 7449747535)) (lf 2105589) (lf 954857684640038936))) (node (node (node (lf 352267) (lf 8486313007608072929308) (lf 352267) (lf 352267)) (node (lf 12282405043) (lf 1117009263874359380) (lf 12282405043) (lf 12282405043)) (lf 136354006221012) (lf 3162439)) (node (node (lf 10403111059) (lf 116560715481146) (lf 10403111059) (lf 10403111059)) (node (lf 4094124085) (lf 1130517865612050452) (lf 4094124085) (lf 4094124085)) (lf 61030076604459) (lf 3375485)) (node (node (lf 10537312397) (lf 7896161321232462676012) (lf 10537312397) (lf 10537312397)) (node (lf 14027382921) (lf 1130514569895690302) (lf 14027382921) (lf 14027382921)) (lf 2023651) (lf 837769590141796359)) (node (node (lf 783720904639398026) (lf 8412634131997808754742) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7583965261) (lf 999917874867535898) (lf 7583965261) (lf 7583965261)) (lf 3195139) (lf 918834384642424856)))) (node (node (node (node (lf 1204359) (lf 963886874261880856) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 1080963973644107830) (lf 130304007577741) (lf 130304007577741)) (lf 963886882651390098) (lf 3293455)) (node (node (lf 7526974222789667537028) (lf 954848890023739420) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134152566751380) (lf 137999716098084) (lf 134152566751380) (lf 134152566751380)) (lf 7181475939) (lf 3440987)) (node (node (lf 954862087519248530) (lf 125358687682646) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1597507) (lf 1130507970409906202) (lf 1597507) (lf 1597507)) (lf 16175177901) (lf 9060565016)) (node (node (lf 15235063971) (lf 8412535051706494795828) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 7231754255613330292744) (lf 927853687049044106) (lf 927853687049044106)) (lf 8121147495) (lf 136348770959466))) (node (node (node (lf 2483134469) (lf 131948912394264) (lf 2483134469) (lf 2483134469)) (node (lf 7449468967) (lf 8486457149184428113996) (lf 7449468967) (lf 7449468967)) (lf 122610110881991) (lf 3227943)) (node (node (lf 1695883) (lf 112161729380396) (lf 1695883) (lf 1695883)) (node (lf 135802505322647) (lf 1130517864806744072) (lf 135802505322647) (lf 135802505322647)) (lf 15369543845) (lf 3539301)) (node (node (lf 1677910037) (lf 6862999537914772619308) (lf 1677910037) (lf 1677910037)) (node (lf 125907840311491) (lf 1130496976098770982) (lf 125907840311491) (lf 125907840311491)) (lf 1080995317645164718) (lf 14228217940)) (node (node (lf 1026919682631049378) (lf 9150503893848021368884) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 121509793849485) (lf 7453160222693544607756) (lf 121509793849485) (lf 121509793849485)) (lf 2039929) (lf 13690830872))) (node (node (node (lf 1237127) (lf 6862963500321660567580) (lf 1237127) (lf 1237127)) (node (lf 1369155862660497424) (lf 9150666036628746534988) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 48934106603545) (lf 3178809)) (node (node (lf 1187977) (lf 131953475846196) (lf 1187977) (lf 1187977)) (node (lf 34638576115739) (lf 138003608600588) (lf 34638576115739) (lf 34638576115739)) (lf 16712081639) (lf 3391859)) (node (node (lf 102814874558611) (lf 7527109346167288709164) (lf 102814874558611) (lf 102814874558611)) (node (lf 12027736550504854511622) (lf 1130522265135022122) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 974947) (lf 1080958477897957420)) (node (node (lf 58827026571307) (lf 1035926877456089140) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448523) (lf 7231979443291280621590) (lf 14027448523) (lf 14027448523)) (lf 1941725) (lf 1080958476085461016))) (node (node (node (lf 1400971) (lf 6863008536317934354460) (lf 1400971) (lf 1400971)) (node (lf 12550856883) (lf 8855464093750886432854) (lf 12550856883) (lf 12550856883)) (lf 23220273178) (lf 3293511)) (node (node (lf 1220629) (lf 12483117114) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 1130493676490096662) (lf 4094074909) (lf 4094074909)) (lf 13355938164705535279146) (lf 3473789)) (node (node (lf 2080595991) (lf 8412679162496524402732) (lf 2080595991) (lf 2080595991)) (node (lf 1777861) (lf 138003609059396) (lf 1777861) (lf 1777861)) (lf 2056403) (lf 100064887128118)) (node (node (lf 1417261) (lf 9150503894947532996662) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 7305766428382346068006) (lf 16174948559) (lf 16174948559)) (lf 3260675) (lf 1035927976698888216))))))
set_option maxRecDepth 524288 in
private def p25176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15641fe80a119b62bfc58b80ed198d336e1008b1b160a336c5764ce399ba337c1008ce1963a05fc5834cdf963605fc5824cdd95fe05fc58b46298ba6089465085810ada0a745998629162e17e603a85f896672c745998b0715de336e0768cc2994301ec0bb8ca09987015c14b813f05aa04ac65dccc30cbd18a603d820116362c1402b80ed0c520274019804b00862bb465d8ab48c5305dc5768297027e1fbc29687f08bf30f442e9822500f616042bf8b3315fe2c5c598805701da331c050809d074e05dc07e8ae9188204fc18f839b02562ce431484f70bf21a0c1cc4cc780ae00cc025804315d22ac465dc13f1975330e3798626994b019c05a8655994a18220c5c0190ba6094403d80eb044a00f42c0856d03160af40e8829d070e330c32a8b31160a036404e817715da0a5c09f87b89987006403d85d30ba224c429789370ab2037466146558b92078429888fc870f232429888c6831709442e4831281d717240c5403d8ba6172401e8cc700f619540758251062a08940c5c1a103f903ae32a8b3d16a2062c02c803d03fe174c2e480eb014a02c418a8b73044a0934669831281d703ac18a8b7281d719545a88cc700f603ac01e81ff0ba617242c0857f0aea095c112824d03fa00840158c8d165a01d466d8cd501aa03445ca8ac518620e1c18980c7058e0f84226813699b717241268cc700f607f401080eb07a2031a66ac23100b232a264ec17f025519566638cd9165a1954152803d04362dcc66a8ac501a2015410b8b63045e01dc03d80eb03fe0c4465f8c9d018e17d41e8863d195232bc0bf8b51057a2c5266cc17319813276068865104b11956663803d04362dcc66a8ac501a2015410b8b63045e07fc2e48c9d062609445a8818f04b2194432a85f50bfa18f430681c9055e2c5409a80ef15f6335e01b814700cd3356663804d00ba03ac0384cd3854a334612c8c490391333602e8070998f00f4662c31500df174c2e48227045601fc126806e81d700f42e985c9016e02e413280d9044e08ac037c19b03f900f665a8b63007a0c545b9820515c6036465a8b63062a2dcc01e820515c601ec1008b3d009a32fc04e817715f605cc596806f009a051c0388ac480df00f465a8b63062a2dcc1028ae300f6080459e804d013a05dc57d822f00ee03ac663806f162a015c0bf8cc5025618ac2fe861b016a33345c78ccf973a32b61e98cac80df331c01e8cb516c60c545b9820515c601ec1008b3d009a02842ea85d3199a2e3c5ce8c31172a0f14246843500de112c5c3406f87a60c8402d83590cee17d4304806f07062b12666cb9d19970fa42474cc98c621bd430c4cc7862a2dcc06a80d1172a0e245624cc58b920a94157831304a22d42661c401014133062e4807d02c532fe2c0857500be01841638c9c997b03bc09a4cbb81a232e609580670c4e1bcc3044cb78e0e1b7265ac5c9015f01fc0574cb387760e82656cc31172930de0408c36995718bc0c781c91947180432146c789f6078e38481bf8df61b1a01ec8c90b9222f439681bf16c6078c01e41f58c8602d4300861e838f172465541bf8b9202be12681f8807b1ca4395803d062a2dcc6518b9518622e7201ec5c9015e02c401e8b2d02fe2c546568cb30626194415282bd0bea2d4431e81c9196206245b1872d03e902ae0df8019038d00f605580a50b9201f40b1817102d205cc57d8ae3007a022c30985f90ca632ce05880a5062a09645b94cb1816202bc657c18f039132b6062848f173932ae07b81669953096405a8ca78ca2329637986169947035412c86510bea185c05a83d307aa327a650c04b0139327e5c38c4f171d32762e480c10625326e05c831299330184128819903a91b5e2a586058c0a1b5a64bc59d0bce306e60d8c10992b00bc0de4c8f8baa15fc2b68c8e9927037c0384c9187ea0f12647c347085532362e48c8b80fa059a644c5970686120c21541a58b2e11c42e341a3834606942c446078c0e1bc20b6c15502d9321e2ce85e8990b166413b829e98f3031424844998b9e126463c86f8990716d46394c8198f6125a63fc4970b1e1034356868d084931f62d485e898f71a2c63cc6fb0d5531de207842498eb16cc2398c738bde31c62c985c68dc31b842b446398c721a36376868c98df0f8c07280c698db1a8c359866898d71a24634c7070d35319e34d87070dcd1a4e383869298cb172417882f3050a07da32cc6ed0cb112b6015802d0959318e2d7846318c3049c21d41f5849a07d262fc24b03ed31762418521069a0f1262dc5e50a921c1438386d098b3125462bc6eb0dda1ab20cec19d03360bd262ac2f105ea01fc0cd824d03ed314e02e8c5181c201c21cec32b0739313e04083e706560e92626c5990539312e08d802b0385312631e86f30ca10bd62e482f4988f02ec0c34c458d9e18b2621c2790539310605f80c3006130fe2c684b7187b173c35c86ed0df930ee0ce819f0b1130e60408ac3186f0fa41d24c3598622b0a619c0ef0239115633b86f30d0d0e7604083e70739113e22a8579089d30c61f1848e985f106c20e85870ae20a74616c1bb036600c2615c57f0ae230a624385e0984f0e4c2858c2588f6308e2e7869b18431c1c37b4c1f834207d260ec6e90d6f1bec35b4c1b8dce30663838704982f105c20c8030982b143449b4c13882211ea608c58b0b81) (q (ReplayFast.packedGroup 6 0x1104595469b963e033458445c78b921d442e38afd02ce03c43e48ae50baa15b42bf81070296051c48c8b11155a0e0421845c78ada15d42e880cd0f920b4c63b89390d12171c3838d2f0d362464698c40f08f931de2c8856d0aea174416989390b8e11646978919020e31da697c471091a2caa573cae7155e01146494d2d95fa34045724d2b8d321acc387468b8df61a2a694c2c511dd194e0f586490c8e1b9437a863f0ca6331c261825f0a8614da693c5a70bd134965bb83db16f9348603e85c91a41348e121831c9a4307ec0158c8c9a3f00ec0354d1d8ba20c7268dc07d0b9200d401b8ad515e203c40ba81649a3309cc18382e6994303646504cbf84aa0f94395c54f0a79188e3838705190d0e1e31186f50c150b8e171803d11920e1c29684e111951ca658d84f716490b8e65a85750b0209542e4831305c60b1c06686291a3232fc45e872d0e521cac0638185108a123c0aa8b2a8e570f441f283f10cbe32a406a8b928cbf056459542e38b9209541898529196a0c1415e84d30a7215041f783f109d623342c5859d0bce1c2437d869d0dbe1cac46485c9117a15d42bf845711862c4c5b0822f05c62cac66c865f15bd0b8e20882e30ad213e46094d19845e08c459f4d17800601aa68ac3f1091d344e19080109a0303c464646418a82138429e45358a7215042a183d104b903ae07580590c3a190405a8535039d083e1078d0115a1035e06b80708bfb2d6c6278b588beb016411a80b50c3617f431f86170bea1944663852f04bd335603f824d0b9207e40ff8cd49a23063c26481ce9a1f02d41e08cae9a1b2c145768ab51a1704f4095420f841e0814598460d8dca1832033c05900cd342627b8b469a0f015c05a86270261341621a8493169d198638386609a070abc50c43bb8102313c1d08ad707762e0a680c2011599019e01b806699ff17242c08575058e0c4a67ecb4709922e0267dc6f50c2533e61528cae99ef2c6459284c9189e2c8a610c5690b9e308436e4cf599de17a2679c58b19e3321c677c5cf18421c12676cc190d6933ae5c18645172533a62598cb78ad232dc35a4ce7809a02721e0c3c10c7d19161f6864499cb185c379861099c7013c0504ce18b9214b451a4cb38baa010c022817c8cef00d4002806b0396182400785f50cee0d6a340c3df196518861ed83dd170118063108cc70c8600143008abd0cfe330a310c5c916322d1c27b8321146a0d6c0ac86038d0202d43018620800b18f432185f50c02182433f80048bf317e411a85c90c522c6c5ac8b5d156a0f742a38a3702b2337e05a86170c3617d42fe86090cf60016002806a842f085c0fc4cdd8c861a9c33f4cdb80b2016c5a2425b80ee08d42e48cdb07ae151c54a8a3703c2096c32885f50c2e18f405a8cc702b22c6266dcb491706331c1ee86430c0219fc1ad835f064210d45c483e90925331e0c781ca99870c841ad4cb380f632ca637c14302552ba601581fc8fbf09340fe46458896124a0e3cb6b189e2da2066c07d038d01b66278b84800f01b40378cb504a2018401e85c90b0215b40038b5315a208d403980cd06260a9415e8b050fbe2ba43228cdf191a33040b8865f002e00ac14f820f037a2cc2322c057158e02d455a861b01be17f43228c358c5604aa574c3d716ba30c45b047df81d203b46468b1a8c8b04fc038804515d9001e322803d00da01bc65a825100c2174c2e885c906260af40038ac90fbe2ba42ac8add0a8e24dc0f0890095d330c456f4ac780ae03440a180b50c2e186c2fa85fd0c1218ac000c067000204aa3efc057047601dc3ef8ac715ba039439688c9018e13dc1ef8ad8958f03541eb861e84bb097405a47df8ba617440bf8acb15be33040b88c31158e156456e813f0a8e1f7a003c0610ba6174410280070e5a232429688cb162631bc2ac4007840a08ec03b80cd00c2197c2e985d10e5a232429685331196001c2ac8c6f05a9197e2c0856d191a33040b88017005605a414f81bd186a197c5744c35819a00fc04582590c262d9e37a86528c8b00f403682510b922b4c18982a5057a2dc45838057047601dc2e985d1186215645b680cf07ae191458e8ce101da02d430d85fd0c5604c4599c43509191916660817115de04fc322465f827e1eda0c5c18b016919163e4852d0f95189e31583c18dca186a0c5c61d01d73114095406d84a203640c5804d00f603ac030803d0b920c4c06382bd19b20f040ff806c8c3f02d42a3825d8c3e0974300865680db174c2e885c900da337c67082d518620fa42ac862702fe2c3c586854709ee056451c4627964e2c942a384f7126d0b5659581e782fe2c4a036c2a503ce2c7458380ed00d90016002835a80db015c0cc806100e22adc0a1812b0c4e17d4304865f05aa0a2c0e184bf16ce00ec03641e78c520f4400380d100c201c461a85f8800f08d412c8ca90ca2001c02b805b0bea2c145858645189e079c27b8b0c8c5301d403b8b1a8bf303540688abe8783066402685810ada328414f81bc8317094403d80eb00c200f42e985c90b0215b4112818b06260a9415e829d01b2031c66c8ca10c5217e445c82970b0215fc07e8aef15ca2b9c11a817f00ea0f4402b80ed195203540688cc300f615fc2be8aab15ee010c1ef83e1014231041e083308bf32c5c66e85f88c53174c11285d1194201ec6718b330c52) (ReplayFast.packedGroup 6 0x172406480d10196034c5b081fd0042031c1ef8b6d042a2b720adc035011d054618a800681bb01d402a815b01ba020462783eb074235d41d28b85074e2d8418f832516fe00ec0a88b930d022b7c06581e7045a09241298b71169e08140c781e500d6183432441e781020fac1d280231a2614f20a8c07500aa034c1ea8151045a09545bd81811aa905461ea80d30a7a15042a184c307f211542f940dd82b601d402a8b8d02a20f9406e822d0492094c12a824f16e22d3c5bd8b6101a2063c0c081e7170a081c1ca8652840f015405a86170de60dbc3048d1f16fd079e1f283d91afe07d206ec15107ca2e340ad80750b9214f42a98b7101ba2d8410381e700be039439b80c6840f08bc0688541098601540ab8b8509aa2d3c0c78cc703ea18fc1ca86e50c9207aa0abc0d107b2337a0a8cb8d08f22a9c0ad807500aa2e4c06983d302a20314116824904a609541278b71169e2dec5b0818f030207d405a84c30c32186c29b86f50dca150c323863f04ba07ac6578207040613e415b4151971a2e4c1e980d300aa17240ab853d0a8605445b08b3b016206040f38b7b06260c5415282bd16e22d3c12fc25f189232ba59dc54109862e341e980d300ea01546718b7b1676330c5c284d5169e08dc6ac4cc387a601546614ce38a82130c1e980d300ea015411c80b50c32186c37a86e50c8e19ec31f8d5f0be62e1426a8cc7169d17ce02a835a82a314f42a18b9301a6056c03a80550ba6172403f874f03f207f45a781ff0042066c063826916e208ac118825d012205444254157971a2e4c1e980d300aa172405f80bb07de2e141908d5316f60c4c152815716c217cc05881e7057a2d3c18a8b71195e18f400286f3098619446c085388be72e3419083d301a6056c03a805516760d6c26185390a8617cc1e980b50c2e186437986f50d0e191c6714b3b971a0f4c069807500aa19ec372861b016a17ce1178d7682af172418982a51726034c03a80550e9e07f45a7818903362cec01c806b0c121bcc2f9801102ae343a6a9c3ef170a0c8405d80bf07a6034c0ad807500aa06046a98b61047202d430b86190c361bcc37a86e50d0e191c33d835b098614e42a18ce387f20e9c1c983a9075a07a45bf8adf03fe338a6a9c0550b921d3c0fe8b4f033608f46a98b3a9aff130c2a7c54f0a6d353e06880cb15a5353634383f881bb172403f81fd00420372689c0811af60e8206ec5d30b9201fc0fc81fd018e066c06e465786b210d409b415b82b2056c6a78657018209546898b7a8caf2c4c03a85c91afe2dec18982a51a9a0c5469b8b7116c203440a1822f00022b1c35383d10cae14f46c0c54304bd35fe2e482e11a262d84010801d03f935f601180c69a9f056c0ac80550b92017c6898b7b04aa0c4c15282bd169e35f41f2853d0a82150c2a984c31a9e2dc26bec2550b920c4c15280550baa174c5c980d31a1e35f45c64d0f972601d41e98d7f1a1e2d826bfcb9307a601d466a8d77862a2dc2689c0750ba617241708b6100fe1d3c12781f91aea07f45a78b8d0312066c11e8b3b0072344c5c983e51aed344e02a80d307a607d405a84c30c32150437a83ef0bee344c5c24d4f81a208c46a74d7d81020fac1d083a5018e0c9406c83ce9a1f08dc6874d7b880a031a6bcc0d9018d35de29e80c70aa6037606e822a9aeb17246b9c07f049e07f401783eb07491cae1f2824f0e55354e05a80391aa535c656f86811725359617084f708f2357c0f481eb07322a9c2f183011ac917ee37285fa9adf0e9c1d04069827a01a26b6c13d025935ae01c806a9ad30d6c6b3c4c303b20a941854d65832e065428c8c209ac704943948b2c9ac30b6c6104d45847235126afc23905c2003c1cb81ea99bf015466f4c358dca30d2310c621170e0f645c74d5d9a9208cc5aa4d5b8c522c6c6acc18f03e9329e05a8ca704bd355e6ab823f04822d0a6abcb51047a2df2036c06d1719355605a8d538c2e1bcc304806a856f0adc1588c209aa30db41bc845083eb07d40e54d4f839a312412f46df8df61b7c2b44d4d99fe2dea6a5cb6304262cf26a4c239045e2d9226ac4d50a81351e27b8b8c9a8b09045b14cb989a61502307c05500021a9c32181c90016000c65c400180aa183c317800087830f040e64d438d9e19c26a0cb65056a2c1a123c5c9048e0c4a69fc5510a71084e0cd82128c6b060403a86349a7b066c113421580f6172410a81f88ce7154429e46358616057433986a70c6934ee67280b49a73066c0de4cc985c202d4664815c870f0e1c0854d3780fe1d3a109c5c900fe084c0fd4d3580aa032c04580690c1a1852699c41108f934be03b81e4829305240a28ae49a53090c0fe474f8b921d3a331c6fb0cc5339e03d80db0436339a63bc31516392b9e02e85d502fa32cc06b474f8342092c0fe46eb848a074a34ec5cf0dd21bec37c46558caa01a2303c5530a79171e303869082c70c542b685811a02323466c829f0056005c03781bc829b1c240a0c6fb0d390496092814d0e9e1f240a1813f15cd0496092814d0e9e1d442e4816702c6005c07881850f9201c42e38497028a050455545c78d561ac437d86b30d3a1c3c23e85610bd104960a681250b9223fc2c08575060a0c1c69444418dda1baa0a6c5c711ba16042b6829f053a014407f874f1a5a34040778c930f9204dc557814d1652))) (q (ReplayFast.packedGroup 6 0xc8e58682390ce62d1a0cbc0dd025e003409682e107a60e541e884930b92065c21f8c31101e06540a28b90832f30c45c1412d87b20f54553400d825e08e40c080dd00ea015405a86190c361bd437286310c8e1a0c315800d032e002c5c0864507da2c3424980ed086a10fc09681451715065e00680dd001e123a0cacceb161d05460c0807502a1003e1f683f1170d0036097823900ea060402a80b50c361b9433d86190dea1a0c323863105c20374566800b154a0654249843506b2191c3188075001a003c191815d03d6079418084f318490656097823915fe0b84062806100ea060402a80b50c3a1b3c338861b0dca19ec30c86f50c6206546b385f2832b01d4006815d02d2311a005c2e10472060403a85c908f2357c27b839903d61e140f483a70a32002c0c68197032a07fc2f1815d02d20c040448c21153a2a7c02680a2966f33f46ac4acd81ba2bfc5668b8f16670fc4597c25319712bfe097823900ea060402a80b50c361b9431f8acd168e0aac6574acd825e08e403a818100aa02d430d86e50cf6186437a864701ba357c3a7421787c60fc45ca412f81ba332c06e8217025e0f5c1ed8aa798622e22097c2170482060406e807500aa02d430d86e50cf618ac0978d3716b61e0c5ac864507da2c1424980ed086a10fc096814516bd1e0e190874f80aa07365998358825f085c120818101ba1d3c04581cd01ba0604120807500aa02d430d86e50c5604bc02a8b450c8a0fb4581849301da10d421f812d028a2d2a097c07f0482015405a861b0dca18ac30b86f30ca20c142e48783018203142498435154e191421f812f159a2b7e0fd81ff04b12b3630d86e50c7e185c379860900aa06240cd81c9056a35ac57f412f80aa35045b78b07028a04ba553c07f0c361b9431f86170de6194412080550b922da455381ff03f600ac0c481c9054a0ad409a8b0a954f090412c478380fe174c2e481f903fa07fc010819b04561e0c1f68d788f07185c3798651048209645b441cd80fe090403a818100aa02d430d86e50c7e19ec2e4835702a62d1c67e81cb039a062400782a5056a07f41b08b0d018210d409d415380ea015405a861b0dca19ec19081530f060314249843506b11e0e03f86170de6182402a85c903fa066c6b58b2e82a70c8403f8055016a186c372867b0b9213241b08435092603140fe818903e9022e03f807500aa02d406e85c90486084c10a81f903fa07fc0108189011618440a98b808c230fb40adc0e3018d054e30c86f50bee185c379861100ea015459b8ad70072056a045c07500aa02d430c86f50bee185c379861102a600e43408b47159e0c84045468180aa1a020a9c6190dea17dc30b86f30c2201d402a8b39159a0c8401a808b82a6022a3a7c24100ea060402a80b50c361b9433d8b5b167e1d3c5ac864507da1e0c582474f80aa0c842648361198610d45ae83e30925085e06e8d15171e32b45b1807f0e9e2d441828d57030201d402a80b50c2e186c37986e50c1219ec10b8b870c8a0fb458a8783892603b415a84351a0d085e190807f00aa17241ac806b086a00d401c849315c62cf406282168e570514339c2b50c1d154e2a98b8116b20f4c3958b828aa70f641ea8b5b0e562e220f3c233047a2d020c9c3f103230924339415181da0ad468340dd8afa15d42e480dd173a06446278b850326154c0f38b7b02a2056418a8007169e135c26488fc82a32e740a8823b07ba01d402a818f0d0313240fa41e78aa601d40c082e103cd154e06580d31ae1079e5ce823b189e2e141ee808100aa02d430b86f30c22079c5b88cdf0cbe2e4c34083df0aa62b7a32fc5d10ba617241fa85470ab214c451c41e7989e2e745c283dd0476015405a86170de6186c372867b0c7e079c03086190dea191c3438245056e2e4c32f85f3098607540c4853103d5197e11d8081063e003c1d181eb074e14b41fc41e7973a08ec5c283dd00aa15f42ba85c9169e135c0c784c9039e1e0c1af82a5056a10d409d8b12832703745ce8191189e2e141ee808100ea2d843a78b4f047e13240f3819316f6060432f41e796c2064406881e704862dc232fcc4f19be2e120c8c0dd173a2e340c880d101962dc456f831516f608545b084f705c2172447f4653969e2e742be85750b922e142a2c4d70723132451a4215848608520c8c0dd173a2e341ed819116f6064c5b084f7072205460a88b4e872303745ce819316c201d40a785c9062a2dc42fa865f11fd064e02a85c900fe1d3c1268cb5169e07f418981ff047e062415281c90c7a1bcc32882591aed064606e8b9d07b601d402a8181048202d430c86f50c62191c34181911a6e2d8427b82e11aca07ac005815c832303745ce83db00ea060402a8241016a186437a8647169e06445b084f705c2063c0f54191969e03745ce83db00ea060402a8241016a11e4553839116e2194c2a38545172606441ba8b8483230f6c03a8181048202d430d86e50c7e19ec2be857506ae0c8426484d703ea0d840e68ce10322064c2d78d608ca70904653439180fe186437a85f70c2e1bcc308807500aa1724121821503f207f456f81ff031200d40adc15b01160e440a9c1530021154e10285528c1b0c545bc44038806031a2a9cd6f02b513e618a8b7488ab0c545a1436f854a0c4a15bc08107be039c6be83a4840f00f45be41e78102) (q (ReplayFast.packedGroup 6 0x183406680eb0186172405f867382ce00ac324c2c50dd503ae2e480c5017e059c01581fd01e203a4066800b024a19241f480eb0ce3060c58a8b0d04bb13dc58240eb9a8a034c1e8800b024a0154075863100ee02d430d86e50c56097402a84c9162a2bec337c2b51a1503ae06983d1018a02fc02a84f3171e2d1c2fc8b0d01d62bd2324c0cd0b92031405f8167005607f407880e901a6192232fccd915c5192600585451a8a01545ce8b61169e2c4c57c80eb80ee063c15a813d01d518c65b184c9167d18360058125165a183469b86308c1b002c596824101a60f440928b1909921834318c7290c3f0fa4595460d8016015410a86771595181e0058b2a83b716042ba82c503b5056e11e8b3e8153092400585c901522c7c03e8167003e056c1f88b7a877701f40b3801f02b502a612d81cd015206420e6c00b0196034c56e8cd9164d02a600583f10a8a0fbc1f583d1018602fc054823900ee092402a80b50c361b9431586070c1a07341dd460d801601542e48b23019a059c585802b01d203c4579813d02560a943754607815201dc11c800b07e215141e88055016a186437a85f707de0fac05f825b049218342e086071711183603b800b024a01542e48b23168a2e040b3818f072e03a40788011006e2bca2e0c00b07e215141f583d1039b17045c640a984b6002c0548d37163601f40e6860187e22d8212dc3e504b517ce00585c9163e2d5403e85f2815306440548249001602fc1f583f107de180430185f90a8a08f430340a98196034c054460787a209242e083ba8c07002c2e48b230be62d62300c00b0b922c642f98b3e8bf3002c2e48b2516b617ce57481668b83002c092839309f115160c18b13019a2caa27cc07900aa13cc05a84c30c2e14e437985431a9913ce02a80790c06330a12fc05504bd115602a845484bb34245a841fb83f607fc12e44c780aa32a222ac0c5017e17240fe81f9031207fc66843c187822e541f08b8687af2d741f08b5887830f941f78b8287770fc41f28b9287572d841f68b58874306045bd436f878202d2134c1e916f5096e1248606847f01fc12180c6846b02041d0400380aa02d430b86f30c1201ac00181f483d7172403f81f904d2031a0a2c0e3030d037659f8215159d022e56a821516a9002e06e800b0116034406981e9062a05120f4cc3116f107360718322825f02041d2408b8116123c06e408b801603742be85750ba2174c1f183ed07e2081c0458b7507ae04bc5b48559000e151c26b8197926614c449b412f801603741f684f90117002c06e83f1040e0fb41f1857d0aea17442e9808b16f204bc2ac80071692135c26489310a5a24ca097c00b01ba0f8c306808b801603741f8820707d20f8c1e8807500aa17442e985c9011608ec0978559032e001c5bb8aa316ca13dc2a38a3902b20b7405a86170c361bcc37286870cf60fe466183ab098e33d20cbc0dd07e20f8c2e885d3025e15640058207011608ec1f483ed07a201d40a780550afa15d42e484d7039a13dc0cb80b502b206542978a38839b01545b58cfd04b5065e30d86e50cf61e0a097c00b01ba0fa40e68197025e002c06e83f1040e022c11d83d101760314061807500aa172419084f703d228d4263852f1472139c2758a2f03aa28ec2c68189190e07ac38286490e0e1b94373867b0b8211841ac41e98986330c270867904d61bd40ff864703d1065e06e83e90016065c0e6c31516ed065e1e88075001603741f88207011608ec02a8159016a186c372867b06420732097c00b01ba0fc4103808b04760fa41f683d100ea053c02a80650afa15d426b812f032e33f4300419781ba0fc4005820702a7172427b88fe825f002c06e83f1040e022c11d83e907a2031403a80550b92056405a861b0dca19ec31f8455031e132466181cf06de2dda045c0dd07e2002c045812f1a6e001c5aa412f81ba0fc41f185d10ba6022c2ac800b040e0fa41f683d1018a02fc0a7857d0aea172426b812f03f207fc0a98159032a132432f8b40832b17246708a3682a7065403a805502a6187c5b54195846a08fc5a0412f80aa01945a98b3f099217e2045c00b011634dc097408b801603741f8820707d20fb41f180c5017e15f42ba84d70116065c064819500160c5456a40c98baa174c04183ad079603220cbc5c916b633f40fc8ce104ce28da064c5c9144a14c4511408b801603741e8807502b20554064800d0116065610a812f862a2d52045c00b01ba0fc410383e907a22b440458ace8193002c06e83f1040e0fa41e88b5b168e022e11f808a801b00d419083ad011a1854372867b0e9d002e06e800d0192034406580d3028a04bc170819700f6002c1eb8323077630c40ca44d5856a13dc4f8419587ae0c142c085750b922e24675819516920b2c15a819113e213dc5ca43d787c60fb45c1400b81ba002c247432380c20914063400b81ba0fa4005419798622b720a2cc3116d904be61880a995ba08545ae40a796c60854571400b801a034c06580d10152029c0c080dd00aa030c06283e307e2085c5c48b6d15ba0c8410a8b5d05c213dc097800b0dea19e43378d68801718c43238683001504be1ab857d0aea17242a28b48825b0f5c5978c9e801b0374665812f0302037400683d1092604b40cb8b810c8a10fc5868b8b028a0c8c1cc8b8f07ae2a9a1ccc25309a9) (ReplayFast.packedGroup 6 0x2c1c58a8b0b161a0fb42498c3119b210fc2ac8b0f07962b245888547075a052440d418b807200040068d5700ca172403e816701e207d406685350002355c01c800d00ca062c0e481cd87b6333a0e4cd2100f2172403e816701e203a40fa80cd00aa02d430d86e50c56072403c8308839301545838aef0cde2d020c5c5c900fa059c07880e9019a0eec1e0406580162cb40698b1d164a2c8c58c807907b601940c185450c8a2bf2032c0d100fe002c09280550b9202d430b861b0de61b9430486510c7e019457e82b506de0724295818903f50196068807f0b9201940158ade80cb018c02a8135054a345c0e4400d800200e4005812500ca34dc06980cd03ea19c406985c900fa059c07880cd1a8a0d5c3108055039a003433c8b5a801b123c6a2805500f202d430b86f30c12002c09280cd0b9201f40b380f1198205a41f1818b07ae003427b865e839b002c15b8124832b097458a40a996d62d4c27b8b7280cb000401c800b1aae01940548545046603ac0c540a9807200046ab80650b9201f40b380f101d200ac06681f50152123c0008d570072019403e80cd03ea17240b3802b01d203c405483570c4201540e680b50c361b9431581db000200e46ab8065039a07d41ab8621032a2dc4690830983fe131a0e6c07917190656032807d019a07d42e48167005603a407880a906ae188402a81cd16c22e7403b8b368153172406281fd0e0901961ab85750afa135c310800b0ba2174c5968b2516321324032854518621564184819480cb132403c800b163a034402a82ab06dd00060328b2f00ca08cc032848f169e00e403280a90b8201f406681f50b92059c00f80f109a2093c01681e70bfa13cc00085750afe3542000c0550986331c3218b1315f21a9c15a813d000113460f3854109a22d1411984f3961613cc57945fd95da13cc58245c183ce002c58e8b23163203443038493089610fc57e8b2903061caa054c065165e019405480cd046600e40fa85c900fa059c07881e70c82093c0e68535968e2c3457a84f3856a04f430742338016123c2a241f599b2353a0e6c32107b201e40f385c900fa059c07880e9019a015405a86170c32186c37986f50dca18242fb862b0c7e055c0e681db96062bac6828d6c839b172403e816701e203a40668055031e004401b8ae5056a32ba0abc5c900fa059c07880cd15da2c142798b3e815301940058b25165e00e40058b1d091e02a2095cc31164d02a60058b190c82093c58d818f07b201e411980d100aa151405a81f50c2e130c37985370ca23602032c039001601542e480bf018603141e883e507e20fbc0e68545015203340b3802b01d203c40fe84f900ca2e045858af300f204f405a86170c361bcc37286090c56019c0958b45054a074a032c0390b92031405f80a902ce00ac0fe84f901e2033400583f10a8a0f94061806503b6130c0ab44f99a9235745a941578d062d745c48b6d00ee055a1ebc1cd00aa2bb45828069806e01a2032c5c9018a02fc01c80a902ce00ac0fe80f101d2033400583f10a8a0f940e683d100aa079c0328077016a185c379860907ae07345a48b0f15ee13ce09e806687af00e40f383e5039a03142e040a980160fc42a283e5039a0fbc1e880bb018a02fc02a8b1d164a2c9c591823300f213e427983a707520eb42618b211596013c05081ff0a6900e600581250b9202a401c8b1f040e01f40b3802d07ae13dc2f9cb77074a0fa45bd43d7807217cc1218b548783015458a8b6316a2060c15a8cab0c4d0eee2e4807d02ce03c407480cd0016049402a807907b613dc59f8aed160a04f415a812b0c5a1b3c30e80b501960d9666c8ad0842f184459540398072123c01c800b042e02041d2802d191a2caa10bc0a90072002c0928607042e090c15bcb611a8e2e7210bc5c90775034e0058d62807300e406980c5018602a469b8217019a172405f8167005616042ba8648842f002c0928b27165a0adc39440d3801600e40c58545018a02fc05481250b92355c06983c1042e03340b3802b01d203c40fe83d709ee0d9462782b717050d9638281cd07c22e0210bcb2707c22c8a0c5c0c5017e002c09285c907c6085c1f48b271712059c27b802b03fa2d72069c039018a034c15b8b9281a7002c2a280a91aae031405f81250b92034c0668167005603a407881fd0e0a032c5b0865f09ee336456c40d387a2031405f800b024a17245968b19164a1ca403c821503fa2b2c0c480cb0d0100e61e880c5018602fc054800b00aa1724069860d0c0615140c58d371a8a00e40668167005603a407881db06ca0e3c62785fd16162bcc03b813d016a1bac30d82a518690d961fa836507e5062e005860d0c0615140548d570315180e06280c3017e002c092800f0c220fa430184f71701062e06983d1018a02fc02a85c9007203340b3802b01d203c40fe8705071e313c2fe8b4516162bcc03b82b5027a062a382c3d10016049402a806500ee02d430d86e50c56189c27b8b47161a19bc57a462780aa2c5457d866f16a101961e880c5017e015403285f9167e2c1403c82b5016a189c686403981a60f4406280bf0016049402a85c916462cb46278729164a084c10a81f900f22c5c56581ff016a00e41d68ce5011d1a0e06983d1018a02fc02a84f30bf219e65868af50cef01dc01b813d194918362c085750152)))) (q (q (ReplayFast.packedGroup 6 0x13d42788c20800f001c0c98b2a800f092400280070016018c1f78541001a0d9c249400d84b609242c08575059617542e9800901c2031c03d83cb16f6172417087790f0a1e045898393056a2d1a005c5810aea0b2c0c9800916f6064c12d82e1171a15fc2ba84570baa174c2e48b13169e2e1415a89f113da0e4c21b89eb17320e041e2400980022b0a002c0050016358c006805f0b0215d4004403789ee194a006c0010afa15d42e48ab315722af456282e109ee2b0c32284d707222aea005c19100be00042c0857500160024557400b87e2001402f80030ada16042ba85c916f62d3c17082c3026a0aac07480ef0fea18d457c829f0206265a004c2c3026a005c649400580be000c3148001156a2d6c59f8059000e2d8c1ed8009000a002c5ad400980022ad45ad8b6307b62cfc02c805f00060024002c0b516c230c40028b5c80172d8c1ed8b3f00b2186c372867b16c219142498b59086a0c84318836080132d8c1ed8b3f00b2186c372867b07560c84318835a800f18040c84005819e2b4402180d68007000c11c82371685000e0ad8b548003000418a8003000a002400040038002001469b800b00063364037800705c6058c1074007800a00040018007001601f412880611982061406383f116e1002e00080050b92094418982bd1a6e003416a8b3301a5001600085c9006e020400280cd02ce00b41d280c519fd001601b80810006003405280b10002002c2e48b19163a001458d824d062607f4152802f08aa0e92002c00300162c7458c8037189e2c8c1c7800d01660294058800100aa00e401e8cf7000a331a01cc00d014a02c400085c904aa0fac189853d054a150c12f40378002172401c807d02ce00ac3ef85c9007201f40b380170056000c000800b024a019c01e80a919b201bc171820f037a0a2c01b84f7040a2b6201bc5c900fa059c0748cc102d23404066800d014a2bb40ab8b05006e04f41c3403b8d9e189201cc003001a02940588001001601542e48b19163a00e403f8cb5049a07f40ff83130312334a01cc00b164a003405280b1000217240698b1b04aa0c4c152825f1962150c321853d0a721a9c1f283ef098619fc5938cc31645003600080390076003400180098012001a01dc0650001003601c80810b9200340b3802d074a031401d400d8072000c6278001001601542be857516322c8c58e8231001a00f426b83dd0992356c3a58cd48073000401c806580ca0c540fa4039800200e42e4825106260af469b806100d201b403e8cc11a0205a4001800719b206140638079011a08bc300408d815a002c0928aef16a62b4c01b813d03be34d203ccb07045e2c12036c00100162c6c1178c7680d3000401c85c904a2018402a806900fa33040b380e9030a031c1e8806d016a01dc03c85f880db00042e4825106260a9402a86170c361bcc37286090c5631bc00085c904a20c4c15e800b00aa335c6964069800200e42e4825106260af41528d3700162c94069862915fa000c58e8ac707a20f641cc8b22807300042c085750072019406681f5058e091a032c0d10002002c63b4039800216042ba85c9007208b41898065019a0b1a032c00100162c641188c7680730194000800b024a00e4299803c807300e4033c001019a095467f40658072000401d824d00ca01dc03c8b5a80cb002c0928003000200e401d824d04aa02a401e8055016a185c379860902ae13dc2fa8b468077033467f80008073000c0058b1d164a2c6401c83d302562caa01cc00b164a01e400080550b9202d466a861b01a62c6c37282550c7e33e41894003862a000600585c900022c7c03e8167005a17cc0058001024a000c5a18d3716aa13dc1038b3316f5000e03c800b00021a6c58f85c900fa059c0788af1027a33040b4803903ea346c033860b0dea184c5bd81e919b22b541d6808c800300e400580010006018469b84f9001200ec66585448077313c040838f0016172401d8b2302ce00b41d283e900d900ee04080550b92019401d816703ea00b407883a507460f441ef83e9074e2dc403480eb016a01dc039836481d7185c37986871726151c1fc406980aa2d8c58a867715f500ee0058055163a18a459680d107ba02d430d86e50cf600ec097831f06b210d42498b2a80cb002c02a80cd163a18a459680d107ba02d430d86e50cf600ec097802d063e195a01dc00b0c3d00261f58b2e8007000400580030a8a0fa411940038072079c0008c4f01020e3c00585c90006071c5918b4501a203340b380f109e5000e01c800103ce003404085c90006059c01683a501d60f7c1f48b928007079c006838f001601545968b1d163233dc1ee80d10006001400481ca801b313c005805507d635d4097802d064a32345908b1d16462c643148b1b0076034403586090de6185c31e80b5198e0f54261854f164d000600581250002019469b80d3019a19c400080651a6e034c2e4807d02ce03c401c81f5019a3514006805500d22c3457a8b5b006e04f403b8149016a0f440968b8918622e320a4c0550ca901a600080651a6e034c2e4807d02ce03c401c81f5019a351402a807900d2073405a40698016049469b819500aa185c3798609029213dc0348aec8293185c379860900aa01a457d4065801a000401c800b0baa17442e985c91aae019403e80cd02ce03c40c581830a8a) (q (ReplayFast.packedGroup 6 0x1bb434b41fd8dda1ae20e4c6fb039107ee37d863683f319d433541f78cea19720fac6750c9d07ae35986b083d31acc35141e78d661a620f2c6b30d21077e359868483b71acc31d41d98db21b2a0ebc6d90d750646383819083ab1c1c36241d38e0e1b020c5c6a70315073638185ce83971c042e741c98df2173a0e3c6f70b9d069637f85ce832b1bf42e741938dc615a20c8c6dd0ad1062e3368302802317fc008418985c2060411c830a830703b402b8c9c82d716cc0d2416780fe317a051c07b0145028603d80a082cb1664150416380c2074a0b0c081073d057604083a282b701840eb415980c207520abc06103b1054e03f81fc82a301fc0fb414980fe307a09dc5c905e104e62cb842c826f017c09d409f80f6027a04ec07b013904d602f8138825b017c09b412b8b2a1302092c597086503ae2cb842e81d3165c21540e78b2e10c2070c599053d03762cc82a281af172417940d38b920bba068c07d02c1033603e8164807f0e3c01f40c98b32310a05ac001158902ce0008ac08163000455e40ad80022aea054c001156d029e0008ab4814b0004559408d80022ab2045c001155102160008aae80f3000455c407580be32f2038c6d90c9901b602f813480d32d9c3234047808e019e02e8c928087010c02e80d680cb018c1b640498bb60c7201fc315000500e60238c52803f10041e240038ba20c7400f80610006033403e85810aea1724339401f800601f42e481670056007c2e48d28803f1724001807d02ce005c00f80e3019a16042ba82cb000200e40388ab88073172403e8167002e007c660817101c633640a78125019a01c400085d50ba62acc55e8aad15562ad415a84f7027e2b1412d839307961fda019c0f10061000e68e8039000634dc0198d62807300e40018d1d00022ae401b806101be174c69b803f00ca08a201ccd1d0006018401c8d370092019c01b85d3007e08a40218c50807f038c122806104d600fc00c84e103a9019e1708001157a00040a98ac48093038c0018d3700c2000455a804900cb010c0384049800634dc5688001156a2d6c2ea856d0b02174c01b8b31053a00fc0228cb300922bb45ab83cd02d60a5c1d78870807f018464940398066000a01bc061008e324a019c24509a634fa007c199038100361b38452801716a46104007849e1502002c4791841000e68e85c9000601fc12181fd0042001c10b800300fe172412181fd004200040038aaf01c2031c0028b2d16322c9458f82150baa16042be85750ba6135c59184c900160b2c57e82b5006e0f2c1f18b2a800f00040038ab906f6000c0ee80070116084c59a803f168601640028d2516ee01d46ab85c900fe090c0fe818916ea0c840058b0901da05fc00885f70dea186405a80cf04d1001e03a80050b92000c03f824303fa00840fc81ff042a084c0c0800d001e0dec00080071579003e07383e1018d001e0008ac507b62acc02c8006801b00146ab85c9000601fc12181fd004208542ea85810afa15d42e9862109ae002c1658033001a0f2c0078aa5168e2c345c78cfd17122b6415a8a1913de27e406782db02a21044613400f8ba6175410a83cb00fe090c2e481f903fe07f42ba857d09ae336c0c481dd001e00e403382b5161e2b2418380c8807308540ee803700ca037401c8b4880cb13245c18ad700730eb429889fa806f28641c989f8801f01d458a8b95014e352c5c380ed001d00ce2e4800300fe090c0fe8021042608540fc81ff000a01d40c0803301c2031c1c483f28067188466d8001157a001c004800d81ce0f8c063400b8b92000c03f8243001607f2002c003001a0fc45958003001a0fbc1f8800516f500362e4807f048607f401081eb0a79001603a800504b6000c03f82430b9207e40ff82150426077466d8553001a064405d85c900fe090c0fe8021003201c2007c321007e0eb4067808f002217ec30a400d8002001c55e400b805600842c08575058604d2003c00115662afc5588aa9047a00fc1d680cf1a76023a001c57d0aea172400180051ac606040bf83a116ee2d0c5aa82071612191427b84d716ea13240ac8a34800b001458f81930a8900160c983a0800718a400280071ac6002c006800300020dec55c40038b0215d416580030b920b840078b47161a2e3c02c818f01da0ad44f88531171a073c1f684930c8610d4353862f0261003e2c085750596000c1ab82e1006e038400782ab00cd003e17085c90eee1de44f88395032a13dc1cb80ed16a22e74007818f092610d40a881310c5a18ac36786e50bfe192c319801103ca0574019808503fe05a404e8ae2801b002c00385810aea0014165857d09ae00345bb8b4316ea081c58484c909ee340a006c575000e15f426b800b1ac6160400282cb0b920b840068b47161a2e3c67e82b513dd003600580071ac616042ba80050596003424783e305c200dc01c85750afa135c0328067855a2c0a032c5c9056a2c2c58a8195072100e62ea85d30b9227c41c989eb07060f1201bc0010b922acc55684d51589003617080371739002e0038d630b0215d400282cb0006000455a8b5516b62cfc5828b63056a0f6c0058b6107da124c21a815106ee000455a85d50ba62d740678ad1001a0dcc1e2400d808601ec070809f02ee2b9a005cb63154215f42ba85c916b2135c31889ef14320b7c16d84790bc6) (ReplayFast.packedGroup 6 0x1976271871c8cb711543544237846e318a32bc523036e0f861f08c4c8cab018402f8277058d08de34986a882ff121407440ed813a30a4050405782fe03b402b4059846e0162329c35300a204aa328c1a503b213ea327c1d90d411936326864f0f5e041c44d464f82060424410464d8fd621d408289c28c97017c0968025018d19260308159004e031a323c5c90bc119162cf8c108c871054320c5bb0b1118fe23a8c888c7b127c10b44b58a0e12d42b185610c7713ec31bc1e30bc918ce01e82550a7112d628384b508f518c62dd844c8c5b143c296849f07de13ea30ac27d022205922fbc52b094213ea2f1c5250136089a21bc33d069600c2144c7370bda178c05f80bd0c5a1cd43a685f705120c4c2a08437060e14bc1578be48bef141c3a842898bee17bc63887350e9a16b439b82730bda164c30a807b004a01fc01386310e8e148c313875104520a2439884a1097616242c882f708163082318c74d0b1a127430e84750e861cfc2068c2103260bdc21781e50e6206ac21880ff01b914ee18e82570a9510de2f68607017e02f429d87370bee18b401381630bc600a42d980650626170c1838bd7180a2ffc600852b086e1e4a316c6070ea917de2f6860709da189c2fb87588c5307f436a462780f601fc29181b7045117b62f687368be71a4c21d45ed8bda1d642f7861d0e6a17bc31686270c52164c30a875b0f1a0be42f9863108d21c6a2f9c505185217ca318c58f0c4918a62f7807b00fa12140b5817d022e1c6c16687688c4f18b42f786270c3a1c9a313c5ef0c4e1cd42f1861d017e01f424586288c5f18bc5e083a9177918be1d683af17d118b639a84350c4e178c05f80bd06261244183862b97c60abc601462982aa2f4c1578bf48c4f02f401381628c4b13c424b461d88e60f62309c1e5046117b6396861d0bc6184c2f643cb890e0f2a309c2d10e2517ce28c86128bdb0be42c585f30e4a18942f6877d039607940f58719010201ec24d8627090e1dec207861104620ec41d4813f177d189e03d807d02fa03fc308462580f601f4242817d022e1c6416987648c4702dc0c3462183921ba430fc59d1821187605b8169030d186e0eb865a8c0f01ec03f82670c0d186607f817c801b16dc0064617893e085230ac0bd01020c4c00146138a1a1e22308c4690c1f103c119460d881a117c1194609834a18142a446078a3e089a301c1d90ccd180636b81a48bff076427e45fd86de13f22fdccef0bcd17e62fc87990a261d722fcc5070a1a1d7a2fbc735059e1cc22fac511039517ce286877e8bdb119c3be45e3804a01b22ebc2130e150e061c0819487b70f6c118435b8b160d6a2e7c24b034205622abc2450aad013e02780a08353143429881c90e1215520d3c1a7035216222e0c5d70ba20a142b6c58903520bd22b4cc1308c20c5a2abc19902b115562d285e68aa7143c21945518c461b9a2a7c363006113e602f84f88a8b127c12f45358a9614ce30286ee89ff053423e44f980c6113a27bc051024113ce1c98bc289e307ac0e544d580fe093406344d180a600c2264c4a90b72162212cc0bb017214f2117c2650a4a024c1134069845e09640348d2e898f03dc09a44c189fa12de18281dd01a512d60f4870f0d42076429684fb0967157c2f244b182f21782249c30d04fe034a23cc3a90929115660c85e4887f116c63f4433893a0852218c40d08b608ca0e9c4cb03a61ad2213c40d084d10be2e685cb093a33a2216cd270857125c214c1eb0e1d109e22d8d2704661a343854123867600c208fc123002e047a212c52d0bcd108e1a1812487f317bc2f043ef842e0fb60fe86c887c717b42f043e18b0a04aa1edc1e503950f662d98c7087af09e417a43d58d161adc10b856304610e46283839087a709e40b2436581360d921e0c27901c10eee2dd8456875716ec16243a5868e0e8e20a80ea874306941cfc1d90a010e6620a8138872f0d3409543958b3217821c8c52d09fd0e263558494870f1a7c1c0c68d04650dee2f885e086ef04540734373894e1294018436f83aa071a1b6c46704620ccc1b2c3cf06c30fd424d435f822e05921aec1c704e21984175435b8d3a30421acc27901a50d5e13882ea8653045c06e432788821b22190cd33062f050435584968617127c2804309881e1202181c07b1af10bce00b81bc85df14941e640cf80a60704055802f022e0d52066c0f102e20332047c0ab038209ec0704041819e01041d8808e8437038c65081770096087c10d809f05aa120c2cb82ee847312142f0407780ee08e466442f184ee3132177c31b0bc10926124855104d50b8602f80c685bf120c2f042db862e178216ac11d024603cc62642bf88de105464442bb857e0aec2c442c984e20b92160c48302710ade2ab85550bc1088611085e0856b30ec0e042a384aa14fa01dc19d0379004601d80108543079c0c940e581ca061a14fc329064e162206fc3190bc1011606f804519990a76096829b8b760b0a14bc2c10af60b2202dc05b1a2101ce0398d3484d30144625406b8b92315202ac05500d5097e2c684b4811f01cc047425d80b60d720e7c05b06b104c602d835e80b301640e7405780ae04c212dc5910535091e2c78428847b163c21342338b1e1092118c58f084508b62c684b6842f163425842158b1a12ca109c6ed0dc1083e37686c2840f))) (q (q (ReplayFast.packedGroup 6 0x26ac0aa88748ddb26bc43c8155061118de0a9802f025d08fe1c78007047e1bb431b87430fbe0bfc3c4889e8fbf1f7c4e347438e8622a44508a25881e119c3c089eb93d61a7a450c4b5114122a645482ff096a22d2454c4b513cd1d0e3bf89e905fe22da31bc0070dda07741c787430b2222a431b836f123118de1c78a7503ba137431b48a98e861644003823f0dda07741c78a2511520dbc1c784dd081e119c51a823302121c9c4574a358d1231a43c048a9871e22a42c8838702121d3426e88b0944b16440ee838f144a0dbc3c081e909ba1c3c3fa8a96944b0e3c50c8a9a8e9b16942988503144a0764182874c944b103c25085a50a061b24366821303d209b4445830894331e0435081d90a06137454c4743800e08fc0ee838f0e8628644e3836f1391288e43d836f10f128661c781dd000e08fc3a186438efe190a503c52f192d27be16289ed81ee0342450c4dd0fed190e4f489e70a0e190a3cccc1318d610c2376c23f000e313c0ee838f0dd91d761f5853c8ea71d7411946ed9142164437687990ea60bfc3c44799896a1e624f5c68d052a08ca3ccc9eb0f3222aa4f5c59105fe04241c387548ddb16443768a7514ee227c53482ff0a1e071c3108c6908b2118423d8a63059e102c3188a068ddb1bb4498c77f11691bb62c882ff021221c41c386ec915313e454d83878f02103c23383869143060445087df096a1e4c4ed48a193ce1dfc4e3489b860a222e0a7813a90e3308c3c0423f988e08fa31bc78514e2169431b8502903f09b409d481b837e203e36985488fef27944e389df0f0205343fac5a50a5e17923efc4b513911e662848793893e14043c1c7830d991e2e3c58a74847f17bc2c985c90bc20efc11f478b8a5e29ba27cc8b3021229d211fc12f004613e4132823e89f313e41154789896a228227cc12f003607c427c47858a5a14c453846f98a5a1be23c1c1e90f03103c23d477f881e11ec2338c670c3d1dee20e8588899f103c26783088bbb279c207846708f6133e635823087c703bc16343bb883a04cc1dd43b98b260f8a1cfc39f0d41001e0f785c90102099c1fe812f00460cb419783250ef61df42ee83b90a72092c1768589099e001a125c5f104951df66bd83ce8ef7099c1fe80810126031a1fec3fd07d614e23bcc2f706ad1dde16987c88ed7099411543f98b260fe23b4c4010871140e25085310a051d96296868489df13bc2f2475f833604aa3aec1e50de2187a3adc52d192d1d5637a836f15251d4e37a836f14d51d3e0ec874d8e1a179a3a5c1b902550d762c88a6906ba289a3a1c58b0b1e272a39ac52f0aa91cae13385388e530d1409547278a5e1a12392c2f705fe2242391c87b05f626c2375c1cd034a07e40ec86ea864f0c9c32243ed87da08521b7c3910a0e0dba38ec6e918211c6e167871985a61eea383c9c3138e163437a47058ed61bd43b6424b84ce0c720d0c1a10496054a37fc6ff0a1e22a2381c2cf140d1c06230881e86bb143c1ae46ff8a0e142445546fd85ee0bfc44546fb938621cc4d489c70b1a142424f82fb07411bd628486f48df314c44f046f7935e34644d046f5893e0e82379c3270c3d1bb654d850f15211bae2808565093e0bac4d546e593560bec43a46e388ce116c4ea46c5935e0bec43c464393d21b144f341818302276428389da8303143c28489e481db17240764077830201da2a2c5090a8905b617d816c896b14b425a423b8b2e190a02dc23b00b510e624384388bef141c2fb4001800230e2370c0c100be008c061812f00c233fc0014681899a1a020a4c24b02911b761f482348db308d40628151005e057236bc56309011b3e1fb84948d970c1463e46c586de0e42361c27f05851836083860c8d8311bc07446bb848a055a35cc02b002e070a359c19902b51ac62c382c6831f09e409d4059831e01622a2c3370a891a9e35386b10a22143c52746b18d4e2a3c28a8a5a8d4f141c285850914a11a8e4bc851314e91a6e17f8301129d1a66084842680e700d4039469783360702348c589053e1a1e25580308d0b167460d85e48d07119c1ad45398be215620b3c1a102cd14de29b80c50a71074e24e85530a5e074a340c5770ade15f42c181a3048a056233dc515042d19e623384610f1519de207823089e313c424d46758b06039a22bc06300be160c2bb8456807f00fc05843af97660ebc5d1467383221b9a338c49f0a120852337c5830aee114a32ec5b70cb919b62f88646891716742f244398a4a026c1e742a18e2210e423982a100be10e4030829708b21d04182842c854f0bdc31242a1887211d424584e9087211cc27187410e7a163c20687410e661d143a485af18c6127415382a0891710e4239848a8cd7143c312448b8cda030c24544f989d2070a21cc4390cd613e221cc66b087116c62068230887319bc2d8806300be2fc460583f500c601743a08439071a13ac27484e306661d4c3a2874907ee143c24e8739042e0d0c35e86130e7919be2d883f500c6017c02e866b089e1d0422d873d071a13ac1a1875307ee1ce232ec06300be105422945b18cba31cc2d8859b09d613a43a987490e8a14bc2878c5a8cd7030c247465d8cba030c23984910cd519b6030805f00ba2eac0a18bda8cd7017c02e838517de050c5da465d8186030432e84c309d611cc1c2853f0e46124432fc52f1819) (ReplayFast.packedGroup 6 0x194226fc4e502d224a41df876709ce0bfc2c787830eaa0e3c3c1850d0b1e0bfc0e381d50e9a137c36347f7829e035a3c1c2ff071e1e0c1c782ff0b1e14240e381d50fed1e0e27586c68ecf0e3c33446c78b1e262428688708d37036404e4651846a0fac1ef872a89cb05a41c7896f0d8e0efc4d784e50ca20c0434d87830e9a1d9a328c58f071e1942272c96f0d8e05a41df89a906021a6c2728946935325bc3638169077e26a44d7c50d111e13944a746c782d202041c7823502ba03141ef83eb005a0344395874318ca1bfc18286c69353163c1c7887092df0e3c3bf49298be205a411a815d018a0f7c1f586e5005e00b4395815101a20c5406b48ab83ba0c2a376c6ed0d7922a613f8493061a16d4450c1670585227e2da82c2911f14242868946911b16e41634879855a10ea1edc58f07b521d6249830d0f111fde275850909c21db226fc4df12511f7e16789568ca3194427084eb0f6714c44f147938b6e0d9c226478982ce1b0a37ac1fd04290ed602680a2801709bc005420b866e142c2c781cb032a1bd40ef81fd076a082c2a2477d859e25623b6c74d131d1da616789528eab06b436b47058a121c1237fc02f00361bfa3a6c4a10a6213ea375c50d0a162502363c6f90b1e1d5424f86eb066e1d34180869b127a16a436385310ecf137c4a4475593ba251c18081a909be275a3a6c49f032a07f433d46c78d8e179a375c58f12820c0427086ea8e8709fc186813a8e4b0c342dc86c28e0f1c1c28b851512e11c1e4c28519149d1c16286850b12dd1bfe19783250dfb06f409546fb809a027a37cc50b0a1226da37bc50b0a12294a379c67b183a187a376c1e5048d1bae4db89b90a621942372c3df07d615621fec5c904fe13221dfc0c3044317242f88267044a089c1fe83bf044204bc2b9802d01a20bd236bc49f0a121b1661e82148ca3127c284865081f70cb407d8c41025d19a60848386876f120c1db83df01d2105c0974637817202ec31b46678b6e135a332c081182e03a409c83250c87043c018462d8df2325a2fbc9e513ce281c4ef45b38de617da27bc2cf1091113e16788ee8723169c67a437b825e0f7c1e74377892e315c6084033810203a409c832500650d3e016812e8487120c1a78376847f16cc6278c83089a113c20e806c818708fc243809b01860dec645817d09ee048411580190486054a1bdc02b005a054c062812e86cb05041c443578e1e1fd2184c01b03850606645817c818708fc1ab818106ca0e3c06184b5123506061b281810b92121c1c783f9096a29e20c0c3650302172424381dd071e0fe41bd8309072228621bdc5c9090e0fe42c8838f0eaa17341848501093e0e44549436586ca0dea2eec34508710d9648c80c381360e3c1b240238046030a1bdc5c9090e0dec1fc8a7686f71724243838f07f21e040a086ab092e0dbe234884086db106c0184357847e0ba60f782e88617142418542e986de099c1ab83fd004604ba0c0c1dd071e06042e682e906da0dec3ef838f06121404250839109ba27821aec4b513d10ba60c085cd03ba0e3c174835d0c5a06fc18486d3138617744e4462d8a02127c1c889da8ab707543684309881e026c243838f0d921b3434681e90612053c0be80ff047a0ccc21c83df025e00b400d855a8bbb14b4316854906660fd421c435d8b92121c1c783f906b9156e090817c85d306042e681ef03ba0ba41b7855b0ece0d5a2adc4870b920ee404d838f06ca0e863c989dc86df02041f5812f00460c946bd843885d31db41748356830307741c7818106da0dec3ef84dd0b1e0dbc3a689e086f70e3c1ae84db0fed0db624385c90b2a0dea061c0c3025d0d761ae89c6830307741c781810e0d0d9620784870f021a7c0a0868d0d560db20c0c38f03ba163c38281ef05d20d5c0c0887086bb279c24385dd08ce1e0419981410d560d921abc09b090e0204133872b07fa0edc3be42e987d614f409783250ed108fe0ee838f047e0ba41ab835d0dfa0bfc17b83a10942127c447888d09b6289444a43a1881e173428086cd03d211ea1aec35d07421c8a281c3f50a910e861c784b506ad0d761ab85cd03ba0e3c27386fb0f261b921abc7250d890ba611f8c4f03ba0e3c17485910ab60d741d0835706de215a1abc59106de13a4480815506ae19943338669088207640f48309090229e420584110c3e140c532845914e216dc22643a18b221bd41b78a6b11560e84518435d847e0ba42ad838f06ba227c207864309d222d416987b28c8722cc2c886ff18490d762ad81dd071e0d74321815506ae19a40f4847e8d4b16cc2264643944e0424274838714750d76321815506ae19a40f4830906ba29d2321c5911472289c517850f10e1156e6b984010e550e860aa830918da0d5a175c1e50d790ba611f81dd071e1bac27382e9135221cc4e389c902aa141c175855b0aba1404327848085d7071c1d08c690dad0ba611f86eb09ce07741c7858f0c86163c0d081dd071e0ba42728a2309b6163c1b789e11362140c0aa86cd03d20c22174c9af10f21bb40aa86a503f21bdc17482eb0b6a0c1413682c28dd706840ee838f0df6163c37587430dea26ac43a815506121a8435281d903f2140c17482eb1a32275c182826d133e16e41614743830226bc43c86ed02aa1a940fc82e9060a092a375c58f038e31a437686f50dd6)) (q (ReplayFast.packedGroup 6 0x2a6a076c2070d3d027624185210046313c2cb8081071e102c2bc85830b0e105c095812f018a02ec1ef83eb0ad60f3c026809d182e03b40cc819d01a6135c0a78175060a120409281e90b8a1c3c54d8735152d194e329832506860572352c14f0e85194e1748653059e0b4c352875f046a057406283df005e006c0e28151092628544fd8959143e1db60d683f717f91d7e3a68591090603a43af82fd0fb91a9616786a48e9b1d34289850f13091d7e22c86208d4b164420585790b0e1d7c17e86a512b11d7e1c78c2508f607a43878c87060a199450a850f143d1d3654785171321194e329823502ba031401781510926113a329c52109060d3416782d30e9a039c197865302561d7c64a812e8ebf0d3429080c50ad6124c400474d869a148420b812f018a15ac24988ee865f120c1a680e70a42008c2c284a7065e28d409780f107be090c06846a589260c3445042e985d20c2c46e42e98e9a08d41f583df14321d340ae801b005e08d41ef80bb06160ba405081c50d4a13ac363c70713262a4452e81ad051e289c5fe46a58e9a0c2c0ae82e90e0e08d4062802d000e020436380d118ca0c1432886a48d8f05740178235018a054424982e90e0e0c941968081090a039c36383050d4a1c6e17e86f98fba0b444ac46a58b2233c2328c2ff09bf0bf443344058b921d7a185c4eb06150c3e23886a486171d340ae832f065a00bc11a83eb018a0c3c62780070b2e0e3c20289bf0a1624c44f184d907fa137c4ee89a50af616dc4ea8c130d4207a40ec870f061612dc63e44058e9a08d41f583df14321d3418780070ca205741968325090a039c17486f7046a031419783eb189e165c040838f080a1b1c18284e10df20bf4110898e8df3127c2c88195034a071c0ec8c6912aa1db40d6825e880b16440178a531312101417e83fd09be309c2db841115011b1e0b88c648ca31d3418786c702ba00b411a80d105d21bdc01780c502a20cbc1f58c4f071e124c51b865108091b1e17f82fd10d519462c881a503b219443b646658f12034a202c989080a2a32193c5b909561622187c74d02ba006c017823507d60f7c062871b0046001c1c7830f1432054424986f9090a199422c86c7064e138446d46f9846a03140ae802f07d60f7c50c815109260c3c37c832f005a313c040838f01a2319451b83050442252443b830119e51d36511800687df127c1f7874c946f28d42bd84d709be059c12880d68487120c040824300620c941e7817501cd28d617a813b049a054238dc007144605740178235018a0f7c1f58a1902a2124c38d4a2f85a61ff2511c5970a3a120c33649558ace11ea44dc56704bd1d7e13f823a8e57053c37fc30501ad132e0ca825f8cb207f412d825f066603fc073420f85561b2410784ca877b11b441240c39136321a003c0c3000e2462174c51b0dfd001e2758006844314c43a681e30aa9001e061838f0442165428d866d061e001c1de84d90dfe04bc06285390ad6124c174897d080a29ca174c8c10a1a0ba22b5c75f02a114e64a189c5080b1434498430f8a3608d40ae83df07d61cac37f4221818628bc51a8591000e0884536865112f9088628e85f1000e030c11083eb025e00bc0168405061e093c06980d70ae626a4068440582a2124c4aa42218be2008c040822107be1014063830f04c60c72110c51d0be2001c061853904c60882174c2cf144508864aa827f09261d0c186815102ce00ac06889a90ad60b0a003c51d05d2001c11042e984ce14741744a3581860e3c4e18509126213844e24a2f818608d40ae80c507be0fac0178a1902a223545178a6d143225f4518c5910ca128be1ef83eb1432124c46a8955859e2552513c3b1178925562c88a030ca22552511c9311409286628f872a93af142c49849af98b2187a3ccc4610f310c9e28483270e9924c63a681e30ecd1af628b81c88c27184c35e479998261a7c103821305530aa421d46c7933e139616887ea851f0bf40d68c3e8417163c4d78970818713ac061851f0a0a0e3c4eb838f0186141428f851b0a3a0574192801b005e0714105858f051e1d543cc44df82c6135a147c28f0d8d082e46c8755137e253c1d08337041608245fc40c389d6139426f838f018628642ca86ff02ba17c44d489308ebf129c3af4a19871e23743bf89931522145c4e349d7938e1dfc4f349c78b1e0efc4c989af85fa21c24d4c5c91851139627584e492531c3c3b344e589ce13923b3c5310b4a17921edc40f07b513962c7838f018613943b386c70f33103c3c0849f0a121a840f481d903960c2c17e81dd0926257413785a903251b1e4c482fd0d8d1d9e1c7828e89df0cdc1ea428f881e16742c78781070e0efc0f4828f0e1e13bc0c944e58b1e0e3c447896f13ba0e8424f840f0f02077434f81e909261c3c4d28c7d0b520c1427282128eab103c24f859d0b1e1e0434f86a103d2084c0ec870f04da0c2c25b8c868ca30bf43aa43bf8b1e1e045128c22818717c413386e5018608d2174c2e90bc5030e1df80c30bc5139613680d289bf139c27284df0b1e0e3c328810905fe1d9c4d48929047f0e3c3cc823f130126a61c7879914fa08fe239823e8ecf194417f8109071e163c3b38387132624a628b88708f07065432c81fd04b6159410a4767870e2a42328c58f071e27644a58517060221c2272c169077e) (ReplayFast.packedGroup 6 0x8a03bc48f08ad008e03b84e7004603ec08b8033056e234c1aec3b711b90ade4e989bd13ca0e4c2b4417587260cba097c46d08c21fa207dc48501ce161c070807709ce1214092802308b2237c46e88d3056e235a019c9e7137e0e4c1ae402389ce0c3c242802301f603a426e8117022a14841c283c5079e00cc09781750b7a0e5c2e081bc81f7148424285830b0e105c1cb806b02ea0dea011c52100ee121409280e70b8a11642c18587082e106426e839700d60dec1c28097078a0e3c01180fb185a066c06983050bee18b41ae46918a3226ea06bc13b01ae01fc2fc466d8fc2118c4c1466980fa01fc06b465f8bf200c432cc15f146918fe69989828bf30a1414380308b8b01f403d817c8a4f0e4c5f642b787ee0e4c15b437b86f60f3227cc59107260cbc25a82fd1329136e2ca85c9050a129c2c443df882a121436043b7872612d21b2c4150d810ade1b28c12810f021c285850d0a0e25ca03bc34700ed07162db81c4833b128429884c10aa901de03b828b076e0f7c15b8481090a14142ca85c90bc213e408a84130bf20a84293812b0b8a06f40748285033a066c205814f02ea034c23e83cd060a07a4043870f0a161434693896c89031a44286850713290ade24285c90c7e0adc238c4710a1614344ba44719326146452e43eb82e201aa1efc3b700ee12141f583df05fa136c23884810a5a12d41c98975082622a44b689530b4e10442f2870b040e318c3ea448192e626541c984e3090111c624285c90a42317423883f50d5e181432c852d0a9119661fc899489b70bf446443df87d616440d281c70396076460c8c6903d611c41ef832f0ece0e4c26d852d0bca17ac2af86538ac20c1427e847d0ca307743fb44db94be136c52b43df8b22071c60c8195040e0f7c3fa865109330fdc24c465194ba136c52a43df890a2a6c2098a890822349c18283df143e318c41f4471890a148462e83cd07ea125422c80e9024a160c2c3817500d60e5a1dbc07707d60edc2828485059e0b4c3288471079a021c286865e8ca31944286850712b5194641f851312b10ede1f586510ca60bf432c86690ca60bf44b98393090206641db465f8cbe19a625a839305a61f5232fc9730726137424046598ca60bf44c8897107ee190c4c581990df1190e2ce86428ca716440e38c190916194c197852d0726243a329c59105a6126440c83f7107d194603b84850a4231741e683f50ca20bf416782d308e21f42328c5910931190e2978c5a856f12142ca85c9056e317231fc51b0771186618686c28a4f12142c184a7094a190c07344f98b8a0492262c40b01d111c60b987428827105423880e887d712142ca851b0cd901de665828b00ed0c3e2ca8521135101de03b82e9071e0fac209830f09b6120625a897313ae2632209c3eb00ee0ba41c784b5132a00cc1dbc2cf12b50c3e24285950b9214841a685e10b8a0edc0748125079e05d418743eb80ee143417e8591071e0cbe0e38c69034a076423f847b029e158c2b0850119ea077437f424388c21a12019c49300661b62097c583065d00ce1a68521004612143a1849302be15ac06281f3025e006c1968033070a090a1efc5b5070f09fc332435792b20b343ee423f861a054624985bb0f1101c62c88195034a1964038825b0422020c30c407780ee05441ab838705fa0e3c2408993047e041c3ee4387871e0ba403b81510e9a0d5c2c8887086af0ba43a6859112f229a417e81ad071e06540e381fd18d211ec105c56304290546174815100ee0e3c10586a3070e0f7c28989930f02136c0f4835713150f7e2748a9a870f1a8c1c385130cd2219a1c3c4f9070d082e3288591071e18fc10588710ca5082e328838f082505461748077071e313c293865f046a057404380c507be0fac0178151092618fc2c8865304160fdc43882fd13262564207878109b609bc2d48c09181a1a7c4c584c50425194e2c889790ca60bf4677463f8b22264417e863e8ca729dc26d86528cbf16542e48521090e178432f85ef0d232a6c28989928cbf0e3c2f789c714ed194e3fa8a6e8c7f21c453a452785d201dc1c78481082625bc351448185fa28944bc441388260ef623383bc882716440ca84410b7e191426e89c714dd0c3e2c18587065a01ac0ae8521025507162e48031050a1a420ccc5b910e9021e0438a5b0a32264203bc2e90b920e3c627865300ee104c11a815d01760f7c017801b065a071405085270d8e0c3c31f874d0b2206646128411090118fe17f82fd07f21214433448194fa26043b68a4a88270d0c24182e90ca601dc20980e701fe1d341c7863f0b22264c54882fd035a06540e3865918d2255412d441385d21d341c784150816164461282fd13262604454847b12b21f7434f820718c501de03b834d013b0c940ae4077989e0e3c04e823502ba03141e883df07d600bc19680768767071c0efc5a50a5e115203bc1510b220664043807705fa25c44c984db07ee197c4c540878a22144c4b84077838e30646348c1300ee136c18787f5150501de0e581df038e31a44c9879b14ba0fdc23d847f0766301c2b08413010e022403b8cf48333164452d899115360bf428c830f184a1044544409d8906027407380e901fe06643af851305fa12023afc475132512062c881c718d2065432c8521071e11ec2b3825b03560cbc1cb419988ea))))) (q (q (q (ReplayFast.packedGroup 6 0x115c2c6849f0a5a274c208800508f50d5e0fe86ac852331d401182910cbe22a42e482e905fa255c16687da85d327344ec899f0fd61044631869503ce0504387847b02160e4c4ed868f136d0a46011848d0cbe0ee41ab849f1152131c20c82fd0d5e0ba435182911186172c2d384110dbe1edc45d869518c51a8e351896d072602ac5fd46a381562f545fd839312a6049c3ea44199152131c352841905d2149e46986a30a4d1a9645484c70d491afe21585e8898f131c09a802b050e28d21dcc65f07720d5e45486bf05fa0d5a35fc9d108ae1fbc10384630d5a125a1dcc65f091a008c2e4848707721abe45481370d5e0a4c20cc4190a5a237a20cc5ff0b9a1794384870b037e081c1088209128a24f420c87ce8d5f22a435282fd01562f5446187b7024e22ea352c8a901562f54351c7b9119e049c46b46919a4e31f4507468f890e0ee233bc21103c617aa259c4b309f900160e38c6903921c242d38d271a660014182814f103d0c5e2318317182519ce06982f5060a053c67a856108f91996699872b1a4d08362c781c9041a1c2425946538b1a07240e3870918d20754328c49f0a5a17ac32985e487db06ac626420d8392071c3848c6903aa17ac69884fd060a1942101c49f0a96080c10683ed0421196e3a685070a1a14244c3464f8b4e14b432d84968c87308c69946358b4e16a45054071835a01c22ffc5a70b5226722b6c74f04210ee628e83b88423127c27e41f5835a08440fa86168a0717242b68a3489b330f431e41f583ea1afa267c1a5093e17fa076c0ed0875100e1fd84028983193c27d4479847a0bac31e435186a234c2238c393066e19dc267868f029e076445582f487131c14383430f8b1a1b5a11bc5210e51058620d8c2c818308dc24a4033871e3242011c4e7061e13740b085bf0066008c06083db14ea29bc412852f08da1a12060c52109ba0d1424380c086c3106c1b1833081830f6c060891b096a0e3c1e283f50c86245a187c1610b7e00cc011830f07b62462187c4e7004605842df803307b618d20b0c16106c20c3c2f7893886c3139c0b084e9006609e40118a7714ba2a6c1fb884108d211e41c44161804611c418785ef0066247413c830f0bde17c4240852109ba0d142438361096a14b41c781610a060f121b0ca9910861d9c234870f09b207ac1b04471804613a42388665148a0e4c260466589d200cc33284e70ce5199613c84b50a5a0e4c40e846908f21c2408585e50bd627fc2cd83050cc919ce13c8a5f10860e4c3c0869f0d1a0dbe1b786108cbf09e41f5cc4d07d60382260c4b51262130231ac905076e246a299c5330c3d14e620d8588831f063c69843db881e09e423383db0d3e1c2c6988c87031f053c182818e87b71a341ed44f9871e0ccc1e244d98ece24c4384838f0d1607941e244c194e6136453c4479881e1a2c0a086af04610f6e1b78232877f31a423e436f81fe03821a8c69f0d1a19da14dc39308fd09d60f586da83cb0ccc33b41bd83d224a20b0c6d30da206fc60c85e50bd6157c260410b8a5a16a42f2410183921c242f2403b87d20582019c101021600ec2738032821700ec08081bd02160792120c1eb092d042e46983930efd004613a80110215079601189b30726137429c41bd8b8226ec27389e507ee190c26e89de8353041c30841018076040423881a905fa25d44c984e709f106a60de81e506de164423881c71832072c0f48d31077e11c40e581e9053625d413f8471038e07540d484dd14b107960de859108e2072c0f2840f046603fc1ed8333038e30640f482411a62053c1a8827f077f1a4414dc3930f0109061ed81cb03d6297423c8870837b008c2c884710cbd040601d829b020217340de86a30e360e4c1df41bd8e86053c0de410182d20b64352867308ce103c2c881cb038e0b3c0f281e9183208cc698859d020233d42f282410c691abe199823301fe0d440a78d308d4b1a9427380868d4b16440e581e90d4a34c20d4c1a90a621284260429b8d5e008c2de829b0d821c0a14dc6af004616f414d86c18726164419784b505fa139c4bd429b84fe16444bc82fd0b3a072c67a81e9060a04ec069814f02ce34cc14d8a628d5f008c2c8896b05fa16f40e38c19148216742f287670a5a28fc26c8a428d470bf43b446918b2229744ff832f0b5209bc00284f50bc919ce16786730a32142c4ac467393f614344a9465f94ee05d452245bd8b7a146428589788b7b2904286896a86a316f40358a35025600642ef83508b831bac348894a86a305f406c80a0837b103c23389eb1a61030635185070a1a25ea04bc58b0b3e1284339864480ef313c226403b80ee16f42438521068a04ac01d809700a205f203bc077090e148400d809706a20dea03bc0c100ee17041a28521025634e40de828501a517de16788e680ef057c03e84a7094a310403b865e8b830c6418745bd8b0a129c51a44db9a4e31f450940c1868a030220fc5f901a505ce03e8027146903062438521004613742e0837b083e01ec04b80c1092616f426d81bd025616140b98a348b8300bc00d84a50df9001e003801e8ad70b3c3e84569861a07ce0968296818315ac06081f30cbd107e2c18587083e04ac0af806a80470d1c011445793a21fbc4d084198822318a1cbc4a10a5613f215bc5a30b42267207dc11701c1008e274848506ca) (q (ReplayFast.packedGroup 6 0x1423682e90fba16742c68517035a0bf467a819503960c140fe81e90276053c105847c85d301c4002846d000e28c4159823f0ad50ace23684610fb100160038071000a2324158c58d0a2e0bf43104005800e01c40028173059e08fc45d41738a12163417e8624800b0a44002820d03390016284849f0b1a0bf419782d3000a1f0a003c07107d6001c23687ef00e20fac003846d08ce1f3c28b8459052205cc0e2812e848314b409441c58fce1c542cb8485082a0e6415f80e9022a1f94199833b07260fbc0e287ec800f0fac00388dc8187103c37486e702823064061847c837b09043784007800e127c03883eb0b1a1d941588291041a233c2ce829b14460b443f481bd0fc9001e03883eb000e0ac611f88cf05530b443dc429b85a21fc2003c291000e083624981670ad1001e1f588cf07d601c42ce849f0b1a001c104847111a508264e089b3037b10442ff4007891a01c41f58487037a080c28e8b9706fe001a0dec7650b3a127c2c689c913a6103c0de8d27060a04ec0a78320840f080c4cc41bd8e121c2c36f82070551067616788ba81db118437189c080e30fac005801100e208fc2cb8415090a0ce42c680ed037a053c10481ad05fa06540e581e9033a11f2104c3391326257424f85a90412077406983050bd21c240a0847f07260afc4ba420983c62654511897507260e7c23f41bd8672163409d82f50a060c140ee859b0b6e17a467a870905fa06fc4c9898f0a620842076c597082a0ce44f389a50b5206f40a7820903ba034c18285e90e12050423f839301d908264f3849f134a078c10489e90d9a288c0f4829b137d06f64f3833902760bd4281830503ba16dc3d9867681db0afc4df407180221214005833907d6163403884930e86059c0a786190af216e407681bd03d218fc23e81ad05fa158c2b384ca837b1c3c0e582fd13261d9c4c740ed93ce27544f181bd1a6501c6008848500160ce41f5858d041a053c15880ed1516284c4c1849f04de16a40d682fd032a01c461042b193aa0ba469983050d42034c0ec81dd0411083619c858d02760bd418281dd09b61c2438581bf0392082417e899312ba260c24f8411042508264f389a5093e14040f18393041227a2076c339082203b2104ca23137d06762b1889a8333142431a418f88de0e620a6c8e705a21f02008c02300160044536858f15222624286840f029a277417e81c7032a0cbc1068c6909ea34c4109814f0e86285a0a6c209106e063c50b401186de002c19c83350b1a00444a78993093e05342b9827f12ba103c109869f0d921c2c3c08651072626541018974829b002c4c9840f029a053c698869f0d4207a40ec870f033a263c109819912b9084e13785a9042505363a1813b12ba0c1413785a90bae31f2008c33506de004413f857304da002c19c858d029a0bf40d681cd03ee096c0838a311081053600583390b1a279c4d2849f0b52103c109869f0d921c2c23d8651072627a410189be80230cd41b7800b0672163400889e705fa07240e3870918d234c40a7874302761b2c510401180160ce424f80110926059c5188743029e124c0ee8d310d42076427e87250f650046518849f00160ce42c6802302d226942d4840f0862053c6988011029a1a7c35081e9060a084c0ec870f01a60ac4159819d021617940ee816713c627a429483a1072626fc101856f16022d3422586668863127c09d82f5060a07740f1867713d213843d9436f86de082613c829104110dbe19a800b06de2884420818f88d2063c3548496831f3064634818f18f90dbe005833504f2166406481ab00d6053c698869f03d207f4346870f0a8a0dbc402810b103a080c4214419866e1bb42a243518836132219cc5170a12264a0a6cd31029a31f219ac00b12390826249830d02ce0e1c2dd856883c714b408581e309f9080e2f885ca8253145c2c681290392071c36b86d303aa152c10082108253080c36986b7037e185c104821081db1634076849f13260bf432140ed8c860bf431f841912b900462c689d50ee61dbc4f389a50dc61034699849f0b5e15941a880ed0d3e0cd419c81290d1a084c00884308833106434f46359822307430b45ff87261e622e5c51d135115962d7812701d9115e103843a8773061406340ed81da11f2174c5a7082213fc2f442918056196212fc1fd0aa505ae2f7816a801731d414888a90bde164c01185c90016197c174859104be29f42ff845684bf172401188a90522002c32f82e90bde164c1dc85910c6a097a1dcc50513521c1212fc5c9065e07240ba87090bca14b427a8005148e1a3c53f400b8522008c00583b880e3102c12f400b915217bc2c9800b090a191c28285cb00e2283c166882e80e316340e38c6903921c2434a84111a66304c332814f000a07742b280710fba318c4ac45cb8b1a164c2f7800b090a191c28288a90b92127c3298175065e00142e5868f10260b344fa45cb90620b34508400b8bde164c00585cb0bff14144d487068b97002c2c681950d1a115c53181a9105d115e45481c90e121a4418281c718d217bc6998665029e01fc6918c64801716342e48509093e0654005868f02ea0cbc002896d035a1bd2005c58d0a12127c4548653065e00145328a11081e002a20cc26f0b5e084a1dcc2910046197c27588a90bfe163432d81c9038e1a543848c690bca) (ReplayFast.packedGroup 6 0x190e236882287ab228c083887c83af095c0eb42398b2e08e215cc3d50e39058e2c484d70346094415c81628147012c05143c384f631321d0c3a10061013e2ca80610786148c0274641860e09cc17243f18a5a13f21f3c3f103190cae24280e684ab14bc2d28c5a849f093c0a94201890604920c6c2550a7901a60c6820100d103de07b812c80cb0f9c19580648c7f02ac007863d84ee014407043258d02155c095403b864a00ea31dc51f044918e607781348c6b16dc1b384d68c430b4c4a04617881a11743a945ff822e32122fcc46d08ce1f5a2fbc97d08d21f82102c599040904a629681290ce113ee297843309f61adc29dc3050da614ea2f5c3110639175e18285d683a7074c15584fa8bc3120c1e74571849a0c4a2a9c41d08a513ee39a8ced0aa5075e24f81d703b217ac10a44cf903613ea03bcc3700ed0ab62c684ce85330a6449b851112190a66283850b121d05ee35b868b039208b414c823c81f307bc002406182f6178202fc2d30e2100860aa8d32803b0ab41558bda802716ec370806300c2017c009801d004219bc22985710b0e03e22f5c2110356077411245d784ae0c722e5c5230cea04aa2b7c4350cf2116c3c741d38b4a074a15bc09b056d080e284820284231424108401f8906007a2b5c5090c791116077812c8793163433543c78792177c1e340f98b7603e416383bf088915a62c686bc8acb125421485e88aa316340e4454584ca098406345398b421194608453584fa0382293c40f020a08cc31c816c8a07154430f4501845608a4130815289ff1f0416988d4812302443b544f587e6199c24643cd80f602041e644e582660b1a1d0c339074108362ce820c866b0d4c19a415f8062057c06b44c988360cc21dfc5bb0a7108860dd83be840b09dc26440a987260882045c0a9040a022a26dc5b70ef50b8e04084da840b32d41718205014d0bce01582f289b70c9401844cb82ba1294192812a898f099c11544c588ce201a164c2f7059112ce126815288ff16741ad44718b0e0382227c12d058d112e2c1812a82c316541f7859507420582222c05f006108362d3820c887709440ac443184ee0a721f7c2770c810a7614e8296877f30b41c883be87d716e419c858881f30b1c07c8588877f043407043a18b761dea1cfc10d00610e4613d827d00610cd61a0833486730a0419c436f888a0dae21e858886730a0c018425384a6056219ac1170c2a059413d8030864316ec20e82830b110c2e04d83ca85df16d417740f381e603d42c440ed8b3a03b2177c28305850ade24382ee856314441ad4291812209941134287850e117423587d8850f25dc23287d6847f0b343e6406d80da114a104c1dd041108362d28a8684130e3c28042078af631c2101c49f09f5071667685ea833b113c46e417591de0b443e441738a5a14d430f415188223182094c6b7101d03ee1df81c680e3169c03885e481db169c2d48a128047169c20884ff0bc9002e2958128800f121409c4005804600144958023001609fc13c80068017002c1868151066a002e0058023000f001c0028122801703ec005401188c20042005c0ed047e001c00280230016048e0918a2f133d048e16784e481db0a441068023000a001c00580ed0a1a1f7c44740ed800a008c003800b0b162364167895714160bf4190400b80460014003800b05a20f6c410401188da20aa005c3db1405001e01180050016262400389dd05fa1644286801101da09fc50b81750392294c3848a2302162a4a076c0050016008c4c4800713ba0bf42c8850d002205d40e481a5038e294c38481d918d2288c3398a9303ba14b4259400784f2001a002c005050e0a142c3800b01da0674242817308b204e40748115024611b419d871f0e4217e2091c79f0f3a048a0b9c00501da05cc101827f0389080e0b980ed000a09fc0058a21059a21020e2c2b10ef9067600280ed002205cc13f844e82e7001413c88dd01db001413f826d0b0e0ce4076817306de06720b9c0ed0672001413f817308ce17da0b9c0ed0672001413f8173033903b607682030672001413f8279050e233c210850905a21c5c23781c484070ce4002827f04f2080c49e82d10f9d080e19c800504f209fc2b982410552266c4d187550726081a076c0ed000a0ce413f8a31033903b6002827901da09fc19c848d025e1d941c88a230616131c29340ed800a0ce413f82790ae609b400580ed056e1d94104820312990ade120820904060e42104c2b70412266c4cc83930ea9082624f858d0412103c3aa86df07261a54384836b13690e4614d89a286d721e463e433987220ce40088485093e1424002827f04da161c005836f12ba1d843b185a9057e25d41c989310c760dac4c7436f890a127c284858d06dd0e460028279001609fc4d287710eea0ce40088485093e14242d482bf137e0e4c49889e30c760dae294818f04fe0a1c1428585022a00c41b58171146d0ce624f800504fe09b42c6800b067225744c185af08221b7c34a8c630fc10ce6005858d000a09b413c827f093e00442c38339090a14241b7c1ad05fa132a19cc9a513aa16bc20886df0d2a318c3f943358926059c1488568865f16dc2c4832789521a1a00fc51d0686007a190c41103960e440f48305111611f2174c3270061082e19984c480e334ac21d400781f60042002c071000e))) (q (ReplayFast.packedGroup 6 0xbc431f82c28deb142446446f391a20be445c46d98176123a366c46d08c21f0a349c12d058919ee2df806380c61f12203c03f01150ffe1ff8407018d19be08c866e827312142c18251027114e613f830d0a721d0a337c111006118be2dc827f061a27bc3a1432f88360cba2b4c0f102390f4e29686da85cf0bec1838c7d02aa0b9c38443b19936061a1d7c2f90ad10ea60aa83a883af14b40eb43a9838e198468c40d18e560012035c0d100d5084635a81d50421023e20a832e80bf18bc0a1805f075e0ea41d88ba080a7014c04743bf8a4a075a068c0d10dd61b841e9401380260efa32ec0130cdd0e8600983a084a3004c128465580261b621f4c01307d1184e00986cc86db004c1b6432780260c9a197c013065d171e00986f488a3004c22842e980260ba214fc013053d0ee600983b887d7004c1f5437380260dca20fc013083d1516009854482bf004c0af42e380260b8a110c0130441058600981608723004c1c8433580260cd219cc0130671100e009840281af004c06b4437802610da26ac01309a90c0e00983028adf004c6164561802630ba063c013018d00c600980308abf004c60b453981ee0b12277c5630dad0ae619b82b90abe1584309867a875b13bc38e439f8b461a0a150c525013608a20ebc6050a1e075c2a5427584ea1b6a08dc6b102ee046c08f80f5191108b60098113073d018e49782d311b1017e1d68b9e80270a84009405d85a62372009c05f00261d5c1fa805d0e2211b462c8c1080bb166c32a872e80271d5c02f877500c601741c6822d0e7a0ccc38880130e8215bc2e3853880271cf423380130e5e0dda116c333068e0d0c3a287390e221454236822d0cba1d2424e86f2845b11b43a085390dd21b9c35b8693045a06ac178873302a21d023bac459037a1d5a397c5a30e6506f60de861e80bf1cbc02f875688f70ea423d435f822e0d7c2c3832a81f70bec07d46a58a3a1a922b7c56f0b611dce298856c8d7b045c35e47718a0e30823b7c09b0a4a08aa15cc515057111c608b847106551db6283852b0a911dae24e82168ed321a417f894c8ecf0be417d886a8dfb167c2d188ec849b09343a546c192a20c0443f46bd890a0492020c1ff0081109e540842714d919be2dd84530cde15fc2c383a0877f305c07343a1877e0e8225ac6c10d790cb654984b51521081619682048c5f18bc37e8bbf07622faa3b2c5cf044d1d860a1813f174905265e48147174d02be0a480af05850b7e2cb82de8ebf0bdc42f46ed88ce239a2b3c3370dda1b5a293c52714a614644c445278a2e14544ba44d988d2149a23ec58d09b10b9e331814105ce159c23e43d587aa1ba22a6c3f70a991d5653a850b148503f609980fc87ab1a2c30741058eaa0f54082810313951d5641487b502121fca3a7c52f0db5155660c85548e9b29042838a428e9715ec2b985810b0e069a391c72305ee0bfc44946e3860e349a277c51509dd17962d385e487e3141c1f842558a1e0952045c06f0115108e24184228c77099c31d43a588de0e92263c51f098d1ac60bb86e28563167c158456d8a1215b223cc50908f107d628b81f483c7141c0f141518b4e0542109c59104250fbe2cc83ee8c6315e43584251822a043c19342078bde081a0abc25102ad0ae619b846705710bae24e863105d61b5a395c51f04711ca6002852513511c961838a068e430c1c67a471f976a051c5e646db8a221b6a1c0c58f070103ee0aa80fa8e370d9c2db8415089905ce28381728c3706b42194271842a186c13847178e2e2a642988a9a8e2f14b42978a968e2b14bc41c4707857a01d2382c5190cb118a629786288e07120c074427184e20bdc12d4701858a0b1c12881a2840f081c626416184ee058236fc2730dbd1a8e0f087788c63116c351454f8156070c28f8d3c88a3114431881330a9d1bfe18082fb12d10eb65d883ad175d1bf63178be68df30064015811c8deb044c08683268cef19dc37a810502121fb237ac82302062712301c52d042113f60f0839686db03d41b642e589fa180c17242e984ee081417446eb81e20342371c0d9013f012c04f46e18056005c0e046db87ee1522156c50905591b661c881648daf0cdc33d46d18bb60f3a31ec63d05e11b3613b8c4d075606d409980308d9700b400d811a8d8311b4360464388ce190a1f4c08107d2031a363c5d906391b06231846914cd1af635e882908b620ca35ec4670e011a066238490827b2fcc5dc813d17a10dae2c985b50bde320c44f82c5063a1a041b580f6807b0f9c01e46298a1e12742a48629042d0e5e283839684030d0c10046af8a4604aa352c5f107291a8e206833704610c2e292830a89a316142bb82c28347068c0ac41a7834e054a14fc29f09a11a863d584670f691a7e6268c850d2b014408e46918fb61a1e28c88148bf314543ea45f78bf217da228c5bb08a119e624383c48c571ee43e081090f41007600e862a8cef1ec444e810710ed171608b84850b8919d623384610f190f362908483069a0f32339c34706c9035600a8027038501a606a806889830e4c28584c108f501fe03d807f0bb208a2335c5251851199603d807f044e01ec00a807f004e148c0e182228bdb17b41ebc07f00fa0f5a211c4750845197e29183530e95036e11480db013d196618081c88ca7051c3e64651996e085a26cc50909b1) (q (ReplayFast.packedGroup 6 0x1bfc26e84e70785039e0738c4c853f231428c8908850f0a1c2ce858b0fda0a7c3ca81c90dd22024608429f89e6180417d86b2850f313426e84e701ce1dac06e801b009603340ae828681cf161413e827b086e04ac2ef858701ce1f543378379188e08d41984205821a09dc2cc81af045a0a7c10282b686af0d5c338466d8f9a11a448e440388060f3a15ac59905690ace159866c8073010c01c822690131b343e68463124d022642c891101122332360c7cb07ee1efa322ca5307262a42108c2110ce1082e10580308b3f23dc47d82b911e9131622e88f711fa1b5423384410c890ef623387c0873f11b426240978a86021c3608097118e245c47682f9073d025e1de88bb11822324139840f08ce025a1dec59f0b160be40d2835b03b213f41de46c191fe23f447a84a10d811dc64568a6d09b220da350c46d0d411cf617d86cf90a6213c15c884c8d8314ac1c983f7083d1ace16887a08c031b0417c881e8b47162c300445d920223fc47e865911e90f0e22e8939126a23cc4818927123a24ec2508273081a163c3b8415b82b61acc1e144f391c60b443de432988da0ca2232c46d08c2202222ec45d142616ac50e445d8b5a16bc5434287810e168c3c4835b050e13cc232845d0f8113ce4288923120e13cc47c427584ea1b3a30ac61500d9097e12f81948def169c2d28a7a8daf118c24b413b8e7a04ea2f0c5a10b3e29ea019c76d006616ca101c54907ea080a054ca9114a62a3437b80a88803147420083430bc108f619b823d0dad1f7e19d866e8ec3210429688428e771cec4ca850f131105263b081488f172f940a18bac8f0b1e143c544ab8b0e12aa06dc0db04491e5628b851510c2257c17389528d0f145c34346c58b1a1b1233ac6750f22116c3ca47a998620e322afc717181d03ce2af80f28e77144c28b8a928c730c0417c87a885ab313406e82f10c7211bc16a44198e761d1c3a884190e7d1d9e3ef81af036a1f5a37fc7670dfe22523d6c7ad06b5135e1f980c6864f16dc19384d68fc3031405d826a8e4b1f1c3e587bd0f9a1c943dd44db89b60cbe19780308eb71d6c3e6415582aa20423eac0e90bbe04aa3b4c7690f911f4e16888e48f5b20740cc87e88d3f1f3434f88f28eb71f243ad87ca8e071c0c3dd45579932155c18e470380be23921e6c3d70511093638183cd0abd088e36386b1049a088a3b4c7bf076e1f2a1c8c3910ed11e36016801b02391dae16a80dc8dd702e40c346dd85f61f4a255c585066112a62c284a909561da234fc127124d19a61c989108caf239c093891289231244189c0c50625195662680e100a230ca2b5c52f00e1159e24e856689f30dcc19c823a84071adc0df856b09f2080a202c139080913be2d0846106b508f62b1823c8937119c24d417b89de05ea10bc1b70c4e195c626833d06960e42105c1af0ca9064624f821704160642142c28503e2171637582f48a170c1c3ad44718a1a142c3ea432988c21eb2110c6dd0005014e110805285c70be4341422188e217141a08220821f04540878372822f10e4171830a80a70ca408b805308e1196629586da8c7315ec3f0836307210d7e286865881a3172406842b988ce0ae219ac3350b8a0d7a29ac2f90f190bb6287876a849b0bb4126417b8b2205ea174c59905d1133e13b869e883f141c267404f81b2013a094c50f025107d617e81f4854319a420f422184421f7a104c2a104120ada09ac6390a6a04d240ec81d06020be4448481f85f6217240ec96505f6219a19ac5c5066901b62db8367082a11bc036481b835606623f2c5c50fc9105e23687fa824b03a409284170cdd203e4e482f714511f9e47182f911751e263c487e6900f0bdc16987d28bcf00142f389b105f2253238cc52d0bc90d7e08b835f065606ec38c480191e20b443e5471b88de1c6a3e8c7d110b60be443747f785f60ea23f9c2ff11111fc623089d28fdf29342858a888a7b0f9429e435988de0e8a07cc35901f2031a279c08902aa13ca2d1c59f0b451fb63e282d111d51ece424830111751eae3d587b280d7032413c806a8fd31e2447d47e790960c0445e47e5822e11c4070834906760e423f0c58704fa01b23efcc4d01ba044c1c847d9845a05923aac75513560be44a347d7872208b40704695989a038437086948fa30c0417d893e8f67211417f88b88f570bf418088468b4716842d18a0c8f3b0c640af46fb8df608923cdc77d0f011e6606c82268e3306cc2af42df8a4a0b7a14dc719059e0a6a38cc9a305a6200a047c597011d0aa638c82cf05511da633780e08e331c6446746a38ed21a8c180887a8f1f24fc173885a8f1b0c0417e886e8f130bec17c88448eab0bdc17e8960848b173c12240f381e604723a6c74d0a221d523abc7890ead1dfe3bf8a950a16295a351c28b05fa1da20a7c14f0d451e26283851313151e064a482f9060226b400288768eff141c2888a548efb0bf417b82ff12c60014432477b88ce11b441345e785fa0bdc3b4800512cd065e21281970bcd1de646f82d30f9509160ac824504491dd660a88ca8eaf2a54286898c8e0304cc380474982660b2a3a2c46708da1f022dec4670b79019603283c68df71bec11344ad895a03ca3a0c02f0036070239ec0f7052d1ce64f682968e67236c16987c68e5f111414b471d88da1f12379c6f305fa0bdc45e471184ee) (ReplayFast.packedGroup 6 0x1740cbc1ab061e1f2208cc4330aaa1ad206cc30f11dd02ae055805c80ff11844ce405d80ba005c03f82f10cf501fe02e80170fd9017603f805d05e2036446982ff1099036606c805d00fe046417f829310ae0fdc094885482330bc442388df05f6234424981dd11ba180c2ad83d281b30174178807f01b21eaa02ec05d01cf1f4c3df405d8446039c064819700fe173400b82b91002017436a84410232091c30a859d0d9a3042123c6cf05f6167a08cc0c9002e0a2430f846d08c2091c08c87c2848f1cf447b4223832e0a6c03f824d06b9065e111819701cd088e03f824d09c21bf403f88db108e0c0445c863b049623740ee83050ee501fe11182f1048e01fc12882d30ed1094623f846d0f71091e28485151219088e00b824701ce065c35380e7032e162c23f81c908da1b4c40087bf00bb313413d80c901ba153412b822300b9091e03f825105360fdc28a858b0c1214b40ce407f89c2005c03f80d90d4e091a132c7090fe9091e2c5847f039211b438482470f95036631d80d9098d094646982cf11c9091e3fa87c680ff005c2c5824705e201fc23f819503fa11b43dc87b70c361f1a0b7c99705f621b20a5c14b02dd093617f84f6848f0aa4073c5bf0bda0324073423d869a093211bc58d0ca108c62d3872083cb143c27d411b8096046a0eac5a70ac901fe03f85150a2e18820d3c4f50b06094409c837f0655068e20884c081b3092c62380d909a9021e28a86b7010d065e26386b101b905ee358822a82bf243415c891880bb0174280410f902a1b5c52340ed8fb61b5c4bf4087866e05ea03fc6910d0e17e202ec04b01d9005e26e801700ba0d1c043852300fe114c013807b0a01021e00b805d068e0f7c366801709ce025c043409f8b06043c195405d80ba0c542df8017032e0cd402e84e70a6e0c3418883050a4602442ca8225047a07742e784d506e20df404f8643096a1dec29785bb0c66069c26583f3088e18c204fc0970c3e1ba437786630c0a1174164862d11b9017604b8471032e057c133852303aa095c19a80970c3e1ba4377868b0c0a170419981a300ba16741ad809f048e16c414a88dd02e6274a0d1c33502be065c291809703aa170419e834b0666187c374868b04c216542dd84cb000613fc118840b034e08a403d833903460b0a0eac3970669057e00b81970a46089404b8665045602542df84e70b9e0cd429b815f0b3a12d460886e90d1613fc26881e50d5d057e0af8523012216542dd81d50d5e0cf404e837106fa0ce41658003074216240f681f1888e135a0eac5bb0b0a1d241e1415f83e2057c15084a50d5d065e00b809709ce11c4043c0870b16187c1ce869c813f1e142a5880e80bb17343a6877f0b621fbc15885071495005e26e8237068e0cd40ea830d062216540cb805d0a46099435783250b0615f42c28577094e069c28080db013e005c1d2844e80bb025c19a81d5061a139c182805c832f025c11b8347066a075418684e7060a08f402ec2990e12025c2ce8769032e017211bc1d5062a08dc04b8470847b148c259822483ab05140ea8347047a116414342998b16177a143c0490d8e112c07441d589ba08f42df86a1096a0cd404b84e703aa0e5c2d1829904ae0a1c17d84c485331b1c3758c470456199411280d905c21d2c1d541d58b7e12d42dd858b0b7a0b541c381d4847b137419a809709ce187c3778605053211fc11e823704ae14cc1cbc27f0926173c36185bb027508de04b833509ce08dc291822b01b2061a11ec8dd05fe22cc457874f113108de30f86e9037e021c11e847f09261a8c11b81dd072e1e6a2f3c3830255177e04385350391172e3bb88dc88d704ac12284d0850f13fc23582870f95168e3a6846b0f96141c2888818850f168c0c0871483ab13fc0e3846b03aa0a1a299c1730e4512ce35784a70965060629685a2822b121400b811503010e76299839c8ac3172413f830d070e059c2bb823a82cf09fc186849302ce04ea11ec23d0a6a11fa11ec56104791706095832509a114d63e8853505fe1d7a2b0c5c10a1a1dda11ec5c105a608f21cec005073a179a28cc30d096506860d084b30585137e2c5859d0bf511c623384fe86a7037c161434189261d0c2e7873885b71bcc23f407f8a4612142ca85c900fd0a861a5833d02bd01fe11c807f08a60d041a9879d03e2089416d82a0873b0e7417b82fd0efa259432c895e873b23741ce86590f01114e24286af021e172a1e1c523094e0dcc04a8500873b250417c89a6866b025c154433185fe0bdc43f42d5853e11ac16a82ff05fa218a16ac943060221ca14fc29f05fe0bf43d1429f8f9e0c043d2423791ba0bfc26f88dc81db036c04f80b902a5025e10b80c909ba139c17880ed0bda0a7c11b8096853f161425284a70fb1025e0768335012e2002143c7c90f6e1f1c3e584fd0f7903b617880ec847b11c43ee40ed819217b42df80e70a420d141f040e781ce03b406e81190f120a1c14f80ff0b16065427981fd0d1a0b54473823d11c90b561838cf28233037408c82d4853f145428b88be850f1e242c588fb053e23ac1d4885281db039c2ce8789189a03742b0857b04f609f427380a3086e021c1ad845900ea0114229839d06ea33cc381830709e5039e07382870a4e1bfc48180ed0b1a24ba076c0ed039607ac3908a130dae2012073c28701ce)))) (q (q (ReplayFast.packedGroup 6 0x6640b286e10337113c64c8692822709dc1788c8502260434007844e83331be40c8c19108760f8c2274191888a0b120c0c5ef0b6a12bc0c0827705e21b8431f861d089d06062758c831152116437984af0cb60602085c475190500ae2da802b02b2042a015c02b05021a4a0c1c7e103060c54085418f8f7e0cdc3e04183830a0c8a0c0c58d0c4903a607487b682f710f415d41198a62173408c84b7042105ce2e6843303be1ad20b3c8750b76059a0b7c48d179d058e14184e482bf0b5c65d8182827309fc186836b0e8504be42086d7151504a6113822b0336146208bc20d0bd1042e17781f2807f15f401f8c4f0eba199a06ac5370abd02ae67682ec800312bc00080d5004e00540e082f1015503f603b840681d306b43dc40d58002035428b86f481ab02ac17884af000218f434b84930c7e1b840d585bf01aa03a42fb84b5073e16ec17c8711060a1b1426f849d0a52190c1b3832681d30004055863d05e206ac2578697092607040cf80d504ee014c23680e90c721b743d140e98b1a1b1461f8563066603a407dc23b0baa0d92074c32901f6119206ac0ab05e212bc000863d0d2e124c0d58c8501fe167430f86e90d6e1a2c10a856301aa08cc46083af11ed03560008053095e1eb2055c0010156145c0a640ab815611c40de40c384fe030c27f40ab800203a408580d5025e12bc15f80aa81ab042c074800105a60a7c0a68459035a035407e833301fe0e8c366410b81d2000408540e9800216fc242815f08b2045c159841501d204e419980010ac204a208bc15f08b21214000816305fa06b436681170731058e22c8485025e105407483330ac2237423e82f908da1f8a0afc001000a0b6a0a6c8b905a61eda09cc46d0f9d04a6169880708fa1f7208bc0ff01f904560d680fc82171eac23f40fd8b1a1e0a077c88d01de113a06ac517051d023e20e80fc80df16042b9866a8053025408a4021818e15142f540018002147c010859904ee321462681af0052099c303824b09c200e402e817902ee01bc06f405d8b7609dc62681af190a1e3432a861319320b1a01cc46f082a09dc626805107221f7c22883630db233343d440298002181c000824b06220c141ff8a190a521b3464b4021800212bc303824b060a008401484ff08e2187c64b86f10a5207ac50c83f5093500a618885f104ce147c20a85bb057e11bc1ff85591a2a11341b883df06b209a402e402184960c143668502800316fc25784ed02520d9c01082f1190a06ac0da81af01fe00ec00080250102133c01482b706fa0c2a014c0b7199a02fc014835508120e3422c8418800312bc2df84ed0252008464282f1036a06bc01d836d00720004034810d022e30c422840018a4a0bc40d781b5190a0db413b859906ce16e4267878d0caa0eec309800d111a0f9c1bf838b070a13340b180010baa0f1201cc2f1035e06d4642836d007609dc2cc81ab06ce10d42dc84c3054a1674047810d0fae0ba418f83fd0ba6068401c80a7015a097433f8ca300b2029406a84590332057a06ac36d0cba11443838220811f0bc40d781b5190a0db413b878d0caa184c0068305048d00ee1b3846f0e36044436c8c31199a123c1c6833b1881008601084710ef2187c377814d08e2042a010c0210b7e12bc2768129057e1c6c02e83df070600ec05f848e807712140c783df06760d242dc846f082a0afc2cb813907d601dc2e9803f02f500862df8129095e06ac2ce802108e206642e5402181aa008435c84ed06ce0afc38d808f04d201441ef81c306fa00ec0e8848f1a2a069a047c359031e0d242ea8339011d053629281d70b95042e30f86e90d161adc27f87790b3a0eb4287814d0216234a0a6c4ff095e1a9c34182150ac608cc14a88d282531b340de410b852611fa073c09b0a9e1dba06cc0e701b20aa400f87e5090e1a940a681750b021674233881b1899036606c80e78552007c3f280e70572053206cc2a9003e1f943a2801f1002143c24381750c3e093429686e90dde1764302820280ff0d3c645406986fe0e1421c4021805e0c2200fc0d902e60afc366801f02e605d428480d9057e120c2ce85bf033206ac0648c4d09e6160414383070d4a0b443ad401f82e6036401082cf11ba127c0348459003e288c15f8c890402161c2e281dd03c61fc200fc021059e23740ce817301b2163400f82510a5a0904085878f077e1c3200fc8dd003e0e3c270893111b501a601082cf11ba06740b9859d01b211fc0cc81bf035601a4511829a80d31c8c29a824b0ae218ea010c19d02e6036401082d9144601a412b82bf00fe1184507888105fe0602034c17301b2008451182d9033a11fc094806911dd00860ce80d902e6120c2ce858d02de06540e581c706b607f40f4845904f6064444389f100420afc50741918b1a0c3c1468190833b14240ce428790920bec1ad84ef082d09ee27782bf1339095e23082bf1421094643d87f7136106fe285806882e706f40b982d1077905ce37681bc80d3187c37786050dd206fc287859d033214b40b9860300d215220c0c52d0b1a0c3c0c082ad00d21822126c61f0dce30642ce84250bae05ca123c4590a0505be198816e82531fcc4d140d981ce01740d580d9044620041fb812902e9036606c87b305a21acc18087b68447138430386eb188e0ffc2a08a1881b301740d580d905a2) (q (ReplayFast.packedGroup 6 0x6e40258500825b16ec19c87010061033e29184a7036204aa011c0c709ba06740678022820b1e6437d4023820a1b34493871708c6008c0aa87b4820b040424b83770d521c5c22a41018b3a169c49340c7818e000403180011906193448a84590209031e063800102d6018a063c001018e247c23081bc818f031c0804105892e31ec30740fd8b76058a07ac3f701cd03be25a811f08ee04140b740d1950220dc5498a8d01a21b5a061c9271222068c49c408f8506023a015c0c300560004273867a818703d4077802b029a11c43bc85130c3e11fc17e80c281df00ac15f80ef0ce60e9400b85d5090a1b2c02882f309f1030e17c80c311a103d601580010cf603d4273877881eb1b3430f86e71832000433d87f509ba1cca015c0fd0056238401588cd020224ec26e893502ce24e407a8902825313740e38c1912761fd449a4101800224ba07ec02b0002139c497403398221bbc302803281f7178407d851314fe11841bb40fb8b1607242778a7f04ca29ea07ac4a10a5e0bf4289859103c217f2079c71709020834080404d809a1a6a077c0010cf5039e24a80d188521fd204fc4b9013d00ae27184eb09d2042c09c80cf1906000432d875508e6060c000800d0bde0c74182802a819f13a4063cc83000211d423980cf060a031a067c5ef0105031e46c8853123e1a6448a40a38eea144c28388c880571bdc67a400d8b1e16444e14001801a00ac000875880bb166413b85890c7a03cc64240298b7203ba006c029095e0bc400680770072017203bc5f109c2155a01cc5bb190a09dc2cc82c3007201dc28f817702f2331406f407784ee16ec161831107fe0b1c1788047190a18f40e08741033e01dc067815d014605dc20340a384ee16641f7836f08920e3203bc3ff0be214746158177090e0f2c1bd837f00ed00e613b85bb058e0b0c1788047190a18f432a846f082a0afc01c8223056a028c01780fc80bb0034270800d0be200a41788047190a00ac00082a50aae01742ff810d086211dc25a812d061a02862468c8b176e2fc45fb814302bd01761788c8504ee12bc02e8505018e099c05040c78d2a3284200852680bb17c4178855700ba099c28f80a1835e06743758c470606089c1ff824f1431017617881ab0c7a09dc25781c10d2e1b840688694801b00ac00080c700523214006810d000200ac2ff81690c7a0bc413b85990516017421a85bb01ce03d426185c706ce02840ff81af0ece0db41d083fd0ba617440d08291008e029c0108c8d015a02141e8813105ba062c33f40a180ba00a413b8599001a321401580010bfe12bc07a85c70b7603fc178863d001e1c441638635062234540c6875d0a7a09643f08ccd0252022e0bd80fb0142022a094c3670f260e342058333123a11e449c40fb82f60dfc2e9867881eb00ac25784ec81cf321407f82f10356163418781950d1a29dc308884080bb00a4642800d021a17fc01582f104ee00042578477096a13b42dc844f091a134c01b8c0f176e1d840a1844517e100360148c850c7a00ac00080e70ad21d0c00680fb0a1e210c51e88b709b229e2006c029190a18f407385690e86133c07a82770caa12bc34a802b05e206ac000811500ba0eac006830508b204a445b88b50a5a0714338412985f628ec1ab8496822b12d408a82fb0f6a228c03888a6822b12d44088a2b00e228b207dc4af04ee1a5464284cf01ea195407f82f10356154436286ab0ac603ec02e800d08b2125a07dc4b5070220a436b8a6681cf00ac0148c8505e2000407381af0072067408a80c701f5045601580010223216417d890281f70bc40d78c85007206ac18785510d5604ba073c029190a044401582f1035618f413b8001095e070400786970e7603460cf84930dfe15443628c3f0d56127419980fb089e16e441e86d7150d00a601580010eb200a2063c50f127502c6186862f068100a6015800100522382041c145063900a6015802900021f3448e8469190206a2014c02b02e60004257808304960c44186851f04ce17c4068872b030a00a40638ccd01ce24e43728669016103461888c47060604a2041c173005600042f887cd119a145c0d6811510b2121406889031272127c0f081f50ce209c404186b501fe05f4330814e822b040c17e8517022905ce015800102e62382038c5a700e105ce015800112761f340b9891d08d2070a0b9c02b000224ec0df81a702e600ac000893b0a1e163415f8499122105ce015800105fe0a4c17b885902e6240c2028934834f00ac40481a6837f11640158001037e247447087cd1276070e0e189030926077449c849f07e21b2434681a88387143c08382f7081e0e020dfc45908de069e015800111c224ec0ce89030a1e1634153419d84fe14e4249830d0b72173c09d411384ee044c6428191035e0bc20ccc199190906063128295087d00ae0c0802b190a0bc40d7819984ee16d42f7861d09c60642038c40d092e10fc356813f08ad00ae085818109d6066464184590bde187427188df11ae23543dc88db081a14bc015813f00e1066664184590272138c2758199033a041c015cc8308b217bc30e84e3005610fc4908567120d00ae30e816508b201a435f86eb060a00aa0cec58d0f961ef428782a68333163448d88f7122e143c17b83b28273172409c41658b4a169c4904009891a0022089c2770226) (ReplayFast.packedGroup 6 0xa74182802703320bc403e8743001e0044009872d0b3a1d4439b873f0a1a0b8a009c7970f0e1e7c3b187910b4a0be428685310b1e17ea008c001097608ea007c009004a02fc05b80bd0c9209dc14e8305004e066400a8ccd00fa1d0c152864b001e17fc33a84770a060282007c62300110036004800d0e621c4c1698758801b13a4000c0010e8e002600884dd001a09dc00485bb00260bc4070805100ce172400884c3086a0d9c056800f035e06840538017054a04341168c8d063e021412e867d0cfe31146a18ca300ae06240468079057a01640524017801a0024008801304ee0384178805109c6003c0d7803b0b92000432a801707561c741828018801f0d9c13b85bb05e215fc2be80e100a2019c2cc86e1001e1c44193888d062214a465f84e1007a00fc0c6875d04b21e4c0458c4680270044004800d0026128c0b082f08027004c0068011001209dc31e82f10b320d440d784db0062133407e40198002140c00bc7711465004e006801100120d9c271863d05e216ec00082b50c7e1c442c18667060a14a43e2892f08da325a008c00d0012004400982f104ee16ec02185c9015e17446428435054a155c02280fd0586029405384e70ade18cc18f8363015a0f740e78cdd00b5004e006801100120bc431e81b301de0582008c011001200341788077007100460048c7509d900260068c8505e2004413b802900ee004426e80110b72003413b8c850052166400485c709c617fc25a82f1006e03fc000863f08ee02cc10285890816004c3a98914802719141964009802213740068c8501fe00442718001002e003417882770022321401481d1006e16e4254800900b900460108019001a00441788277190a04340cd85b50b3603fc2ff800109ce245425a80128043003400882f104ee3214086819b003216d42cd85ff096a30443738c190dd21a2c07f860f00450066008800d0bfe0bc413b8c85021a066c2da80ff000200642f884e70aae0a7418284268033003400885ff190a0bc413b810d033616d423b84b5091a0352008c01109ce00840068047002206cc015804300321674404804880430134010802b0e2e012a026c4e70021012e49a89390942030a00cc277061a006409d40218042003402380110056012c02681bb008615a4273859d0e8612d4024404d80960044010800d008e00ac0dd856909ce010c3a18477096a045429b8717173603ca025c011068a14840068047037606cc021823d09060e1402683ce80933044220858b0f12028c0ca404785e20032021c1b705e100ae2748010804332140064017923e24bc30b891480270f546084011801a321413b82f1002606bc0c8859b000206640ce80ff002e092c18281170e121c2c0fd8441002222b40b68a32802300446084017801a0bc400981af033213b2009c2f1190a18f413b80010d2a1b8431f86970216066c24985790aea166c3f480130e5e0c141c480a900220d6a009c7e909063224352845901a2187c37881eb01f603b2006c02b002e0034009804b008613740108047097606e406784e7009203f4018841b06c20e3c0278ccb08a1013e22c808f009e244413a893a809f1de439985b30b9501260158017001a004c025804309ba008402384bb0372033c273859502b2094c01b808f018a02d411a832106c200c2023c1b9019e0f7c29185950136121c03485dd056e0fec1ba865d0806151409985e3024207bc03f817c804304bc18680208087003427384dd0056012c00985bb0a46165400b84b9097e0d2c1b88383068a0cf41be80910672010c047809d0a6e02d42c480470b9e07b40f88630808f00ac00684bf0a46089418d800d097e00ac29180170452012c27384dd011e0e0c29b80b5009d010e291824501fa10da010c0cf0a4604ac010809501dd008e3c2848a8027003426e802b033a00340098043008e0e0c0678020802700ac00b800d009604042918595002611dc25a80b30046037c0bc8062804711dc25a80b30a4616540b481ff00460c6c03084b1091a2edc5e78bc7028e01ca011c47702020124011811b00c712d423b848d176e2f3c1bb86528047018c1134013802e00ac0068523090a027c1a3865f019e004c0118177088a0c6418d8765052d018e2e7829701ee11140be404b89d20036006800118ea018a011c0090471003600b802b0002008c0318001001a13ac641845900d2247c48a86a7030201c43f540238002042c03140218a46140200cc5cf0876034a00bc0c709ce031c26e80230042012c2dd802b018e148c2ca84e90126006425381b10502005c06d85e709121c5c2e78537016a0d4a049c02b018e148c010804b026216ec30c86eb028a054c082408f8e2e1de429787328043012c01180c700560d1426e80cf013203bc2ca811f011e106c1b0839b0162024c010848f08a10086291834509ba033c1c286d10041024e0498186811f0ce401883a11982023a077c5950b0615f4252812c813306e404c830d025d008604c852301de03f40188373067e04e4264844306d20a5c0108519045d04e61cd80210c6e08ba025c0c709ba012a098c5cf02b202e413086fa825f033c291846a81df155c12240998a4600640dc80990a01012e06384e9004612d407787790e4e1cca011c02b018e008c26e84150b2a11bc1d28347191e02c4067804b0d9604b2025c0cf0a46))) (q (q (ReplayFast.packedGroup 6 0xc444289f914360bfc01fc511093100c62f78c710af203fc64182c101d6001c01284eb0b360f6419985910062284444489fd05fe10446138a1e806300a400784e913ed00a6297851107ee316a012cc830bde31c42bd80ff01c2233a011c1071906200c010c52f0019005e23181d4802b03c406681710071004e23180c080230004011400b89d600ba002c0050f7e002c00f87c500620062002c04b0f9a001400587b9002e007c3e2858d00221edc0108517039a07dc00087bb04de096c07f84230c55004602587cd0bde00143d08017003e1f142c687c90a12127c0ca803f00161ee400f87c50b1a1fdc10987bd081e172416f87c0800b005c00f87c50b1a1f2428480110f6e00143de81e1039a07e4320803e8023007c3e287c9093e005c008400b803e1f140098015005e009402587cd005217bc2718c4d0f921f1c037800a8053007c3e28017032d00963df804f0026007c3e28c7509c61f943e187c705d61f0200ac4eb009d004e00f87c5002a13ac00987c1002e007c3e2858d005e143c0128c750f86116c312400b80161eda00ac0150f99004e0098025804a1f32009c029003e1f1400984eb09c6161c01787c7191201343df401387da005c00f87c50b1a13ac271802f00261f1a012c01f002a1f1200bc01f0f8a005c01287bf003e1f14018cc750f86138c3e384eb0091009601287c1005200c438984830686080435e81250f420bec18087bd050a1eda00bc0170f990096012804f8f9a012e00f80170f89009621080310b9a007c3e28c750bde009427187c30f761f1c0b2840d093a012c3de82f905f609cc3db87a1085e08dc0d5818f00de3132025c01f0f8a00c413c80c9035604643e440318f921ee417b87bd05fe1e8417e87b7003217bc2c987290f7e172402580310f81012e00f87c50e56138c02587c680631ee417f87a1003e1f1417b87bd003217bc2c987290f7e021c36984eb09c600bc360876d0f8d007e27484dd0f8e006400f84e70e121fd4017401f80621f342c5801f00a61e843db835f0f9100c63e687450f82000401884dd09ce0f6c392404d8a860e9c36086290a8601243e183330826176c30e404b805e0e9c24e852b0d820e4c20f4049805e011e20882550fea1c2435b814108f60bb2017c00111e200b446f82cd0f9500b6017893b18ea249427189330b5600040ad88f10f9604d40168463024e246c23a8bd905561afa01ec4e9004900de000817480670f5c07c402d8b1e31d4492840d08be049c2d7803302a2183c0f380ff005a03841368192806710342f98688805b00b42718933093a13a4496402d85a224ea014c02908ea1f32014c029005a00be0008800805b000400b846f005a139c415402d805e005c22c84e70b4230443738c190dd2162c3fe87af005a288c40a8243135e1c1429483f514321f6a017c02f0fca1ee2017c28b09ce011a016c6e3101500a622c859d005230443738c19005a00bc38c87f509ba20e2017c34708de1164409882f0906148426e8033105900b600b84590b3a30443738c1908de20ac38c8834805311641fb89ae804f233c45d81ad11d5008607487c4803700dc00c800111e616a400d893b0042092c18280270fca19b435f4027849600041d880e5143214a406481ab078209e449785c5005224e2010c0370032008401680370002008401e82e711e5008649788cd0a2e16340008026803700dc497858d0002143c00d88cd0042009e002890305f2009c4794021803600dc00c803d004200b6035890280432334180892f0a1e163400083a911e5006e01b892f0a1e163400088f3003600f4010890302220ea2010c01b006e24bc00088f3003209e406483c100ea06ac0da81d3126a00840258927009224e2010c8f30f1a15a417a80d712720774182852d0041006e01b892f0eb2000447980190b321d9c3f2802f005a006c48e804d1206172413c80c9035619b40e98071126a0cbc493404d92720004479830700321f9448e8037125e16342d4849f084a1c2420786de806f0064027851b127600dc49c8217119a141426e84bd126a03240268902809f006410b84e71276013c1d3851107ee015c4668059007a022418085f509e2076c0a540598032085c273893b009e0fdc029866d09ba039c49a40578b1e139c49d804f07ee0e9c00c8217123a1f9426e8347011224d41f0852f076a2b8456d83e50dd614fa027c00109ce24ec027858f0aba244448e84dd057e24d4404869f0ad6249a027c04f0032085c466830105f200f40028902809f139c00c8217090204a2026c2f903c209cc2d684a10a5613f410782e480970d9c2db806d08de154a021c001119e010c473402381b2008a024c4630c9d011e00080d9024501164f98a0901ea2812021c4691902183201fc0010f75006600082a9003100f601e82d110b100f6000884880771cd42eb854a8073047c08e8051019100de00088f280630004154402b909e235408187c08053077410840278b521c82012c5b518ea138c0858112804700043f640218b5215b200fc1b7012d0066479823f11c1005e00080d8802b000400f40138a1e097a008c5090b1a11f418781a5066606ac0ec8208801f02ac3fa400d88b610ac2f24009870a0f1a000c0090002020400180b700f6005466684068003000426e800d0002002431380bf004a02dc05e864904ee) (ReplayFast.packedGroup 5 0x32008c4e9001f003c00884dd0002007c01b82d108da23b429886848017002c25640198c8e002e2cc800b0b26013a00bc00b0009004e10c8696801f006c027400b801e0b4400d800b001e0b34168801b18ea235c003847511aa138c01088da801f00640078001002631d423a804311d1003e00088ce801b0dd4032400789d6003410381ab001e17bc01781e509d20f6448f800f005e14bc2f2800d040e06ac00785ef005e07942748c71000e15e41ec8017087e245200bc52f19121c3c0f5870d0c0a1b6c087400d802617bc1ec88d7005e005c00780130bde31c42bc852f0046003446a40239912011c4694017802613a446c401389d600bc0098c8309d223ac2f7800f002e14bc199850f05da1ad435b8c190da600ea00bc0130bde0f6464188e9190617bc6388579000e003c00984e90b22008c00b82ff05260794441817f087e280a00bc00f0a5e17bc638859b002d008e29785790a1e14444fb8c89001a280a00bc5fb039214ea007c00f09c6320c4768013859a0012007c4e311b6003c2f78c710af2138c0098c89122d004e271890b09c6320c47680130bde13ac2718c8302b60f6409a802d07ee123400e8305002e0012007c00f002717bc1ec84e31241003e21f80078bde31c42bd80ff01c2003c27188db0b22001c012800f004617bc638857b01fe03842ba84e30b2619dc009868f0e5219ac3ab877d059a08c44064013800e003c2718013147e041c40b4013800e003c2718591004a008c27582cd104620ec288845b0301001e275800f09c603fc2f78c710af20b042bd80e1000e26e41ae89e0800f03fc2f78c710af2003c27182c1000e00940118013020620ec40b83b71071004e44b88b10f620fdc2088012804b003c2f78c710af603fc070857909c60f644e78591004a298400382c1114a292417f84eb007e2a12012c5ef18e215ec07f80e107b2138c00789cf020e20b2007c0250bde31c42bd80ff01c200a40b4802b01fe17bc638857901d60ccc16084eb005e14bc3fa800f0e1a13a430286db121100a601880250bde31c407f859b0af2213c160884d0052002a018c025004617bc638857b01fe03842bc800711aa0b343e0402782ae1aec18e40258bde0f64012802718e215ec07f80e111ad009e08380250bde0f643e140258042002a011cc83004600940138109020e1e9a013c0311906239a011c049006213ac2f78c710af603fc070857509c60f6464185930046280450487f909d2118c501804503ca19ac013402389d6012401285ef07b2320c08380230ff50126018802509c6320c50281070ffd00c6012859109d603fc2f78c710af2138c64180070582)) (q (ReplayFast.packedGroup 4 0x2c00e878b09c6001c22c801109d614bc016400b801e31d409a8005003e00b4271800b09220c4c151800707160e1418a801501fe003400184590026004200ac71f027a151c5ee813f1795004e2d686be802310b4490400b801e001c23a84e30b920f04008803909d2170c0054011801e0f040038475002a09e417a8011001e03241e080510bde004c0bc8018803f13ac007401d801e0e2c0034003801e007463a8003071e008c002831711d100760078c750bde0c1418e80e30006007c011813709c6009c00e400d801e008c003847518ea239c004c43f11d1000e00785ef060a001c63a80250d021bac0018023026e138c013831d01c611d40048489072a13ac1c5837f070a09ac10f800500be00744724009801e001c2f7830500060c74006821b06fe0022006c00f000e17bc18280250dd6138c01183cd063a038c63a80e101ba09f467384eb001a09ac1bf84ab0041009600785ef060a0c740718025018a00cc63a8c7904c2098c0038023026e138c0138459005a13a400e88eb0fce0f22012c00f000e0de400785ef060a0c74071802509d609aa012c00f060a000c2718023079a001c3b3802506fe12aa012c00f0bde0c1418e8c4d01c208740bc83f8804700f40074021836a082a00fcc7907d1006e05d80b9016e0ee4041400d86e2) (ReplayFast.packedGroup 2 0x170002003c00185ef000e31d42718027026a0014005801b063a007403c8149043603fc006801100122e9c5dd803501960154305837f070a092467d8bdf00822f82004c00f000a001c23a8c75055e002432b401197ae050c5d4400d801e000c63a8135000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25176 : (runProg 6 (evenMask 217) (s25176,get4 s25176 0) p25176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h45 h48 h63 h64 h76 h79 h80 h84 h94 h96 h100 h109 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u63 (R u48 (R u45 Z2404 45) 48) 63)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u45 Z2351 45) 48) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4809 u76 76) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,Z5464,Z1077,Z1077⟩,⟨(R u100 Z2068 100),Z7601,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3326⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4957,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),Z5805,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3651⟩,⟨⟨Z450,(R (R Z5112 u20 20) u84 84),Z450,Z450⟩,⟨(R u62 Z1520 62),Z6182,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2744 u61 61),Z3878⟩,⟨⟨(R u7 Z719 7),(R Z5281 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1859 100),Z6632,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2960 121),Z4380⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4862 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,(R Z5504 u117 117),Z1121,Z1121⟩,Z2136,Z3390⟩,⟨⟨Z296,Z5018,Z296,Z296⟩,⟨(R Z1339 u94 94),Z5906,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u57 Z2518 57),Z3738⟩,⟨⟨(R Z490 u76 76),(R (R Z5160 u20 20) u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u1 Z1672 1),Z6264,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2815 126),(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5323 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6725,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u57 Z3021 57),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4899 u76 76) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),(R Z5713 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2222,Z3503⟩,⟨⟨(R u71 Z328 71),(R (R Z5063 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1388 u92 92),Z6016,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2611,Z3784⟩,⟨⟨Z550,Z5197,Z550,Z550⟩,⟨Z1746,Z6408,Z1746,Z1746⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),Z5373,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1963,Z6912,Z1963,Z1963⟩,(R (R Z3092 u52 52) u64 64),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4926,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 Z1210 96),Z5756,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u48 Z2248 48),Z3589⟩,⟨⟨(R u71 Z366 71),(R (R Z5086 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,Z6097,Z1461,Z1461⟩,(R u116 (R u100 Z2698 100) 116),Z3837⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5229,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1791,(R Z6484 u47 47),Z1791,Z1791⟩,(R u57 Z2940 57),Z4246⟩,⟨⟨Z1032,Z5409,Z1032,Z1032⟩,⟨(R u71 Z2010 71),Z7260,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R Z3210 u94 94) 126),(R Z4782 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4817 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1081,Z5470,Z1081,Z1081⟩,⟨(R Z2080 u112 112),(R Z7824 u47 47),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3351⟩,⟨⟨Z267,Z4963,Z267,Z267⟩,⟨Z1282,(R Z5811 u117 117),Z1282,Z1282⟩,(R (R Z2396 u109 109) u112 112),Z3707⟩,⟨⟨Z459,(R (R Z5142 u20 20) u84 84),Z459,Z459⟩,⟨(R u63 Z1569 63),Z6200,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u62 Z2777 62),Z3882⟩,⟨⟨Z811,Z5301,Z811,Z811⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6656,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u121 Z2964 121),(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4866 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1127 u94 94),Z5548,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2162 u46 46),Z3424⟩,⟨⟨(R u7 Z306 7),(R Z5043 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1344 28),Z5956,(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R u121 Z2547 121),Z3758⟩,⟨⟨Z509,(R (R Z5178 u20 20) u84 84),Z509,Z509⟩,⟨(R u65 Z1695 65),Z6280,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2825,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),Z5330,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z6809,Z1925,Z1925⟩,(R u63 (R u57 Z3031 57) 63),(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4906 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),Z5720,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2230,Z3521⟩,⟨⟨Z334,(R (R (R Z5069 u20 20) u84 84) u117 117),Z334,Z334⟩,⟨(R Z1392 u92 92),Z6036,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2632,Z3805⟩,⟨⟨Z561,Z5203,Z561,Z561⟩,⟨(R u100 Z1753 100),Z6432,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2899 u52 52) u64 64),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R Z938 u20 20),Z5379,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1973,Z7044,Z1973,Z1973⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4934,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1224,(R Z5775 u117 117),Z1224,Z1224⟩,(R u48 Z2255 48),Z3595⟩,⟨⟨Z387,(R (R Z5093 u20 20) u84 84),Z387,Z387⟩,⟨(R Z1471 u61 61),Z6116,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u116 (R u100 Z2706 100) 116),Z3859⟩,⟨⟨Z652,Z5233,Z652,Z652⟩,⟨Z1802,Z6508,Z1802,Z1802⟩,(R (R u57 Z2948 57) u61 61),Z4280⟩,⟨⟨Z1047,Z5415,Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z7267,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z4790 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4824 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,Z5478,Z1101,Z1101⟩,(R u57 (R u45 Z2095 45) 57),Z3372⟩,⟨⟨Z287,(R Z4975 u117 117),Z287,Z287⟩,⟨Z1293,(R Z5858 u117 117),Z1293,Z1293⟩,(R (R (R Z2452 u79 79) u112 112) u127 127),Z3713⟩,⟨⟨Z476,(R (R Z5146 u20 20) u84 84),Z476,Z476⟩,⟨(R u96 Z1584 96),Z6220,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u62 Z2786 62),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z825 1),(R Z5307 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u45 Z1876 45),Z6676,(R u45 Z1876 45),(R u45 Z1876 45)⟩,(R u62 (R u57 Z2972 57) 62),Z4584⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4873 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1135 7),Z5574,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2187,Z3443⟩,⟨⟨(R u7 Z314 7),Z5048,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1352,Z5976,Z1352,Z1352⟩,(R Z2581 u52 52),Z3762⟩,⟨⟨Z519,(R (R (R Z5183 u20 20) u84 84) u117 117),Z519,Z519⟩,⟨Z1706,Z6356,Z1706,Z1706⟩,(R u63 Z2836 63),(R (R Z4128 u20 20) u84 84)⟩,⟨⟨Z897,Z5337,Z897,Z897⟩,⟨Z1937,Z6858,Z1937,Z1937⟩,(R u121 Z3046 121),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4912 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),Z5740,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2238,Z3545⟩,⟨⟨(R u7 Z340 7),(R (R Z5074 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1404 28),Z6056,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u116 Z2645 116),Z3826⟩,⟨⟨(R u45 Z603 45),Z5208,(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1757,Z6448,Z1757,Z1757⟩,(R u116 Z2911 116),(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨Z958,(R Z5386 u117 117),Z958,Z958⟩,⟨Z1977,(R Z7171 u47 47),Z1977,Z1977⟩,(R u126 Z3195 126),(R Z4769 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4941,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1242 57),Z5780,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2271,Z3610⟩,⟨⟨(R u65 Z418 65),(R (R Z5099 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1496 u94 94),Z6136,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2722,Z3863⟩,⟨⟨(R u80 Z679 80),(R Z5264 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6524 u47 47),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u121 Z2952 121),Z4306⟩,⟨⟨Z1054,(R Z5427 u117 117),Z1054,Z1054⟩,⟨(R u71 Z2023 71),(R Z7287 u47 47),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u96 Z3305 96) 126),(R Z4796 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4855 u76 76) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1109,(R Z5499 u117 117),Z1109,Z1109⟩,(R u121 Z2119 121),Z3384⟩,⟨⟨Z292,(R Z5008 u117 117),Z292,Z292⟩,⟨Z1305,Z5866,Z1305,Z1305⟩,(R (R u48 (R (R (R Z2478 u16 16) u46 46) u47 47) 48) u64 64),Z3722⟩,⟨⟨Z486,(R (R (R Z5153 u20 20) u84 84) u117 117),Z486,Z486⟩,⟨(R u96 (R u80 Z1642 80) 96),Z6244,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,(R u62 Z2792 62),(R Z3992 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5316,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,(R Z6692 u47 47),Z1894,Z1894⟩,(R u126 (R u121 Z2998 121) 126),(R Z4712 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4894 u76 76) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),(R Z5581 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2204,Z3454⟩,⟨⟨(R u71 Z321 71),(R (R Z5057 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1378,Z5996,Z1378,Z1378⟩,(R u116 Z2589 116),Z3778⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1732,Z6380,Z1732,Z1732⟩,(R (R Z2873 u117 117) u127 127),(R (R Z4146 u20 20) u84 84)⟩,⟨⟨Z909,Z5368,Z909,Z909⟩,⟨Z1952,(R Z6882 u47 47),Z1952,Z1952⟩,(R u121 Z3059 121),(R (R (R Z4752 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4919 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5745,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2242,Z3566⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5082 u20 20) u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1447,Z6080,Z1447,Z1447⟩,(R u116 Z2693 116),Z3830⟩,⟨⟨(R u45 Z615 45),(R Z5218 u117 117),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R Z1787 u36 36),Z6468,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2928,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R Z968 u84 84),(R Z5404 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),Z7223,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3201 126),(R Z4775 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4948 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1268 121),Z5786,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u45 Z2313 45),Z3644⟩,⟨⟨(R u65 Z428 65),(R (R Z5106 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1509 62),(R Z6160 u47 47),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2738,Z3874⟩,⟨⟨(R u80 Z691 80),(R Z5273 u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6584,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u121 Z2956 121),Z4316⟩,⟨⟨(R Z1073 u117 117),Z5459,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2053 u36 36),(R Z7543 u47 47),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3320,(R Z4803 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4810 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1078,Z5467,Z1078,Z1078⟩,⟨(R u100 Z2069 100),(R Z7602 u47 47),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3328⟩,⟨⟨Z247,Z4960,Z247,Z247⟩,⟨(R u121 Z1277 121),(R Z5807 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2391 126),Z3663⟩,⟨⟨Z452,(R (R Z5113 u20 20) u84 84),Z452,Z452⟩,⟨(R Z1521 u32 32),Z6184,(R Z1521 u32 32),(R Z1521 u32 32)⟩,(R Z2745 u61 61),Z3879⟩,⟨⟨(R u7 Z722 7),Z5283,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6636,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u121 Z2961 121),Z4402⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4863 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1123 u94 94),Z5537,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2157 u46 46),Z3413⟩,⟨⟨Z298,Z5019,Z298,Z298⟩,⟨(R (R Z1340 u92 92) u94 94),Z5918,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u121 Z2535 121),Z3739⟩,⟨⟨(R Z492 u76 76),(R (R (R Z5161 u20 20) u84 84) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u1 Z1674 1),Z6268,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u126 Z2816 126),(R Z4038 u76 76)⟩,⟨⟨(R u65 Z851 65),Z5324,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6726,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u57 Z3022 57),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4901 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),Z5714,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2224,Z3505⟩,⟨⟨(R u71 Z329 71),(R (R Z5064 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1389 u92 92),(R Z6020 u47 47),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2613,Z3787⟩,⟨⟨(R u28 Z554 28),Z5198,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1749 100),Z6416,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2878,(R (R Z4156 u20 20) u84 84)⟩,⟨⟨(R Z914 u84 84),Z5376,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1969,Z6926,Z1969,Z1969⟩,(R u116 Z3105 116),(R (R (R Z4759 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4927,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 Z1217 96),(R Z5757 u117 117),(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u48 Z2249 48),Z3591⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5088 u20 20) u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1464,Z6100,Z1464,Z1464⟩,(R u116 (R u100 Z2700 100) 116),Z3840⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5230,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u100 Z1793 100),Z6492,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u57 Z2945 57),Z4248⟩,⟨⟨Z1038,Z5410,Z1038,Z1038⟩,⟨(R u71 Z2012 71),(R Z7262 u47 47),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 Z3229 63),(R Z4785 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4820 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,Z5475,Z1082,Z1082⟩,⟨Z2083,(R Z7827 u47 47),Z2083,Z2083⟩,Z3352⟩,⟨⟨Z268,Z4969,Z268,Z268⟩,⟨Z1288,(R Z5812 u117 117),Z1288,Z1288⟩,(R (R (R Z2449 u79 79) u109 109) u112 112),Z3708⟩,⟨⟨Z461,(R (R Z5143 u20 20) u84 84),Z461,Z461⟩,⟨(R Z1574 u32 32),Z6208,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u62 Z2780 62),Z3883⟩,⟨⟨(R u1 Z814 1),(R Z5303 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6660,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u62 (R u57 Z2966 57) 62),Z4554⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4870 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1128 u94 94),Z5549,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2183,Z3425⟩,⟨⟨(R u7 Z308 7),Z5044,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z1346 28),Z5960,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u121 Z2548 121),Z3759⟩,⟨⟨Z514,(R (R (R Z5179 u20 20) u84 84) u117 117),Z514,Z514⟩,⟨(R u65 Z1698 65),(R Z6284 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2826,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z864,Z5334,Z864,Z864⟩,⟨Z1927,(R Z6815 u47 47),Z1927,Z1927⟩,(R u57 Z3032 57),(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4907 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R Z5721 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2233,Z3522⟩,⟨⟨(R u7 Z335 7),(R (R Z5070 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,Z6040,Z1393,Z1393⟩,(R Z2635 u52 52),Z3806⟩,⟨⟨(R u28 Z562 28),(R Z5204 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1754 100),Z6436,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R Z2900 u52 52) u64 64),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R Z940 u20 20),Z5380,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1974,(R Z7125 u47 47),Z1974,Z1974⟩,(R u62 Z3190 62),(R (R (R Z4765 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4935,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1231 u84 84),Z5776,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2258,Z3596⟩,⟨⟨(R u1 Z392 1),(R (R Z5096 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u61 61),Z6120,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u116 (R u100 Z2709 100) 116),Z3860⟩,⟨⟨Z657,Z5258,Z657,Z657⟩,⟨Z1805,Z6512,Z1805,Z1805⟩,(R u121 Z2949 121),Z4290⟩,⟨⟨Z1049,Z5420,Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z7278,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z4793 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4850 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1103,Z5479,Z1103,Z1103⟩,(R u57 (R u45 Z2102 45) 57),Z3373⟩,⟨⟨Z289,Z4976,Z289,Z289⟩,⟨(R u28 Z1299 28),Z5860,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),Z3716⟩,⟨⟨Z483,(R (R Z5148 u20 20) u84 84),Z483,Z483⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z6224 u47 47),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u62 Z2787 62),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z5308 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u45 Z1879 45),(R Z6680 u47 47),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4608 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z4874 u76 76),Z35,Z35⟩,⟨(R u7 Z1137 7),Z5575,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2188,Z3445⟩,⟨⟨(R u7 Z315 7),(R Z5051 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1353,Z5980,Z1353,Z1353⟩,(R Z2582 u52 52),Z3763⟩,⟨⟨Z535,(R (R Z5184 u20 20) u84 84),Z535,Z535⟩,⟨Z1712,Z6360,Z1712,Z1712⟩,(R u63 Z2839 63),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨Z899,Z5363,Z899,Z899⟩,⟨(R Z1948 u46 46),Z6869,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z3047 121),(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4915 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1174 71),Z5741,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2239,Z3546⟩,⟨⟨(R u7 Z341 7),(R (R Z5077 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1410 28),Z6060,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u116 Z2646 116),Z3827⟩,⟨⟨(R u45 Z606 45),Z5211,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1758,Z6452,Z1758,Z1758⟩,Z2914,(R (R Z4178 u20 20) u84 84)⟩,⟨⟨(R Z964 u84 84),Z5387,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1981 7),(R Z7185 u47 47),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3197 126),(R Z4770 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4942,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),Z5781,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u100 Z2276 100),Z3611⟩,⟨⟨(R u65 Z421 65),(R (R Z5100 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1497 u94 94),Z6144,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2723,Z3866⟩,⟨⟨(R u80 Z680 80),Z5265,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1848 100),Z6532,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u121 Z2953 121),Z4307⟩,⟨⟨Z1060,Z5454,Z1060,Z1060⟩,⟨Z2024,(R Z7291 u47 47),Z2024,Z2024⟩,Z3317,(R Z4797 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4856 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z5500,Z1114,Z1114⟩,(R u121 Z2123 121),Z3385⟩,⟨⟨Z293,Z5015,Z293,Z293⟩,⟨Z1313,(R Z5869 u117 117),Z1313,Z1313⟩,(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),Z3733⟩,⟨⟨(R Z487 u76 76),(R (R Z5154 u20 20) u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z6248,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,(R u126 Z2809 126),(R Z4016 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5317,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,Z6697,Z1898,Z1898⟩,Z3018,(R Z4713 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4895 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),(R Z5582 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2212 u47 47),Z3456⟩,⟨⟨(R u71 Z322 71),(R (R Z5058 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,Z6004,Z1379,Z1379⟩,(R u116 Z2590 116),Z3780⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5190 u20 20) u84 84),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u100 Z1740 100),(R Z6392 u47 47),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R Z2874 u117 117),(R (R Z4148 u20 20) u84 84)⟩,⟨⟨Z910,(R Z5369 u117 117),Z910,Z910⟩,⟨Z1954,Z6908,Z1954,Z1954⟩,(R u121 Z3060 121),(R (R (R Z4753 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4921,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1205 u20 20),(R Z5747 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u48 Z2243 48),Z3568⟩,⟨⟨(R u71 Z363 71),(R (R Z5083 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1450,Z6081,Z1450,Z1450⟩,(R u116 Z2694 116),Z3831⟩,⟨⟨(R u45 Z618 45),Z5219,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R Z1788 u36 36),Z6472,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2935 57),Z4220⟩,⟨⟨Z969,Z5405,Z969,Z969⟩,⟨(R u7 Z1993 7),(R Z7224 u47 47),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3202 126),(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4949,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1270 121),Z5802,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z3645⟩,⟨⟨(R u65 Z431 65),(R (R Z5109 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),Z6168,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2740 u61 61),Z3875⟩,⟨⟨(R u80 Z693 80),Z5274,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6592 u47 47),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u121 Z2957 121),Z4328⟩,⟨⟨(R Z1074 u117 117),(R Z5460 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u100 Z2057 100),(R Z7554 u47 47),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3321,(R Z4804 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4811 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,Z5468,Z1079,Z1079⟩,⟨Z2072,Z7604,Z2072,Z2072⟩,Z3335⟩,⟨⟨Z259,Z4961,Z259,Z259⟩,⟨(R u121 Z1279 121),Z5808,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2393 126),Z3677⟩,⟨⟨Z453,(R (R Z5138 u20 20) u84 84),Z453,Z453⟩,⟨Z1553,Z6188,Z1553,Z1553⟩,Z2772,Z3880⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z5299 u117 117),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z6644 u47 47),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u121 Z2962 121),(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4864 u76 76) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1124 u94 94),(R Z5538 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2159 u46 46),Z3417⟩,⟨⟨(R u7 Z304 7),Z5024,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,Z5930,Z1341,Z1341⟩,(R u121 Z2541 121),Z3741⟩,⟨⟨Z493,(R (R Z5162 u20 20) u84 84),Z493,Z493⟩,⟨(R u65 Z1692 65),Z6272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2818 126),Z4064⟩,⟨⟨(R u65 Z853 65),Z5325,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6739,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4735 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4904 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),Z5715,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2225,Z3517⟩,⟨⟨(R u71 Z332 71),(R (R Z5067 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1390 u92 92),Z6028,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2625,Z3801⟩,⟨⟨Z555,Z5199,Z555,Z555⟩,⟨(R u100 Z1750 100),Z6424,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2882,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨Z915,Z5377,Z915,Z915⟩,⟨Z1971,(R Z6956 u47 47),Z1971,Z1971⟩,(R u116 Z3114 116),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z141,Z4932,Z141,Z141⟩,⟨(R u96 Z1222 96),Z5758,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2252,Z3593⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5091 u20 20) u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1469 u61 61),Z6104,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u116 Z2703 116),Z3854⟩,⟨⟨(R Z650 u109 109),(R Z5231 u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u100 Z1797 100),Z6500,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u57 Z2946 57),Z4256⟩,⟨⟨Z1044,(R Z5412 u117 117),Z1044,Z1044⟩,⟨(R u71 Z2013 71),Z7264,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z4788 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4821 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1087,Z5476,Z1087,Z1087⟩,⟨(R u57 Z2086 57),(R Z7847 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3353⟩,⟨⟨Z269,Z4973,Z269,Z269⟩,⟨(R u28 Z1290 28),Z5855,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),Z3710⟩,⟨⟨Z472,(R (R (R Z5144 u20 20) u84 84) u117 117),Z472,Z472⟩,⟨(R u96 Z1580 96),Z6212,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u62 Z2781 62),Z3884⟩,⟨⟨(R u1 Z817 1),Z5304,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1866 100),(R Z6664 u47 47),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u62 (R u57 Z2970 57) 62),Z4556⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4871 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,Z5557,Z1129,Z1129⟩,Z2185,Z3427⟩,⟨⟨(R u7 Z309 7),Z5045,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 Z1347 28),Z5964,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2556 u117 117),Z3760⟩,⟨⟨Z515,(R (R Z5180 u20 20) u84 84),Z515,Z515⟩,⟨(R u65 Z1703 65),Z6292,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u63 Z2827 63),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z882,Z5335,Z882,Z882⟩,⟨Z1928,Z6855,Z1928,Z1928⟩,(R u57 Z3033 57),(R Z4742 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4910 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),Z5722,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2236,Z3531⟩,⟨⟨(R u7 Z337 7),(R (R Z5071 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1397 28),Z6048,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u116 Z2643 116),Z3808⟩,⟨⟨(R u28 Z566 28),Z5205,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1755,(R Z6438 u47 47),Z1755,Z1755⟩,(R (R Z2904 u52 52) u64 64),(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R Z942 u20 20),Z5384,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1975,(R Z7164 u47 47),Z1975,Z1975⟩,(R u62 Z3192 62),(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4937,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1235,Z5777,Z1235,Z1235⟩,(R u48 Z2261 48),Z3603⟩,⟨⟨(R u1 Z398 1),(R (R Z5097 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1484,Z6124,Z1484,Z1484⟩,(R u116 (R Z2714 u84 84) 116),Z3861⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5259,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1817,Z6516,Z1817,Z1817⟩,(R u121 Z2950 121),(R Z4298 u117 117)⟩,⟨⟨Z1050,Z5422,Z1050,Z1050⟩,⟨(R u71 Z2021 71),(R Z7280 u47 47),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3301 126),(R Z4794 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4853 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R Z5495 u117 117),Z1105,Z1105⟩,(R u121 Z2112 121),Z3375⟩,⟨⟨Z290,Z4977,Z290,Z290⟩,⟨(R u28 Z1300 28),(R Z5863 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),Z3718⟩,⟨⟨Z484,(R (R Z5151 u20 20) u84 84),Z484,Z484⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6232,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,(R u62 Z2789 62),(R Z3986 u76 76)⟩,⟨⟨(R u1 Z828 1),Z5310,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u45 Z1885 45),Z6688,(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u126 (R u121 Z2996 121) 126),Z4616⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4890 u76 76) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),(R Z5577 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2189,Z3447⟩,⟨⟨(R u7 Z317 7),(R Z5052 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,Z5984,Z1358,Z1358⟩,Z2585,Z3775⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5185 u20 20) u84 84),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1720,Z6368,Z1720,Z1720⟩,(R u63 Z2842 63),(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z907,Z5364,Z907,Z907⟩,⟨(R Z1949 u46 46),(R Z6875 u47 47),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z3048 121),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5743 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2240,Z3547⟩,⟨⟨(R u7 Z344 7),(R (R Z5078 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z6068,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,Z2658,Z3828⟩,⟨⟨(R u45 Z609 45),Z5212,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1763,Z6460,Z1763,Z1763⟩,(R u116 Z2916 116),(R (R Z4180 u20 20) u84 84)⟩,⟨⟨(R Z966 u84 84),Z5388,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),(R Z7212 u47 47),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3198 126),(R Z4773 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4946,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1250 57),(R Z5783 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u100 Z2282 100),Z3620⟩,⟨⟨(R u65 Z422 65),(R (R Z5104 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1498 u94 94),Z6148,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2731,Z3868⟩,⟨⟨Z683,Z5266,Z683,Z683⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6576,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u121 Z2954 121),Z4308⟩,⟨⟨Z1070,Z5455,Z1070,Z1070⟩,⟨Z2030,(R Z7329 u47 47),Z2030,Z2030⟩,Z3318,(R Z4799 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4857 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1115,Z5501,Z1115,Z1115⟩,(R u121 Z2125 121),Z3386⟩,⟨⟨Z294,Z5016,Z294,Z294⟩,⟨(R (R Z1336 u92 92) u94 94),Z5878,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u57 Z2509 57),Z3735⟩,⟨⟨(R Z488 u76 76),(R (R Z5155 u20 20) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6252,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,(R u126 Z2812 126),(R Z4030 u76 76)⟩,⟨⟨(R u65 Z845 65),Z5318,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u109 109),(R Z6708 u47 47),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4714 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4896 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1146 7),Z5584,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2219,Z3498⟩,⟨⟨(R u71 Z325 71),(R (R Z5059 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1384,Z6008,Z1384,Z1384⟩,(R u116 Z2599 116),Z3782⟩,⟨⟨Z548,Z5193,Z548,Z548⟩,⟨(R u100 Z1741 100),Z6400,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R Z911 u84 84),Z5370,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1955,Z6909,Z1955,Z1955⟩,(R Z3069 u127 127),(R (R (R Z4754 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4922,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1206 u32 32),(R Z5748 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2245,Z3570⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1455,Z6084,Z1455,Z1455⟩,(R u116 (R u100 Z2695 100) 116),Z3833⟩,⟨⟨Z620,Z5220,Z620,Z620⟩,⟨(R Z1789 u36 36),Z6476,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u57 Z2936 57),(R Z4240 u117 117)⟩,⟨⟨Z1023,Z5406,Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z7245 u47 47),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3205 126),(R (R Z4780 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4950,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1271 121),(R Z5803 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z3647⟩,⟨⟨Z436,(R (R Z5110 u20 20) u84 84),Z436,Z436⟩,⟨(R u62 Z1518 62),Z6172,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z2741 u61 61),Z3876⟩,⟨⟨(R Z703 u94 94),Z5275,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6600,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u121 Z2958 121),Z4332⟩,⟨⟨(R Z1075 u117 117),Z5461,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2059,(R Z7558 u47 47),Z2059,Z2059⟩,Z3322,(R Z4807 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4816 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1080,(R Z5469 u117 117),Z1080,Z1080⟩,⟨(R u100 Z2075 100),(R Z7679 u47 47),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3337⟩,⟨⟨Z263,(R Z4962 u117 117),Z263,Z263⟩,⟨(R u121 Z1280 121),Z5809,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2394 126),Z3689⟩,⟨⟨Z456,(R (R Z5139 u20 20) u84 84),Z456,Z456⟩,⟨(R u63 Z1566 63),Z6192,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u62 Z2774 62),Z3881⟩,⟨⟨(R (R u80 (R (R Z806 u76 76) u79 79) 80) u112 112),Z5300,(R (R u80 (R (R Z806 u76 76) u79 79) 80) u112 112),(R (R u80 (R (R Z806 u76 76) u79 79) 80) u112 112)⟩,⟨(R u100 Z1862 100),Z6652,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2963 121),Z4416⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4865 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1126 u94 94),(R Z5547 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2161 u46 46),Z3422⟩,⟨⟨(R u7 Z305 7),Z5027,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1343 28),(R Z5942 u47 47),(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u121 Z2542 121),Z3756⟩,⟨⟨Z503,(R (R Z5163 u20 20) u84 84),Z503,Z503⟩,⟨(R u65 Z1694 65),Z6276,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2821 u117 117),Z4088⟩,⟨⟨(R u65 Z854 65),Z5329,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z6755,Z1924,Z1924⟩,(R u63 (R u57 Z3030 57) 63),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4905 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),Z5719,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2228,Z3519⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5068 u20 20) u84 84),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1391 u92 92),Z6032,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2630,Z3803⟩,⟨⟨(R u28 Z560 28),Z5202,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1752 100),Z6428,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2888,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R Z916 u84 84),(R Z5378 u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1972,(R Z7031 u47 47),Z1972,Z1972⟩,(R Z3120 u92 92),(R (R (R Z4763 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4933 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u96 Z1223 96),Z5759,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u48 Z2254 48),Z3594⟩,⟨⟨(R u71 Z370 71),(R (R Z5092 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1470 u61 61),Z6108,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u116 (R u100 Z2704 100) 116),Z3858⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5232,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u100 Z1799 100),Z6504,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u57 Z2947 57),Z4274⟩,⟨⟨Z1046,(R Z5413 u117 117),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z7266,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4789 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4822 u76 76) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,(R Z5477 u117 117),Z1088,Z1088⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z7850 u47 47),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,Z3357⟩,⟨⟨Z270,Z4974,Z270,Z270⟩,⟨(R u28 Z1291 28),(R Z5857 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),Z3712⟩,⟨⟨Z473,(R (R Z5145 u20 20) u84 84),Z473,Z473⟩,⟨(R u96 Z1581 96),Z6216,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u62 Z2783 62),Z3885⟩,⟨⟨(R u1 Z823 1),Z5305,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6672,Z1871,Z1871⟩,(R u62 (R u57 Z2971 57) 62),Z4582⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4872 u76 76) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),(R Z5573 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2186,Z3428⟩,⟨⟨(R u7 Z311 7),(R Z5047 u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u28 Z1349 28),Z5968,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2560,Z3761⟩,⟨⟨Z518,(R (R Z5181 u20 20) u84 84),Z518,Z518⟩,⟨(R u65 Z1704 65),Z6352,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u63 Z2830 63),(R (R Z4126 u20 20) u84 84)⟩,⟨⟨Z895,(R Z5336 u117 117),Z895,Z895⟩,⟨Z1931,Z6857,Z1931,Z1931⟩,(R u57 Z3034 57),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4911 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R Z5739 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2237,Z3534⟩,⟨⟨(R u7 Z338 7),(R (R Z5073 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1398 28),Z6052,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u116 Z2644 116),Z3823⟩,⟨⟨Z599,Z5206,Z599,Z599⟩,⟨Z1756,(R Z6440 u47 47),Z1756,Z1756⟩,(R u116 Z2910 116),(R (R (R Z4174 u20 20) u84 84) u117 117)⟩,⟨⟨Z943,Z5385,Z943,Z943⟩,⟨Z1976,(R Z7167 u47 47),Z1976,Z1976⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4938,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u57 Z1239 57),(R Z5779 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u100 Z2270 100),Z3608⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1495 u94 94),Z6128,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2720,Z3862⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z5262,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u100 Z1845 100),Z6520,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 Z2951 121),Z4305⟩,⟨⟨Z1051,Z5426,Z1051,Z1051⟩,⟨(R u71 Z2022 71),(R Z7284 u47 47),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u96 Z3303 96) 126),(R (R Z4795 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4854 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z5497,Z1108,Z1108⟩,(R u121 Z2117 121),Z3382⟩,⟨⟨Z291,Z5007,Z291,Z291⟩,⟨(R u28 Z1302 28),(R Z5864 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R u48 (R (R (R Z2477 u16 16) u46 46) u47 47) 48) u64 64),Z3719⟩,⟨⟨Z485,(R (R Z5152 u20 20) u84 84),Z485,Z485⟩,⟨(R u96 Z1641 96),Z6240,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u62 Z2790 62),(R Z3988 u76 76)⟩,⟨⟨(R u1 Z830 1),Z5313,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u45 Z1888 45),(R Z6690 u47 47),(R u45 Z1888 45),(R u45 Z1888 45)⟩,(R u126 (R u121 Z2997 121) 126),Z4704⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4892 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),Z5578,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2198,Z3452⟩,⟨⟨(R u71 Z318 71),Z5054,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1359,Z5988,Z1359,Z1359⟩,(R Z2586 u52 52),Z3776⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R Z5187 u20 20) u84 84) u117 117),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1729,Z6376,Z1729,Z1729⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4136 u20 20) u84 84)⟩,⟨⟨Z908,Z5367,Z908,Z908⟩,⟨Z1951,(R Z6878 u47 47),Z1951,Z1951⟩,(R u121 Z3058 121),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4918 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,Z5744,Z1182,Z1182⟩,Z2241,Z3550⟩,⟨⟨(R u71 Z361 71),(R (R Z5079 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z6076,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,Z2665,Z3829⟩,⟨⟨(R u45 Z612 45),Z5216,(R u45 Z612 45),(R u45 Z612 45)⟩,⟨Z1765,Z6464,Z1765,Z1765⟩,(R u116 Z2921 116),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R Z967 u84 84),Z5403,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),Z7218,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3200 126),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4947,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5784 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2291 u76 76) u112 112),Z3642⟩,⟨⟨(R u65 Z424 65),(R (R Z5105 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1507 62),Z6152,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2735,Z3873⟩,⟨⟨(R u80 Z689 80),Z5268,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1851 100),Z6580,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u121 Z2955 121),Z4313⟩,⟨⟨(R Z1072 u117 117),Z5458,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u48 Z2044 48),(R Z7392 u47 47),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3319,(R Z4802 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4859 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1118,(R Z5503 u117 117),Z1118,Z1118⟩,(R Z2131 u109 109),Z3388⟩,⟨⟨Z295,(R Z5017 u117 117),Z295,Z295⟩,⟨(R (R Z1337 u92 92) u94 94),Z5898,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u57 Z2512 57),Z3737⟩,⟨⟨(R Z489 u76 76),(R (R Z5159 u20 20) u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1659,Z6260,Z1659,Z1659⟩,(R u126 Z2813 126),(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R u65 Z847 65),Z5321,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),Z6723,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3020 57),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4898 u76 76) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1148 7),Z5712,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2220,Z3501⟩,⟨⟨(R u71 Z326 71),(R (R Z5062 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1386,Z6012,Z1386,Z1386⟩,(R u116 Z2602 116),Z3783⟩,⟨⟨(R u28 Z549 28),Z5194,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1744,Z6404,Z1744,Z1744⟩,(R Z2876 u127 127),(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R Z912 u84 84),Z5371,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1959,Z6911,Z1959,Z1959⟩,Z3071,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5750,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2246,Z3581⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5085 u20 20) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1459,(R Z6092 u47 47),Z1459,Z1459⟩,(R u116 Z2697 116),Z3835⟩,⟨⟨Z631,Z5224,Z631,Z631⟩,⟨(R Z1790 u36 36),Z6480,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z2939 57),Z4244⟩,⟨⟨Z1027,(R Z5408 u117 117),Z1027,Z1027⟩,⟨(R u71 Z2007 71),Z7257,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3207 126),(R Z4781 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4952,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1274 121),Z5804,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z3649⟩,⟨⟨Z440,(R (R (R Z5111 u20 20) u84 84) u117 117),Z440,Z440⟩,⟨(R u62 Z1519 62),Z6180,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2743 u61 61),Z3877⟩,⟨⟨(R u7 Z716 7),Z5279,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z6620 u47 47),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u121 Z2959 121),(R Z4356 u117 117)⟩,⟨⟨Z1076,Z5462,Z1076,Z1076⟩,⟨(R u100 Z2062 100),Z7598,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3323,(R Z4808 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25176 ok25176)
