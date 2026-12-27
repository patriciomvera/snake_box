import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s37581 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026906483658555403) (lf 7305703377987562766374) (lf 90117)) (node (lf 434221) (lf 1053936877918928940) (lf 434221) (lf 434221)) (node (lf 1053962173196812426) (lf 1103489670912180246) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 958565) (lf 8781559980984648679432) (lf 958565) (lf 958565))) (node (node (lf 1269899) (lf 1026920779927552054) (lf 8560181059691454447664) (lf 1269899)) (node (lf 7449485359) (lf 954863182198407222) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865737) (lf 1130534359494672422) (lf 66526426865737) (lf 66526426865737)) (node (lf 3416479) (lf 7010555458514021908492) (lf 3416479) (lf 3416479))) (node (node (lf 954848892909928580) (lf 1035947770123173978) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526455) (lf 1026940568519524424) (lf 12953526455) (lf 12953526455)) (node (lf 6913024067) (lf 1103503968992739416) (lf 6913024067) (lf 6913024067)) (node (lf 3408183) (lf 7305703368091958116372) (lf 3408183) (lf 3408183))) (node (node (lf 103914386186389) (lf 1116978477548503068) (lf 103914386186389) (lf 103914386186389)) (node (lf 5570650179) (lf 138001058430984) (lf 5570650179) (lf 5570650179)) (node (lf 1925227) (lf 6493974564656153624584) (lf 1925227) (lf 1925227)) (node (lf 3457383) (lf 8560181045397803286550) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597573) (lf 954857684640038919) (lf 8560145025396877279270) (lf 1597573)) (node (lf 1035923583015338118) (lf 1026920777309929524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 765696606900404250) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 7453151215494289850380) (lf 7986667575) (lf 7986667575))) (node (node (lf 647185) (lf 1026926277485690944) (lf 1071964475802632260) (lf 647185)) (node (lf 16040583343) (lf 1053942375477067830) (lf 16040583343) (lf 16040583343)) (node (lf 122610245001371) (lf 1130514568956166192) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 8560172032700990390284) (lf 3211535) (lf 3211535))) (node (node (lf 10805764233) (lf 1117019159478976523) (lf 10805764233) (lf 10805764233)) (node (lf 105565801250972) (lf 8486529211176512684116) (lf 105565801250972) (lf 105565801250972)) (node (lf 7315693667) (lf 7010393326728413020168) (lf 7315693667) (lf 7315693667)) (node (lf 3547567) (lf 7453376399873705295892) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 8486529180390187106332) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 1130534357481406472) (lf 14295802051) (lf 14295802051)) (node (lf 1126030764498763978) (lf 7453232278088559411208) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3506547) (lf 8191102050933888303130) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630585349) (lf 100064886702132) (lf 8560289140584953397286) (lf 4630585349)) (node (lf 58827026554915) (lf 126450682888244) (lf 58827026554915) (lf 58827026554915)) (node (lf 102762974726248130400632900) (lf 1130534358689366042) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521802424) (lf 7231817308207136849932) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214731785) (lf 126450682888203) (lf 7969885257028256448574) (lf 2214731785)) (node (lf 450611) (lf 1053947873035092032) (lf 450611) (lf 450611)) (node (lf 14832853149) (lf 134705745166440) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 6125012668180596998164) (lf 3244315) (lf 3244315))) (node (node (lf 828750302433935496) (lf 819740897712701468) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105565935550638) (lf 8634103167064992415834) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808136231) (lf 7453151213295266594824) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260747) (lf 7231844335302459260950) (lf 3260747) (lf 3260747))) (node (node (lf 14966579351) (lf 7084369473998944649260) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 1103500665357533196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 7453277314084833198088) (lf 16040943791) (lf 16040943791)) (node (lf 3506557) (lf 8781559990880253329434) (lf 3506557) (lf 3506557)))) (node (node (node (lf 319495) (lf 126450682724363) (lf 855785096081817648) (lf 319495)) (node (lf 7315267629) (lf 1053962166686400564) (lf 7315267629) (lf 7315267629)) (node (lf 47834326425623) (lf 1130531060557086752) (lf 47834326425623) (lf 47834326425623)) (node (lf 7449862207) (lf 6494001588452941152268) (lf 7449862207) (lf 7449862207))) (node (node (lf 7748434236364146507923) (lf 1117009265149542484) (lf 8781650087062056714310) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 8486529200181396406336) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967062686) (lf 1103500669115629636) (lf 14967062686) (lf 14967062686)) (node (lf 3326247) (lf 7969714097152671875092) (lf 3326247) (lf 3326247))) (node (node (lf 981870491076804746) (lf 8486322014807327686684) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115557171377) (lf 1103458883646619656) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870067985174806694) (lf 8191029983444245594120) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 7305703369191469744150) (lf 3490139) (lf 3490139))) (node (node (lf 1335331) (lf 954857684640268332) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 1103500665894404116) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056437) (lf 8191210127429340741640) (lf 2056437) (lf 2056437)) (node (lf 85771235524636) (lf 972878685319921696) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 155655) (lf 1035913685531148316) (lf 855785095410728998) (lf 155655)) (node (lf 3557138437) (lf 8634058105779951190060) (lf 3557138437) (lf 3557138437)) (node (lf 13624713357) (lf 1130514567211335702) (lf 13624713357) (lf 13624713357)) (node (lf 2007269) (lf 8781650052977196253192) (lf 2007269) (lf 2007269))) (node (node (lf 24740957921293) (lf 1053942375476805643) (lf 8781623053369664536624) (lf 24740957921293)) (node (lf 4228243495) (lf 1035927976699035702) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 1130511270018580522) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 7969786150348663422988) (lf 3383707) (lf 3383707))) (node (node (lf 10256777031044682629126) (lf 1117012563415990362) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136352328261814) (lf 1035953265466703944) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 1130531064717836382) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 855785094202769428) (lf 3359035) (lf 3359035))) (node (node (lf 103914654638221) (lf 8486457122796149047324) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161584323) (lf 1103490769484300296) (lf 14161584323) (lf 14161584323)) (node (lf 59930565173323) (lf 7305631303900850290696) (lf 59930565173323) (lf 59930565173323)) (node (lf 3195245) (lf 6272613645666841002010) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1597575) (lf 981879282806915079) (lf 8560172046994641551398) (lf 1597575)) (node (lf 401447) (lf 105557948629044) (lf 401447) (lf 401447)) (node (lf 5839151171) (lf 138001058578458) (lf 5839151171) (lf 5839151171)) (node (lf 136356019617974) (lf 8781316788803793485836) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 647199) (lf 1053947873035026443) (lf 1071965575314260038) (lf 647199)) (node (lf 3288702993) (lf 8634058111277509328950) (lf 3288702993) (lf 3288702993)) (node (lf 9224371956933029609626) (lf 1130531061630828592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326223) (lf 8781541968785162420236) (lf 3326223) (lf 3326223))) (node (node (lf 14563860617) (lf 1117021359777448042) (lf 14563860617) (lf 14563860617)) (node (lf 4362592287) (lf 9150639019429028773972) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 7969624018563054534664) (lf 7315693637) (lf 7315693637)) (node (lf 3342661) (lf 8560199058696801173524) (lf 3342661) (lf 3342661))) (node (node (lf 6375596059) (lf 9150620974244193681436) (lf 6375596059) (lf 6375596059)) (node (lf 14295801989) (lf 1130488178260787212) (lf 14295801989) (lf 14295801989)) (node (lf 7315742821) (lf 8781397851398063046664) (lf 7315742821) (lf 7315742821)) (node (lf 3424633) (lf 7453250302382673575962) (lf 3424633) (lf 3424633)))) (node (node (node (lf 172037) (lf 4832264203) (lf 7453277332776530870314) (lf 172037)) (node (lf 783720904639398026) (lf 981901273039798324) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311307530437) (lf 1130500274231050272) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056411) (lf 8191048000041778364428) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 136347495497739) (lf 8191327250706466537534) (lf 1543675923)) (node (lf 417811) (lf 8412670166292385923136) (lf 417811) (lf 417811)) (node (lf 1826911) (lf 1130511271360757822) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 7010456383720266088468) (lf 3375389) (lf 3375389))) (node (node (lf 972878685320429704) (lf 85767678754844) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015575691422) (lf 9150639022727563657306) (lf 105015575691422) (lf 105015575691422)) (node (lf 108203214782563847118569510) (lf 8781316786604770230280) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375445) (lf 6494001593950499291158) (lf 3375445) (lf 3375445))) (node (node (lf 2214846493) (lf 8043600165833586163756) (lf 2214846493) (lf 2214846493)) (node (lf 13356253318) (lf 1130531059214909452) (lf 13356253318) (lf 13356253318)) (node (lf 16040927409) (lf 855785093397463048) (lf 16040927409) (lf 16040927409)) (node (lf 3408255) (lf 828753601639006240) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1368199) (lf 136348502523956) (lf 972878686393663536) (lf 1368199)) (node (lf 97318390292621) (lf 1117018059967332404) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151126) (lf 134702523793446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014103650366) (lf 7305658327697637818380) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 46732801187861) (lf 125353386082390) (lf 8781695136252470034526) (lf 46732801187861)) (node (lf 105015777091751) (lf 9150639008433912496192) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376103969) (lf 1130534361507938372) (lf 6376103969) (lf 6376103969)) (node (lf 3309867) (lf 7231871355800711905300) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 864776896133988380) (lf 18143888236557) (lf 18143888236557)) (node (lf 869299194305118384) (lf 1103464381204840456) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500755017) (lf 6125012661583527231496) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408225) (lf 855785094336987158) (lf 3408225) (lf 3408225))) (node (node (lf 3422871587) (lf 1035922479140896812) (lf 3422871587) (lf 3422871587)) (node (lf 99135754527523827993837576) (lf 1103466581167652886) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2056439) (lf 7453367386077380771848) (lf 2056439) (lf 2056439)) (node (lf 85771235688476) (lf 8560145022098342395936) (lf 85771235688476) (lf 85771235688476))))) (node (node (node (node (lf 548875) (lf 1116978477548142603) (lf 972878685722574886) (lf 548875)) (node (lf 3691372583) (lf 9150611975841031946284) (lf 3691372583) (lf 3691372583)) (node (lf 14832672909) (lf 1103509462121775126) (lf 14832672909) (lf 14832672909)) (node (lf 8121147495) (lf 5903624713299868942348) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887652997286160605194) (lf 105562176553024) (lf 972881985465417790) (lf 9887652997286160605194)) (node (lf 11879702695) (lf 8043735279319965663286) (lf 11879702695) (lf 11879702695)) (node (lf 52232909905995) (lf 1130525563669954602) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260681) (lf 1071957875780075532) (lf 3260681) (lf 3260681))) (node (node (lf 10671546515) (lf 1035953265466703883) (lf 10671546515) (lf 10671546515)) (node (lf 3422904347) (lf 1117021358502264904) (lf 3422904347) (lf 3422904347)) (node (lf 15504007331) (lf 5460866824533992112136) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 999900282278887444) (lf 3506491) (lf 3506491))) (node (node (lf 8117288054694580748428) (lf 1026906483659030556) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235342531) (lf 972852294155173896) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 8560009900915381501960) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 7305631313796454940698) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 1035922479140667403) (lf 8191246172719034187814) (lf 1335443)) (node (lf 7046832167) (lf 1026926274868150324) (lf 7046832167) (lf 7046832167)) (node (lf 14295916739) (lf 1130512368456482842) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 7453160222693544607756) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433739) (lf 116557292929096) (lf 1044953873154637912) (lf 1433739)) (node (lf 11879702701) (lf 8634112154473037873206) (lf 11879702701) (lf 11879702701)) (node (lf 761947) (lf 134703463465030) (lf 761947) (lf 761947)) (node (lf 3277077) (lf 8560262104693537964044) (lf 3277077) (lf 3277077))) (node (node (lf 14563942549) (lf 774704902646890524) (lf 14563942549) (lf 14563942549)) (node (lf 4228309039) (lf 1117012562409111638) (lf 4228309039) (lf 4228309039)) (node (lf 134155989721314) (lf 5534689829625983565832) (lf 134155989721314) (lf 134155989721314)) (node (lf 3260743) (lf 8560289130689348747284) (lf 3260743) (lf 3260743))) (node (node (lf 10805829787) (lf 94562832252972) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 1130500272888872972) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 7305676339897124077576) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 999900282681540634) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000343173) (lf 5771788299) (lf 972878685991010346) (lf 10000343173)) (node (lf 1053937981793255562) (lf 1117009263874179124) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9003002018649834406036) (lf 1130507970812559392) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056381) (lf 828750301761896460) (lf 2056381) (lf 2056381))) (node (node (lf 5570224147) (lf 116557561380948) (lf 7969885260326791331908) (lf 5570224147)) (node (lf 3557187605) (lf 981890277923536960) (lf 3557187605) (lf 3557187605)) (node (lf 778327) (lf 1130522266477199422) (lf 778327) (lf 778327)) (node (lf 3522845) (lf 7969687075554907602964) (lf 3522845) (lf 3522845))) (node (node (lf 6107144219) (lf 1053928081825628188) (lf 6107144219) (lf 6107144219)) (node (lf 175926223028256) (lf 137997837049864) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526567) (lf 6272568599774962565128) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 7305658333195195957270) (lf 3490133) (lf 3490133))) (node (node (lf 4362346525) (lf 864785691287486508) (lf 4362346525) (lf 4362346525)) (node (lf 126457193447558) (lf 1130491477332590612) (lf 126457193447558) (lf 126457193447558)) (node (lf 974947) (lf 972878683709308936) (lf 974947) (lf 974947)) (node (lf 3539327) (lf 8191102054232423186464) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9740205138888510980100) (lf 100064618414134) (lf 7453340386469849055280) (lf 9740205138888510980100)) (node (lf 96768634470540) (lf 864791188845625398) (lf 96768634470540) (lf 96768634470540)) (node (lf 5973401685) (lf 1130511269750145062) (lf 5973401685) (lf 5973401685)) (node (lf 3219847) (lf 8781397853597086302220) (lf 3219847) (lf 3219847))) (node (node (lf 10182981059645083369476) (lf 126453166162006) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642742935) (lf 1035944469373550664) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585318752055656480) (lf 1103509465343000646) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3309873) (lf 8560036929110215540756) (lf 3309873) (lf 3309873))) (node (node (lf 10478164982626875817996) (lf 8633941003393546321948) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 869298094524989600) (lf 1103469878763061256) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 8121032805) (lf 7010456377123196321800) (lf 8121032805) (lf 8121032805)) (node (lf 3539297) (lf 1044936278686892054) (lf 3539297) (lf 3539297))) (node (node (lf 12013854883) (lf 8043735273822407524396) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 1130494776001740822) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 7453376393276635529224) (lf 2056419) (lf 2056419)) (node (lf 85770967367708) (lf 8781623044573571514400) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 1106053) (lf 819749693805658123) (lf 7305766428382346068006) (lf 1106053)) (node (lf 100617059360931) (lf 100060390408244) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731147) (lf 1103469879971020826) (lf 7449731147) (lf 7449731147)) (node (lf 974935) (lf 828743704692031500) (lf 974935) (lf 974935))) (node (node (lf 11611119757) (lf 105558888153099) (lf 891820490707484740) (lf 11611119757)) (node (lf 12819226795) (lf 9150539923744552026166) (lf 12819226795) (lf 12819226795)) (node (lf 12765570287955625001034) (lf 138001058758704) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244301) (lf 8560145011103226118156) (lf 3244301) (lf 3244301))) (node (node (lf 10805764245) (lf 1117018061242564708) (lf 10805764245) (lf 10805764245)) (node (lf 172626681348122) (lf 1117009263874195540) (lf 172626681348122) (lf 172626681348122)) (node (lf 59930430972003) (lf 6124949611188743929864) (lf 59930430972003) (lf 59930430972003)) (node (lf 3408193) (lf 8560145015501272629268) (lf 3408193) (lf 3408193))) (node (node (lf 8117414157133615890572) (lf 8412697168098940895260) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042054213) (lf 1130525561388253192) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355938164705535279146) (lf 828753600028393480) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3359091) (lf 6494001596149522546714) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1089541) (lf 1116987273641295883) (lf 8560199068592405823526) (lf 1089541)) (node (lf 860169) (lf 116553870278708) (lf 860169) (lf 860169)) (node (lf 1744981) (lf 999883787524096026) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 6272586616372495335436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 95668115947654) (lf 125353386082376) (lf 1071984267011932264) (lf 95668115947654)) (node (lf 3691421747) (lf 105558888218688) (lf 3691421747) (lf 3691421747)) (node (lf 761885) (lf 134704671424600) (lf 761885) (lf 761885)) (node (lf 3277079) (lf 5682272796012252938260) (lf 3277079) (lf 3277079))) (node (node (lf 12416458889) (lf 8412490002516081475612) (lf 12416458889) (lf 12416458889)) (node (lf 516127) (lf 1053968763756265558) (lf 516127) (lf 516127)) (node (lf 61029942616135) (lf 6493920521460625080328) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490121) (lf 828747003898052630) (lf 3490121) (lf 3490121))) (node (node (lf 10671579287) (lf 1026915279751774252) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 1103489670241091596) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449927759) (lf 828759097586614280) (lf 7449927759) (lf 7449927759)) (node (lf 3391869) (lf 8781505947684724785178) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221666949) (lf 125351036878859) (lf 7969876238833885413418) (lf 13221666949)) (node (lf 59926672416811) (lf 128649974693940) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232775721031) (lf 1103500666699710496) (lf 52232775721031) (lf 52232775721031)) (node (lf 137455329837244) (lf 7453205258689818394636) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 14161191059) (lf 1035944469373550603) (lf 8781560015069509140550) (lf 14161191059)) (node (lf 34638307581975) (lf 1116998268757917760) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087639) (lf 1130534361105285182) (lf 6376087639) (lf 6376087639)) (node (lf 3277089) (lf 7010483405318030360596) (lf 3277089) (lf 3277089))) (node (node (lf 120407060603027) (lf 7822239228152575868956) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421857) (lf 137999850315814) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394278) (lf 7231799291609604079624) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 8560036930209727168534) (lf 3490135) (lf 3490135))) (node (node (lf 106113677910173) (lf 8412580083304722071596) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333745223) (lf 134702523645972) (lf 57730333745223) (lf 57730333745223)) (node (lf 811059) (lf 7231979435594699227144) (lf 811059) (lf 811059)) (node (lf 774704900767711243) (lf 7453277327278972731424) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 221195) (lf 100064618528822) (lf 7453367408067613327408) (lf 221195)) (node (lf 1433647) (lf 8412580088802280210486) (lf 1433647) (lf 1433647)) (node (lf 8120901719) (lf 1130514568285077542) (lf 8120901719) (lf 8120901719)) (node (lf 3285391) (lf 7453250294686092181516) (lf 3285391) (lf 3285391))) (node (node (lf 10537312389) (lf 136347495612427) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 125351037157448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859683) (lf 1130522267282505802) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 7453250299084138692628) (lf 3473717) (lf 3473717))) (node (node (lf 88521223397517) (lf 981870486714122268) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570601027) (lf 1130494775062216712) (lf 5570601027) (lf 5570601027)) (node (lf 136904835916005) (lf 7969687068957837836296) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457381) (lf 7305793441184017317910) (lf 3457381) (lf 3457381))) (node (node (lf 1017911383730471075) (lf 9150539918246993887276) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 99740291233317385788735498) (lf 134702523662358) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 8781541966586139164680) (lf 1859763) (lf 1859763)) (node (lf 981870489734168604) (lf 8560054953404329705510) (lf 981870489734168604) (lf 981870489734168604)))))) (node (node (node (node (node (lf 155653) (lf 1026906486276390940) (lf 7453277330577507614758) (lf 155653)) (node (lf 827437) (lf 1116987273641639980) (lf 827437) (lf 827437)) (node (lf 1663173) (lf 1130511268676403222) (lf 1663173) (lf 1663173)) (node (lf 958549) (lf 8191327221019652587528) (lf 958549) (lf 958549))) (node (node (lf 1400971) (lf 1035927978913873974) (lf 7969903263730184568880) (lf 1400971)) (node (lf 3154468903) (lf 100061330079798) (lf 3154468903) (lf 3154468903)) (node (lf 8120901705) (lf 1130500274902138922) (lf 8120901705) (lf 8120901705)) (node (lf 3449251) (lf 7231916387398939181068) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 1035947767908483083) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 1035947767908483144) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913024035) (lf 1130525566756962392) (lf 6913024035) (lf 6913024035)) (node (lf 3424567) (lf 7453277320681902964756) (lf 3424567) (lf 3424567))) (node (node (lf 103914386186381) (lf 954848888681562140) (lf 103914386186381) (lf 103914386186381)) (node (lf 6644392003) (lf 1130507969201946632) (lf 6644392003) (lf 6644392003)) (node (lf 61030211084387) (lf 828750301493461000) (lf 61030211084387) (lf 61030211084387)) (node (lf 3391851) (lf 8191327228716233981974) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1138823) (lf 954857688331354156) (lf 8781505954281794551846) (lf 1138823)) (node (lf 1035927981061849222) (lf 1035927976698888244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839167571) (lf 1130496975293464602) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 7969660049559096819724) (lf 16712130791) (lf 16712130791))) (node (node (lf 253963) (lf 1035933476472012864) (lf 972886383511928902) (lf 253963)) (node (lf 1450033) (lf 1116992771199778870) (lf 1450033) (lf 1450033)) (node (lf 120410684874907) (lf 1103500667773452336) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 7453376395475658784780) (lf 3244303) (lf 3244303))) (node (node (lf 12416458903) (lf 1117019160754192486) (lf 12416458903) (lf 12416458903)) (node (lf 1564735) (lf 8634103163766457532500) (lf 1564735) (lf 1564735)) (node (lf 59930430971973) (lf 7231754255613330292744) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178821) (lf 7969885233938512265236) (lf 3178821) (lf 3178821))) (node (node (lf 6375612447) (lf 8634103132980131954716) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 1130484879725854732) (lf 15369543875) (lf 15369543875)) (node (lf 1126030764498763946) (lf 7969741112153366380552) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3252619) (lf 6494019610548032061466) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 105557411659787) (lf 8781650069469870669862) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 128649974579252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632852) (lf 1103473178908606496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9187586568371679461560) (lf 7305604284502109274124) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3288473609) (lf 126453166161992) (lf 8191246185913173721150) (lf 3288473609)) (node (lf 3691405347) (lf 1116998268757803072) (lf 3691405347) (lf 3691405347)) (node (lf 1810645) (lf 138004280049768) (lf 1810645) (lf 1810645)) (node (lf 3277083) (lf 6272586620770541846548) (lf 3277083) (lf 3277083))) (node (node (lf 972865490509791368) (lf 864776894657495068) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105565935550622) (lf 9150612001129799385178) (lf 105565935550622) (lf 105565935550622)) (node (lf 108203214782563847118798918) (lf 7969660047360073564168) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293515) (lf 7453205264187376533526) (lf 3293515) (lf 3293515))) (node (node (lf 14966841503) (lf 819749695013699628) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821732469624815622) (lf 1130522263121756172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911023) (lf 7969786148149640167432) (lf 16040911023) (lf 16040911023)) (node (lf 3539325) (lf 8191327230915257237530) (lf 3539325) (lf 3539325)))) (node (node (node (lf 581639) (lf 126453166161972) (lf 882806693846089776) (lf 581639)) (node (lf 59926672416781) (lf 1117012562409111604) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232641372183) (lf 1130534359092019232) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652382) (lf 828753600296828940) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1220629) (lf 119855827861590) (lf 8191327257303536304202) (lf 1220629)) (node (lf 11437512780695877238806) (lf 8634103152771341254720) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826974) (lf 1130525565414785092) (lf 1826974) (lf 1826974)) (node (lf 3195179) (lf 6272640663966070390804) (lf 3195179) (lf 3195179))) (node (node (lf 981871590588432522) (lf 8633895967397272535068) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557171361) (lf 1130480481410842632) (lf 106115557171361) (lf 106115557171361)) (node (lf 1908841) (lf 8559964864919107715080) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 7453277321781414592534) (lf 3539291) (lf 3539291))) (node (node (lf 319523) (lf 94563771940908) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 1130525562193559572) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007267) (lf 8560145008904202862600) (lf 2007267) (lf 2007267)) (node (lf 819740903148535836) (lf 1044936279357980704) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 548871) (lf 1053928084040663068) (lf 882806693175001126) (lf 548871)) (node (lf 6778429485) (lf 9150566939844758159404) (lf 6778429485) (lf 6778429485)) (node (lf 1810629) (lf 1103500666028621846) (lf 1810629) (lf 1810629)) (node (lf 2007253) (lf 8781695088973470040072) (lf 2007253) (lf 2007253))) (node (node (lf 80999653353768227677749252) (lf 1053942377691824182) (lf 882809992917844030) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 1053942375476953142) (lf 7449468967) (lf 7449468967)) (node (lf 52233044189259) (lf 1130512369530224682) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178761) (lf 855785093665898508) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044238822162438) (lf 1117012562409111563) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228276267) (lf 1053967664244621384) (lf 4228276267) (lf 4228276267)) (node (lf 15369789603) (lf 1130534363252768862) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 882806691967041556) (lf 3391803) (lf 3391803))) (node (node (lf 103914386137229) (lf 8634031075386093895708) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235326147) (lf 1130512367248523272) (lf 15235326147) (lf 15235326147)) (node (lf 59930565173291) (lf 7453205256490795139080) (lf 59930565173291) (lf 59930565173291)) (node (lf 3244397) (lf 828750302701420570) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1204363) (lf 981879286095626284) (lf 8781532975879558823974) (lf 1204363)) (node (lf 319497) (lf 954868679756480564) (lf 319497) (lf 319497)) (node (lf 5839151123) (lf 1130507970409906202) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 5682272791614206427148) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 1116998269764829248) (lf 972888582535184458) (lf 647215)) (node (lf 4362477585) (lf 8486529194683838267446) (lf 4362477585) (lf 4362477585)) (node (lf 9224362949183415074970) (lf 1130534360165761072) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178773) (lf 8191264172823892541452) (lf 3178773) (lf 3178773))) (node (node (lf 14564139159) (lf 774704901304713244) (lf 14564139159) (lf 14564139159)) (node (lf 532543) (lf 1026940568519524438) (lf 532543) (lf 532543)) (node (lf 107598678076773038304280644) (lf 8190984947447971807240) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162439) (lf 8781559987581718446100) (lf 3162439) (lf 3162439))) (node (node (lf 4228112407) (lf 9150638988642703196188) (lf 4228112407) (lf 4228112407)) (node (lf 15369543813) (lf 1130491476795719692) (lf 15369543813) (lf 15369543813)) (node (lf 7315742765) (lf 6494019600652427411464) (lf 7315742765) (lf 7315742765)) (node (lf 3449251) (lf 7453277323980437848090) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 116557292929076) (lf 7969786166841337839658) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1026937269984591924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117112149942421) (lf 134702523744288) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 8781343810401557757964) (lf 893021) (lf 893021))) (node (node (lf 1812111379) (lf 136348770959432) (lf 8560262132181328658494) (lf 1812111379)) (node (lf 12282388643) (lf 8486457142587358347328) (lf 12282388643) (lf 12282388643)) (node (lf 6376087639) (lf 1130512370872401982) (lf 6376087639) (lf 6376087639)) (node (lf 3391773) (lf 7231817312605183361044) (lf 3391773) (lf 3391773))) (node (node (lf 972878685320413320) (lf 981870486713958428) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1581121) (lf 9150621013826612281444) (lf 1581121) (lf 1581121)) (node (lf 131407277777095) (lf 5682272789415183171592) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391829) (lf 828753600967917590) (lf 3391829) (lf 3391829))) (node (node (lf 4362346527) (lf 8412535047308448284716) (lf 4362346527) (lf 4362346527)) (node (lf 126457193447558) (lf 1130534357749841932) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958065) (lf 882806691161735176) (lf 1958065) (lf 1958065)) (node (lf 3441023) (lf 7010510433512864399392) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1630343) (lf 136347495333899) (lf 999900284157935664) (lf 1630343)) (node (lf 103915460059277) (lf 1053968763756265524) (lf 103915460059277) (lf 103915460059277)) (node (lf 103367511405016791359471638) (lf 138001058676774) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162371) (lf 7453232280287582666764) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122309) (lf 125353654517846) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091735) (lf 116554004594760) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376071201) (lf 1130514570432561222) (lf 6376071201) (lf 6376071201)) (node (lf 3326251) (lf 7305658332095684329492) (lf 3326251) (lf 3326251))) (node (node (lf 15944730714125) (lf 8043645193033766928412) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194305118368) (lf 1130485978969063432) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8121032807) (lf 6272586614173472079880) (lf 8121032807) (lf 8121032807)) (node (lf 3440993) (lf 891813891356016662) (lf 3440993) (lf 3440993))) (node (node (lf 6644097059) (lf 1053936877918814252) (lf 6644097059) (lf 6644097059)) (node (lf 12101532535098123534344) (lf 1130488178931875862) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2023651) (lf 7969876220142187741192) (lf 2023651) (lf 2023651)) (node (lf 954848891969896476) (lf 8191246169420499304480) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 286739) (lf 1116978478823964700) (lf 999900283486847014) (lf 286739)) (node (lf 6912663591) (lf 9150620983040286703660) (lf 6912663591) (lf 6912663591)) (node (lf 120959836651660) (lf 1130531059885998102) (lf 120959836651660) (lf 120959836651660)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652997285959254020) (lf 954868683179196480) (lf 999903583229689918) (lf 9887652997285959254020)) (node (lf 12819243183) (lf 8412670160794827784246) (lf 12819243183) (lf 12819243183)) (node (lf 52232909905947) (lf 1103509463463952426) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 7305766414088694906892) (lf 3326217) (lf 3326217))) (node (node (lf 12282159251) (lf 1035953267949748324) (lf 12282159251) (lf 12282159251)) (node (lf 172627486720042) (lf 981901273039814740) (lf 172627486720042) (lf 172627486720042)) (node (lf 15772442819) (lf 5534653800828964536328) (lf 15772442819) (lf 15772442819)) (node (lf 3522875) (lf 1044936278552674324) (lf 3522875) (lf 3522875))) (node (node (lf 8117414157133615939732) (lf 1035913683047989276) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235375299) (lf 1103500665089097736) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 8781370829800298774536) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309935) (lf 7453205266386399789082) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597587) (lf 1053936879865249836) (lf 8560181054193896308774) (lf 1597587)) (node (lf 7046750217) (lf 1035933474257109044) (lf 7046750217) (lf 7046750217)) (node (lf 14295916691) (lf 1130514567479771162) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988130267224) (lf 8781325796003048243212) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302663) (lf 9060401224) (lf 1071975470918910040) (lf 1302663)) (node (lf 12953460911) (lf 9150620988537844842550) (lf 12953460911) (lf 12953460911)) (node (lf 6241869909) (lf 138001998348358) (lf 6241869909) (lf 6241869909)) (node (lf 3162391) (lf 8781623033578455236620) (lf 3162391) (lf 3162391))) (node (node (lf 12416360585) (lf 7822194192156302082076) (lf 12416360585) (lf 12416360585)) (node (lf 4228309023) (lf 1035953265466703958) (lf 4228309023) (lf 4228309023)) (node (lf 134155788370116) (lf 5682263782215928414216) (lf 134155788370116) (lf 134155788370116)) (node (lf 3293511) (lf 8781695095570539806740) (lf 3293511) (lf 3293511))) (node (node (lf 10805829783) (lf 954857684640104492) (lf 10805829783) (lf 10805829783)) (node (lf 47833655337027) (lf 134702523580428) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449960551) (lf 7453250292487068925960) (lf 7449960551) (lf 7449960551)) (node (lf 3187075) (lf 1044936278955327514) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 119855827861556) (lf 1044936280029069354) (lf 13221568645)) (node (lf 1417261) (lf 119852807929908) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 1130511269347491872) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 7010483400919983849484) (lf 2007261) (lf 2007261))) (node (node (lf 10134659219) (lf 981901273039798283) (lf 8191327254005001420868) (lf 10134659219)) (node (lf 1387172460461703188) (lf 1026926274868330560) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 778319) (lf 1130525565012131902) (lf 778319) (lf 778319)) (node (lf 3178785) (lf 6272613642368306118676) (lf 3178785) (lf 3178785))) (node (node (lf 6107127827) (lf 1116978477548339228) (lf 6107127827) (lf 6107127827)) (node (lf 175926222913568) (lf 137998776573974) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941351) (lf 6493929528659879837704) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539285) (lf 7453232285785140805654) (lf 3539285) (lf 3539285))) (node (node (lf 4362346513) (lf 7822284272944942678060) (lf 4362346513) (lf 4362346513)) (node (lf 48933166964805) (lf 1103473178103300116) (lf 48933166964805) (lf 48933166964805)) (node (lf 974931) (lf 999900281473581064) (lf 974931) (lf 974931)) (node (lf 85771235328007) (lf 8560036935707285307424) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 9195012228) (lf 100064886849590) (lf 7969849220534656024624) (lf 9195012228)) (node (lf 846773498580123788) (lf 7822284278442500816950) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48934106603593) (lf 1103490771497566246) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 828755799320117260) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 128649974693899) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 1053958868151468104) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520355475488) (lf 1130531063107223622) (lf 193520355475488) (lf 193520355475488)) (node (lf 3375413) (lf 8781397857995132813332) (lf 3375413) (lf 3375413))) (node (node (lf 10478164980977407000588) (lf 9150449837458353291292) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 1130491476527284232) (lf 1597507) (lf 1597507)) (node (lf 7047258185) (lf 7231817306008113594376) (lf 7047258185) (lf 7047258185)) (node (lf 3375461) (lf 7305766419586253045782) (lf 3375461) (lf 3375461))) (node (node (lf 15235080355) (lf 8412670155297269645356) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 1130496975025029142) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056403) (lf 7969885227341442498568) (lf 2056403) (lf 2056403)) (node (lf 85767678558219) (lf 6494019617145101828134) (lf 85767678558219) (lf 85767678558219))))) (node (node (node (node (lf 1138821) (lf 819749699509993516) (lf 7453340380972290916390) (lf 1138821)) (node (lf 127005875298467) (lf 954863182198259764) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 1130491477735243802) (lf 6375989319) (lf 6375989319)) (node (lf 974903) (lf 7010429357724455305228) (lf 974903) (lf 974903))) (node (node (lf 774704907278172292) (lf 981890280943468608) (lf 972885284000301124) (lf 774704907278172292)) (node (lf 16040452267) (lf 981884780365398070) (lf 16040452267) (lf 16040452267)) (node (lf 12765570287955625000986) (lf 1130507971886301232) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260685) (lf 8781505939988143390732) (lf 3260685) (lf 3260685))) (node (node (lf 10134659209) (lf 1053968763756265483) (lf 10134659209) (lf 10134659209)) (node (lf 12953559213) (lf 8412697198885266473044) (lf 12953559213) (lf 12953559213)) (node (lf 57731139264581) (lf 6272523563778688778248) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440961) (lf 7305793440084505690132) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 8486484144393913319452) (lf 1302559) (lf 1302559)) (node (lf 11953868501719538221060) (lf 1103509461182251016) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13355929156955920744490) (lf 7010510420318724866056) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3391859) (lf 828753601236353050) (lf 3391859) (lf 3391859)))) (node (node (node (lf 872488965) (lf 1116987274916986924) (lf 8781559997477323096102) (lf 872488965)) (node (lf 7046832137) (lf 5771952180) (lf 7046832137) (lf 7046832137)) (node (lf 51132995625029) (lf 1130525562596212762) (lf 51132995625029) (lf 51132995625029)) (node (lf 136904835801273) (lf 6493947545257412608012) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1140957193) (lf 125351037042699) (lf 7305793463174249873470) (lf 1140957193)) (node (lf 434227) (lf 981890277923422272) (lf 434227) (lf 434227)) (node (lf 6241820701) (lf 138003206307928) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 6124994653782087483412) (lf 3326231) (lf 3326231))) (node (node (lf 14563942537) (lf 8486276978811053899804) (lf 14563942537) (lf 14563942537)) (node (lf 106115691372719) (lf 1117019159478976598) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029942616103) (lf 828743704423596040) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 7231817313704694988822) (lf 3162443) (lf 3162443))) (node (node (lf 12819095707) (lf 1035922479140732972) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 1103490769752735756) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927727) (lf 7010555456314998652936) (lf 7449927727) (lf 7449927727)) (node (lf 3416479) (lf 7305793443383040573466) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 125353654517812) (lf 7969885246033140170794) (lf 1105927)) (node (lf 3020251149) (lf 136347495612468) (lf 3020251149) (lf 3020251149)) (node (lf 52232775720983) (lf 1130522264463933472) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986864223) (lf 7969714092754625363980) (lf 7986864223) (lf 7986864223))) (node (node (lf 10403111059) (lf 1053958870366240852) (lf 8191327255104513048646) (lf 10403111059)) (node (lf 65424633159703) (lf 8412697187890150195264) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087631) (lf 1103490773510832196) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 7231844334202947633172) (lf 3227943) (lf 3227943))) (node (node (lf 711654513434574986) (lf 819740899860201500) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691389105) (lf 138000118751274) (lf 106115691389105) (lf 106115691389105)) (node (lf 8781695141208057757862) (lf 7305586267904576503816) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359067) (lf 828755799991205910) (lf 3359067) (lf 3359067))) (node (node (lf 12953329823) (lf 8486367059599694495788) (lf 12953329823) (lf 12953329823)) (node (lf 48933166964745) (lf 138001058529300) (lf 48933166964745) (lf 48933166964745)) (node (lf 679987) (lf 7305766411889671651336) (lf 679987) (lf 679987)) (node (lf 774704907143184412) (lf 7969786161343779700768) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 352267) (lf 100064886964278) (lf 7969876242132420296752) (lf 352267)) (node (lf 3288719403) (lf 8486367065097252634678) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882121) (lf 1103500667102363686) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293443) (lf 7969759128750899150860) (lf 3293443) (lf 3293443))) (node (node (lf 14295474325) (lf 136348770959446) (lf 14295474325) (lf 14295474325)) (node (lf 9076626847213796245654) (lf 126450683002952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 1130525565817438282) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 8560054943508725055508) (lf 3506485) (lf 3506485))) (node (node (lf 103914654638235) (lf 1026906483658915868) (lf 103914654638235) (lf 103914654638235)) (node (lf 5033746499) (lf 1130496974085505032) (lf 5033746499) (lf 5033746499)) (node (lf 16712016103) (lf 8191047997842755108872) (lf 16712016103) (lf 16712016103)) (node (lf 3506533) (lf 7453367393773962166294) (lf 3506533) (lf 3506533))) (node (node (lf 434211) (lf 981879282807259180) (lf 434211) (lf 434211)) (node (lf 14698504387) (lf 138001058545686) (lf 14698504387) (lf 14698504387)) (node (lf 1728691) (lf 7969903241739952013320) (lf 1728691) (lf 1728691)) (node (lf 981870490002604060) (lf 828759099599880230) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 286725) (lf 1035913685262712860) (lf 7969786164642314584102) (lf 286725)) (node (lf 434181) (lf 8412697176895033917484) (lf 434181) (lf 434181)) (node (lf 1810635) (lf 1103490770423824406) (lf 1810635) (lf 1810635)) (node (lf 958517) (lf 8560262102494514708488) (lf 958517) (lf 958517))) (node (node (lf 1663115) (lf 1035927979182309430) (lf 8191327243009885143088) (lf 1663115)) (node (lf 4228243499) (lf 981884780365283382) (lf 4228243499) (lf 4228243499)) (node (lf 16711885013) (lf 138001058709546) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 7305703363693911605260) (lf 3514795) (lf 3514795))) (node (node (lf 47832446984211) (lf 1035947770391609434) (lf 47832446984211) (lf 47832446984211)) (node (lf 16711622839) (lf 1053962166686400584) (lf 16711622839) (lf 16711622839)) (node (lf 15504023779) (lf 1103509466550960216) (lf 15504023779) (lf 15504023779)) (node (lf 3473719) (lf 8560081965106489327636) (lf 3473719) (lf 3473719))) (node (node (lf 121506572230797) (lf 8043735265026314502172) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 1103489669972656136) (lf 13356277955) (lf 13356277955)) (node (lf 61030211084363) (lf 7010483398720960593928) (lf 61030211084363) (lf 61030211084363)) (node (lf 3441003) (lf 8560262110191096102934) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1204359) (lf 94563771711499) (lf 7453367402570055188518) (lf 1204359)) (node (lf 1035927981531652230) (lf 1053942375476805684) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107603027) (lf 1130500273828397082) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 8191020978444014092300) (lf 16712130743) (lf 16712130743))) (node (node (lf 385035) (lf 1035933476740448320) (lf 999907981276201030) (lf 385035)) (node (lf 4362477615) (lf 8412697182392592056374) (lf 4362477615) (lf 4362477615)) (node (lf 9224371956933029675210) (lf 1130522265537675312) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260687) (lf 8191246158425383026700) (lf 3260687) (lf 3260687))) (node (node (lf 14563942551) (lf 1117021359509012586) (lf 14563942551) (lf 14563942551)) (node (lf 4362592311) (lf 9150611997831264501844) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 7305541231908302716936) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 8191246162823429537812) (lf 3195205) (lf 3195205))) (node (node (lf 2080595991) (lf 9150611967044938924060) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 1130485979237498892) (lf 125908377182403) (lf 125908377182403)) (node (lf 1126030764498567338) (lf 8191102041038283653128) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3375481) (lf 828755800259641370) (lf 3375481) (lf 3375481)))) (node (node (node (lf 106501) (lf 105562444922932) (lf 8781695105466144456742) (lf 106501)) (node (lf 129204361732267) (lf 136347495497780) (lf 129204361732267) (lf 129204361732267)) (node (lf 102762974726246480931749908) (lf 1130494776672829472) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1121530463204868280) (lf 7453178237092054122508) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 3288604689) (lf 128651921014856) (lf 8560181067388035842110) (lf 3288604689)) (node (lf 3691405331) (lf 954868679890862144) (lf 3691405331) (lf 3691405331)) (node (lf 14832803997) (lf 138004682702958) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 6493947549655459119124) (lf 3293467) (lf 3293467))) (node (node (lf 972878685320429716) (lf 85766739230748) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105565935485086) (lf 8634112174264247173210) (lf 105565935485086) (lf 105565935485086)) (node (lf 108203214782563847118798886) (lf 8191020976244990836744) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342667) (lf 8191075027137100775446) (lf 3342667) (lf 3342667))) (node (node (lf 8191210140627843104918) (lf 7822239236948668891180) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768226848774) (lf 1130525561656688652) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407344877742) (lf 8560081958509419560968) (lf 131407344877742) (lf 131407344877742)) (node (lf 3359103) (lf 8781650062872800903194) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122439) (lf 128651921014836) (lf 891813893100847152) (lf 1122439)) (node (lf 7315234829) (lf 1035953265466703924) (lf 7315234829) (lf 7315234829)) (node (lf 65426780905495) (lf 1130496976098770982) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640652350) (lf 7010510422517748121612) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 29139004465171) (lf 119852807929867) (lf 8560289168072744091736) (lf 29139004465171)) (node (lf 11437512784544503480342) (lf 9150611986836148224064) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14967062686) (lf 1103509465208782916) (lf 14967062686) (lf 14967062686)) (node (lf 3244331) (lf 6494001592850987663380) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 864776895194464284) (lf 1286173) (lf 1286173)) (node (lf 106115557105825) (lf 1103463281693196296) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273498697) (lf 8781325793804024987656) (lf 57731273498697) (lf 57731273498697)) (node (lf 3318163) (lf 7969786155846221561878) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 981879282807144492) (lf 352291) (lf 352291)) (node (lf 57730333745161) (lf 1103509461987557396) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007251) (lf 8781505937789120135176) (lf 2007251) (lf 2007251)) (node (lf 819740903416971292) (lf 7453340377673756033056) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 155659) (lf 1116978477548142599) (lf 891813892429758502) (lf 155659)) (node (lf 1368103) (lf 8486529189186280128556) (lf 1368103) (lf 1368103)) (node (lf 1613965) (lf 1103503964563554326) (lf 1613965) (lf 1613965)) (node (lf 2023543) (lf 5534689831825006821388) (lf 2023543) (lf 2023543))) (node (node (lf 9887580933094851559428) (lf 1116992772206690358) (lf 891817192172601406) (lf 9887580933094851559428)) (node (lf 7449600047) (lf 1116992771199664182) (lf 7449600047) (lf 7449600047)) (node (lf 51133398278171) (lf 1130514568553513002) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211529) (lf 909828289194442764) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044239291965446) (lf 1117012563684425818) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228276251) (lf 1117018059967332424) (lf 4228276251) (lf 4228276251)) (node (lf 15772475619) (lf 1103512766159634536) (lf 15772475619) (lf 15772475619)) (node (lf 3440955) (lf 891813891221798932) (lf 3440955) (lf 3440955))) (node (node (lf 121506572181645) (lf 9150539909450900865052) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624729795) (lf 1103492968507588616) (lf 13624729795) (lf 13624729795)) (node (lf 59930564976683) (lf 7969714090555602108424) (lf 59930564976683) (lf 59930564976683)) (node (lf 3309933) (lf 7010483408616565243930) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1335435) (lf 1026915279751708679) (lf 7453376409769309945894) (lf 1335435)) (node (lf 860199) (lf 105558888153140) (lf 860199) (lf 860199)) (node (lf 102157552558725185994768402) (lf 1103489671180615706) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872496543863466164312) (lf 7010438364923710062604) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 81605370723245044590002182) (lf 1116998268757737483) (lf 1044946176573243466) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 8634103147273783115830) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956382669815962) (lf 138001461477438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195157) (lf 8781559983183671934988) (lf 3195157) (lf 3195157))) (node (node (lf 10805747849) (lf 6715389547731715719196) (lf 10805747849) (lf 10805747849)) (node (lf 35738356211759) (lf 1035947767908483158) (lf 35738356211759) (lf 35738356211759)) (node (lf 128108474425541) (lf 8559919828922833928200) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211591) (lf 8191327227616722354196) (lf 3211591) (lf 3211591))) (node (node (lf 6375596055) (lf 819749693805723692) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 1130494775330652172) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693613) (lf 828755799051681800) (lf 7315693613) (lf 7315693613)) (node (lf 3473785) (lf 855785094605422618) (lf 3473785) (lf 3473785)))) (node (node (node (lf 565253) (lf 116553870114827) (lf 855785095679164458) (lf 565253)) (node (lf 1053937981860438154) (lf 1035944469373550644) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311307415701) (lf 138001058627616) (lf 119311307415701) (lf 119311307415701)) (node (lf 208914994790492) (lf 6125039685380314759180) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 5570207763) (lf 116557292945492) (lf 8560289153779092930622) (lf 5570207763)) (node (lf 12282388627) (lf 8634031095177303195712) (lf 12282388627) (lf 12282388627)) (node (lf 6376087631) (lf 1130514569895690302) (lf 6376087631) (lf 6376087631)) (node (lf 3440925) (lf 7305604288900155785236) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 1026906483658752028) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 9150639028225121796196) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777063) (lf 5903633718300100444168) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 7010510428015306260502) (lf 3424597) (lf 3424597))) (node (node (lf 35736342732817) (lf 8486322023603420708908) (lf 35736342732817) (lf 35736342732817)) (node (lf 126457193447558) (lf 1103466581033435156) (lf 126457193447558) (lf 126457193447558)) (node (lf 1908913) (lf 891813890416492552) (lf 1908913) (lf 1908913)) (node (lf 3473791) (lf 7305658338692754096160) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1122313) (lf 136348770959412) (lf 1044936280431722544) (lf 1122313)) (node (lf 103915728511117) (lf 1117019159478976564) (lf 103915728511117) (lf 103915728511117)) (node (lf 103367511432038939215052822) (lf 1130507971215212582) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3187075) (lf 8191102043237306908684) (lf 3187075) (lf 3187075))) (node (node (lf 10182836931262867980292) (lf 126452897726550) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 981901273039798344) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241853473) (lf 1103500669249847366) (lf 6241853473) (lf 6241853473)) (node (lf 3178801) (lf 7453232284685629177876) (lf 3178801) (lf 3178801))) (node (node (lf 18143888187405) (lf 8412580074508629049372) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194305052832) (lf 1130488177992351752) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047274569) (lf 6493947543058389352456) (lf 7047274569) (lf 7047274569)) (node (lf 3490145) (lf 909828289865531414) (lf 3490145) (lf 3490145))) (node (node (lf 3422904355) (lf 1116987273641525292) (lf 3422904355) (lf 3422904355)) (node (lf 12101532535098123517960) (lf 1130491477466808342) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2023635) (lf 8191237149027105013768) (lf 2023635) (lf 2023635)) (node (lf 954848888546885643) (lf 8560181050895361425440) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 548883) (lf 94561490010123) (lf 1044936279760633894) (lf 548883)) (node (lf 30239724199971) (lf 9150638997438796218412) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302214727) (lf 1103512760656707606) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246853) (lf 954868679756480523) (lf 1044939579503476798) (lf 10537246853)) (node (lf 16040468655) (lf 8486457137089800208438) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 1130531061228175402) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 7453340366678639755276) (lf 3178765) (lf 3178765))) (node (node (lf 12282224791) (lf 1053967666459263076) (lf 12282224791) (lf 12282224791)) (node (lf 172627486720026) (lf 1026937269984608340) (lf 172627486720026) (lf 172627486720026)) (node (lf 15772442787) (lf 5682227753418909384712) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 1071957876316946452) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 1053928081825906716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 1130522262853320712) (lf 1613893) (lf 1613893)) (node (lf 13355938164705535475786) (lf 6272640657369000624136) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3342703) (lf 7969714100451206758426) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597603) (lf 1053936880133685292) (lf 7969903258232626429990) (lf 1597603)) (node (lf 401417) (lf 1053947873035026484) (lf 401417) (lf 401417)) (node (lf 14698569923) (lf 1103500666297057306) (lf 14698569923) (lf 14698569923)) (node (lf 136905775456473) (lf 5903651734897633214476) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1433735) (lf 119855827861576) (lf 1044957171689521246) (lf 1433735)) (node (lf 12953460909) (lf 9150639002936354357302) (lf 12953460909) (lf 12953460909)) (node (lf 6241869853) (lf 134703731900490) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 8781650055176219508748) (lf 3211543) (lf 3211543))) (node (node (lf 14563844233) (lf 774704903586414620) (lf 14563844233) (lf 14563844233)) (node (lf 516151) (lf 1053967664244621398) (lf 516151) (lf 516151)) (node (lf 134155989721284) (lf 5903624711100845686792) (lf 134155989721284) (lf 134155989721284)) (node (lf 3342663) (lf 5903651740395191353366) (lf 3342663) (lf 3342663))) (node (node (lf 12819112095) (lf 94563771777068) (lf 12819112095) (lf 12819112095)) (node (lf 56629748359235) (lf 138001058463756) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449960527) (lf 7969759126551875895304) (lf 7449960527) (lf 7449960527)) (node (lf 3219847) (lf 7305766421785276301338) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 119852807651339) (lf 1071957877793341482) (lf 10000375941)) (node (lf 3288703019) (lf 125351037157428) (lf 3288703019) (lf 3288703019)) (node (lf 9003002017000365523092) (lf 1130512368859136032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 7231844329804901122060) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 1026937272601968724) (lf 8560262135479863541828) (lf 10403094675)) (node (lf 1499191) (lf 1035933474257289280) (lf 1499191) (lf 1499191)) (node (lf 778271) (lf 1103509464806129726) (lf 778271) (lf 778271)) (node (lf 3211553) (lf 6493974571253223391252) (lf 3211553) (lf 3211553))) (node (node (lf 85232590831888008332066826) (lf 7084369465202851627036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691421881) (lf 137999045009434) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143297191) (lf 828744803935240200) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359063) (lf 7969741119849947774998) (lf 3359063) (lf 3359063))) (node (node (lf 10625612834976808796176) (lf 864785692227010604) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259987013) (lf 1130494775867523092) (lf 57729259987013) (lf 57729259987013)) (node (lf 974899) (lf 1044936277747367944) (lf 974899) (lf 974899)) (node (lf 85770966892555) (lf 7453250305681208459296) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1138699) (lf 954863185621057590) (lf 8560145030894435418160) (lf 1138699)) (node (lf 103365704237196) (lf 864791189785149494) (lf 103365704237196) (lf 103365704237196)) (node (lf 66526426882133) (lf 1130512369261789222) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 7010528436916257636364) (lf 3252619) (lf 3252619))) (node (node (lf 14295408787) (lf 128652189450326) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 1117009263874179144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520355442720) (lf 1130534361642156102) (lf 193520355442720) (lf 193520355442720)) (node (lf 3391797) (lf 6494019607249497178132) (lf 3391797) (lf 3391797))) (node (node (lf 10478164982626875768844) (lf 954848888547246108) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4765294659) (lf 747672312786239496) (lf 4765294659) (lf 4765294659)) (node (lf 8121032777) (lf 7305604282303086018568) (lf 8121032777) (lf 8121032777)) (node (lf 3391845) (lf 7969849206241004863510) (lf 3391845) (lf 3391845))) (node (node (lf 12013887651) (lf 8486457131592242069548) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094792527882) (lf 1103478675795738646) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056371) (lf 8191246156226359771144) (lf 2056371) (lf 2056371)) (node (lf 85771235803164) (lf 828755801064947750) (lf 85771235803164) (lf 85771235803164))))) (node (node (node (node (lf 1204357) (lf 864785690750451723) (lf 7969849215037097885734) (lf 1204357)) (node (lf 127005875364007) (lf 100061329932340) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731143) (lf 1103473178505953306) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 7231790286609372577804) (lf 7986798679) (lf 7986798679))) (node (node (lf 253969) (lf 1026926274868150279) (lf 999906881764573252) (lf 253969)) (node (lf 12819226791) (lf 1026920777310191670) (lf 12819226791) (lf 12819226791)) (node (lf 12765570287955624935450) (lf 1130511270421233712) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293453) (lf 7305793435686459179020) (lf 3293453) (lf 3293453))) (node (node (lf 12416376981) (lf 1053968765970890854) (lf 12416376981) (lf 12416376981)) (node (lf 12953559197) (lf 8634058127770183745620) (lf 12953559197) (lf 12953559197)) (node (lf 7047258211) (lf 6493884492663606050824) (lf 7047258211) (lf 7047258211)) (node (lf 3506497) (lf 7969876226739257507860) (lf 3506497) (lf 3506497))) (node (node (lf 2214846491) (lf 8634058096983858167836) (lf 2214846491) (lf 2214846491)) (node (lf 11953940559313576148996) (lf 1130531058946473992) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407411765419) (lf 7231871349203642138632) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424627) (lf 7231871359099246788634) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409359877) (lf 100064618266676) (lf 8191327237512327004198) (lf 1409359877)) (node (lf 1400875) (lf 119852807815220) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 1103509462390210586) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521933528) (lf 828747003226963980) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214731789) (lf 125353654517832) (lf 7969876249829001691198) (lf 2214731789)) (node (lf 3557187619) (lf 1026926274868215872) (lf 3557187619) (lf 3557187619)) (node (lf 14832853205) (lf 134705074077790) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 8191029990041315360788) (lf 3162395) (lf 3162395))) (node (node (lf 14564139169) (lf 8633850931400998748188) (lf 14564139169) (lf 14564139169)) (node (lf 106115691372703) (lf 1117021358502264918) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731273252903) (lf 7231790284410349322248) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 7305604289999667413014) (lf 3195211) (lf 3195211))) (node (node (lf 14966579355) (lf 1053936877918650412) (lf 14966579355) (lf 14966579355)) (node (lf 56630687883331) (lf 1130512367516958732) (lf 56630687883331) (lf 56630687883331)) (node (lf 13503516619794991923246) (lf 7231916385199915925512) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441021) (lf 8191246166121964421146) (lf 3441021) (lf 3441021)))) (node (node (node (lf 73735) (lf 126450682724359) (lf 8191264189316566958122) (lf 73735)) (node (lf 7315234859) (lf 1026940568519524404) (lf 7315234859) (lf 7315234859)) (node (lf 48934106488855) (lf 1130525562998865952) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986864191) (lf 8781370831999322030092) (lf 7986864191) (lf 7986864191))) (node (node (lf 12013756563) (lf 1117009264881107028) (lf 8560262136579375169606) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 8634058116775067467840) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827034) (lf 1130512371275055172) (lf 1827034) (lf 1827034)) (node (lf 3260711) (lf 7305631310497920057364) (lf 3260711) (lf 3260711))) (node (node (lf 8043492070650799079562) (lf 8043600157037493141532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389089) (lf 138003608412254) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076843046387410583718) (lf 7453160220494521352200) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391835) (lf 7453250300183650320406) (lf 3391835) (lf 3391835))) (node (node (lf 12953329821) (lf 8633941012189639344172) (lf 12953329821) (lf 12953329821)) (node (lf 57729259986953) (lf 1130507970007253012) (lf 57729259986953) (lf 57729259986953)) (node (lf 13651122103079349665842) (lf 7453340364479616499720) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 85770967089180) (lf 855785095008075808) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 614411) (lf 981884783653765174) (lf 7969885249331675054128) (lf 614411)) (node (lf 3288719399) (lf 8633941017687197483062) (lf 3288719399) (lf 3288719399)) (node (lf 5973385289) (lf 1130525563401519142) (lf 5973385289) (lf 5973385289)) (node (lf 3318163) (lf 8191120057635816423436) (lf 3318163) (lf 3318163))) (node (node (lf 14295408773) (lf 1026940570868416602) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 128649974693960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181475939) (lf 1103509465611436106) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 828759098391920660) (lf 3522869) (lf 3522869))) (node (node (lf 121506840682651) (lf 1035913683047874588) (lf 121506840682651) (lf 121506840682651)) (node (lf 5570617411) (lf 1130500272620437512) (lf 5570617411) (lf 5570617411)) (node (lf 16712016101) (lf 6125039683181291503624) (lf 16712016101) (lf 16712016101)) (node (lf 3359079) (lf 8560172038198548529174) (lf 3359079) (lf 3359079))) (node (node (lf 827427) (lf 1026915279752052780) (lf 827427) (lf 827427)) (node (lf 15772246211) (lf 1103486372377247766) (lf 15772246211) (lf 15772246211)) (node (lf 9224480056518695862450) (lf 8191264170624869285896) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1026906483658555399) (lf 7010555472807673069606) (lf 1026906483658555399) (lf 1026906483658555399)))))) (node (node (node (node (node (lf 548869) (lf 1035913683047514123) (lf 8560081975002093977638) (lf 548869)) (node (lf 827445) (lf 8486484153190006341676) (lf 827445) (lf 827445)) (node (lf 1663117) (lf 1130512368188047382) (lf 1663117) (lf 1663117)) (node (lf 2040053) (lf 8781623031379431981064) (lf 2040053) (lf 2040053))) (node (node (lf 1155085) (lf 1053942375476805639) (lf 8560262124484747264048) (lf 1155085)) (node (lf 7449468971) (lf 1026920777310076982) (lf 7449468971) (lf 7449468971)) (node (lf 16644776148) (lf 1130507971483648042) (lf 16644776148) (lf 16644776148)) (node (lf 3547567) (lf 7453277316283856453644) (lf 3547567) (lf 3547567))) (node (node (lf 10256632915856606773254) (lf 1053962168901124186) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 1117012562409111624) (lf 16711688377) (lf 16711688377)) (node (lf 15772459235) (lf 1130534362850115672) (lf 15772459235) (lf 15772459235)) (node (lf 3522871) (lf 8781442893991406600212) (lf 3522871) (lf 3522871))) (node (node (lf 103914654638229) (lf 8412670146501176623132) (lf 103914654638229) (lf 103914654638229)) (node (lf 13624713411) (lf 1130511267736879112) (lf 13624713411) (lf 13624713411)) (node (lf 61030211084331) (lf 7231844327605877866504) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457387) (lf 6125039693076896153626) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335431) (lf 94567328825388) (lf 7969876236634862157862) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1116992771199516724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107619411) (lf 134702523695130) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 8559955859918876213260) (lf 16577781943) (lf 16577781943))) (node (node (lf 647179) (lf 1053947874981527616) (lf 1044943977549987910) (lf 647179)) (node (lf 4362477613) (lf 8486484158687564480566) (lf 4362477613) (lf 4362477613)) (node (lf 9224371956933029675162) (lf 1130525564072607792) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293455) (lf 8560181039900245147660) (lf 3293455) (lf 3293455))) (node (node (lf 12416376969) (lf 1117021358502264843) (lf 12416376969) (lf 12416376969)) (node (lf 4362592303) (lf 9150621005030519259220) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 7453115184498247565320) (lf 7047258181) (lf 7047258181)) (node (lf 3260741) (lf 8560181044298291658772) (lf 3260741) (lf 3260741))) (node (node (lf 4228112411) (lf 8634112140179386712092) (lf 4228112411) (lf 4228112411)) (node (lf 15369674949) (lf 1103466580496564236) (lf 15369674949) (lf 15369674949)) (node (lf 1126029114627145898) (lf 8560036922513145774088) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3408249) (lf 7010528444612839030810) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630618117) (lf 9060286516) (lf 828759099868315690) (lf 4630618117)) (node (lf 129204227498147) (lf 116554004594740) (lf 129204227498147) (lf 129204227498147)) (node (lf 102762974726248130400518164) (lf 1130496975696117792) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056427) (lf 7969687071156861091852) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 136348502523976) (lf 8781541996272953114686) (lf 1204243)) (node (lf 417827) (lf 8043735284817523802176) (lf 417827) (lf 417827)) (node (lf 1810589) (lf 1103489673596534846) (lf 1810589) (lf 1810589)) (node (lf 3326235) (lf 828747003763834900) (lf 3326235) (lf 3326235))) (node (node (lf 972878684649324680) (lf 954848888547082268) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 864796144030826654) (lf 9150621008329054142554) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 108203214755541699262988326) (lf 8559955857719852957704) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277139) (lf 8560009908611962896406) (lf 3277139) (lf 3277139))) (node (node (lf 1318945) (lf 819749695953223724) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1103509461450686476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958121) (lf 8781442887394336833544) (lf 1958121) (lf 1958121)) (node (lf 3383707) (lf 6494001599448057430048) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 128652189450292) (lf 909828291610361904) (lf 1237127)) (node (lf 103915728511147) (lf 1053967664244621364) (lf 103915728511147) (lf 103915728511147)) (node (lf 103367511432038939215151174) (lf 1130500274633703462) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640521278) (lf 7231871351402665394188) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 46732801122323) (lf 119856096297046) (lf 8781695132953935151192) (lf 46732801122323)) (node (lf 101717107957927) (lf 9150620994035402981440) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376104025) (lf 1103512763743715396) (lf 6376104025) (lf 6376104025)) (node (lf 3260715) (lf 828753600833699860) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236565) (lf 7822284264148849655836) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 1130484879457419272) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047274597) (lf 5903651732698609958920) (lf 7047274597) (lf 7047274597)) (node (lf 3375457) (lf 8191147084731138834454) (lf 3375457) (lf 3375457))) (node (node (lf 2886000675) (lf 1026915279751938092) (lf 2886000675) (lf 2886000675)) (node (lf 12101532535098123534404) (lf 1130534358286712852) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2007219) (lf 7305793433487435923464) (lf 2007219) (lf 2007219)) (node (lf 864776894657298443) (lf 7969849211738563002400) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 286731) (lf 1116978478555529244) (lf 909828290939273254) (lf 286731)) (node (lf 3691307043) (lf 8634103141776224976940) (lf 3691307043) (lf 3691307043)) (node (lf 1810573) (lf 1130525562327777302) (lf 1810573) (lf 1810573)) (node (lf 991351) (lf 5682263784414951669772) (lf 991351) (lf 991351))) (node (node (lf 9887652990688889487364) (lf 1116992772475125814) (lf 909831590682116158) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 954863182332723254) (lf 11879702699) (lf 11879702699)) (node (lf 51133398212635) (lf 1103500667370799146) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 1044936278015803404) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 1035953267681312868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228210715) (lf 1117019159478976584) (lf 4228210715) (lf 4228210715)) (node (lf 15504007363) (lf 1130534363923857512) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 909828289731313684) (lf 3473723) (lf 3473723))) (node (node (lf 6936696433977169445004) (lf 981870486714236956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161600707) (lf 1130514566271811592) (lf 14161600707) (lf 14161600707)) (node (lf 61030076801099) (lf 8191075019440519381000) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342701) (lf 7231844337501482516506) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1597579) (lf 1035922481355735084) (lf 7969885243834116915238) (lf 1597579)) (node (lf 3288653833) (lf 981890277923356724) (lf 3288653833) (lf 3288653833)) (node (lf 14698586323) (lf 1130511268944838682) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583272) (lf 7231799293808627335180) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302667) (lf 1116998270033264704) (lf 999917876880851032) (lf 1302667)) (node (lf 106114751783085) (lf 9150611981338590085174) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810525) (lf 134703329247300) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 8191327223218675843084) (lf 3227925) (lf 3227925))) (node (node (lf 12416458901) (lf 7084324429206577840156) (lf 12416458901) (lf 12416458901)) (node (lf 4362592311) (lf 1053962166686400598) (lf 4362592311) (lf 4362592311)) (node (lf 1099005867797004484) (lf 8781280757807751200776) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3227975) (lf 8560262109091584475156) (lf 3227975) (lf 3227975))) (node (node (lf 6375858207) (lf 864785690750517292) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276495052932) (lf 1130496974353940492) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639370194860933164) (lf 7010528434717234380808) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3506553) (lf 909828290133966874) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9463472261) (lf 9060401204) (lf 909828291207708714) (lf 9463472261)) (node (lf 1053936882281627786) (lf 1053958868151468084) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9003002018649834406084) (lf 1103486373048336416) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056413) (lf 6272613637970259607564) (lf 2056413) (lf 2056413))) (node (node (lf 1812127763) (lf 116554004594699) (lf 8781695118660283990078) (lf 1812127763)) (node (lf 100067571941522) (lf 9150539929242110165056) (lf 100067571941522) (lf 100067571941522)) (node (lf 778331) (lf 1103500668712976446) (lf 778331) (lf 778331)) (node (lf 3490077) (lf 7453178241490100633620) (lf 3490077) (lf 3490077))) (node (node (lf 1946378259) (lf 1035913683047710748) (lf 1946378259) (lf 1946378259)) (node (lf 175926223028272) (lf 9150639029324633423974) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608413863) (lf 6124994647185017716744) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473749) (lf 7231871356900223533078) (lf 3473749) (lf 3473749))) (node (node (lf 2214830097) (lf 8633895976193365557292) (lf 2214830097) (lf 2214830097)) (node (lf 15436669062) (lf 1130488178797658132) (lf 15436669062) (lf 15436669062)) (node (lf 15973810352) (lf 909828288926007304) (lf 15973810352) (lf 15973810352)) (node (lf 3506559) (lf 7453232291282698944544) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4899086345) (lf 864791188308672523) (lf 1071957878195994672) (lf 4899086345)) (node (lf 103365905588394) (lf 1117021358502264884) (lf 103365905588394) (lf 103365905588394)) (node (lf 1777753) (lf 1103489671985922086) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 8560036924712169029644) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046450943836164) (lf 126450683002891) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841255) (lf 1026937269984591944) (lf 105015642841255) (lf 105015642841255)) (node (lf 193520355475544) (lf 1130525565549002822) (lf 193520355475544) (lf 193520355475544)) (node (lf 3211569) (lf 8191102047635353419796) (lf 3211569) (lf 3211569))) (node (node (lf 10478164982626875818004) (lf 8486367050803601473564) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 869299194036617376) (lf 720650715021967368) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500738633) (lf 828747002958528520) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 999900282413105174) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 954857684774584364) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1103473178237517846) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 8781532959386884407304) (lf 2023603) (lf 2023603)) (node (lf 954848892238331932) (lf 8191327234213792120864) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328546860) (lf 1071957877524906022) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 864791188308672564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 1130534358420930582) (lf 6375989323) (lf 6375989323)) (node (lf 974951) (lf 6493920523659648335884) (lf 974951) (lf 974951))) (node (node (lf 11610988677) (lf 105562176667712) (lf 1071961177267748926) (lf 11610988677)) (node (lf 11745452199) (lf 8634031089679745056822) (lf 11745452199) (lf 11745452199)) (node (lf 50033349713947) (lf 1130534359763107882) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 8191210129628363997196) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 1117018059967332363) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 172627486654490) (lf 1035944469373567060) (lf 172627486654490) (lf 172627486654490)) (node (lf 1876069) (lf 5903588682303826657288) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 7453340371076686266388) (lf 3375425) (lf 3375425))) (node (node (lf 8117414155484147122316) (lf 1116978477548617756) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734143692867) (lf 1103503963624030216) (lf 46734143692867) (lf 46734143692867)) (node (lf 13355938164705535475754) (lf 6494001586253917896712) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3482023) (lf 6272640667264605274138) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 1116987274648551468) (lf 8191264187117543702566) (lf 7158066364012550996100)) (node (lf 860209) (lf 1116998268757737524) (lf 860209) (lf 860209)) (node (lf 14698569875) (lf 1130522264061280282) (lf 14698569875) (lf 14698569875)) (node (lf 136905775456441) (lf 6125012663782550487052) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433759) (lf 119852807815179) (lf 1071978769453793374) (lf 1433759)) (node (lf 105564995961004) (lf 954868679756546112) (lf 105564995961004) (lf 105564995961004)) (node (lf 761941) (lf 138002266783818) (lf 761941) (lf 761941)) (node (lf 3227927) (lf 8781695091172493295628) (lf 3227927) (lf 3227927))) (node (node (lf 14564139157) (lf 8043555121041219354652) (lf 14564139157) (lf 14564139157)) (node (lf 516143) (lf 1117018059967332438) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 6124985639985762959368) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 6272586621870053474326) (lf 3457353) (lf 3457353))) (node (node (lf 14966595743) (lf 981879282806980652) (lf 14966595743) (lf 14966595743)) (node (lf 47834058006599) (lf 1130507969470382092) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960495) (lf 8191120055436793167880) (lf 7449960495) (lf 7449960495)) (node (lf 3375485) (lf 7453340374375221149722) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221601413) (lf 119856096297012) (lf 7453340383171314171946) (lf 13221601413)) (node (lf 26941055131661) (lf 126450683002932) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834291348) (lf 1130514567882424352) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1810621) (lf 7305631306099873546252) (lf 1810621) (lf 1810621))) (node (node (lf 12013707411) (lf 1035944471588290644) (lf 8781695121958818873412) (lf 12013707411)) (node (lf 30239992635415) (lf 1053947873035206720) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909938767) (lf 1130531062570352702) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 828750302298767380) (lf 3244321) (lf 3244321))) (node (node (lf 120407194837147) (lf 819740898920677404) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691421873) (lf 137999447662624) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266394310) (lf 7010438362724686807048) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424599) (lf 8191102048734865047574) (lf 3424599) (lf 3424599))) (node (node (lf 10805829789) (lf 8043645201829859950636) (lf 10805829789) (lf 10805829789)) (node (lf 40136939708425) (lf 1130500273425743892) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 1071957875511640072) (lf 811091) (lf 811091)) (node (lf 9060401163) (lf 7305703374689027883040) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 106507) (lf 954863185889493046) (lf 7305793455477668479024) (lf 106507)) (node (lf 103365905588364) (lf 8043645207327418089526) (lf 103365905588364) (lf 103365905588364)) (node (lf 5973401673) (lf 1103492970520854566) (lf 5973401673) (lf 5973401673)) (node (lf 3260675) (lf 7305676342096147333132) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670547) (lf 136348502523990) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 119852807929928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520221224992) (lf 1103500669518282826) (lf 193520221224992) (lf 193520221224992)) (node (lf 3424565) (lf 828755799856988180) (lf 3424565) (lf 3424565))) (node (node (lf 88521223397525) (lf 85767678918684) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 1103473177297993736) (lf 5033730115) (lf 5033730115)) (node (lf 15638257893) (lf 7453178234893030866952) (lf 15638257893) (lf 15638257893)) (node (lf 3424613) (lf 8191210135125922136086) (lf 3424613) (lf 3424613))) (node (node (lf 15235113123) (lf 8634031084182186917932) (lf 15235113123) (lf 15235113123)) (node (lf 12175328519692063694858) (lf 1130500273559961622) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1859795) (lf 8560181037701221892104) (lf 1859795) (lf 1859795)) (node (lf 981870486713761799) (lf 7453250308979743342630) (lf 981870486713761799) (lf 981870486713761799))))) (node (node (node (node (lf 1335429) (lf 94567060275244) (lf 8191210143922015158310) (lf 1335429)) (node (lf 819750800901554310) (lf 981884780365135924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 1130494776270176282) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 7305577262904345001996) (lf 7986798647) (lf 7986798647))) (node (node (lf 385041) (lf 1026926274868150283) (lf 1044942878038360132) (lf 385041)) (node (lf 16040452263) (lf 1035927976699150390) (lf 16040452263) (lf 16040452263)) (node (lf 12765561280206010400794) (lf 1130512369932877872) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162383) (lf 7969876222341210996748) (lf 3162383) (lf 3162383))) (node (node (lf 14563860629) (lf 1117019160485757030) (lf 14563860629) (lf 14563860629)) (node (lf 12684992669) (lf 9150566961834990714964) (lf 12684992669) (lf 12684992669)) (node (lf 59930162520133) (lf 828739306377019400) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522881) (lf 8560172037099036901396) (lf 3522881) (lf 3522881))) (node (node (lf 2214846487) (lf 9150566931048665137180) (lf 2214846487) (lf 2214846487)) (node (lf 11953940565910645915652) (lf 1103512759717183496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 129207851638955) (lf 7305658325498614562824) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473779) (lf 7453232287984164061210) (lf 3473779) (lf 3473779)))) (node (node (node (lf 73733) (lf 100059182432267) (lf 8560262118987189125158) (lf 73733)) (node (lf 7181017131) (lf 125351037042740) (lf 7181017131) (lf 7181017131)) (node (lf 48933972254741) (lf 1130531060154433562) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521933496) (lf 7010456379322219577356) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3288473613) (lf 126452897726536) (lf 8560172060188781084734) (lf 3288473613)) (node (lf 3557187603) (lf 1035933474257174592) (lf 3557187603) (lf 3557187603)) (node (lf 1810651) (lf 138003608961118) (lf 1810651) (lf 1810651)) (node (lf 3195163) (lf 8559964871516177481748) (lf 3195163) (lf 3195163))) (node (node (lf 14564139145) (lf 9150359765465805717532) (lf 14564139145) (lf 14564139145)) (node (lf 864796144030826654) (lf 8486529214475047567450) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808365639) (lf 7305577260705321746440) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244363) (lf 7453178242589612261398) (lf 3244363) (lf 3244363))) (node (node (lf 12819095703) (lf 1116987273641361452) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 1130514566540247052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943847) (lf 7305703361494888349704) (lf 16040943847) (lf 16040943847)) (node (lf 3473789) (lf 8191264180520473935898) (lf 3473789) (lf 3473789)))) (node (node (node (lf 188423) (lf 126452897726516) (lf 8560199070791429079082) (lf 188423)) (node (lf 3288702989) (lf 1035947767908483124) (lf 3288702989) (lf 3288702989)) (node (lf 52232641470535) (lf 1103509462792863776) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986733119) (lf 6272640659568023879692) (lf 7986733119) (lf 7986733119))) (node (node (lf 14161240211) (lf 1117009263874179083) (lf 8560289158177139441734) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 9150566950839874437184) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967062686) (lf 1103492972534120516) (lf 14967062686) (lf 14967062686)) (node (lf 3309863) (lf 7453205263087864905748) (lf 3309863) (lf 3309863))) (node (node (lf 981871590655615114) (lf 8412535038512355262492) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691323553) (lf 138004682154094) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266164902) (lf 7969669054559328321544) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440987) (lf 7231916392896497319958) (lf 3440987) (lf 3440987))) (node (node (lf 105563922088092) (lf 9150449846254446313516) (lf 105563922088092) (lf 105563922088092)) (node (lf 57730333745221) (lf 1103489670777962516) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023669) (lf 7969849198544423469064) (lf 2023669) (lf 2023669)) (node (lf 85765396856843) (lf 909828290536620064) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 1155211) (lf 1026920777309929483) (lf 8191246178216592326704) (lf 1155211)) (node (lf 4228259887) (lf 9150449851752004452406) (lf 4228259887) (lf 4228259887)) (node (lf 8120901717) (lf 1130531060959739942) (lf 8120901717) (lf 8120901717)) (node (lf 3326211) (lf 828759097855049740) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670533) (lf 1026940571136852058) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 136347495612488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181492323) (lf 1130534361910591562) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 7231916391796985692180) (lf 3359031) (lf 3359031))) (node (node (lf 86322065875085) (lf 1053928081825792028) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644359235) (lf 134702523547656) (lf 6644359235) (lf 6644359235)) (node (lf 136355080093924) (lf 6272613635771236352008) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424615) (lf 8191246163922941165590) (lf 3424615) (lf 3424615))) (node (node (lf 6778429475) (lf 1035922479141011500) (lf 6778429475) (lf 6778429475)) (node (lf 15772377291) (lf 1130507970141470742) (lf 15772377291) (lf 15772377291)) (node (lf 991349) (lf 8560199052099731406856) (lf 991349) (lf 991349)) (node (lf 1026906486007955484) (lf 7231916401692590342182) (lf 1026906486007955484) (lf 1026906486007955484)))))))
set_option maxRecDepth 524288 in
private def p37581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x784328829d0cda09bc03d91ef00be47d46128ca71942033c20f84950b220fdc8e58154a3ef1e4436151f5846a09543388cb702662e3a338c28700f6192432384190b22282412186e30ce21a8405680c51836125462e51f38ca20a7403f866d04de0d141a482e906e2077404d51f1993208d45c051ef8ca20a74336826f23da0d2417482f117f547b601891b9006a192432381c3037e10045fb8beb1812303c12a8591092a28228f5cbf3188e320c6118c91191a03141408079019e107c24a800a8cdb191c8f643438ca2191c1a1866d00fe479414e91eb04de47b60f78250a3d747948f38cc4a3d314dc1e351e786b60ba41a051e58cda32041158ba123c701948f0c04f00e5477e8db80b88cf319e435c8106a3bb0d2c8edc2d5068147660d28106a3af05e48e251b1845e32aa336c66d015e0d0c8e9829323620d12336c3430cda47563288274a34b1ed435f466d97960d0c8e991cd18c602f48d2829300ee094c324864704a200c401a8045237231040b4808b0d2a19b435e91d5068a070c0df84011a16305c67f80cf092a05528eac3432362474e3288276a3a31ecc39551cf8f6a1a82005c1550d7e1b0c33886790d421d04056800b07e547360da829306be0d121a1c3431989472e36187910e814726328864f0c8e01fc0408195047e202a8e3c1d5015a468436951c58c92470e040815ea3830d241498370a36f17d42f4806700d20bec6834343a36e0d0c655835b056d46fe0da835d06890d0e8d78c9704aa0d0a8dec0cf015a1a8435186710cea1afc35b8155099604228ddc22f190146e60dd918ea36f46bc64b83430526095465551b58d721e4436e51ab8d661ecc345519f8f6a1ab21a1d1ab198a0d6c6558343045232048cf91b385d20d228d5c343233e0d121a1d1ab0685467e14e8293190208a465543438c9220ac1a18647038606fc0dd81b51a16305c62080cf233e33fc89e8cf508c627ea8d8c35b198946be3238be781062f9a8d6c08508011b7e33e86dea357070c2678d0aa3531f243c1c7bb0f05469e14980b8a34719248d14be7853209321a1d1a518c60d0c62081a5182e3314341c2eb06ba0d021a1d1a518c6066c051809d0d060d0c324808102be058c0bb816502f2031c5f38bcb0086022c34c86750d5e081c07651a5833619240ce819f1882305c5afc08123451a0e3418d0716bd468e06d8162a3431ecc34f519f9882318c8cf919500f219443278649092a24dc0aa81950d8619e43a083f306ee1034674519f82ca059c0b48be71796467602a809aa32b1924323841b082e33d489e8cfe9a0f02cc05a834896bf2d7c14e8293190232ac117919f17412d7e34183410692070c0da8b5f174233141ad823519552d7e6628c631a1604fc2758d068d071a0c2f485e116be0c1431f4b5f8d062d7c31d8cc48d0746548d08647142a0c8c8d18ba10aee284c27f8617233a1dfc34187cb0cc946762b1919d0a89468e41b919fa33e01ca8d0c56316be11bc191919aa33f17c42f080530a65467611785cd1955466e3078665233343fc31651958be217842984b5f8be217842988b5f0c8e15f450a856316be341c4f685771426185c27f91950f961a0c3bf854307b60f4c5d08ce9232f014c8905195864619928c9c61723171994344c7c50d121ede3db864c96bf462c5af518f8c924636040816296bf463468385f10bd20c8c60b8b5f1a1e1564324918f08b6342c8c8c1c309c9463e2b589fe96bf2d7c2b191038c1e440a8c6c2e91989462e1758cc48687192450284cf22ea342a1a0c343016e0d02383c2a10b891a1e34387068d030c54384870b0d121a043d287010c5e08b416f41f183e207cc2fe51898c0e0c1c32046858d0a1eba8c3c31d230b182c32c51838c1e199a8aad1550e1146063d3917f8f761bd28bec7a90d061c6c1a7517b8c3a0eec23351798c0e0c1432051778c4a181c1818640a2a7181c8a951758386138a38bc6890e2d45ce30d8666a2e30d44170916f8e2e1bfe3e386fea2db131432c516b898219628b4c4ef22cf1d2c3dd8768a2cb07441a8516381f6064a8b0c47913f91bde37b83510d061c6a898c2d30c9a44c437b515f8bfe18c28aec4dd22b712fc32c479d8f3a17723a6c7ab0e9945663a4875b8f8e1d6a8abc75b22ab1f1c3d251538af618f28a8c6830e060b828a7c4670e921d563e387548d9b1b348a6c7ab0ded452e15980b8a22717c42f19112a2930c7432c514789de45163d487ab0ed514be304852ea287186c8a0c32f05bd44fe30184730846110274fce9f04be41ea89ec085071a100289dc1c109bd44e618d8658a26f1cc489ac7910d7144ce326877722631eac3de512f80d60f22896c0850c8e100275ecf2d1d7a1174792512b8c46190a894c4cf09e5449e05981de8c8b181c3225125816e077a891cb8f092a2e621e5c06b070a0f2a890c06500e5447e0db84e0a23b19341a787b90f761c6288dc5f30bca44662639117863e196288ac5f30bca444e18e9111898e1962887c4990c9a1d6c886c7c70f6d442e14d824ca21307bc12451078f4e1dd63dd8774a20b12c424d51038c5e440633290ff8f4a43f63e387c4a1f717fc30a8630a1f310c42198036a1ef0b041928312a1eb07bc14b8226a1e712c426590f1884e1262877c47909062ae2876c47909062a0a875cad908ee2b0a316c5ff0c59) (ReplayFast.packedGroup 6 0xc1c0a186b9144a2ad423787910576183c31886e70f4e1eec385831903f608041214b558d0219245aa808101aa05848c78177037a1944937832306d603ec1838137066a19243238aa9152e2ad455084d908ea340a5aac681064649bc94a8b6d01c630a41838b550c8e4a5c5128ab505760b4c37e87210f6208e49455297866a1a0294ac651025a04cc1b5529389ba30ea342c6850ea14a468a284f0a51f0d6c1a046818c8e1a04512868105760c5438987210fa2191c9368aa0a517183c3174b498cea319a5a0c7c90ebb1eec3ae46818c360b04340928b062a1c3438987ab0e421c0c3e882df040e084c5a08b490ccd2d068b985e10be22d0494786490c8e2d1426c8b38968319243238b4109b22cd2947c5790a614a2e946917325161f22946c6490c8e298426c8a588d03186c340528b8f761c2c92e46818bfe0b0434052898452450a5a4c6470c922d2426c8b3ca50f090c0839285a3fa1b92941c7ab0f511a9e35380aca50330ac8d18bfea4ff468c614527d8eb21dbc3e7474b8f761d2a93dc60505760b4a93cc401199949de1288c86a4eb191c19589dca4e730ac2fa85e905fe49ba938c35b185149be19a8647065629f238bc3150e130d3c38b8708a4db18642688666a4d7333420c8cd8a4cf02043239266a4d306ec1a45267849e093401880b7231d499611e836723ae492412d8bb0a4c706c48eb51a38372468a92fc0810c92497a930c0810c9200ec01e8bb717ba497e06a817f02c14976160833506291f163e387c523051ab635687b50d192f26611859118650aae15182ab0ce22f241148c6a85572f2415186510bea17a415082ab06920d141b8925d05f631ac11781211701448e8918b6ca4bb0a841558bc9236e191c2e2854d198602e492dc01b22414966324911e85570a845e491af05461944323819b037606fc0e181b50b8a47e41b892130aaa0d0416a9259196632fc20d82a505562fec6148463019e48f292cc64913ae275426c8cbea40309ec13e8c64a3df017c6488c8b240206b48f752418836105c9205257837e0bac1a44c6181aa46e25e4c2a3045219d415091bf06461944327864724ae494c0dd81bf0b8a2f240c98133054619d415086470b8a08dc11a8b9d0a9a2de25e4c5b1179224ac49f8605046e440a5e4c0af24b204cc8ce8bc924b605a46228b730a9a08ec630525b983e2db42a6823b187d2f265d68b630a9a08ec5e4519d815e467292cc64f0bc217cc5d1809b2442015c0a18455090d2e8e92c925b1746059c5d4525b82da05a45e7525997a2306c0b58baaa4af0c1c1828340a4ab191c2e2525386920c041a2525198ae067c604522fa45e2fac0ce8beca49f066c623819d033e308c8d18bf2a49b041c06780c9179d1b7603086a50dba02b42dc8216a497090c05691cf0dc5492612f8255175d491e3248647191a44f46455245977a00ec046523f8f461b6a91dc0c3017e2d8a347c7a30d1d471e0b381d48d0719243238b8f227a2e2a33ac343050219c4921923b241a19d40df91a305d61a0c60f8341188a0d2c0ce8127023a2de45ea805d02ce471a33ac671241a48ec3248bf10cea067c0d6923f18894836323807500f201ec60f8c650376483291dc0c52476311233ac67117e2017c1a19243050202b435186750d6e48cc02f8649021213742688c7ca48719243238419083a490663c913d18e948fe88f8c7ca47b017c05691fb021d48ee061813916f148ce06380cf246548e6324846309ca31f291bc7c70e1148d629d854119e548ce8dc8c1e977b1924323913d080e2ef2918c0c501862dca917c19f034a306a916c5f50bd206d48df82fb069148ae63c854119d548a63da8696a21b1774326910d0f311a263448666a44f1ed43715225833a05a4056808d24471a7c3d98694a44301fc027809aa43f1944327804f00a2065a90ec419083a33aa90dc67524331a8c05652178f461cba90ac06100c631d2909c6510bea17a417d8371068148461bd8463078d483e32484e4a41b463c14c920b80620942904c29904a1481e8eb8c48a40b19243238419083a480e650913d193d47ae2c8837b092a0fe28d1c0812345472e89e8cee8ce3472c8e991af068619c48f58c84a403031c06791b9184547ae1a191cb0ce20a74328807b2402480c1b88341068a0b54178819b038606ec8f55203a4020d0c8e5867123a60a740da8bb500d2095c05c8647010a20d42c88cb6a4030d0c8e58671193147b604280b88ce3474c8d7829d00d2194432786490c8e0ba48df8349043e02bc0cd81c3037600d40f08195080247b43388c49184a2ec46418ca7194205a424a825b126d19c602f91f92402480c12a8670a4070a0462b8bbf186633ec0628169083e46f2900c6510c9e06543248baf1846311c6468c9104be05a424a8936a3db06fc05791af23da2fca8ffd1fb015919e633c80aca3fb1e8c35b51eb85022fec6268c2900be033c062810723d647ee35b87a30d4519e633c86a499872e0411d8cc28de302b435382ad0cfb19f437851f980f201ec61151f58b6626ea8f9c7b30d65472e8e5829d00d2087c17491e123e146f602f91bca34302b48d0868aa3df118c08751eb97f632fc02f841f0159472e328829d00fe19b413783430c9e1924323801f006200d48dc91f30336070c0da809b0802064c0b291cb037e47aa8e5c0312372)) (q (ReplayFast.packedGroup 6 0x2bc02e86490c8e44f42008c7506e60e1c23183bf07ae31c2395c6490c8e4902053c0b7015e192432392b10e56029c20b841f0836465492385c50aaa4b6c6758cf308022ef420185cb006600ec66e8c9f02c20f8c12b816525511cae9588b5703764b7c395872f0e621ecc3d187910d2a1a8c35c92e3190e49141438cd904724b6c66b52e3a5be1cbc3d186a3256206c40cd805d25ca311c060823925c6325403e92db015a4b9e1468c96a5cb4b7c39787a30d46053426d81b103360174036807b050a02b4060923118924b8c96ac59125a94b7e96f92e2a3d302dc05980af0c92191c666913d0802332c01a837308c647a411352e3a5620b540d881bb033602dc05980af00ba1924323821f006200d40b0840102ca315c6668c8d018201ec14280ad0d3e1ecc36992e1865e075296fd2b105aa2d5c0a684db016e02cc02e92df0b2208e41128c950a6e153c9088c8aa5bf0b545ab80b701660174112853724224b7c67a854f0472343a96fc55525b608e467952dd87ae0f02967c53704412d5e8d181bd181e06ec5ff822b17e24b3c5fb823b16ad4b3e8d181bd181e06ec5ff8661259d2d5e6098b5725b702dc323854d0b894b66060923118914b5e20f9194a5ab172c63152d389a20432968c661192d4b360cd80af00ba192408381d5018e4b32967c5cb182d4b360b28160a48b06ec0d88c51018206f4669819b00ba1924323924517ba03240848463199644f4666807d082e02b2922c1bb0362314406081bd19a6066c057805d0c92497c06a8bb702c201dc0b280ad082e106c9228ccca597326c16c8bf6a5930a4c93452c7a3fa1b028e7c017015a473c33752c58eca1ba2961c2eb251d4b0662092bf861e325a39ac7150e694aee13c92bd18ca0a1c95d52bd80fe191c134824ca57717246405223a44602b295cc6a10159498e06080bb188a498c5d652b78196032460f91a317e14ad664192b3861e326a958c08311514abe94a8352a55b0a7c2e752ab82ca0752954c05d0176022c03892a78d1e1a62952c0cf020d4a8e25884270996126a950c1bb25170a4c1a25287813209d2932c23318cd47c614880b88f5317fc945470ba31e03540cc46f5854e0d4a26dc70b0bfe08e411a866d02be01b4323928b0f521eac38d86f509b64a8c1808c5b14691bd611c870b0bfe4a2c3d487ab0e3608d433691a30102057c0368647038e06c48f8918f23ae00c495092670dea08041a98a3524ca0d9c64146f58cda02040d891d7231e00c4950806d02be468c8f88647137a1bd418089dc8e1708d433691a30102057c0368647250e071c0d8918f23ae00c48f8870b04024a8450a86f506062772950c6510c8e09dc13a928d851e0942385c15f0c8e29bc9468303146a0d4c19587190e3e1eec390870b0fa20c542ea8666a3e317d42f482f9239a47c2943c66d02be01b4323928725460c14537528782be19b403692a3060a0c043238ae90deb0cac95244db857608e4302815f0cda01b4951928b0f521eac3b5871b0f4e1eec38586f5040207ec11a830100ba468c16980e302864a1c06084db18b70cac1a748a98c8e316a26dc46f0c92191c4548add06320c54142824303421b8c3da86a10daa02b40ea84db096a13ba943c66d2346057c16a864717da0d4c06488a906320c549508285250d4a9615d8315046a1c22951d1a30bea17a40a08c6105f14a860d681ab23060c5494fc7c9253b1eec385529980ba03040cf81d5020e49ce8fe86d6979f1e44373471783760a741a2466d8cda2f3c38b812f18511c5e3368bcf0e2e4a645b6471782be19b45e7927318363094323822f1852307c1808137023a0ba45f58c2b0e2e0d3456b5299826630a2939c66d179e49cc949c06500a201ca939d29d16d949360358385079130de37487650d391c5e61b864908b64a4a336c15f05aa038c61483010cda048c09c813d17d62db461b805f007a1c5c61592730356493435987b30d164a64612929d8b9a08e461f52998476030c61f807107b60f846188c2f0a9e0f2a38bc2e9239a2f42336cc2902be306c33681a1245e0bac615466da5323094328864f01c6064c614815f06021c5c5d1807f05aa4a7c61592a105da0a445f5866d056e017c9268c2323f2094c35c828503ca1e4494e52a182be30a41808c1f24e608ac0938b6ca53f4a6461286510c9e038c0c98c2902be0c0438b8ba305aa0ba41758293183e2fac15b806103c6493412982690d72308c8fc879105064a7637382428e2f191c4a8897105760cac38b52998ca2193c07181931836057c61483010c8e4a644b8834d185608a41748c1ea533306c32780e302be30a418085e10c8e17cc5d1929d08a24a641a68c2b05d6478c0a15299a53228d294ecc29027e08d45b6529b84a60ab294cc0e915994a5e8e68c24a52b4a0c38d4c5b83de0a5c1284bd1983e08bc61246818c9213720afc68102be0cd40e386470ca249bc191836d144a080415a89ce96af198460b4b558522087a444c62f067319343d387bb0f71057e34083350d0249bc32486471552222c19c81dd03b6057c267863189c230ea19ccb550d0249bc191865106d6306c5ab8bd123462fb419c863116e5221e00e804f03320582318c64f0bc2191c2f98307027e2ad42288c5b08fe2a5a19cc0c90ca21a04937832306d6191c19c83371112221c5aa806d020e) (q (ReplayFast.packedGroup 6 0x29c95886610d023242967c28525cd2e9698993110006029c95891f9033602dc05980af00ba192432383ef0802100c2038ba5192e32241468c5301592e9601a93132622000c05392b123f2066c05b80b300ba0a140568ba518a619846744c538d461e8c3978373006a01741eb92cf07812e9600180a7256247e4989819b00ba0a1405686a30f461cbc05b80b3174a06dc96792dc974b000c05392b123f24c4c0cd805d050a02b434f87b30d162e9498c8c52974b0a149898003014e4ac48fc805d174a070461d8ce3263a2f125d2c2852626000c05392b123f2017498b8c03174a2fac98ec04124494c5e00180a7256247e4989819b00ba0a1405686a30f461adc34f87b30d1602dc0599317263730bc98cc04107ae01c298bd2a5262b0b5410f5313a622107420d86811a154c462e592daa61f483466981b518b94c368f38cbea617479c5fd52db814e000c0cd80b700ba191c11a8c252616326c0df81c30ce22fdc65385c525b64b9406785371952327c1ee841b08c6042489b83c4a617029c95882351906000c1878c24a5cb191c97253098cc2329a96ec0af00ba19243238cfb227a10046778373070e4b72983c66119214bce89e8cfaa3d3066c97980ad0d461e8c39786490c8e33348f4913d05aa332c231923ca60b029c9588c87000647e4057805d0c92191c01f81e5002e090c1b993038b2249e290ed21d19ea105467f530199a607045ff52ff8d3e02b297ec40719994bee11d8c94a5f308ec66b52f5a5d609fc64340a7814e4bd497c8cdd18cd4be62e580a6a5ef32a42a58c9ea5eb029c11782330b96171c65452f38c92191c20b841b199a4bc689e8ccaa5df4bbc145828d18d94bbe640828919b1029e05392ed8456320295bc4071795029e95b80a7045631f296fc30f1921472e8e58cfaa5bb4b7467140a7814e06fc115866118d94b663308c86a5ab150496e43f78b220fda969c30f18a14aee1878c46a56f0704053c0a717e208bc5fb82330b9a304a93bc0b7015e191c0f081e704a22fca931c253049949062c88c86a4670ad48d7520d836e070c62840a78456029a8cac7bb0f361772679ccd3245a317233acc3b036e306a053c0a7020602dc622922d18da0cac33a472b861e319233ac0a7188a06dc63e872b016e040c9168c6d0bea17a417f8003183e01e40cd80af00ba1924323867518ca0944126803504a6100463c849516ae0ad463380c304fe1bc25abc649066a29da33ac0a7188a02dc081922d18da000c1878c1e814f2d5c1158675014e0b549478c6a814f19d40538b570456070c63e872b246648340018c1f0182066c05b805d254a4a6435c81690f222eb435292bd015a319414385cb190119d65ab822b038e040c63392130cea33762e38c55847631fa5f1c2b506d9029e1a580a705aa0d045ab4bd5816e02bc32381e103ce49da5abc003038e040c34081c4814f0d2c0608003033602dc02e822b183e01e495286b30d721ecc3c886950d4a2d5c056803f047208d463f8c67056e4aec12980a717592d5e3958c7d03860cac63640a782d2022a001c19b016e02bc3248647037606f40d8822b16ae029c0018c6d18fa31149208c6524ce09441298031006a0584200816518f201f419592df24c6075494c86d9256e1e445ea869b24be022c5d64003836206ec05b86510c8e4ac45f192cd0006105c20f841b232a491c2e292db0aaa33cc62a8ccb19d6172c5de840708060db41398c9f19ba0d3412b83e313a14b3603d807700fa2ebc930c4071919000e95881b10376066c02e8003190e311c06092cd24c202b2966d2b1051a09fc64b85cb190549869698be280074b540538b570376066c02e92cd00064984083828523fd4b3696a8be3014e2d5c0dd819b016e02cc057805d0c92191c9668161006200cc0638401020e1ae43c886a50e6202b414282870442333466c85370aaa484466552d5836201b4060923101764b5462452cd836201b496692d903764b349758be30336017496980aca5d70a1413d8c9aa59b2f8c0dd819b00ba4b3496a92d3015a0a1414385cb19b14b4e0538b570336017435187a30d6e4b4a96ac14d09b606c40608bab080e4b5462b52cd82ca096c05d8be3014e2d5c0dd819b0166017404586990d2e1e8c3da86b70d4204340568463050a0a1c6658cd90aaa0f3a5f1d2b1014e2d5c0d881bd0376066c05b80af00ba19246698c5d1922030403d828525d602b434f86a30f661e8c34a86d30d6e4b34083834b069a031c00180c9194e05845f182b702ca497c129808b17894bae95881bd192201ec05786490c8e4ba467d913d080233bc0198387083a05846718d0b02ca01041eb8407178a172c9548257194d4ba605b8647082a10646778d0b25cb15542e240a7814e06f416a822b18fa4ac4648814d09b602dc05980af0c92191c11c821f1a1200d496d84011a164b8e2c88cfa814f08ac0d881bb033602dc057805d0c92191c053926318da311439592df24823194933825104a600c401a81610802059463c807d25c61ed434b808b175a4af411a8c66a5c71a8436a80ad065a0752920c22b0e562d5c0dd8c6d24c6053426d819b016e0174323807b050a02b435187a30e5e490463c85911902171429b921118ea152c63f823b0b96319a96fc03b007a2eb492f8bd4a48b017402083e300e14906115872b16ae) (ReplayFast.packedGroup 6 0x314c64e86490c8e33660428251006a1002644c34319b1314e0a986470c92327489e8d0925ae06a403c805d192e3194643828b19124ccc90d8c529913054c6438293264d314e35b800306920b548f78bf324ae32120a9cc9d010a342496b81a900f20174324864702a609e4200838718a64ac41488c891906010406191e9015a021c34f87b30d2a49240474c5382a6314c14791b0a5a3101c5d851b19a1219848d88c8098a734249684153993a021468492d7035201e402e86490c8e4ccc99680692562054c96780ad080632246298400a6670214001864701764c7c8f4532d9a120c8c9778c9d25ae06a403c805d015a1a7c3d986950cc24cb2997c03b011d4cb604280790c8e325c1268253080e00fc0478bca993b125464e932d199a0a741499330a65b1254684932aa6470304061932318ad3276684849519fe4cbc646828725ae06a403c805d193a02b406080c318ae32848e686611999327668484950352000c02e86a30f461adc9958ccd06920d1416a932d193a31e2997c495265d4cc663c822f19414cbe04188a9045631e2996c22f196e0d6c650532b8cc233fa684c4cf0b96171c653823b1a114ca61ad8cbe993b0bc495292f298e3017420d921b18e12ec606180bb176131c602e872f07820f5c638822f19394c9e6419325845e3192930c6490c8e4982991d1cd19414c863238083263f09440139311810602e2930c085177b100401480b88d7f09541554681854202e20a7c083053602e2053c0830c8e0a6c12880350c921002001c003029e030c05d80a7184a2ea420385cb263d029e34081b5016e029c0a780c30d7e300c988830f19b202ec5de8ccd0b222edc95892b524c219243238b05081a173466483e319ad4c4605b80a7029e030c35f8c030d0206dc0da92fda5624c2a601d2e50b96327a35fc681036e06d40d9814f0176029c9588c0324c24c2c18786bea5b7342c2318c168d7f19243238cd317fe33645db8463080e1afc59752d3880e2f12930c0a72562053c05d8681036e47a40da830f23d7334c5db849525f947a66488baf092a4982601c681036a053c06180a72562172c95a4681829e030c06080a718921a048f38c4c8d03053c06080a725624b4c623414f814e000c05b86490c8e053c3408c31227a4b9498f4bdd800e01c2340c681014e4ac45ee9311016e053c8f58343050e4b6c8f38c8497bb4c4405392db029e2f746018003256247e40cd805d015a4c848f38343264a4c8c3238649227a000c05392b123f2066c02e80ad0d421ed439e8c0323d24c5c65b51e9816647a2992c14f19654c8e05392b119094c8635087b50e7a47e4324864726164c4e989830f199644f41fb8ccca5c719849715313861e3362985d307190d1aa635480ac9807053c05392b1180606d40db8ba5061e054a982c66119f54bce607849518114ba667a866119dd47ae8f58285050e332c9728cd8a3d74ac46438c8b25ca4b3a8f4c373079147763d18672980f4b3c9824c038d02053c96d8003014e4ac48fc819b00ba054c5ee8c03038a47a41a18287015a1a7c35187b30f461b4c35b8151180e303c8ee8c5c980f054405392b1029e054c0018c03038a47a41a1828725b62f748fc819b0c92191c24a8c07227a46f46044c07829e000c05392b123f2066c8de8c06a3d34b6c0538003038a479c0a780b725ca32ca601c0a7029e4ac40a981bf061e2e925eec6490c8e172c96b8cef25d24bca5d2c6490c8e332c669913d092a33320a9d247092a32420a7c003014e4ac48fc819b00ba4c44989814f1882308c99082870159053e0a9814e8d7f16446664153a3d22e9498880a72562192432381c7036a4c3c6438cd917ba2ffc2318ccd0b221254597414f829e47a45d293132622000c05392b123f2066c02e81530d7e02b499286490c8e071499183428d7f47a45d292db0006029c95891f903361a843da86bf02aa033c9858bfe82a7053c8f48ba526264c4400180a7256247e40cd805d02a6300c05691eb264b070c982cc87050e33628f5c0a72562000c0cd80af00ba192432381c506860a1c5f98c9108c6125496e8c8d0d7210043c88373070e1cc41df83d71911300e32484dd0d461e8c35b869f0f661b4c8f492db014e000c0cd805d038a479c6268c0323bb07548ee92a4980747a498980a7016e02cc05786490c8e303c24a8c090802314c1c38c02a3d32e9498993110006029c95891f90336017408181bf2602321c66c8287015a1a843da873d17ba47ac6664bdd8006029c95891f92626066c02e8ba5262233646438287015a02dc05980af0c92191c2008c53070e33220a7cba52622000c05392b123f20174324864702a2053c5ee81c7036606d49878bff190e33642318287165e16448f44bdd97ba070c9888bdd068606fc05392b10c92191c9829323850e2fcc64884630b6e2cba982cbdd037e4b6c05391e72626000c95891f90336017405686a30f461adc5fd92dd08c632fa5eec165174a4c4c9888003014e4ac48fc819b00ba321c66c8c51050e059c0b480ad17ba2edc350919d0f6a094c33786e326094c1e9838c96a6434c4c98880a7000602dc05980af0c92191c98f840118a60e1c61752dd80ba04225d2c0a725624c445d292dd192d2e969888ba5061e4c7e05392b100064c7626d93199792310298bc59107f14b9e186910ca5bb)))) (q (q (ReplayFast.packedGroup 6 0x326466e473d98060fdc0a9807900ba19243238cb3180e4ac497a80ad0d421ed439e920324b24c4c92c9203196601e402e8c0307ee301c95892f5015a1a843da873d0d3e1ecc34a815324ca322498b8ccd080e31c45db5265861e4966603920300064ac4920c64909ca4c2a901cc03180e191c14f9203061e17142a692f8a4070a7c95886470b8a153497d4c079806480c6038c9919022f743308c7c993308bc6014c07980632646035203845e31b2603cc03180e4c92659c1a7033a4b4c6594c99845e0c3c6364c0387ee480c6018c9899530a649904c998ce208ac6334c03a4060fdc2e382a11952326460192649933000c15086470b8a0d242e385f10bd20ec42ae82e91931480e1fb920317ba2efa901c3f71936000c629830f19054806324864724052d261178b48993b483c6534c078006314a5dfcc9b261232aa597cca708c62fda2dbd2010506319a1fbc1530006192432382a307ee01a495882910b6e2cbc6018bbf191202e42da8906977f4b5c96f4b2f85220ec493085cb243916de1fb8291000616dc0d392bd239a496465945b787ee0a4495880690546054c0a680030ca2193c32486470b6e2cbc8e6834506920d2c16a82f118060d0c6039261017201fc48381950b221fec62b8169177d301e0018c4717e6033c05c929900fe05a45d74b2f8b6e0fdc14892b100d20a8c0a980031806301c999830f165d301e6449261248202e2597d2d9192d16de1fb829102a6000c3248c0706920b542e58343165e16dc2728c9c965f301c1fb800305220d2417892b102a601e402e8bf324c20a1c60480ad262e4bdc35045b780f2192432380cf08c62cbc2db923c980f0fdc14892b102a601e4001805d0b96301c05686a10f6a1cf499a807900ba0fdc95885cb180e02b418792f0a66b321c6449261262e3332978c6a10f6a1cf41fb82912562054c03c800324c24bc46465241a4823332999d2b125bf000c32484e525bd4c5e1bd9316a65b1344597532988c60422978c37b07e532ce0d381a919a524169078cfa87ef0fdc1498003068a0d6c8db81530c92191c48292610b9602e463c83430106241c2c88c64920b0fdc0a985cb06860a4c001834506b646dc3248647120a32cc89e8cb70172020c4838591190924161fb829300060d141ad91b702a619242f885e9076233bc1a185610a82241405c4ce98bfe440a626c00305260d141ad91cd18990fde0a980030c92191c67483f70b9649ac99492f087ef33a4001864907ee139466943f799d2054c03c800300ba192432381a90b964bbc64480ad0d421ed439e9329199601ac89e8ccd248202e414783f6a483192432380832482241a994cc8918da19242f885e90c8e0ec42a08561120224145a280b9051e321c158823f140d33a65ee8ce8a5cb0ad41264ce98b964b942e5932919d20c3c035800326214ca60a980030c9217c42f4856125d233a42a08901061e4c4633092ed192133a61878ce8a61b1cb497bc7b50e794bb6147931087ef0fdc64352e598fa19846404bad98ca46c45d652d5976e46c464351fb815a47ec0844007815a1a7c35187b30f461a2c3978071000e0efa969c64925a3447c62852bd829a06749178c51256f0bc41a4512d8c9244b28f8c06923e1495e324911f18912eae324911f188e46c45d5521b992e46c45e54cef8be217a43238ceea3d70a7c9724d09845e08cc97b4bbd834e01e45de4cef852a17142e4855c82a72f740a94ce9992e020c45492ec99c709fc1448c6698a70a6c9904bdd8c92000c2724bbd819e0b6491e41539a12054c5de8c5317ba334c64ecc9d23d52f766718079034e2f72671c0bb25a52f7668582870c8e192489e8cef083a0174056869f0f661a545ee8ca7080e31c45e24bdd8c8e192489e8ce31a1633bc20e828700ba02b434f87b30d161a8c3d1872f19d2342c677841d00ba31f42a08bdd0781314e0a98bbd192202144548c7d2436314a671c6470c9244f467783d70806338a90dc003051e49825dec153177a030406180bb18ba329c5e291cd19a64b7c8d8c28f25792ef6684815319f62ef466991b123d731f49868670a363054c64ecc5300060a4c9948344977b054c5de92b125bd2ef60a992df02a631f46848d0b083201e40d3805d051a02b45de8c53845e329a5dec0830d3e1ecc34a815300f2191c14792bd049a2f14129932e82a734240018c9d02a6314c5de91b1017647ac14e9260a363054c6848c9d18a62ef4644828725ae06a403c805d015a1a7c3d98695236219c464d8c7123d546c664e8c5319d3000c1489260977b06a403c8bbd05224b445de82910cc24b5c142805d015a1a7c3d9869519564adc638c257265d314e64e8d0918a633a463880bb23d60a4c9684c719a1232746298ce919120214324864708020e1c1b98279227a4b5c0d4807900ba02b435187a30e5e486c14991b118e215045a4521b9a12322402e8ba518da4b546644ce9810a19243238401070e0dcc13c913d25ae06a403c805d19d202b405d8661256d33a63308ce8a3df14e42e68c7e99d31a8c3d1872f25ae017467a8ce907ae13641df4b49969231aa8d8cc75045e327a629cc9d177b191c324808500062ef20a9cd090006054c62992b1190e0a741a483450ce20b54178834b239a2fcc62380cf02a24a62629c15318a646c414c828f18da47a61178c9aa363) (q (ReplayFast.packedGroup 6 0xd141a4834b05aa2cbc04091a3238a058c91682fb02ca00c4063835b04a216dc8dd4b2f879a000c13c834502a6307c13e9271184922a645483cd02a6136c59785b506852cbe32486310102000c0b180250d020f32454c15309b60fdc1e6863111520a641508bab06864c9c2c8920291531924040800302c6031c01891c502ca468c1e6805d0c8e0d141a4922d04a20d2c16a91bb00f602b434f86a30f661e8c36986b703aa041c5f6463197920fde1e68153000617d42f48293068a0d241ad927f05f50f360a980030c92191c1e68c2b0102058c019927902a60f349408c2b0c9202040018163018e009401883f71762136c03e863118da4ac46438bbf0b22322414f8901115206b40cf92d119a522a602e88a90159240620a91eb199522a602e86a30f461adc98a81068c630fdc8f483cd87ee054c0018649079a22a49588bbf1202472c3238649227a02140a9800318e2191c324808500062cbc2008153000601743248c2517d647e462080c3083a02b435187a30e5e44b41b98387185e0f5c1df84630c612cbe0a9805d234630948fc8c4101861074056869f0f661a2c896838726352406034829f23d922a61fb88a9079910060b18033080122a60a98003225a00cc8c78bd0879b240445492b1237e1924040800302c600cc59783cd19d601a41e443cd920222a495891bf0c920204001816300660fdc0a984db17562cbc0a984db256201a41e685910792322a1e6c06919ea08ec687854f079922a60a980030c92472c1fb8b2f1152480c90048a992024bbc1fb8bc917ae08f45ee8c53083222a25eec07d0c9202040018163018e2ec48d1805d015a1a8c3d186b7046a01745fb8c9918cd2f5e6618bdd18992cbe48083f702a6136c59792b1237e468c5d88cb30c92000c96784e117ad327e1a681d497af46fc32480810006058c06391a3076248740a984db00ba2f5c03e80ad0d461e8c35b8c03193e164496d8108993f01749948c90980732a460b4bd780ba32346048cfb00f6118c8fd4bab9942320c2c88caa965f477c324800309ca240497783f7175602048d18bb10c92000c0b180c70762487402e8bd7015a1a8c3d186b7180624041fb92ef1756468c32480810006058c0638bb1076248741178b2e97af17a41d885f10ac201f467f8c0919f648ac23188ee965f32849658bf7165e01f491e4bab82a631040a98bdd175524060a9800312022f5c034829f23d630c462ac08101712f5e1fb890117920204001864902c600940198bd718ce31d41e8854b18a92f5e1fb890117920204001864902c60094019822f07ee327c68483d09793054c5e8448b8922122c8864901800619245e4808102c60094480829f017124065e491df07ee2ec4480829b17ae4cc2901c22f18f1477e0a980030c92472e27281ae9763000c06080c3240e2ec25ebc37b082a01f467186490102000c0b180c72346017405686a10d461ed43d1866f0d6e4c9c5eb8c0397e248e40844bd78c920204001816301aa031c02e81e7002e00f41178bd692031924040800312012f261fb8153184a054c11d85c7187d2efe97592f519050fde0a984db0006192432385cb177e30ac644808102c600cc9818bbf07ee0a3c6434bbf8b96000c5df92b105222c145e44bbf82a6000c3248647177e300c042913d18e31004618803302c5300e5df85cb25de000c3248c03160a13941478153035e3134661866118e1330e32480810006058c06391a302a6136c02e807d083216446328bf305b2041c35c87910d4a02b406080bb188e475c5d74c4d82a606bc32480810006058c06391a300ba325c6858cc300f64b5c35c87910d4a31340564c0382a6000c61891bf00d64bb25dfc0030c9213942e58153000619243238c03010a1004019918f177d300e2e583b125de054c26d8003243a300c582828f260e01ec97186490102000c0b180c72346054c0d78c1725b6320416c923d189b030405d8c4c960b192458251bf82a64c728ddcbf32532311a5e4c15309b6000c62092611791337616c86789987017460b8c99190132ce0d58c17181232a62c88bf299330b640834c4d98c6475c5e54c3b89a22cb2603cc970a823192601c153177f31045d5c66118752c16040890182c6009405c473da3a21a2a1fbc153000619243238c2b190e02049058162835f06ac0d78c0f234630ea0a9c0030c92191c0a983f70182030c39e89011762312403f840726462eac1a18ca9190616445824bab854246fc8ef49018e7a0fdc0608c4c8e7b2eac480873d1912054c1fb80bb176e101c66685910c92191c582c06f16092d166368c890c9217c42f486470ac2332c2a08b4497570c3c4804b4982460bfa480c3f701861cf4060890124ae2efa480c3f701761cf40608bab25aa4bf41fb80bb175a03045d5873d2436000c0a9890125d201ac98849018c9217c42f483b10a82158448093108e7b0fdc06180030b964acc5a443f787ee1cf46018c07068619c4629822f2485301e6038c0398060c3c39e920325ae2f746694b5786562d5a601c73d07ee300c96b8c531152107420c8bdd18e3192432391ca9153325c04188a92375314e9028caa98071cf40018c5318e2491c20b8c0298e3106c601cbdd19212d266298c828e7b0fdc601873d18e219c45a44c718e7a301e601800300da0a841a485c7180e0ba46614c079806) (ReplayFast.packedGroup 6 0xd0c9358cad193631440628c6d00c209f405686a10f6a1b8c64480031706019426d8073190e006c24544db84fa000c5c186510c9e079c2c8824304a6095c5db85b72441122e03286510c8e01cc00f804f04ee093a1a1cc6d1936171c1188cd6861b1924186911f061a0d0c0018aa68687122c18681e100060d0c3958b98868717d42f4849506862d245ab4497800622a2245c1e10ca20da45a2830d02722e92186cb4503c2338c0d380790ca217d42f4864706da136c05780b7061a31e46508cff18ae01841a680c5265633ec0e082ff24de0c3c2da8c8d24c61bc2186c4db016e02bc32881e106da2d14323848b038218c41268251061a31141148c48861b094c2fa85e905fe2d5c67181a700f22ea41a680c524de0fc424b890516b20c32482c0610de1125e1148c80861b2d5c2478497061a49ba318c5f50bd20bfc328836d19c64ad495d8b57091e125c062926f07e2300c95f85910b1e16145ad8c65177a1864973448b8ca207841b68003091618c45be44db968a136c995890489b707845d8920f091707845a2848b23c62e92245c65106da193c0ca8ba50916318c3308c5c89171924323834d1796136c5ae8bc502d225ac2458970979719246858bcb092a05a44b54bb18ca20db40018b7d193a136e2fa85e909b52eb603f80b8954f2a9c5c74b4583c2191c5a2808305360944013801f175201cc001822916f12ea6013801f000601cc5be4b4583c2171c1878c8318ca08c464a4aa7827232da395c139197d19d635280ac8c6317d42f48ca709b712541a18b57024e0bfa1a1c6510bea17a417b836916ad07863238343015e02dc0cd81e1185630cc60f807d00c20a242e583cd188246c412684191752094c02283f7017a198433a41e1868602dc05780030c8e136c5c181e10e56321a0f0c4db0b9649ac64492ef068631b45ea8ccd00062e0c0f0819b016616443188aa7241a47840308079176e02f405686a10f6a1b8c12d82428c6306cc0e08630954f07144d3c003170604e465644db868602dc05780030c8e136c5c7830f191a1cae55882508cbb17342ac44db8b964bbc1a180b7015e191c26d81b70cba46c41288ab100f2000c5bc8ba116e62d8c0308419008a197e05e92248cbb0d0c26d81b70cba172c0598bab23c217d42f482ff0ca2193c0ca830f0c92191c64b8b5b18ca2ebc5f98c4705b205a44ae848b12c5136e2e58343016e02bc32384db04a22ac45d2465d8b960d0c05b80af0c8e07045d2865d003e094426d465d816601ca26dc30f260d078603c834303364854677921d25de07846668c6d1912332c5ea837b0a82136c5ff80cf0cba164496a8045002e19bc3da86a10e5a02b490880bd261d19762f48c6d19de3224665854100062e0c2f885610ca2193c3238b45092a054466989a7195a06dc2dbc1330325136e6368cef1912332c2a085e90be21584328864f0c92040c0d9930118a212545a28591190e4b548d88169032a266a0f0c5e9068633bc2f88561016e02bc2fa864717a20d0c67785e90be2158490a8079016e02bc328864f0bea191c5eb82ff0b6e06dc32e84db047a46c41268251032a094c0f0872b154e31d45f88c45175a0dec0678169008a02f400b865f01152a9e16c85cd045a304a395c72b154e47bc63a4aa78e56173491a472b8c922a9c0a8896089b7136c5d8872a8cbb17a42f885610ca2193c3248c81182e33d42e682d91a1e14f455392c102a246c40ca89608b6f17d42f48bd705fe0d0c67781c50b9a19742db81db16ad2f5e2f4834319de19442fa81b303822e9409382f706d6054c5ab4bd198f233fc9158bd105fe302416c830f065632349728a7a97a307049824bb185b20c3c5f944db861e136a5d5c003061e2dea558c0271537007c03943438686191c041828f263d19762f485f10ac2192432e8c8118ea31f463f84950a722a9a32ec6490cba2a9c54d923525b633d232ec647092a125c2478d0b16ba48d4558830d8b1e1614186865d22192e960018ba1115319845cc465fa3ba1a621fbd223011d0d0e00186490b960f341a183f7061e2e0c6668c890b2232b409c84e50c63000c5c183b100d619243238ba500e60144027921f174626722dbc49525e60b6463e43f78686172c1e685e9000617c4323856107ee2e0c6668c6d1996322403285410b222d140a889a7243e01ca1fbc5cb07ee0d0a26dcc9716b619242f885e90c8e322c2b08c07154e2ac4245c30d092e123c32e858f0b0a4432200c65f0616122a1fbc30f079b4c6433643438b9649020a9c495197d000e1a183cd02a6000c5e84343879a2ec40a9c0030c92191c0a980850801054e1e680030c92191c318808102c600c490486310006468c1fb83cd02a6136c4548343175616dc8eb91d324920aaa358c7910d6116de2db815309b6493c2c8925091530f3400191a30c920a841a28349245a0d2c16a84e50c9202040018163018e47140b291a30b6e22a494c81ad18b922a65f681a3181d16de2db8bd700060f3445485b78b6e021400186490c8e10062008630979307741b845b7879a16dc001829d00d231545e44bd780060f345e8c29d16092f261e685b71763000c454c29d06920ba40a98c288b6f0f342fa85e90b6e22a48d18bb1165f4a84964835b05f522a606180c1079a054c94b8c1a8b6f0f3400186490bea17a432388a904f2))) (q (ReplayFast.packedGroup 6 0x1786093904e8b6f16dc0b481671c4116de72c816b1dbd164e18782ad824e3eba0f0c1e1055a406c8388fb720ae09f403c81e709163f9406291e31d2a095c0b482430dd21d9434e808b00863c5c099908e891704e484742ad855a0f361e68faa855b164c24582ad1f523d7473c80bf0b6a3f541a68169034e136c93981d4855b079c03d827f0b6e0c3c7228f93017e095c1a682430dc61ed437782ac8b6f0c3c2c645938916164c7d48f5d034e09fc26d86b30f661b4c37685b51faa03141a681d502ca4a6c91045b58272413a2c9c30f1e7e16342c980c51f25164e16c81ab03ce09fc2c68f93069a16d43d185931f5d16d603d86d70dca0754121816504a648822c9c0610d6e22a40998ece8b1b04e47d744db834e018416c92a489af0d3415640ad8dca1b8c3d187b50d6e1a84056810889173fdc1f8c30f1f3d07860f083f087a301ac1e84401845e36ca056c4d701590fc680d9071070308bc6ee41e183c23e7c6bb822f1f5507860f08381079b0c3c82443c9836e138a1c0c22f061e36ca0f0c30f1fed054e5e786c28237195c1b4407382c617d42f4807323462cba039c16302360d04919811b02a6058c94780730e5d054e0f0866d02c60a4c08d8349038606fc94791cd0646194432786490c8e06540a9899d265a0e020a9c1630692070c0a94073809e341c03941e18236058c94781e119090e066798169178906be26889fa8237058c14985f50bd206bc17d81bf068a48cc0d7811b02c617a42fa82fb236e058c0df834385262eb208dc1630bd217d40d782fb037e483c1e486510c9e058c8e6819507020a4c2f485f5035e0bec0df83450c920f341a1811b18b90d0e328864f032a19241a1811b892a1fec08d8ba2868732441a18bc4879b058c2f485f5035e0bec0df91b7234d0e0e38a8744870306bc397434382d20ad48e487da835f0b540b191cd052601f41ad92c3068a48bc05781c3035e0d0c0b1829306b60d14059838123c2058c149835b23aa0ada1c0c00316f2000c11685cd17390d0e8d891af110e094c00f912100062db45b9912316c6033c0228169017a022c0aa869506231ecc35e41e18b22172c8f241af82c60a4c1ad834503864b0c1e682a300fa0c8c324864717e22fac5a99277181e4bcc20b82b704a607845f981af05062b7412186e50dd20c441a787a30eca1c6436d87430f76085c1fc879b0c2e0e041c185dc83c3000c0b192c316d60a4c1ad8345015e2ac444341af8b96300a0b1c58d196e058c2c68cac82c707848d1858d080206c40a685f50bd20be40af81af256219240408163004a00c410f829f0c6106be0f0814d0bea17a48d1858d05f2057c1a1865106d22d5c1f8840109b6192404081b102c6031c8eb807d0bc20f342458ce3223e04ec0d7864117f6041c35c87910d4a02b42c980bf1769164e6538ca508b643b4551458d86860784001840102722e3c5c184db80fa06c48e2817702ca475c8d180030c922df45b5923b16c62d9c13f805f0356010c26d808b0d2e1ed435080ad082e447c5cc44db8006094c12b926716f510062db840103c2000c26d8b82880316dc03481e10802000c5c785b500e510062db81e1068619441b692b1177e136c03e91a300062df49188b6b16e6017c0d5834d08022d9c064858d037a2e6420b80ad0d461e8c35b810702120b542658b568b1b000c8d18b6b00be01f432491c502ca075436c87910d4a02b420b84e5173110060018b7b16fa2d44328864924be03545b18273231e095c93a89d7037a16342c98401173116de0f080030de20784001869f0b6e2e3a34fc1e10686468c2fa85e905fe19441b685b716ae05340af83f100fa338c8d183cd0102000c3248b7916fa48c45b58b7305b206ac1a680ad0d3e1a8c3d987a30da61adc4548b6701aa4aac0b048a98192041a1a1c3430522078445481b1160922a61a181e1115232b40018b8300d23144148813f19a21cac2758cd291530d0c45481e109b716d426d48a986860a4403481e10006172c5d088a90e5702040de80b8868707840408649068606c40b180310e56221e323928c8e5707841a191a30bea17a417f8649010206c40b1801d029a057c39591210e5d122e2458bfa8e5f000c5c0472b8272000c5c78b7b0b22172c5d0434383c20d0c00186f18b6e2e0a318cc850b2233121a1c1e1234617d42f482ff068616de89085b580a20204328864f0c92221a245c2d918d50f3602f806117e10d0e0a6815f00062de45c78b7300c20a2403e81a10b962e8420c859116f6499c8d8825316c602f402283f683c307849588343079a122c612829f24aa08dc2a68c3e89170d0c0f092b10793172c1e64343868632b41a1848b03c24ac48fc80690006194432383c906862e0c6668c9b190e16d4644859100e60144027921f04de49245d1893c8b6b326c62880c5033a000c5c192b1177e191c14f91eb1202332c031837b015a1a8c3d1872f0b8a171c29b8cd707820f548cb8cc889b701a4039434383c20d0c03480730c9e013c02984128793078403480030be217a414885cb0b6a2e0c1e485cd09b516d60f085cb068601a41e482910b9a16d21e4c07300420f222dac0690be217a426dc557153608821a1d2b117550c36041910a83c307841868c1f04523092186c30d134e0d0a245c00302722e0a1a1c30d03c2333403c8c51033a) (q (ReplayFast.packedGroup 6 0x478c7188e8d052601ec1ad82b704a6090c37291fd0e8a0b5409985b7015a2ea475540ad8dce47dc06780ad02a92f3e0ce81a51e852f2e0da835f05260a0c0f3833f05aa2f2c3a24bbd836a0a4c09c8bbd1d192f2e35a82b7244e2efe1298242977b01945d647bd8f8e1ef47db8d77055a2ef4722858d1f26018416c8bb51d9e010c0b6879d0f721ad25dec2ad0b1a3e4c16c8bbf02ca2ef45e2c28303ce01843ce804901921ad48cf922701da08041214bbf8506079c910825304861b948fe8bbf055b0ab479f4bbf80c20b643ce8bbd9d9e2ed60998fae8f7b1f1c3de848b176a0a0c4fd4bb789621e3a5dac169061e3f925d8c295056d1ef63df91e30f792eae0b292210136362c02a81671a812e8e34a808c8f8f1f1c6d0819104722e8a5d4c1c3067d2e9603381bf01712e8e2e69038974309b432c47c79f3e06448f187c71f9e403c73580bd02d23fdc187901b06b60a4c15b8253026604fc0938eed206a3d4c02184eb011640dc0e18aa6973b0a4c5ccc1c301712e560e1868088030dd41df4191880206448334b8f837e019c3404b8b8a0e169a5c3c6af0d312e068cf80ee880310040c890031f564124743828317023f640b480bd13f52e0e188815493f7096c4fd4b819f563a1c09c8dc1170204bc7814b8182d6032c01d80bb024604f47b19083034a269c34c808c934f1a3c35791fd134e01c20c8c22903212df615d83128123090c962869d01212dee261845083233e7c0c88ff68803478c2009003045637025bcd1b5042d2d9e08491350ced10068f1840104522d9a5b9d2370f6d2db6303865896d704248f986aa96cf06447cf4b63887e03ba5aec109258e05525adc19d0dce489c8fb92b902aa122426691911bf92d660778b578d6219da5aac4c30cb12d4e021816b01151e8e0c4809a832306447e787a3046a36825a8c7590bb92d263558b4581de2cbe21c8486960b103c32c4005811600141214aa7819e067434c869b23fa1b6408381d505aa0d2c19f4a9b870a0eba4fdc04503ca022c61b82428f47403c0ce8127026604fc7a98eed206a033c0b3827b04aa079402482430dca1abc8fe80ef08e204220c8c1911cd6095c05f87c71b4200ec8078123025e04f47a98eed206a0694067816b01161e8c34c86af23fa269e07784730211241632689018e3e0d421c5c38b071217f2454d1ab0e8906460c88c7918ee403c3da835d036a077a443c2df0dfe1bca3e3c139201d1f0e3b684ee8f83049c7ae47bf861e37723dec30f1d291eee34687b9a4520232245c30f091637723dac4c705fb062432c42f585ea17bc17e40ad835a02b23d9c1a92379002e03e800a87ef01dc1fb46dd85161b723d5c41724211e8e03b92a88f4343bc875479d833e22a23cdc06b01711e5e0cf92dc8f2b01dc99747938006448a038c05d00e1023e03b808e812701dc049424380f6090a0aac07902a90f0e03183c28783018c1e0408b80ee022a1fac07d07e90efe03183be878f018c1e343c580c60f1210bc061042d043e02f810e8213017c084410b80be042a086c05f0219041e02f810687e701f41f9408d80ee0232048c07701210b4e30282d2888f180c22344458c061112221c60308850fe603e83f88c5f17fc31746338bfe18ca220c603088114ae300852a8f171eac3ce477f8f561dfa3abc7ab0ead1c0e3d587028eef1eac3bb476f8f761e6a365c7bb0d9519ce3d186728d5f1e8c357473b8f664bfa335c7b30cd51c863d9873a8e3f1c8438f47138e421c4a37ec7210df91b4639086d08edb1dbc3b647618ede1d823acc76f0eb11d463b787508e731dbc39c46cf8ede1b3a3c3c7970f0d1e063cb87808e6f1e5c39b47798f2e1de23bec7c70f151c563e3877c8b5f1c542d747898e2a1e52394c7150e511d963b287888f231d943c9442d8f2210b236cc7910db11d1e3da87468cdf1ed433747258f6a1c92326c7c30c991e7e3e0864c8f371ee432647998f7e19323c7c7bd0c9917763d085dc8f1b1e7c2ee478b8f3217722d7c78f0b5d1e263c685ae8e8f1e242d7467f8f1616ba216c7470859005e33f80168cf719ec00b46778cee005a339c673002d19be33780168cd719ac00b4745819e017c8ec46f180d22d52377c607225514c63048530843f01a410f45a38c8e168a113c069044d088e0348222844301a4110422580d20892128c08304a1092604182488497020c125424d81060932376c0832211093e041824e8c7b181c31e44518c161142253c649094d169e32385a68953192425444ab8c9212aa252c6490949045e0338116813701fc04d45358c1214d2299c6090a65115e305845688a7182c229444f8c16113a22ac60b08a9169632385a48b43191c2d0463f8c0e18fa321c6070c851906303864082bb02040ae415b8102056a0b0c08102c112b632484ac879f01ac1e7407387de01ca374c083110d1a0e00186828dc7188c8a946db871a44ba361c06921e91af60018ba08d73000c5cc46b780062e52359c003171d1a960018b8a8d47000c5c346a180062df234fc00316f51a5e0018b788c63000c5b545f580062d9a1f8c00316c50f360018b6c8703000c5c141e180062e720c8c1e10322406c8388381024e423a0c8c3cd03220fc4200c4011fed1786289803687e306441f8830f045e35da2c9c31b04dd06460f085930bc1063e0c88657031d) (ReplayFast.packedGroup 6 0xd9c15b4d0f88320dec2a083c6878b15041e24d0b819e3322684c07d082e1cea67fc0bf018a345a67dc1bb02b533e630b86648f8b1f143d24b41a20e18ba3e0c7c1077d0b965a0849a85bb0b742ea82e499eb09f41408ef299e712541f94cef8b220fd2675c293056d338e3b6879e96c7012c5b14cd781060a6405c4cd38b4644f2668c29d043d1ab61f0843f0d5a01c2666c0c9019e383a356c6ad01dd332e06e918c9993017c8fd4cc58c4e17f2659c27b03ca09541214cab8372036c08b4ca7833e47fc0864c9da29a1c6a63bc33521f643fc3334c71898e02640cc4c5385260d22617d0fd0cc5304e0e384f097af108c238844291b3108c46c491b89a249b4481c4f111df1db43e748d988e249b4221874d0f952306312857d0c7d20c606a815a900f246c46c88c1120620c4403807900ee2f5c23789030da21dc4477892189a213ba48dcc2f12421214460490398ee20c64608831120611bc03c807d0962133c62689118eba314a430c42f089d20c641884c10c92304a418cc2f124201e403e807b063e20c443082bb06321c3c3c38ca7041624442be8ca50a62246c27c859a982730bc5b6892098130e341e84bf78da205ca460c8c101c62fdc3868c7110c12f0e30391169183230464e88d9096e32ac609847d181230bc490860700fa32cc4608c9d11b2302423e84b71956304c61789210c0e01dc2038bc2998717c432c4cab995620c25e1cbc30cb132ce67c8658995730bc4908203122232a62be863d0bd614c2653cc2f124216b42d58911123632962be8bfe982701e403b8bf7063e304a650c7510f3d302603c807d19422f3c6044ca198121d7c3a6847d095e30bc490842508820e541cc89110afa14bc2f5863c993b130c64b890300fa01dc22b88ef09b211dc26e90e308123aba64dc4cf193312c42784c97897a10bc2284bf18b522fc264ac5ff0edd3236217845499170cac18b4c898c8e1962643c5c70b412f5e5eb8172985f30bc3d3929d17ed320625f860f0a0e0ffc2528c810b4132161d384549907134423c84f0990316c4264866298ff1e643c3859a98fb1e9c6234c79874e14ca63bc4b9100d31d63868c71a29a49ea636c4c9094d312623a8c490885319e28385a098cb12fc1ff84a498c71b3c3cf4c5d8e96315e2688c538ed213ba617cc2f188d31462858036989b133c24e4c498ea21ebc8af4c478c1e457a622c299068930fe3d3915e81ff03fc22a4c378a16142401b4beb89722faa617c47911dd30ae23f844301c606640e384f6985310bc2524bf780f201ec5fb4c25856202e25e7c4b3179d306e94a8350982f03ec2284c138e22218440386cf181f03a40b94c09897e240a603d2370d91300e09b819297ff141c2984bfb8f6e0aec91b831886730ce43164bf790c22fce15d831897e301f403d8bd097db0ce48af4beb80f201dc0e8817097bb4a8c5ea875e97af03a44304bd5a506457a5e8c4fd0b352f3e212849e97970a649344bc5898e0c7405c807f03292efe0ce80cf092a002a5dec4bf09552ed60db80b89757010c02f80bd16b61e745d4d1f30d292d6e0b6808a96a714342d047c780820f5c1e087c18e7a01c23dcc7b920fa0f8483b47b987ae0f6c83d46e79d5a1504751469d8372036c0ad45e183560b6408345b781aa06c40bb815a8b6b056c8e180df094900169149227000916365c68658891714542f043658912137a049c391071e17f2048c7c7012602441158db28123024c04883651faa02f48f18e7886cb024c2da4343a36a041a049c09304561f1a0c8c3650cb1024e04880931aee478c72280bd0685024e04887c70322122c049858d0b6e349c05e8d8b1b9e04743e045b7826604b434e458d8126163411687b88b1b015489040938b1a024c69380bd16a6362a049c0930b6e1a7674680bd1fbd16de049812117963db2049c29303ce028404f835b024e04e415b85b70dce094c12186e50dd64b148fe8789012602f471887450b96084c2de8eac81271a7472c8043012516368f18d4116a616346e78b531b160d6c9618d5d23b62f125a9cdcf02461f065e58d5c8f7f0a4c3dec1b501711ee62e68dfe891702443df848b23c60c3c74a80bd1fc91b9e76f80bd1c4116366a081671b15136e212849886bf47dc34d808c812302443e3835f032208cc2e6905e86bf02447d481911b660d7c827829306b6049c09991e3056e3d7477c8e790272094c0d280cf008605ac7ea808b0d321a5455391fd0622070c0848155099641721afc0911b661f1c82b904f1f5204cc8f18ef91cf2010c0b587b90d6a136c3e040918f8e08ac04842ad86c21962056d16f069d02463e381910f7a02446bb82ad06be0a4c14181e700f6018405682b704a6090c372922723fa4ae42c686e71f7e070c5da8f931d9e27ee19f82d50f391b9e20f85cb1f810d7e0cf83438b1a3e4a056c35b1f5d024604880ad1aba4b0c6e740ad9b9e033c149828303ce01ec030835b0686349c5e58d8b02d202b21a1c35b019e0a4c14181e700f601845e58d8b068602b65ad80ac86872f2c5c686b3175609b458240ad977e0ada048c0ad06860a0c0f3809113f605a47ef4091810e0a4c1ad8133056e16dc1298090868704e41af82930506079c09682b704a6090c962869d16a63c3a056cbbd015a0d0c9618e8c868706fc0328342815b0a0c0f38061179e))))) (q (q (q (ReplayFast.packedGroup 6 0x12a426087e501d221022c5cf9f096e180c3cf875100fe020423884230ff6071c22180e3031e1f940b38fde866301fc040858b0fca0c7419887ee8ff7338c27847ef8b161f9418e84b110363e7c03f808110ee180c43d84c7032e038c6508bd68b170544258848910363e7c057808109be21ec95184cb0ec230e43cf43338bba09963a884408113162c03f808101120994199831d06610cce2c580890666099482487fb096217fc3f7876f0f4e18548af84830fd11fbe04280830b5616b44058b8b10051f6e262918684cb40dc3f083330c2a17fc03f80830fde12dc23f915f0f4e1dbc132825d1ce50cce2ff807f01023e7c3f2831d06663db443b84b70f3e1d440ee8195031e1304071905e86670c7403f80810663131481a40898b1617fc25c87db01123e7c43b87b720921d6c43e8151254621ea044c7db0972162c2ff87e11d8202242d6876f0f4e0cc487d847911a10cc676087e10b161f6c2ff84b9011216b43b787a70c9a1c4c1609049066a0c540a890fb08f2239a044c615097217fc042807f00ea020c04088230f3e1dbc3b687a722be11e404488f5171623aa044c2c1097208fc7678fa51eb639cc8278333066202240b48d0b082e13ca411c08500fe020c2d588231716236c26183a70825208e057808111aa412447f84e102a2133c7d847db8972162c2ff87e1010a020c23f87db104618548af87a70f4a1dbc87e85ab0b5a24542d2885b0b621992411c47f097217fc7cf88178ede31f23edc4b908fe1f6c3a8843902ca01fc015801b102e03a408084430ba6457c70c8ef90f4d205e0428083171611fc25c85ff1046205c04280831716222c11f90530aea21ca411c5ff0ac6208c7cf88278ede1e9c3194823810a020c5c585ff102f43ec3d38ed90edd1f6e2ff87af0f3e43ec7cf458b8fc2206c40b8823104e1f6c25d82c10c2a162a415ced71d8e05a470c458b8bfe0214041847f22be1e9c3b7882b232a13e42d388350b12162c827482b810a02042108425177a20aa413c615063a209c2128e3b098220aa413c47f096e01fc040915f0f4e1d2c22180e320e1205e3f080b100fe00b404090491056087c261881710363b0405880af0102054479c8f9b05b20d247d648178fb60c7448347e1a0ee3b041838f350fc2406c40d82c1016200b4040821f178a244c3ed8e2b104e0d541b18817179a038c0998fcf05a64124379882b246e054418a8eb91f3208d46b448278582209a71dc0850102108421284ab1055209e30a9185104e208a715c2c10c2a38ac26188229c571f6c413ce2b08ea209a715c81701d20b4c37e87b122bd244e40d8615063a244c41184b708fe457c3d3874b03ba01fc0408195031e1304071906710552f16058802d043e406c40d80af004602041ad83611cb238ac5e287da9c5705945e68fbf16aa3f3a5e6ce4f1d920c3c5e64d7f80fe020c1394c2185720b4a489c07f01021314483c0fb032d215e3c886a68fc33b0481b8857016200b410f82530106080448387e11226365411c82351ff217347f94913816201fc041822b1d02354468d835b1cb236bc6bf82d902d21f923f0c1390266393c3f049078036020c0408f97045644846b548818bfe0cd4881485b866a220242bc8571d820c1c79a9037016200b410f8253010a01fc041823f10b60d6c72c8907171616942e485bf18420c3c715856b0ae2244a715c25b1d31308601680b1043e01fc0408c2104062202610c25b1c5638dc16c8e3e920f222c4058907179a130c7e74bf797ee19325e6c07f01023084764485b90ae195c05880af10b60d241b64907897e241a42dc07f06ba2f341878e3a90af41dc42d88569d0308ac1148daa9c77096c12a8e8090b70d8c42d8ba78c12196242bd03720ee2e9c03f808301020d8442b8fa3179b01fc040825b04aa38ea42bc355179a054442b8e4f061e3b2242bcfcf2092215a42dc2010406216a727c0831d86393c0b4816b1da5393e761807f010638540b38e4e974f021404086590bca3efc2558bcd174e215e1008856979b08043f04ba780fe02040a88ba7179a05b460c5077816202bc042834902c5241e483880aa0e3131c0cb5067884a110a82fc443084a21f2824c085010212f48245037898e40da82ec44305a6415e37e87529f4738e412f8fa2a09310bc2555037863a01fc040903583ba065279acf35040221b279ad01b10753ae616c822b1a95308661082d91d723cd40b68e2aa0370c6c801c07f010609d2760c0af0056045a610c07f01023e1c760816d1c6d2dce0418081063230845b94ff78f0e1c3a7c4c7990ef214aa761c07f0106020471c8f8902da3b0a79fc7870b2d241e0a889069db3205c2d588669d9301fc0408e539ca63b22170c61505c1394e79f8ed902d6394a7f2d29d0e013e368a887ca9d933b247c64fdf80fe02047c58e3d02da3b1a170c2e11fb3457c7eac6870f613f3e015801b02013e7e04280830b5616b47cf888a9f830aec8984fbf8056006c30581009f57133c24d4fa9807601c495387949f3f2e2c4404f9383ba0daa7b6c47f10ed3d8e30a82c1064a45c27aec78b0f953d4e65084409e87195c1b84ec99d9205b471f4f3f82ce05a470d4e5b82d6396a78bc29703de088277cc60504ca1dba76fc5ab0b66464a767c5ab047e1edc91b831283eb07d40fb85fc9d0f01840f1866a9cb3) (ReplayFast.packedGroup 6 0x105401d883304a60c7c18d83f702b6077c0d2819f1f0d20ce0348ef31dda02d401382490b4a3b8c12b859110653bd677a822f1e0d3bd677a822f1e053bd62a0828b083a02d4013837b0e8616042c8824b045e3bd277bc0b500d601a401390511e1a3b9c1eb83dd1e163c4c20185c71e1e3c5420a837b051615043a185810b22094477b5051a22e04c405a806b00d2009c89591512022428c1eb85c7213642cc201841d05161504855837b0e8616042c8825120a145461dc90a0a25744ac1f283db214d44ae85183dd2161445e033806502920ee40358487089a445c891d12307c60f5c8535123a1320f7484f511780d2173488183d72016442e11790629d8f08ac76351098316026a881c06b00d240341198e730b9a429a87ac025003206040804f9180ee00ec04686990d2a47f439d8211020d2e1e0b68b869caf43d47c8816b1cad43d60b681671c8543ae25f905ea1d3130c64250e38c1e198a870c3ff0b4142de13682b6a143120c23b88f6a1070ee4243507ba61a0fca83bc32b230541c61bd83f29a170694685505f816600948c64327884a11043a4875b246e126c0b381d5064e0c4a82ec0b300ca1924829c4e10d71413e8218d351a2205a46995043a086345c0b58d66a08705b40b38d14970f02345c380eea08301940338d55034a067c6b78d8302f6449a81bc28b04fa375c2e48db8a06b1d2c3b484b709e13fe603580650ada0eec6fb4ff3884645ea7efc31b056a0dc27e7c4b10d11224e2bd88929f7f1894181863e9f63108c2204fad8afa0eba3e3c3750f8d3e8e035806900ca367c7cfc23520013e66238847d11650ee644183b89d8708a41158dc29d7301ac0328e070a8237ca727c32305fd341e18e884a87730ee46838069207a393c74c8233045e43942e690849a0f0ee47278e991a0e01ac03480671d723d5c7bf83db060a21c43718ec29edb1c941cd4eb99c9e11741dc8e9900d201ac8188233045e437c2e6907e9d3301ac03380651c06358422e8df49c9f341c05a80b31c9e3a641838305068e206c43c4e999a0e08ac727c0b5016601a41838305112e0d1c43c832f203d341e03288831ba60ee4441806700d642bc8528f6f07b61174459489391da084c43c48838166138a087c217236a043a425c64922b5206e03380651ac20b646f046398c7241048188539208518e631c90df0a76438231cc53d0a8243a21dcc3b90c7602cc03484e320260ee431c80b309c618ec03585c7214a150485b4639877218ec059848509c600a400c857b0afa22fc46b890f075e0e6484e43b988de02d4059806b00d2121440d83070c720c1409b813d068e341c44183b90abe16c430d884a87733a641dc484b80ca198c3e7876d09de12dc449884b065e3db2441c06b00d221d443c8883096e18642af8c2f89de16c461787669a0f14dc1dc821310ea3ae443c481b890a11bc7cc88231036393c441481b9f32341c05984e310353e66312863e9edb0ae430d91730f961c0c16f822b045a378a7adc32f22e63ce61a78f358e3e1f4276cc2291b893b5e18f809904ed31c618f8c709da7415c93d4ec9a2d21102763c06900ca366411a8ffa9d87084c45f43b980d201941dc88bf11ae23b444184b70846188427787690ed61d2c3ab844108ce0f541eb8da6877301ac03480671d8622cc3eb88cd10f2225c427856d096e187c15c8fd31eb240cc77884ef03a6072c06483b90ed63324381832d05bd3b0e76188b11d7312dc75c84ee9d8701ac034856d077640ca75cc4230ed21dac3a58757088245ec1ca8847040e14d445c4e4f90e221e472788749d33235c44188a3096e13bc3b587710eae1c7c114834f11da108c31082d908d13a06282855c9ce701ac0328dcd045e41925a8c61d16a245ea727c4b71c77108c8bd8e2b89de1d543b341f98bee17ec0fc4ca186ea0f4c1df4c7d804200a4017803521f2114a61cc29d256d2f36065816b02a92f1614080bf24312dce0f8821e8e870fd42de87910e852d760d280cf021d245602f81ad0d4d244e1418216920f0694067816716b90aa6031854100fa16440f382a910af090c37587890b790aa615488570b7923fe60d863291eb060441848eb8f321e1c2ca48e78732236e27e852a91b3174c2ea905c91ab06d466b48d1896e236243ec3ff082521ee25884cf093121de18f809904e5216e1978350907742846eb83d72151202e6cc900b07ae40323facff5201e164480b458ba0360222198c5ff090612e45f6408986620b0404490770b16202c41d80850106216c4948b8b0fe9216e824890d096220ec2d5823f09864124486860b16e605448a48812901702242c5833111c220ec042808310162e2c3f28928901720ec3fac20312311f9625b860305820cd476747e184be39ca2c5c85b10ee1f943f0858b2092202c3fa458b8fca1fd443b87e50fc2162c405c0af0102239c26f880a8b171f842c54877810a02042648877097e12a243bc7e51081216e263831d0c0e41dc32c4841899e239a41ac0850102130425448238c4618fa3f2c3310fc202c405787e509be0d24268881b866a424a405c1511f61200e05887ef805a087a3f2c7e12092162e2c5863f097e021403f802f003615f41d784128b1702bc04280810bda138c25643318fc20214040881b1f3e0cc443e904910ee180c25b879f0ea221ec2c58bd70992)) (q (ReplayFast.packedGroup 6 0x20ce13e865e8faf0f5c0f5806b00d21f5c891900b0b9a442a3ebc18703d60f5c1ee813700062f7c4198f1e83d71f5c0c3813703d523f60338065034606b46a645f58e3e0d3a0f5c0650bea23f478783950abe019c0f584631a620f744198ebe83d701942fa855f11fa3c3c1ca81eb07ba20cc5e24d0f816a0ab45d082b6978b07ac20d806900ce3bc475f8403081a06b47948e2706f62f146878f330b9608bc7824bc5817601f40348ef1016a016c013872d242e4bdc914921907ea1e54141858104a6092c77d41eb80ca106c034806700b634c469b81eb080610340d68d411a220dec5e28d470a7a1eac39692f707e6122424a905f1a652f1603280691a6e016c2e385cd1a9234e468792171789381e342863291fb061c2af84c90fae01ac09b84031e42381c2058449094a12141d3839508de39cc47e89090ade18cc39c83e69ce701ac24a905f1d99381e09b848700ca01ac69f80691dd618ec1198f268faf1f5c032806b220637323ebc7d7081601942af8e071a7601942018dcf1e1e39cc6ea85cd1dd139ce1bd806500ce35540348d9908361cbc02d853d0f561cb497b83f3092a35bc87a86589c0f157c20d840d00d2019c1ee8d8d1ee2405474781ad08c602ec703822f20d9381e034901500ce3dc420190ad00b6172c85c828b1dea343a6c6c5cd1d8d1f5e032818700d601a42268d3b1e1a3b9c1ee8f130b9a08bc77e4187830e1f5c6c6840b00d601946e1cdc31b9a0f8484c4dc387b60f4c6e54d8d8fae061c03580651ba2428c20583d72135350e1dd902e9723184c8af47d7830e019c032840b0986131c3eb8b911de6050c1839126972301ac0328d431e460f5c78e47d79dee061a16dc1d109ed061e797855f030e1f5c16d48ed8c5e224e8c082d28faf224c3eb8ee491271f5c034889307ba421c117903e91271f5c035806920fa08bc81747d780d60f941ed84770fae13ac793812f1fd91f5e035806920ba13ac775812f1f990b6e0c38f2f00d20b6c808822f20d10b6e035806907b639cc80641878abe01ac034806521420b6c3978dcd1b3237445bf845907b2375403380650cb20524241818711ee449c8bb889285b74284797855f00d2019416d812f0fae1164833905d09d635f23ebc06b00ca42aa16dc06b00d2019c0328dc31be6357c6d1841b035a118c16d82311c090b6e3eb8065172201a46d180671abe01ac6f9805b0ac6171c0978e071d72363447680c50dc60b6c47b510980d601943528658a143157c035806900ce019469f8d3b1a6234dc6a1846307b2351c82ec48311ee0c144494f2f80d6019482e8f2f1a7e350c1ec85cd1a8d3cbe82e90a107ba0f6c2e68f2ea14301ac79183e50b9a3c9a82ec55f20ba01ac03480670b9a172c2ad90a107ba0f6c81f8f8521ce118c2a088eca14301ac03490a107ca08ac81750a180d601a41159032a0bb01ac032905d025e17342e590a11be642ae2758d88a14301a4035855b00ce01948338d5f1b463ae423188eca0cf01941ec84eb1b21417603580651b9a37441ec85cd1ba941467878ce09f0f1f143d44f3180324422795c73707d93c3e01480191e17182c30483ae9e0f04dc6e946bf8d7e1a7a781c06900ca00a48968f0180e61aca77fc4b320cd3b566ea83d51b950dfe2ea82d286fb1e9c8bf8c2083d701dc03e8d11081235020f4c1eb03d21df216dc5410516486490b83c7002a0dfc1be923d05b60b5c3168d458efa1e922afc0650abe3b544418d4499eb019c0328d31033e01a469b806b1a7e016c2e685c71a72352467a80c5083a150477a83c7002200546644ef58e62485c89a9219001a0422487c53d121e247a76ad1510abe01ac0328ed51b9a04dc6f94def9c160f546f74ed58abe0ee476a90a100ca3bd46e881311b053bd609b812f1b193b562af806900ca3b5477a85cb1db20f64116806900ca368c09b8d989deb01a403285cf1dea36641168dd49deb41741dc81371de9243e2b4856f121d3bd60328ef51dee19645cd83d917253bde01280190986131c0804ef586c202d415b8ef5063e3bb276cced91b4d3bd60348065090638141168da29dab157c2e68ed5026e3ba603480651b3208a46dc4ed58abe17341dc8ed51dd23bce241847d11b93ba603480651b4608a46e14ed58ac60ee407d84c31daa3ba41ca8eed090618cc1f687398e721eba776c80f03a222aa774c0b300ca113c21784df1c060f4c6f64ed589864174305865901f6171c05a80b300520064013831b11ea026c1248ed5089e104c2fb842f0b4646b276ac3b901660194201844b177a42842708e029d7701e432f455f8abe3aec09b8ef68fbb03ec3ee4ebb9daa0f6c75d8ee580d23b8e11582350b9a401276ac3b921423aec0358069205e1734117907c9d77157c77b8ebb1daa04dc1f2806b00d208cc8174ed587724284035813721b93aee1ed8ef70abe04dc1ee888321c9157e75d855f07ba220c798455f816601ac2718f248ab7157c2f5855a9d773aec034806b1dd63b162e6822f1e013aee82e83d710662f7e01480190c1618241d78bde9067171c41980691dd217341178efe90671734201840d081619644198ec51c423cac03b841d1d753b1603e84151d773bd4059805b004a0c7c18d815b03be08bc76a8e171e0e3b1401d828b0cbd20ce059806900ce016c0128ee51d763bb470980c319ea) (q (ReplayFast.packedGroup 6 0x1dc438f836307720f6c1eb90510006196403489a708160d741809027217a0b644464363838e02cc1b188ab03be0c7c37a88368fab061c17e820f07ba00f41ed80c901c6019c032863302861ebc0e3876d09ea13dc15484b709722e0435a42fd830e0bf4107845d01c61f5241dc32f10f11ffe38d87e3a5061ea23eacf99119a130c22b83a7109e081c4744739880e348a17ec18701c6019c032814300ca2e4c0348da30d6e06240c382fd06ba0d8c6ef865905b20c040ee84c310ea1f8c074883c85fb019410780b3030e077c4d382fd1a5201dc0218165038e2e4c0348da30d6e032405a805b004e1ce4701911f091219640bd831f1af209240d28bcd1b6a1b048fb81e723fa19dc1d981088e73061c02180c9041e118c15488970d6a48a48cf808d01de02fc25b835309ee1db438e42fd80ca2e4c35b82fc83131ffc5dd81890d761cd410780651b960dd476a80671aaa01a46cc80b300d6171c41d841d0a820f1c23184e31ba50626107806500d62eec3ff8ed50faa171c41d841d0b9a36e40348d99206e019c6aa8187019217846e48dcb00962dfc39780b300b6062468f80770e7202fc202865906b241040ef873b02ca2e8a0c4c40f0cb206241ac91268e73083c03287ff1b9e105403e81871776372c02583751daa019c6aa80c900d236645bf872f00b6021c63984130cae40dc2e687391b7235bc05f81a525712eee0c3806500ce1ffc6aa80c900d236645bf872f041e016c2068d1f0086100c2058dcf082a0dec10a8d8318e61ad45dd81a51ade34e432c4c7380ee01a40328d9900b630160f1866e97771ffc032805b030e01a46cc80671aaa2dfc2068d1f041e100c6e7841506f608546c180c9021211742318dd11ba60ee488f8487085e2ef469c884a842b010c03b80c9033e34f405e86990d2a47f4339873b042a041a3ffcd8d041e0f74034822b20290aa60d684630211083e10791030551083e10787ff05512a9e11790328fff1ffc692408b84be022a4fdc39908e643423ffc9fb0b9a1ffa4fdc367134e01ac03286a5016619640ef831f016a39624d3c0b3098e077a3ffc06b1e1e33c41f18cda841f0aa4035820f0ffe3f5c03580691f9a08cc2e68fec8fff0aa4107806b00d208bc7e647f986563e1a3f5c0b501660cfa3eac18701c6019c03281408f2f02cc012818302b5083e05a80b300d6019c107819f03423dac7b9879706aa0d123cbc20f033e019c035819d1e7a019c0358c0500ca1a9439cd0eb0cb1083e1548187018200f4059806b004a1ce43cb87f90ffe442426184c7097e102c0ae8e570faa1fac4d383e3072e083c34c8d3d1d4e17341178e84841f00f4035806700b608bc1078f810b9a3d82107d1fd01921e741078672934f02d4059806b00ce3a747bc8fbb1a7a03245538699217647f42f047ff81c601ac03386090ca63c3c6028cdb17760664064816d170e0e643ff47f980d6103420791090c16181c66d83e1090e33b23cbc2a900d60194352818700d231cc3cb8b051cd11e5e033806b00d23d440648c73018200f403286a502da34f45c38699087247f44d38797205e121c1dc84cb0cb2212c26387f88e730aa40c380c1007a02d4059806b00d2019c02d8d410e7235242e6822b1ea239a4800816d1a7a075434c834b069a47f44fd90189a930aa403580691a9208e48194d4984560aa26a0c2a90cae195403580650d4a02d48818d25055a42da39cc2a9030e030401e86d5245201ac03286a50caa195c39c8b5b04a6440c5b58d2584563e8a5b5c0b5055a0ada39cc06b00d239a411782331d0a173475342a980ca01ac0338d5b030e37341548b6b1b12067c06481090d6a01940358d891a921ce4021804b1a4a10346f34739a452019403580671ab603240348d9f00b634f4692840d1bce101c39c8df11b620ddc6a047398032026c034806b00ca367c13487389a7b05b469e4d49a452019403580671ab6362406480691b3e038c05a805b004e05946388d3f1a4a10342038de71be2012c1bb8d41049236c26a0c07b03ce19ba69fc0431a7b02f40464b6b80d601945b5813d1be52dae7cc806500d6019c23780e30166009469e8b6b1a4a34fc6ba815d02f2050a69fc0e31a7a34fc3f8815111c534fe032806b00ce2dac692846f01c6050c032806b17121a943da4b6b80ca01ac0338d5b0192417c6ba81a516d634ea69ec46f192e233269dc04302d603ba69cc0b3004a05ec0ad4d35808633d605e8b868553019403580691b3e0aa42e68739845236fa154c2a90e711f5e29785f708a91ce603580651bee01a46cf85751ff208c448f8dbf0abf172c2ad42a989a20ee20f5c62d0e720fa20c3c06b00ca157c0c381eb0fae0aa469c806519ea04dc69e4cf599ea01941ea81371a8d33d60338065027a04dc6988d3508c633d2154c7d703d6157c035806900ce019402d872f16fe34ec6e68d991aaa372c20d8ed5035a118c1ba85c70b9a40dc41d8db90a820f1c39a8d3f1a3e103c20386591b9e3cc4154826b1b5934fe03b827d017e1aa269cc1371a7d2f7e13e8bde9a6f1324059806700ca00a401286490c6244b48c784630f26238a5efc2831b551f5e0c3806b00d21f5c5ef900d026e3baa699c4c708a92f7e5ef83e30fae061c881806b026e3b14793408f84be023a5efc06b03d61f5c84c8187026e3c6a5e2c5050a5d) (ReplayFast.packedGroup 6 0x1a40328043015633d46be40ab810e02cc032805b0156362c20a82bd064e360467f84df035a138c6c7432780d601a403285cd0b9636442ad890e857b09f41458d810b96364a076c3650d663c3c1ca813d08de01ac034806500b6102c1d380ed0b9a172c32c855b057a02ac5b78d8b1b22364c20a837b0a7a0a2c46b8743096e161467184f6857b01a4035855b008601dc064806500b62dd46be8da11b4e22ac6d4819f02da02f469e837b0a7220145c386990d2a0c7c25b86730e421cec417885f057a0fd41468ece81db010c03b846f019201a4032805b0b1a35f46cb8da1033e05b405e8d3d082a0dec5c386990d2a1a6c25b86af23fa19cc390873b0db203b415482bd07e609ec193458d810e019402d80ab1b02362c67f827d082a137c0d6908289bf016c0558043010e01dc0648065004a19e43b882d924523614046816519f6410a055c04300ee03240cf80bd015634f21b2c13d06ab0324059806900ca016c2068d271a2e346403e841506f6067c1aa8d1d018a09f44d3877108c64bdc695836507e50d561bd841500ca01a42068d19016a009c2e68d2d0b9614f4697828b0e8616042c882511a350856201824a81571a6491491fd0ee2042405583b3042909b6250815c8497090417e8189027a061c064820f00d2019402d826d0b1a092c26f866f033e101c1aa8d9d1b7a348c13e80c502da34fc914877086ab101c0cf80c900ca016c1ba804b07aa1ce426483b906aa02ac050841d0ee248a469e8d2d0b8e34ba1aac407033e0324034806500b61f5468c8d1d16c209f406285e10cf20d5416a87ea8fab067c034806500b605b405e8215106e369c6cb828110351ce6025837500d2019402d873908c60edc69582151b491ce60cf80c900d2019408486b5245234f468c8d1d1a5609f420d89a68cdf137c0328b710bc20d5405a80b306891786014912d10e9137e064806500b617841ba83d509be02ac05480a1083a1f5439c88e90cde36442e38d9291d301946e285c71b8d206e2e38da88e7301946f185c71bc919be0598065004a0d340ea816502da059c0ad84071a291786064806900ca016c6ce8d871b7a376413e819f018a0d343ea81d502da1ce2125c20f05fa09042c6826d031204f40c380c900d2019402d824b0cde10541bd84df1b3a361c6de8dd904fa067c0628cdc89bf0324034806500b6012c26f8d7d0bc2361226fc04b019201a4032805b09be36ec6cb85e18bc2301435a44df833e0f5406480e3016601a4032805b018a206c6d38d9b0c760d3413f89a70faa118c0ea8da502da121c26f8d19081e323240dc0c5033e0324059805b04fa19e44d3846309c6206a337c06900ca016c6c58da11bd237046ee819f07aa031413e82d91bfe19e420e85c71c01092e10782fd048216341368189027a061c064806900ca016c1258d8b1b4237a46e0819f06ea012c062827d180a1dc2125c189041e0bf4120858d04da04f40c380c9016a02cc032805b082a0dec4748355165e1e5c5a2804b067e0b5412586b50f3a1d146b3424b80b64bdc33783f50b02092c0f2806900ca078c6ca424b816a009c135824a968b105406480b300d201946ce8d871b7a35cc0cf80c504fa059c0058bbf0912137c6f64b2f8cae104a4d3c19f018a3322474c20f03121acc17e8241027a061c03288e90826131c25f84c320be410c4d383b908c61fc24d3c48705f923a62078659107b182c30384868d6702d4059925302c51636032802900fa163489686b28b1b23a441e807d00ca103c203858c91d320f403e807700ca2d841f88d2710eb101432c483d80f201dc03d80b5016601940128027107a345468d8249063e056a41ec07900fa01943cb84071aed1dc635a8771257120de064873b16911f5636b86d323fa1cec3b8c3b7021109b612082fd0312083c1368186858744dc1e3426d827a01ac03480650b9a20dc2e5855b1bde09b432b884b20be131c2079043100a14e42a08da684db01942e688370b9601a4035855b027a0b0c78180e30cb209b424283b90faa118c3b88b6b18e203a43f8426d9e06019441b82ad16d602cc032802504a60c7c136830902b60b548218bab101e15d4696483797360f545c242c380ca361c1ea85cd1b210906120820f07ba0bf40c4813d00d208ac7e985cd046a3f1a120c20f07ba0f5c0c3803d0192016c060819f0482102c2078405107a08bc1618e8320f205b420a8f90848308ac12042c3833e030406485cd0b963a8486b816d083a3e42120c20f07ba0f5c0c382fd0312067c060803d08de0324034805b106e20f4201887511d239bc81c8d3d170e10541bd86990d2a1a6c8fe86730e421cec36c82a90f3a0b0c1fa83f3048212c419348e9818200f406480690c76173411a8e61165e2e1a455c41d082a40ea43ac07700fa39aa41ec06900b640a473385c70b9a01dc69e902b1ffe1a5420e82810e7520de0cf80c1007a000c064806900b61034203902918de409431d85c71a1e196403e841520563ffc3cb82811f3a4ae40b3919f16891f5646683bb11ad1dc642783bb10bd0d8e0b681671c8d0bf60c382fd041e0f741eb803d07b603240c480e3016601a40338065005200643ea836308c60aa435a88f70286467c18381df02ca03bc1158439207e3eb48134363841e1f5417e83db030e0624071806700ca0ee40a181c709ea)))) (q (q (ReplayFast.packedGroup 6 0x1f3c74ec76d12413a1626886889d0730143ce48c1860a2302739c5751451399e3018f529cb718946f74e5988fe12dc68f46f783a21bda71fc1c706a538be24090fa9c0315bc4194dff8af637be182863e9b5b03a425d8dac9bcf11d454e459589fe16cc2ca439387260e1c2994dc788fe37160748d1e9b8311e44c14dbd83a224126d6c47f1a3f236468f4dab84520d3a6c9c5b314651bde19786f69b2314142bb85309a3315ec68c4d8f8c0a2fb26c6c4d1206a1e72480c9010fa1362e2d4876e91d713f42d488ea9b1338fc72586611c9122ae45588589b0f05444bd40f781ee00da6c2d1810c65360e30c84d90d11360647784ee9afb13c48a2862c9af3134459540ff89860ea407f4d758e1a2f563078bd49adf0c6c5b64d678bfe180453448c78016231a6b2c00b1121358e0e88d55865e2f5a462c00b1189354e2ff860510d1353e01991ac99b302dc66c4d4d853206ec1a24d49829a2fca6a2c47f185618ca6a0c0e305a534fe957915e9a7b11e458a4bd18b522f4269dc471166d34e630d832f0cc934de071814d032d30ae26387a70f5e1d2c3b68c2a804f13fc30880269a5f18147e04d2d86561ea48aa8b7c9a5749ec8c087a89a530a6c66c4d2783ee14c2692c3231a470c6c15a830106d11f8e3f187ca81b706e406d815c9a3f457c46bc7a722fe1d2c46b46f78dee308239cc60f0e721e121bfc76f0f1e1e9c8a6837f0c5d34762bc85051a31346e2bc8bc49a33188c2ab4b13899e13445894d1788f2120c5754d0f945e28ac51b8cdd884a21ec3078cdc99ff132c86d4cfb899e3e1a67ac56f1f0d338e87e87d8983f108c60f4cdda2ae18ba653c5df0cb1306e2118c1a98ff11fc2234c778f8a457a639cb7d0e261f449364c6f8776150a626c57d0a61312626884f098830e6489f4c39a25e1582619c4030a6503b623880e903a203b43ce4c31816a00da611c10308d1307e0748c1b8c263122449c47511250df61be90fa980b1d4c37e8c2091270ae4074889321f53006307861914b52fde9368a5897bf07445ebcc1b21f52efe1d5853297773c2478a86611e212e8e2ff860314a12e1e3b787a70f512e0602f8ca696eb14f417e48478016211a5b7c47d08fe2c325b5c47f08e223da5adc4d114b122c600588b0969307440b74b45a242050a597d1210281244e23e84711475243e0f7829704a123f606a810091d311f423f847115fd077e0d881de91cf4a7c33248ab8c0216a445548d78886176c16948ab89fa31fa43ec60301d22fda43ac3091971217e23e847f14891d0e20c8742906f186c63b408b818a022a235c61308d5163603f858c811f032c69d4045808a023a419c5a911cd20c625f887c878b10741e2482f80862d6a40dc4b118991eae03187aa900b12c48944189837a0622136c1bd04d920060218d3c8fd706fc61c47d9865e45ca3cec4b717ad1e5602f879c8ee302ec3ca40a780f2191c324807d186644f4618807b18464ac460f80a7188217c42f487708fab19240b080330c8e470c8d681bb02c51a96059806500d61a943248d3720a51bb614b86ec8f831f6410588008f2f01e403d8bf28ee315042b088068e734a0c31746b38bda18f2003c29104490006003800100221f021b3c36703bd1a062fd82fa89eb071c27a466fa35601c21e1c3750785197e0f3891288d711d4211846a86c70d8c72d8f948c6328fc57780e912f5178607488d08b1b019434044df885e129a1b2c1bd10610d562fe838b064f144401b42fd8c1e4664331424b8a960f4206fc0df09464632107c22b1f3d062625084e0830f144c1fe85a080b7016c49582071271016e1008203129900a623f84791199009e6a2862e801701a4033820f031200a4005802707b60f747aa8f850b9a08bc7b2402780ce01940348d5f1a9e0f646b1847720b9002e033806500520624107800b004e016c09e8d4c80b70f5c1258067027a102c7a040278016019c03280290c62083c0c38027007a0f5c1ee82fd064e1964033806900b612fc82f840b080a3d3c7be8e2f1e763dec2e68077082a20cc7af4327881e092e1eb82fd06a9009e0c3802900ce01941258d13008601dc0348d4f0016083c05a805b004e34f434a8721064e102c25f84051ab2417c6ae837507aa352c20a83f51ac6197c2c085cd04a22f7a193c06500ce2da419342bd898e0662125c029001601940338b690c622c12005c0290312083c0c380b300d2019c032813d06ca0e541eb804b07aa353c6a68d630b9a171c6a98d65018a09f420e824b0f2e101c6a58d5d0196059c0ce800b092a12242708d608497019403380691a9e17346a9827d1a9a0314125865700b6344c209816d0cbe0af46a588fd20be12846b04365831204f403380650052083c0c380b500d2016c01383651a9e35341258d59081a100c6898d5d008610541bd8d3d0d2a1c841f983f50912160482f8d4b0cbe0a0c1288d50811705b4045436580ce0f74034836504563d621b2c06700d2173411582351e910d560338065064f18c432c42fd80ce3c3c60042bd80ca019c0348d4f00b617346a9827d257248a4045424b816a019c032802700f601dc6a88d1304d60922120c4c308a908562598425088103b63a5876909ed02ae33190ff22bd00a617e81870312083c120824b042a04f4076802900320ebc2428355003200a41d784390192) (q (ReplayFast.packedGroup 6 0x1a7a916c31d06ba182426386590be214cc0ee8c618d4a06540cc808123720354630805902c60e1e1c38036998703240844c85856a09da1aeccc30c120c7491684c50cb2478c397923106ba458c2f984c502fe3212918c609063a131432c840702c548b666184c7245948be14c8250a45b0c748f186090cb217c439785330812058c1ad835d0d4248bc91681928d7f191c5f386bea45f10240b186472372026412786bea45b04dc47486b6a37300d401891b9216744b40b14cc3a166103491684c50c12330c2994f49885e3d22916d0b3098a10340c5922b88aa17dc2995227899e134459852258eda488e25884eea43b061432c521b8b62168a90aca090b66281a5d1c6051745461630c9184a4230bdc09582fe91230a74110481f9122207a907c0b709c5482e8f589d0a1cf080482050b3898e182420685330be2025404c850b2416478c03f865903161e8c24390b321ce00da66ec9d319ba275a906c32b06a1482e20690268e7316ac39c52099fde43241a69084a40f133c53b508986124222859c0670285422684890af0cc242ca7f8cff121120d34674520582ae129a901ca8108fe2a32900c56b13d147fe31390750bf929fe1958a7ea3f700f403851f99cce16ac1008a6e918b0cac56748919162354c0058891117e231425b832b1dbd47ae2ba91eaa3df27b48f5c56d142547a62d385c10491440688080aaa0eb0b2c83a51d993da11f44fc51018ff244044ee50e782960c240898142804f17fc0134db9a3b236e2872d0e7219619848725075859a00da117d0751bc608bc81051e5853e08825eec60f17b9478605b85c48157183c0554a7f866a29fa8efc32b0cce4a7c18b51dd837e0d128edc12511aa0bd26c9cd931469476611a82291b31475e0ab81d7032547566ea906d045e4052489c913148e11dc51c51cb884e13648bd51c9865619928e2c199032e075c8c647e389921f8a8dfc1150285239e19588e7062d2fee3028bfaa37b11f45674d1788fe345a7f0d09120d20d347f051bb86560c4a6dccffb045636e21c5c2cf071500060318000a36f0cd453951b58e061f2a8d8c6252361035e06b80d90bf946c616682f6a31f463c7fd82331b7146ae2638412a35346340c751a7898212928d1c609063e44463239110a33f084c8a15199865633e28c9c437094d463e118823b1b31461e19a8a168fc71f8c871481f8016207a8c0c23d2301461630b8b3aa3030fbc2cd517d9426082c53645f5854e17d28bcc293068d45c6844825f1d65420e84187b6a2af18642348662a2a73cd433242e58c32136421382e50cc534f623f8d3ca2a30fec01b5145838e4a42193c50f064d11a693e84688937176c24d510ba2164a8a63bc60f18ed2f569368bd50f9544ce23c847f13dd244623c8910a26316b42d48a14a0871d6c821512b8e421a5261fc615187d44a62d685a913ed448e311857b0c7d445e30c842709b20b94333510d812a0af2885c14d0325240e4818666a2130c1c7c94dff8c4637fa883c4c716d92406480926c9e2b12dc78a41af899e06ba881c0fb090a1142880c5b313b543d625b84b1163543ae25b84b115d9435e25b84b114913cfe3cc84fd1e7d327664e82d2a1a3084c2a250b781260f425eed10122bd24463098bdc893312c44888498a15715dc59350a1a33e1cb2841c75b093541e662e913e8c870c1432150678c2e2bea601c13d1805417e1538f5aa0bb1dbc3e486628cd31dbc3e48668a0a70a7c10f5051a28e457a821c42522093316304850519893eae2128faaa07315ac81c5041899e275a81cc57515e140de15c861505bd40ae153834e90bf217c522847d14a1217e42f8eb89a2f120c55b48e991d2345c8154c7f896e31fa81ac4b1163d3f5e2588fd6a0572c6423b8af4a04f14242995025a04a120c23b8a5aa04b29147ffc47914753fe623c8a529faf4a8c26589109fa713442678a529f9b06d40c948278bfe209a7e3c60522613f068d684129f77121418386449f2313147c84fad899624448794f0381f63c0a7d1c46f08ad350621085db1a813ce679c86649f3f13648714f9d9a720cbc79c4d419a8211527c8c4851f213e5638c83529b1b11c46c64ce399c61e927c8c0fb08ad318e3028c62969312e45a44f85934616b449e4d79899e35e27c0c32f24d93df6312848522f13dee14885ce9ef3189c28885fc9ed712c45a14f5f896212e44cf4f59896212e44a54bed8bfe2fb27aac4791ea7120c57c4f51896225aa7a7c4c31e9303ec22a43398bfe0ce27a0d29122bd3cf6883862c8e7315a439c85949e77038c61048178bfe205a799c5050aee14ba798c6db0ab53cbe2d485ab12713bde2d48ef69e5312e44a94f27865e3c8c27684e706a23cd48b94f23865e43ec6aa87a509d243f48b943558c4e0d52790c1d110b53c7e197911c9e3b0a9c88e4f1b8b6616548d48cf89e2b12c44f84f11896212e44c24f0fa2fa18ba786d1470c652d062d48b4111b538fe1518e3e9e1316b43b7426584ca236a419c39910660996132877a9e0b44cc46d4f0383ba066228dc51b22193bf623e839908813bee2d986170cc530fe15c9195187d3bde2d589d89de7177c2f185569dd73a743cf4ee9803e1bc2772c4d10cc53b5610983bb20013b1e2d485ab13713b1627f85b318dd314629a85310756314275fc4b90edd3ae623c8a469d43) (ReplayFast.packedGroup 6 0x13443f848a79136228c2f684c9094e0534306915f0f4e4a7476748a391361344427489b8d4a18342f5915f0f4e1e943ae90fd116622d43138ce311463bec05588a70b6216841f790f307fe226a6b2d27b02ce2fca671c32b18ed22d60058871116a1834671915e916b1a946b2483b9076225a458c5a3047a2fca441c3ef0b411a9693088b10d4a220c306800b22be22d491287aea4c3495c4414c17898a305a458c88324ae498444188b1029a1834005915f0f4e4a7492e8870a4c701a4033903d05b23e0a458c8b124c64982932d29d24a5498e059806700ca0094180815b03ba03ec0a048b18d4a220c458860d22be12dc8a352618166138c2f6925f897e129a92cc1512545382603580651bea1504704525788f222ca92ac0e9184122ce00588b2a4a70aec18a525185820b7a924c42308cd2dd62d880aa923f15045ba48dd80ce0b647b74883a492220c47b88dd005202cc2719243090e12dc035806900ce40f47c190db1b021834333866305b215044468627123d220e1dc86a591061a92927c4c116d91a9647185df0bda12fc35248e389a2133c47152478016491a924c8c70772220c26885df0bda133c47184bd0d4b1a94253524789a222ca921c4d111ed1a9635280b3004a1964920c31d02b53d0625b847f1e8148b669c91b52285486e15d877ca42b45fc15d877d0ede12bc6a052099b3215046e6514185824502900c2b50b9d47e63d391ef8e963ec2014c02908e22372045c0430115464e04c91aaa20713148814f11896e3c42694c59d1a51236e2d488da8b1b070c2c64045817e0112417c0bd105d3e56260919290c312f44304d678c0a359a33cc05f0cf11ece03c87b29deb017c77a4ef9833e330a685c0791a15098e8f782631df23e528f7c76f0e32097c1a94f098c023c228f5c4ef11de199a8e6c2af017146661058a24a30b143c897517181d249ea366c6cd24f5440614a8bb4993b327490650e783a212e427847c58f8a18ca872c4cf22e542ae2d186ed0ac1422603f80850825421e040808509550e9628483a50a5d30c60588c30a09747340b150478bf217ac17c5041a34a1a327f8c60f2309154e2a985fc9f5b189c2ae4433885e10cc8c64f498a1614c2693cd2704a11fe62df85c304a10fc60da818e86bb40241158dc8843308641ae84c7063e182477187f9075644841f880310cb21924630872f025e4712771c27504ee14cc158850b0a0e0942702ce05045640fa1f8c27504ee0ac41284219843211bc26383f1074e113c76fc5f718f10fc6474821885571a8415583f09d9f0aec39c4eb1847a053418b4eaf842a275a73dc255069d39ce2588fac97ef0e9c79943938b7e168a10cc219098e0d745fb83a708260e4c7a48fc09b5709545be4d0f8a0e31e266ec32b21252fde2838c790431281e11e8b7c8ff3191c5d347e5847a486a10ccd910ff20864619922d140e14d45d183950fca343c25b8bf70bb647e2503d1ef19b91fe610c8c33245a0d742b18577140e17343fc8cdd93be284c50a832b0c2e13fc2d986650f961f443bf871f1b561512503c577043230cc9168395140e337425b8d0f8402294266ec7e517462fdc2ed91f9118a2ca476f90aa97ef0804537832b1d9d281e5d189f9137e284c50a84b70576185c27f83330846280a40fc20114c51f961008a368fc31f848234387810a0e1a10ccd910432281c9168c470f621c7c73983ed865640aa10cd22d18660864872835d07da13245fb910087db0fb410c87e5234e17dc29847e59866131c1f69193245a207c41a8219072631421f6c219186643941ae87e5140e121c1f685308fcb4394619821906ba48b43f28bf7890e421c12f8eb08fcb44043f29040940f47ac90047f98a66121c1f6c50b049e343c825825b1d1108662b183ed043213243fc421987da48b42b186330f4e4a746198577103e131c1ae8a07106a464c5fb8413234e12a41d183ab0b8e121c0a68157006e39ec05c821903f208f46454bf7940e19241f68563186615dc87284c706ba182420185c70cb233745fb4e7b8682422266ec6330f621c7c299850b090e093c66e91710cc20d3c687c25504be39ea5fbc6330f4a43f43d3929d0a6617dc253814d02f6121c7f8832b0e720aec8fa8bf699bb3abc12f9084940f0fb491685630c661ec438f8577186643942e387e5090e281c0e386f4940f3fc450383230cc24822503c6330bea1ec23f2c6330f4a43f488084cf140e48548cc473986560c521f6d22d0ac615dc61984c706ba337439c8413072a0e8c1d583ed0992439a1f6c5630c661eb439b87a7253a1ebc40f8835232612a401b84871a1e05340ab87e5017208641008a291dc60fb2873c0ab220208046c94739a45a30cc2bb83ef0ac618cc3d787391a1f275491e8e9c8e73080451a8a290e7228ca3f2cd0f040228d451587e5142d343e92e89c099bb158c31987a70e9615dc66e83ef08260e5468790e704024402687ca2b042a28ba35fc6a10d7e058a66ecd0f0402337291ec4b713a530ce5ff8c330b8e319a91dc4b709ed30ce2838c32a1cb43941518c470f62482e38f8c5aa1cb36449168bb119d646bc2e68e7309c64392739d20b040239ca872c48721c9464e0ac91928e1719643858194a473138c2545235851e0a542d15233851e0922918d06104be3a2a8d7c0b7056d0aae8d782ab04ae))) (q (ReplayFast.packedGroup 6 0x1eac90b841b0356018c03a8081050a41ec90c80bf1ada200c2af4d578a6e02140408ddd1ae2490c6ab907b1bc1490e05784e2a0f70dec20a849520f61eaa8d9c6230ac637ba6fac86d040e24626d8c32f1b9134766d88d1d1be9139605784e49bf302c405791b29a3b158c311863f060a02c4016821f1a3937d605784e31bea134447d4df19bf214ec6cf4db1816200b41108d1d845a367a494cb8b010636c40428df11bf216444948d1d12390b3e01a8033059d4546217845501fa03ec1b280f522a1489626183a724554886019843523f32ef45ba84a4a31312e44b34f3d9e7a236a700c56f1c0145b625b898ca2a712e425b89869ea312e47a8514f87420fec2094b8b810602145c543ad875a14ca169c50b18f10afe19591532419039615f80e505a54506195802980524832893c2692441438e15085a2a1b3128488f410b8192042a5fac5cd17e94346303860b11d1415e7b6868ca083081c592503b82da016a39ec73d09bd40c69148800a05b06ac661500789f63e227f5c6070c162bd452280e913013c162d48f049fcf181c305885f0c1247641058d3b9a762c925b7cb6f15dd2a6e304860b15353f562e185ce9fa34bdc1f940b5809602d27e3c2bb047e0c627ccc50d0b453e3e30f90d09f1b238c00385ce9f1712ec7e34f838c160c7c8b64f7f81c649ec2378d8486cb2ef41b284a49edf130c1d3844e9ebb0cd430a856b1eae3f543d44355a0ea0d527abc21324a13b6676c822b046a401a6adc05d1ab51afe328826f0d7d356e02f80631ab5369e11b82291b4d3d163058649097a196279fc4cf21c511a6211861924da134423884689c0338042408f3c9ddf3ec4211914e9c730cd41608312872714341c94e079dde381c71c4f258b7e2d4a777c16d1c713bb6846853d20113b8619a8a7a9dbb0a6c1284edb8c3e084c8a04709a1ee0c943844ed18986115a766cf3510b53b2e30184bb0edd395672a902d0a7240ea72ac53d0a764362720ce4102d6059c72a4e419c8205b47c74e519ca2387a75ed12f0042448274cce231da205a47704e599d9605a476d4e519dba05a47664e399ca2059c71e4e0987a610fc4ba4e0782d63e2a6a9c201040629a264ccc991442334e10089ca9933081c10189ac8fdf1fbc05c4c55807e01c261fc0cf02112f8e067815497ab0c740ca4ba983ea09220f7c1ef0a9a08821e6c7d507992e6601d807096f30b0418a4b75837a056a5b5c07b00f238e21c5c03500660e2a492c4cf12f1247e28285790a610a5e0f78297043d0b8e02f806105c524268fe86730852330a47bc3ff1779238e14f822491bb03a4466c4bb1a3d231e2658c988d0b1a145c848bf8c0a30fa45cc47917a922d621184751c0e110a459cf5d0ccd229e324924e9137191c5b6489783b60cf41b747cd8f021f32446c31b17c521e63008f3e90e311d48fc8c4690d312547cd484f8a8214ec85348478c363e348b9483b836231523eec377009a19da3adc1f104451ab601e80cb02ce03040aa904100e11a960d6845b198519be20d8ca08b1f01945cc453f871a44f4669850d07a1137e20a837b077d0ee6065819d02a90d66126824903ee16821a3c03d0d5907a61ac8658816b0dd41e9843f073502ce4008ba90f2901a628385a28053499438c4019897a137a005d27b20ae1e72000c8470d4a000444b88b3003211bc00584d1015616c40144019816a000444b88b3003211bc05984e3026e04f42688b75001601a4033806509a202ac1a38f571fa236940f48eee868f01ac03385411c123fac7bf8f2503d303043ca803d0cdd02d63528001112e22cc2378b910f4a43f400586130bfe02cc271806b00ce0ae4268926d015616c401480b505b215047bf40b580d601a403390311eae14fc230877c805301ac03488bf0ac2141410388b8803311bc5c887a521fa02cc271801908de2e443d290fd001601a4033926d06460bd4438401980d213443ad926c8003000405984e300d601a403388970bfe183c00c8c470f4a43f445984d124da436c81e8f831d7a498c1448461123e03240d5810703d22de200cd257112d000605984e300d2163c00084d11d320ee401488528003009400c858f0202038c05984e30d4a213c46688690fba13542698e5924863e648c480b5016601ac0348065111a0c14097800b10f20d1c41d8fe7218240746ef821101820002446c4c1016a02cc034806700ca05240bb84a70bf60bec1a3883b21211f7625b87dc90d312dc47187dd87722dac68f88f68b1f163c459475b91ba404a2c7c89b11c60ee46a980b309c61f7443489090166138c45384270c320ee407180fb116a223415c8c210de643f43ad877d0cc643cc27c858f0b620fbc2d08924914f01ac03388a71edd22d61dc80b309c604bc1808eed116a3fba453d0af08ba4292434ce9900d211e4429c22b20791f761dc886908f21f7442980b3004a05940ae81511f85226e05984e3085e12f425380b3004a305c0ad47f1a4ba4a7438c920c8d4b1a9492383b88d4b1fc492b87f10d4a17b4453889b1dd9229e35287f1114e449c45ac8f7016601ac033924309c63d1422e8fea914f1fc42f6889b913623da451cf352419226e2378c1700511fc63f88897a48e0ee446347f18d4a1fc444d84d1112d1fc63f888e311351fc6451889b114e12bc25e84c10fe2371c26888cc8fe3) (q (ReplayFast.packedGroup 6 0x44c5b482d50562173402b865b16e2067c08391351736172c02f86090066178c2ef86070c160ebc5c28527147e2c3445d81fb0ad61f745848b8d0db6155a32dc5cb173e17345cd8609003a00cc012802b0c0e182c15181c7176a2e5c1d78b850a4e2af45868aef0cb634fc1fbc47515f10bc6303830916fd015e15a88a100ae0bc42f185df0bce19542e5855707ee339466d83d907ba33845c2813f23c604a447043f780ae465c303860b090e0fdc303860b11d233b41ee8b9287ef2e6c67883db1a090bc63038309117a32c465783dd232e2dfa02bc8a10bc6177c30382b1056a172c02b8309195e2a6c1e5801f05e1015e4618ebd11420fdc02b823917090fde75e88a107ee49345c243f785aa228492686db1772337c1fb88c307ca0ac4002879b11422e940dd88af114a49343a28c2c87ef230c15885cb1142094c1fb924d19cd0fde01d80bb00ba00143cd819b08320fdc146924d198d230e45085e30caa0ac46728a9b00ae172c201801f0b42094413a48a1856a094c461806d00ba0f841f18d05117a0b54475812b026e04f44508be518be03243ca8bab226a2f1c1348c93080e01ec0f287dd19f923ae46183e31981230e2f185df0bce195415a88c3173622f42e591e31d7a155c13a8cf11e2e0f4c682813f02520bea461c607056a0f54461830919623af45bf48c387be0f542f185df0bce19544618b8919da172c09f91e30252155c470c2fb11973c5c13a48c387be181c3058ebd090e2e4a45ec60706123302457c83d181522961f286070c16094c45788a500ae121c67048af8d6a48a43b848a5907a2f02450cb6907c63042447c13f1981015e02b8a9a9117332477a8015802a0efa442c885202a08ac6ea4885845a08e46cc4841800e0a5c1c94803a31e4752133c6470c0e099c8ae43618b5a0e647574267900618fc1b082670b9e16fc1828f8c86c3200c31e863f027e20d4133c5cb06c213741ff84e30b4a099c8d740dd81ba056a41aced9046e08e41168d969013109c2334805a46a17042e748038bda13743f7c4e3037a23da3d5c61920cd1cce18282f48d371a6434d91fd0db24b843a246df803e00d41d74005800a15d439986df1b22230a3a0c62b04311cce2b580048dc323bc40246df800a15c400285751179197e0748f8a8bc343ec8aa90f686c70d8c74c458b89860e9c844455f9d9a1f62057c0af010a020491c44e5896e42241ca8ec8800b00bc8978004878301fc015801b010204040978194867f180447542f1843e1562113c5ef0bf2155a067c4b91b7902c615d8c9c800b08e4002402381763ea2002c0230ac6396c00289230ada232a002cd910009008e0028563019e496c2c580b1015e008c19f87ef1d02188c44783091b6222ba067c58b000a496c5c580b1044e033c1e085c505e224a2067c07f0102158c31e863f026e04f40c7904f019d089e18480b1015e0cfc0168227111e22bc49183251dd9123e72b8e5085e302c40028b8b0b8a00b41138df10a7a123a067c8090ada1fa2048c5271c39001692d8005019e02c405785630122248c7df8345114a0cac058802d044208b46cd4091800a033c68e85630a7a159c05880af005a24647df834511420cac1108d9a800b033c68e848f0a7a001404882f1123912b6183863e85e302c4057834905e1024604280830b4901d619a8688800b221430d80b1005a089c03180af010a01fc03a8083010216c42e28581012210541a4858b114a0cbc69c82bf1a4235c46d787d102d2067405e82830e3e4ae48158004891f02c40168227015e020c0408d951ad20d241878d9a878317ac058802d044e02bc1a482f108ca0f044454465810a020c2d343c1923a14f419a8d9a85e33b04058802d044e020c2c085c505e20f04232853d066a2212232cd950b2236a21e0cdaf0b223792178c0b1005a089c0428ddd1aba368472a82d91109033e05880af019e0bc4313834885e30f0427282f1019e0c8c68e80b1015e158c1a48def010a020448688fb08ba11942318dfd1af6123c8f543c1819e0c8c04280810ac6412492184ad106a17b42fb855d1bf218fc47d88e11026178443642f1815e138c0678085010602042b183c11ad636cc6a88db7092a0bc21e0c55f019e02bc01583c1022e02141758dce85e302bc0158117010a020431382eb05e23eb42fb84ad0c7e24321e0cd1d06f610540678537015e00ac36f86e107e61cfc90b923f07820f5408b82d505e2197c6ce46e186f6105429b80af0056020408b87ab0dc21cd41e083d51ae612546f646df9a3a033c29b8741019e14dc68e80af0056020440187330dbe1eac08b480386f6105429b80af00560f1c08b82eb09a2374a3d5c2d505e2197c6b484951b491d061bd8415015e00bc015801b07e61cfc90b923f07820f6408b83af05aa0bc4824865f1b461214486455f8a6e3474042807f005e006c0408d4b1a2635846ae8495083606a41bd83f30e7e1d0490b91f7078e0f045e6845907aa34c46af8d59089a0eba067cd1d010602046fa91b31d82355c92180cf1a960c3c6a840cf8ac646cc7608d57010602040678d7b061e36da067c537010a00bc00d841b08c6157c06783c706ea37a41d790491081033e04080851aee033c39891350551157e29b807f01021eac2af830f1a291eae3d58731226a118c04180811ad60cd45ae455f8a6e) (ReplayFast.packedGroup 6 0x8e4822822b1c1508e611682391b51229652e88a1840626da2e0c5c10171222e1d4824090eb0c7c0c94857897625e2415c65706d51f762f685fb05f11ef615a83688e8b12ec0748ed3088d19e62d880688cb716c490045e7865e40aa2c7c3ff0b4d154e25c916c8aa312dc81a42f78bf217ac17b452785421ef2178c0c505e10fc618e836c878b06ec1f8439d86ee33ba0cdc3090c76050a032c537079d00460088065046a3442008ce17078a00140328d11002208cc0cd42ff83e20882178c281243109a660483d107221682125c5070a6508de1c2824a83df068c684419ba3e2384a086c5510aa50246060807080cb0bc403280911c2e08dc71340918022389c00291f1045a384a032c01100ca385c92d91f10a4e384a032d1971d7a387c03280111c3a0dd41e980911c42021405c8e1903de0bfc70880c5024e38340cf845d021a1074714829f0452384a086cef5077d024675e8e1f1c3a0f4c0f782ff1c22031403e84151c32049c706819f08ba222a008c0111c2602441168e26812300447098229033500460088e0d04d20e72008c09100220e72048c0b7043e007c890839c8023163c048854d0a9e38a470f841d05aa0bfc708810d1c360044062819a8b1f02dc5588220873b0e747138d11046a066e2e68e168023066c146841d0022118c71281bd1c1e333403c867880233bd45c0807b002238541e385371e2d0e7611c8d1085d306fc08b4091a2423864174809085871c941ce40919c4e014c70e813f1c460f7c70d8bc501220c041958abc821b0a7417f8e11033e496c8cb91210b1e387400f8e2506ea0884231853705860432087c00d001e043a293c229045a385c1e2c5cd1c4d09f6049912e83df09e413d827d0502385470981ef1c510f06774912086cf0a1c42b42ff82723862178ce23027e3862134c1271c3104ae703882a82230cac572406b86560cd453c406786563b8202bc32b066a270201fcacf12e603a451b402589824812011c023004a00fc5b88057027a019a02bc02316fe00fe012803f027204fc8688c58807f009462590d1027632e2012c023056a009416a82f125260ad401282d50c0e0c240e386530caa2f6401f81990b9a015c29388bc807f0ad401282d5004600fa012c83d004a008c033d0d11725009601285e30bbe19542e685cb1d7a155c8f188ca804b008c0128b7700ce434463d4067827e31a2012c02500d6019c15a802305e20454088406b804a04a409390d119710096129802500d604ac134813f17f22eac09a813f17b109a609f8bb2825701ac01282b504a643442ef85e70fba09a409982fa80d701ac01280230bbe179c15a825305e22da45c48b6105f6067c5d58b65026e2e4c22e810d0d761cd42e685cb00ae0f145cf406b804a008c32985df0bce1954303860b056a094c095830905fe0d9c5b48b6117562d941e08137172601ac5ce84eb172d0d9e2ef85e30b9a172c2ac82eda24200841e842699782302c5d58be08257008c2ef85e7056a094c17d82f117662fe45d5929317b100962e68024807f478c17840258046478c1168b9a8047173409580c110ea0ad43038309007e0bac17482d50046009402b8c550d1647cc115860b17de1e543a28bd3183a05fc02a412b90ea0ad43038309007e0ba41b3822b188500fe1b388a510ea09a409582a3007e2fd443a8269025600fc11c8c10807f21d41348137007e173411c8be4807f030415a860710ea0c2416a803f11421e52134c02304d20bb411c85cd19250bb6011806d0c0e0ad443a8367061222bc17681430c16009402a817f1152030432d48a9989e0c3c60c465b8c0e0ad443a8309115e0bb432d82390b9a335232dc02300da0d9c0a1860b004a01540bf865b061e30d232dc02300da0d9c0a1860b004a01540bf865b061e2fa232dc1a1056a181c43a830905aa00fc32d88a102190bb608e82ed115122be1b382b50c0e21d4184806d01c6050c8df8067022122a61158bd286cf21d415a813d004609a48688c8f01320d9c0ef81b5186a0c3c667487584721efe2e68cc0804721d412980230b9a08e45e3405580aa0402293c6090c163fac2b886308223195461292ed00fe09d2012c033003a182430583af0a4e0094088812f11521efc11c85cd19c922a606088a58b9a22ba3dfc2b50c0e009418482d5022203540698527114a08e43df48a5856a181c012830905aa044409b80d501a6149c61a8875181622a462a47bf87c2315434591f30b9a30443a28c3c804b00940158c250222034c5fc80d5184e149c012802b0062194c2f282b1114a070c3df8cbd094e312c06088e1195e230c45d868b03c647cc634874505aa1bc2470c033003a3c2a45dc527004a00ac15880310222034c06a8c27114a1efc62580c117f201e401f805d018e00cc461868b0d2247cc33588bb05520ddc0b48cb1196a2ecc1e8913d04d20e4a461c87518a922ee0d2913523ee04242658154914b177c2f382f9043e08ac63448a1a26a1734348805700e1044645085e70bca044407081bb056a181c293806d0362050418482d5037a031c2e685cb00ae22943458c55018222be11c8c5e914b066c8f98107182a2ff43308c0c914300940158c2490eb173402b47dd8c0e21d2293c01d2242149a32dc6070c16196c238847914a1196e30486070c1611c423c90408a4f031c15a801d05e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6c9458c3898db08f47cc4c61806600840804c5f8ae215d455e4c558c1e23b20b7c15101d205ba24dc151096a126a627c7dd053a19b2621c32b066a255261fced31dfd30f692e8a16864f03841934c39988a09c2617c32516f130b61038ac8985307449064c1d8bf20be2607c4b7231130362c38242857f185c15f4c0b959616cc56642bf83a20afa5c6cd751d9d1bde4a681d114611b365c68c4682df1b340b740b181d202c22cfc0e90ded0a262cf85fc850b0a241428ff497fb107c1b34bf982ce4832058c1d101612fbe0a68c6c97cb0cd49364bcd866a45ca5ccc42709b2119a5cbc0f501fa00da1aac11306a92e1630b8b8496d711cc60546ad833a1ab25afc4b71df92d6e30c8ee495ef12f48a743fb87f64882537c2351b4d29ae25d8c0e94cf1054838452b8bc614aa530c6471add0aae8e982aa94b302ec5cc4593856a164a337c4590cdd0ee60b383b8912f0c0444b41b1897a30a20bbc1770361293e03b8b6a948706e45af4a35827a476a199c603066509962d48264944b188c61c40ed897603b243ec4bb10f927063288c60937b0c6c64249518982475a48ec4b31f550b2e1658f78915f0e141c7845490cf134457b48658bfe181453147c3834a30fa340c1bb19ad19b62f686808a5717ac2fc85f1216d0ab614e822481ef2d6c2958a6f172e296445782ad0a5629bc5f787c3137a158c51a886510ce12bc25884b91e4629844a88a25185203dc33686db14ce290c48e8a6a915f14ac53788af183126f62958a6f14b211e4268852b14de0ab451a832b0f8922be52c8a4309a20ab451a81d112a214ac5e6477989a247aa295c8af0a56293c3bc84b114c21e6621791028ef31de45fc8a670c021dbc3e482ad13811de62958a4f115e2fe453385ad137a446c881452b94862fe453388af17ca12dc1cc852b0b5a26f418f88a714c2085426791688a572fe45338a43073212dc3008be50f32399c3bc85d70ae614aa5fcc8af17f2290a07bc3a7074a14bc2fb850b1a6603fc07b4bf997ca2fe45278a590c0612dc2118bfd072a41e25fec57d1cb6289452c862105820ab451a83250a5e346c27c8a6b232a1c047ab4bf9874e3e425e9c70305bd23be2688be8915f25445f282ad146a29644578625144a13447c088ef21cd22be52c8a43115e29ac30e83bb14b22f941568a3509a22ff4873876b0eda1d5c6068467084e2982457c57b17f919b625f864910ca219c25b84b9149e2544305842f18523e5407f83fb064e47fa17ec61f1ead0ab652c82fd144a186c15685b117a62fe47508ee485fb22bc53382b314de290c52c84d109060ab42d8857505f90ace2be8fbe855b0ab42b188af14ce15f45378a4309062f4c5ad8f0c855b22bc5338d910b9e0acc61688af14ce182460e866d0a6a465c442840b055930b67a48220915f22bc5f2cbf914b122be5e988af14de29642688be5137a3c2462b48af915e309e2bd8307104522be53588af0c3a2962457ca6b14862f4c4578a4f07322964612c3bb1847134477748af983a19b4457831b040626f203ac4d100e930765ad8c1d14b12f965e9860f18ee2f941918563111a45143164c1d97f230741918bd30c3247aa60ec31d03ba0dac1838bf903ba22344de8bd314de184c5f685ad0432299a60cd2911721305625c878e97df293c5f78a588f87132430787c29823108461187dc97f311dc5214bf5863a3d123e1ca5909ba2fd4521847717f2254425c87c3181b158c32487af0f9e18cc537857d14ce080c4de84bf1ade27025fcca430c9213045e6857d14ce080c5e189bc97eb29645fc8bfd14de11e45fa895114862f36537847917221e9487e821914ce2f345e989c0979b15bc5e64c0b896e3a725fec63f1cb618f41838a2508de121451a8a4f1f0212dc7504bf994b217ac5fc8a4f096e11c45f78a6f0c4629ac52183bb1dde0e541cc852f14cd2fbe23884b717dd2fe62f68a4308ee2fe44a8910314de22e4191832b066a28d451283bf863a0efa5fccbf514de3eec72d8a3517d228925fac4b917df451c5c84be983a2157a5f2cc2f24012f4e25c8bd3063a25425e9c4b70962293c7a28a6089eb13d44464bcd89063c325e3c5d905bd2f1630c832b18b63cd43334bb9896a05448414b878bfe2e1a5cfc4fb1f1d2e5e23c8a588cdb254432487d50cda05445304b8da52a48323dec31b0f7905be07484bb02dd095e82a8e9104ae41ba5c4c5a90b5a27725c2c4ff0b6615125c0cedd04e12dfe261844e859f01ec9254093859e024a17cc2f905f60a7417f4b779fea0c3c8044b71a2de0b7a5b4c4b912652d9630a88898bfe22225b0c2c1232923fe3bf8f8e89d3139c27488fe96bb163c2fb88f6902f0cac40b8c4718ee1ec4274871f24190bde17b8558956311e45c84a9b8382138a4e0ca59146a25e6195926c9253452c1f8491d8aca0eec86f4919885e0ffc1b2845489a7120c2698f0c8a9b1534471449ba3061f2494e875d09360c52486c15b02c206f4252439d88320e7247dc031006a31441d743bf86023e4a050c72d0d1a0efc0508070868f032c1a348eb882e33ca2cbc5971fee0c4a470c31b1e8906c606a81b102b909261958a74830f00d4124824f0536061a465c4771187180c77548bb88fe0ce21afc5150b1d011e02380bd02d20d7c0aa48af89862db243cc5a910f122a6302911c8473) (ReplayFast.packedGroup 6 0x8fc784814d047a25fc5ae885686670c6c6444283884a36ba0e6c51d1c4a0734141855f21de0ccc1fb81d10ae21ffa1fbc3f709d615c47c3433392f60744199455f988e31dc3d387a50f624a74722871f16f224940a88c2915750fde2af8f6308b625da199c7f11ca22bb2141c95714e243b460b41cd91d2073212cc3f715dd073628e8e251c2618548af87a70f4a1ec494e86ff0e3e2f74160925d1c720b8417182df034a079c14181cd04b230a43d942598c2a457c3d385ff181e2adc5f68f090666303494287c2839b311c3d8871f18ee2f7420f87a715de25ec55e8ecb1aaa0d3c2c38259039a0b3a709c95714e2305e0e886cc8a3b147418e8e571c2611bc60b8e8b8be62d52709c31d188e1e9487e8e13066a3a2c8728e451b0f0cd462387a7253a28f41058b7d1b0e2792709cf450c1e2a147098e9d899e414272bce5716de081c42f4e579cae3a2c62387a521fa3a72750c20714793a765f28e99840e28ea745cc470f4a43f473bcbe515f113de87584f69caf14745438a812406311c25b87a71cae0c8c78489c3111a071c3078a811e8213445414d87847a164a698cd87150d14767128e771a623a2c16086150bfe3a6474e846f01f6305c64b842110ce14747c34867899e219a74ec1650f653a6645c8af89a6339dc7128d311d1722e455c4d319a6222e45754d3182ca11fc3d9c2c121f620dc69886cd05c21e9c3d8841f253a1c7c71c873918b609ec3d94e81863e39ee04c84c7032939de7128e5791722a0a722c33521fa48dc8b984c91c8a2de272ac4cf1f9d39462af87f1099239160a680188a3b147445947b3818a1eca71fc2971e6138a607488ec9c4f0cd430786330f8a1e9c264929d24ba38e40a6823d094e10845b084fd040e2d7407b4d87840e2862576cd871601215e42b8975097612d45764e2586560cd45384e2383ea093a710c6011f11387e18d8b549c3b12e44444e1b8642196270cc56b1611385e2d48b109c2b3d145804e1389622a12708c39501c63e8a5d6cbad04e1383e29184509117038444580369c1b08041018a3e9c1730846fec0e31bf135061ca8d41117d37e66388e3f1dad37d618f92869be311e457d4435886a2c3268dc5f70bf6346a488c1bb1f9910d657c8911160100060008434864f00041934b9780022e5a1aac00106a91a06000868091f7000447d4929800224a22e0c0010b8137be00091ec8a4f00042934c37800230da0a7c001029d37b600091cc9077000441d4de9800244021c3c001070d28d60008a349bbb000483a4c518002314246ac00111a9375600092ec99af000466b4bad80022eb25dac00117692e560008b94973b00045ce472b80021caa2dac001229502e600080b8806f000401b4523800243e228dc4711ccd146610089e6895316d425443338c26108c1608dd50a36146429183329bab184c21183390c5a1e9c3a58b610a3e3ec26e7c34f1b7b08f415188769b6f0c7488349eb8b5a16a44f54db38a1a42aa42bc4b310ad36c618e889b898e226a6d7cb610a3e0852245c001091519e611e86789b530e845bf4da78002026476b82b1098e31c441d81969b4b0dd41cd485390a6380a6d1c0e91d05323625e8c8c9b43433c811853d218d36761928e7b21ed35466a88f76983311e460c4d7d872a218266ac2b919a91a162318f64813b0274038447588ea1a1425d8d7c8a37146c7334d978c4619026cad0e10bee31926bec4751f6135ee11a8da29aef35447ba4b0f9aee2d2c2b98b0e9aef15b42b38b0c9aeb13446be47d7874e130c3eb43e989f615cc1f44d73898a115a6b8c2bb232a13e42984d6d9d1e05b47f14d6b8caa0dc2338c671216535a62678b4297573f747b48bab1d15358668b91bc9abb01dc03e8e449ab3054488b42c385861ad26abc45d08b641fa6a8cd5108c6116c8604d51a18611748644435886e10d401b43278bee0c9a6a5c05f00c63d821f4c7370f020fa411585469a7f145412385a29a671b0c2d14b558c162d52698d0fb21fe34e2690c1a3035a3d1a66fc29921c52d3689b87c2919701ec03b8e769027299c98684de901f116422d8f728bdf17bc2fc8558901b02647e0467fa26228442d58b4c8bbb0c7c409831f12a62604407898d132e154c40689a90cfe187430282bb08462dac2ee480d88e6108c66f8c568cff0c7c4a9880f131a265c00580e701d6154c4c08517101a204412984ff0a02140c339867f119534761ff8b529a3709f42b04b519dbe3dba014c14d0051203e407831f17ee204e4d2820712a5203e18f89a912a6265c5a8831f101e204c4a98657040e26941d382d322a12d464cf84270996260415d860508ee2d4427c84fb18f2269268ac617099e199a5b8cb7106a105be0a8816f22e213ac82186f29a2708f418b40ad864a02b476d4d11945e05444a14d09985e3f9476d4cf38c023c1218ad29d0eba0c542ed910499df06f48e14ce784d614cc20485a699bf1d2c5af8d911349335630a88ec86ff17fc1bf4ccd870a113a663c56b0aea2902660c6110ad618ba65ec32b0ffd32d68348229202132c6103899897af15ac4be49a7899e338a483c4ff1f1d126e267849a899b0c9416090fb17ae0b843d387b101924a7438f90f716f20d3c03d827b120e13344d34b81881a2e02657c07f04e1327615083448fff1ffc1a84c8584423c5c14882709873)) (q (ReplayFast.packedGroup 6 0x11aa774c423004d305660a89409dcb16ac75f4ee1991a28ba6d3c0e3244930361e8838f089d2e66302921a961f0c7c6d341db83b62c3a4e0c287181923ee30c8b98805b00b447d410f814a043a1fdc4bf07f5193e32789c09abb01e46ae4edd9dba487a76fc65104ee1ba413a4edd803a1f54328864f0c92013c02891c49a8b181490a4909896e3512068c0d11211098e3028262985712dc61548bb8c021e3a34dc4b71175069e0d3869a91f7007c47d4919897e2462087c0a3021d3b6689991d89da71dd42ff820b09fa236c4e383950c264852766cdf52302464a6a0c6330f4e45fc3ba84fd1a82236a6becd7d1eb1370623f8dc081571d2c0554d1b8bda346a6f1d0c51bc60f5c85f4ec980d616b402b443b8bfe13f45a0843b0ef93ae625c898a9d5f12c425c89989d4312dc5494e9d896e27ca72bc4b91259394625d89689c4f070c6294bb9884e13645dc4d55829235541744e1988fe11e45474e1381c632326f3c47f1d71377623f8a1a9b8f12dc25c89889b5f12e44af4dab9bce2a4a6c3ca931442371c4af4d83964636b44d14d558296034c0a44d11896e2b2261dc4cf187530f66888c3c9a6311fc54a4cdda32e14d2666c6092291331e25b8a96992f12dc25c8958983f307c4e585a9139d307e2d585ad15592e265c48ef715c52f5e7978f848faf44a44f985ab16450e965eb83a50fad2f5e64b8575183e2f5a64bc62b04321f5a5ebccc7207214746e38bd696170b9c64b49eb93d6279c2d58b0a993b3f6481b4c5f881a115409b8b7e97bf0cbc2418bde98a31bdc6aa4c1f9b221f5a5c0c6f30dfe450a47ec62b11d1222e53989590a1e2a3a0e6c62b0399178611f85e08fbb0d944e547d7800617f631585750399170e098813706d515c61d385348ab312dc25c89468a233d2429a8bff17010e1611091e51ef50456180833d022a0bd217cc1bb1939038629a83a318a100160da80b880070be41808005000614441d183ab1bba18ac1d284870432158c2988c510bee044c1c280e103be465c0a143858c1e038c47e862b11d2311c3d3874b072a100c5de8f11088e2c4c82842f9800a000c28883a3075637741c28609000a158c2988c510bee17c42f5811305f1155e7ef80050ac6149e90085270f79144600185630a69143e26890e6877f0cec05c43a5800a158c1d0c3a5074e1f5c297850b172d0e166c8800286cb311c3d8871f0f4e4a741958dab18b50d561958d828007000c0ed432796661e7459042f7863a3c0a12cc7dd05fd08760ec836a83b715c42ba8e188007000c00283270006076c19d833d000a02e210dc145252605220edc0030ac6096431383010c56001410d821d0172076c08a90470aae121c75e814884b3000c17b833d04b10bde001800505ee0c9e2e585c3112e02e217bc3bf06021ef43138563098609640ed8115208e1f742ab82f7249a1b6c8ce841285ef05048cb845485cf10bc25e836484b300142b185b51faa02e2113c4b900b5086e31382f6821b47bc3e440ab872a3ec2001c2270b62317c001846f183d000e00185fb04b2086c9268b7e8007089c2d882590c16189c0028003099213740558649085e12f423782e70bf9000e11385b104b2182c3138003043611bc0558bdd1c260c8c324842f021a484210dc259000a158c1938fad04360bbe26182ef08a2113c1d08b9685df130c21882ef0a450c9e00284c305cd000e305912f04fa10c41c2864f0006113a177cb970752115a173c5111a61089e12c8c5f0ac60c9c2fd85ef044e0bbc17386db06aa1374261843589c606f425543558362384c66e432784b20c9c2b186270ab2086c305800506aa155c2878b970bee138c0e081bd11150d5636d827d22ea058a193c563199a361c10d82590c16189c31580050986000c2ab85f70be2143c5cb845507520d54193814d1b5e15c42ba84349b5f100c0d840038c161b6c897827d0362008445780032242384c7834d878c4e1562666c2590c4e361c10d80050ac6130c6988557225e10c46664d318bee143c5cb845084b336bc2d882591a61384e433856f1af136be62f8259188e1ec438f85630b9e0a8c62d4d878ac6156212cc5750ae209622acc55b230a1562698cc5f183f0cac5ee46718ce242cc8f3872e96f33b1c07b4aef8c1e12c474e4aed838602e2492c4b51ab1215e25d8c1e8fe322e456947b389a211e4055455f947212cc51e451d896e12e44ba44f7866a43942678151062a1f2224dc2b51dad079e0e68b0d040e29120e7c6471f05073628e85ff039a34c40e781e708de13dc2af849b11c2391464b86f301c630843d984b90f6d1ece2d689b089373a8419a849a8abf0cd4237849b160228fc7228c970de63cea292c4cf0c2a17fc72a85251f0d13de28e897b07ef081c4a241e7988e1e9c3d2929d03ce0cd45bc8e4502a2361c5764367a1ca326c191828b838e22320f3cc470f4a20dc7228924839f23a46988615039a147462387a70f4a4a7487e86ff07ee0cd4160883717ba0b7c92e8e39029a39dc0e784b903ce107c26486150bfe2fb478485a906ce13ec5b0842124bd073e1608c470f4a1bfc30a833505be1e9c94e8e3903ce2f741458837083e0b840d682e30f5e1db442b8bed1e1213dc2d481cf059d0fde62387a70bfe25ec19a883717ba16c41fb92010ac6249425f8e2687ef4a74498925d1c72) (q (ReplayFast.packedGroup 6 0x3ccc2f089cc804f386431987af0eda22ec3a08027143625040e8848c804f1d040138a8f1b5a256a013c7411c3218cc3d7876d0f4e1d2c44588571836108c7d883951e66258416880269117386444548bb942e29cc53a8dad084624244aa47ed8a1e005c3f68dab040e37723f6c50f002e0e942ff86330f4e1ec43b7871f0b52307c53c8a211b0e2a4c6fe8d1e8a1f143c07ec58b074e130c91580f501fa30dc63c45e189fe2e62287c017074a143c23c8b870b522a72287c017074a209c2d48c1f14f22a7431987af0eda1784287895e8bc3026407d831f057a071c62444ed927a03a44fb442b896e3ae200bc017085603dc30a83a50c5e1e9437f8f0f0402277221ec62f250622ea141c74b050510ae30a83a509da18bc3d8871f1e42005c21e80f70bc21fb44c5847f096e0e9430a862f0f4e1d2c21544ed802e03dc21e85e10fda0ae430a83a509da25c23f6c2b90c2a0e946d388ec8bc3005c21e85e101ee1fb43158bdf03cd1fb610389a28bc303dc1038ae289db38a4566442b8856265221ec0170c2a0e9421e862f0f4e1ec48bf871f1c1603da246c47f247510ae211842b1f6110f600b8ad7063e005c30a83a508f218b404c843d159a108c615443d81f62c3a215c8bf072a10a627c853285c7478c6cc42db89fa11ac5a042d789fe16cc7c740cd89063ffa00bc0cd002e11bc5a888fc819b10f421480170c2a0b5c1d2862f0f4a1bfc3d3874b0c5603342ac8487061242c42bb82db072a0f2c85182e31f623b6c52b42e3948e28e41dd8a4c85b715dc65d86090a6617dc2f5875b202217341149068819b185431787a50dfe1e9c8bf86cb0c560ae461082e3009236442438309019a0e541e590a308560b6c1098dc68857185464e90110646001c11291251fc10b6e30a862f0f4e1d2c16d88dd1f62084c4c942db8c2a18bc3d7876d05b60de64c18989077625d2066ccbb1842182428b85330856426c2fb84f90bd622fc3ad80cd06f240441cf81e30e4619ac5f587ec887b1d0400b443b896e26ca215c533213613e421e88be885310a400b82d7074a18ac10c8d63085510b68738bef169110ae30a862f0f4a43f47c0894888530e9400b81ff8c2a2e0c3174017874a13b40ff8de7002e34f20ffc4ed0c2a0e9431787af0eda10a40ff855913a61bdc91d8a4a83ff10a4276861505ae0e9431787a521fa07fc21588dd1f022642215cf81162907fe30a862f0f4e07fc25c8bec885310a427683a5085629545258423085a2424763442d896e10b2215c2d7085218541d2862f0f621c7c3d3917f1c163142214c16509da185416b83a50b5207fc4448615074a18bc3d387830f4a3bd416085e1087626ca0ffc6151e7a013431787a70f062fc427e85a90f4a1bfc94e917f057230840ff8d8f117e3c0c171848d085210ac5ac44ed85ae2d5c4b38615074a18bc3d8871f1b1645842d586f509da2d926c5c46f0c2a16a45a0801716ca0e5425888611ff1259e5ab82d7074a259c62885a9044e2d924b3c3a512ce314662885e11371314630a8ee096af0e9416b8c5116ae11bc30a862f0f4a1bfc87e80fb1ae60e545a08daf1af9314616b83a51b1638046288615074a3b8631787a50dfe36ba700c3a505ae3c9c4e94d8b8c2a18bc3d8871f0f4a43f43d3917f1e0a382c6becf8114a9350625c894496af185431787a521fa11bc5ab8b41002e35f44e94b579f023d4a4e9c5a916c9259e30a862f0f4e17fc27e8f3d072a3d3c2108b608e530e5464642d78e520e948778b571a82303c30a862d0f4a1d543d687810f4e1d2c16b8a2d145228ac4e9913e85af185431687a50eaa1eb43c087a722fe364416b9255156e2b1479d8aca85af25944b4896705ae25ba6a0cb57074a1854877862d0f5a1e046a08a2d14520e9c7998f3b146535061d2861521de18b45c1cf350f4d2d5e1d2861521de18b43d38b57170628a45188e0114552d5e1d286151a82250c51884b916ad35061d2861521de130c6c5864b1a8225b41988abc9b170e9430a90ef0986350456984d120a12e0e6078b8317db17fc6c54b83959236b44b64b578b5222224e9c39505ae3ccc51947298e821ca2484c31f12111aae5c186aa8e530e9430a87291a2e18b43d38b5713a5242604c890893a70e9430a89d315921a6c5878ef693a7185431687a70f0616a477a869b13a52d5e3a580e306fa28ac3ce8a2c8e5343bc39480fb24491ca61d280fb0e521fc603587f08e53131430a85a91a822d045f6839509623b82216c3a516c9005e30a862f0f4e45fc61080490f4a1bfc15c82e30f0617fc2d484fd17e22d040ff8b571d962d948ca80e5096a0de433b8017085a1ca423d839a96af012431787a70f0617fc27e8bf1168207fc8ca80cd06f22d5c5b14f0f874a36be1928f0e982b18cc94185ff182a209c1038dae9e8f13f47a2c46b11b53c3e30a8f0f1e8308a481b4f3b89fe084c1dd85469e6b45fc798cda718413cbe1098a329e47008c32c4f0b8972209a783c207040626ba782c6150c5a1e9c3c18ef49caf17fc60f876f1b5e395c1058c149e0716a487d87a50c2a0ae421d8d8e93a72b244e9820b145512360268bf109fa185415c8c2103fe22fc1718379019a19dc216848d185d3bd62d48ef49dfb286c549820b13890b5e211861505ad3bd627e8f3d08d70e5476642d789fe009c1dd854705ae) (ReplayFast.packedGroup 6 0x183c3d487a50f5e43f43b6837f2392148425c87ff03a21984279452198863e1c45c84cf131d0dfe3d487a521fa1e9c30782270c023d441bf87ef12aa335415c80e30a4246542108b7b08de2bbc5f28ad092ab1ea43d3875d240e29dc7c3925904911fbe621896b21ca25521fdc60f0c5e1ec438f87a521fa1e9c94e8c3d18520fea292c1b10fde089c307862f0f621c7c2928a7322ca22e44c78dc115dd1fbe113860f0c5e1ec438f8d3b08f21fba539c9d31b5a310a292c7a90f4e45fc1138de50a4a133c6d68c431f0d14964e9852514e51fbe30782270c5e1e9c94e8c3d0f4a43f48e487af0eda0fec3ff866121cd0fee621894121ca252a0d8c227002e0ffc1fd842f0fde06c21fdc227002e18ac1ff8f2507f623a424383d1061232723eccd3916ca1f626fec3bb08f623ea6f2cac714ee49544b54db39366306c4db4daf89923652113c22718bf15bc28b81cc86ff130c1bf48d5897e0ffc42585e50bc612945de90e1037a1702441c6010edd089e3d487a7044e16a4441831b0f0618042c989bd047a2f441f7840f1b5e2d542f9816311aa317c7ef4daf8f521e9487e87a71b6636bc18d860f0c9219642f284a509920cd43334db3992e2e1a113c2271413081c07b4883844e37f444185171bca36cc5c385a9183e282419a85249bfb089c44187a90f4e45fc3d286011d7e145c5bc8c1f24aa39148944de58f521e9c30085ad1d7d220e28b805a90f73cfc441887a8fcb12e43f24db3896212e449b47e589622572113c2271e4a1f9420389bc8fcb081c113850d0b7e43843d487a71eb23c243f289ac9b5f3c443b74227844e081c18d8daf0c8e2d546d98ddd1bce2bba6eecf5d14bd36ce6ee8aef143d36be42585e50bc61f8a113c7a90f4e180428b8daf044e1dba6d7c7a90f4e4a7428b85ad1b5e36cc02d4de38c5627c476c8aee9b8710bc3f1d0e118ca16c43f147e58f521e9c94e88810fca38e26d9c5171c72497411e814d02a22d7410388a49b5f081c4d647ff83a21ffa6d5c4d1131d306e1cc8c1a9b5325e44c84da78f4e1ec48bf929d0e3e009a2e8c21314c910f63e88d3886ff209c21e8e1106fd10f62ff843d0ba23e226c7c0b705322fe25d6c8d517592e7e2b38b9e96b3182c5ac4431886236a203ac61900e9034602f80d099cf141c67347798c321de2023c19d008d362e1eb8ce08a27144c4134ca3972608d46514d878b622202445c6db111536168cb813308ad35ee7ae89ca9aeb18ac42f820b1db10fc60ee83f083e707cc2d14d63803e088a6aacfd320ed220e2d888829a7728b461489489a63108c5cc4bc9863a0c045e44c1d8bee17c460e42f7898a0bda46cc4c10c92333246bc0e911b2235c3164d1f94a605444a44cc79ba208d48344cbb9b0a495206ec0dd121132761a09091214631461248e250776019a0a5c65704ed051e0a581470366045a617cf171b7130ae2e3840318cd306e2408214900b173c40282b69707209c5c1888885630ac414c840f04e5261660d8983084e261260dc4250846263a551cc1b154618745594c1b8c3e188459d4c17934a0744572480d898e203260ac6190c2e2cca008ce411cb200425fcc5c10b452fbe01783af21112fb6309861116652f7e27d854497a730bc5b990f69707184430a8d3096e708f40a68b5c96df18048034b65899216c46ca4b59898632221ecd0bb07b242f25a4cb491bc52d5e1ea908a94fb30241e8803514f92d265a48dd907ba42ea5a4c3e307aa376a4b8cb57169225c247ed08d11fa0de25abd0bb1bb20f6c85e4b4987c20f4c6ed4b41a1960f548604ad7a19e431c1ee8de4954314ec29c901892c719248b5451396ca36aa0c3c513030e258a53ec51312e929d630d866517a61f2a124c335049127765b784831a75274e19591b6939f134459d4975a3d216824b8cddf07ae43024b3c4d11679258e1fe85a69213138c25348fd8732422a19cc5ab06710a461488b7291db00cc1d748bb8b7e3c9471f8392911716fc6d9450b8a1614ca293c5271fbd11ae6e1846a90af215c29d853d2151215e8068539202d208e1c980690afd122e2d185a5010a122a3f6cec31af64012394c059075d149e80d85268d57398c12d8ff48bc335541b5446b88d6426a2bcc6191d89143e2bc8822891b42a480b853d217111ae6e883d7214510a67288ac48653056401b40279d9e2fe493d4017802e009c194896314fa305c23c8aa08653005c0138329198e12c407d8aa9191a0e9c5568b0f2332273a194c027002e2a8430983a508f218b43d3874b0f4a2a2c1948a971882108c7d88aad072a03dc2148b988653009c00b8aa10c260e9423c862d0f4e18ac07d8329139e3c2410c8aac865311e430983a518e2071c6ba42d189022372104c4b71389009e0138017041203f43a08c968413005c87682d1004e192c00b83a50c661e9c3d292831cae12c410484b71df908260b280fb08d610e494e917f091a28844e5927b1f8e082411f80cb16fa03bc19486aa891b1dd476988db0e52287a235ca791da6285a168c027002e0e94876864b182a11ac16886330f621c7c07d8df888d718cc3d387830eea192c64b8f471d410b4631987a70f061dd43258a79097213f446d846b12a9009e28787ed002e0e9470c8633104e1e9c3d2874b004e16ac00b850f1c321fb44e289ad138e108c7d88613072a)))) (q (q (ReplayFast.packedGroup 6 0x73410c8a3b02a2255c7ae8d9112f928ee0e68649150a3d746c88b02879b17c467a83cc85872a1c43982c307430e8454049e392f215aa4bbc61b05be46d48b948a3914625e22b5ca3b0ad608044f147ab866a0bf22b5c7ab15fe2a0c1038af91ad62bec66087a722fe15ac4bb8d2b22e2038c9128aea8f571eac55c820715f215f457e4a838f562ae41038af9043215f45418afd860e149a541c20715f21eac55c821905662a0c15c8d6b15f6278c6d88afd09fe16cc2d5823f0b2f0cd42cb47ab9ad61eac15d832b1aea19943e487d1253a1c7c01391bb18b625dc11e82a304aa21dc4f14d75840e2be46b58afb0b6216cc57e850700d208f42988c4d0ac634b457f4d198db634626b5cd911d322be26abc6010c0a28fa6a8c4850dc5009e38f86fd0e26009a69dc2d701ed346e1958ac29a1b0cac514423b877608ea553c4d1178908ce6e490090466425211dcd0d047637dc1188d9e847708ec5534d0da10236fc119900099fb30d483e422f845e33f411d82331ff933f66dd82311b3533d68cb8532999f018c03e8415243132be7838ca7946208044ec4ca38af622ea64ec1d113b1326e4f982011495324e29490d48c4f009400b43f18c4e0fc254cc3a5170d1e5625b8a9888cf15dc45d43bd8fa225e2161c4230c2e12dc268847116b604348ab87c90f961f3c3a587570eda1e7423384f100961e541de82c2991f17244424c7b8682058a62fc56709f6151a43dc7a70f4a1d7487e887a98a7152c1e74015a3e64744231841b002a0aa261ed085186b355c7b384591ec13096114902e901f203c6a84c1b9b6a416c1eb9058980f0d040b183ef070231443414bef852e001c13848ed803a23b25ead01f1bc208cc86646b38d66114a5b4d00d0836404a5b2c00319d117162ce85c4966b31149458272961f173443b448f86461ef21b1c4bf080648e2008c01106c60f4c2474523899e36aa1d6c5f7075a148a568c649097e35ba563cc9b22ce3bfa4aac4d112a929de2d985ab20b929ce25f83ff23f1263e4fe85ab1669255630c8efb0f9a3b12494c0e912512546172867e925314848ac8efe9163141c870478b96d61f3a385c4c70e1503762fd80dc8c07180c3028a4a85cb0aec30c84b902a2109c17292590b621d7c3b1878b0e2613e4458491d935603a45944911896e2ca246ac9f901d224fa45ec207114f080c4d848a1863e229a445ce670bae3882441c4dd0d71210610389ba9047080c3ffc20708751fbe10388a084b31894303825905e91f1613b826f010e08f40ba8c0716f91efe7f886668ce312cc5a3421d863a0cf410e465d8732170a1fec3fd2325177e25b8ace81f30c740ee80f8821b04345ad45c388fa185c61245b588fa108c268917a8adf12f42b7458f98ca43842c788f7037a053a2b7c42f121113361ff883112ea007c04d445582ce4a8a219c4b716d10d6e25b835a87e3222c79243e7890637c21b0c0e3161d0a0e00d8bee83b3020c65741578362055c18f84c7004a005c3238517039a15bc0ec88bd0cb107662e68ed682af145c0e6856f02ae00941a0862b06124254101805682af145c31581b1004a005c32385c70afe208c7928297080607646ba815683b3182c68d8f4e82af171c01280170a2e18ac2bf850d21c207342b787a90f4e055c764828282af009428b81cd0f521e9c3a5917f002e07641418f0919ea36cc0ab927b0732306c4388361099a27221b5c2471be90d6e2588ac6857b04f409b8c708507220c0eccf150327082c86b4157938a20dc19a84cf087a27c2012cc5f004902268e0836a804b06c40ee8089004a06c418e8b55222a058c07d82f708120902044c1b1063a131c01280fb0326244417b8433081a1152012c1b103ba06c40128099098e2f5415a888d179621da012c1b10112444c012408983ba06c2012c157064600942d88ce8804b06c40448157063a131c488802501f235d489081d919a200d4338865905060d6c3df428386e204dc65141d9863a131c141865d06e204dc3f6415783620c740ec8089016e093401283f102ae172c0d884c7050619743788035216646b432c85cd1a1a324c67e859114110a0e2f48ca682af06c418e8d0712a2055c15e85c3186a333c1878c8e811306c418e84c703b2009407c8517011224a45f38c5306920a8414e91211aea073414185b50bbe15841d887a90f5a1cdc1f383990406378a2dac6590e16101c35f42838c56341c24387c4804b06c488a81d9063a18ac28b8d750506341c2da8d6b06d6314c8ba80248b6b341c18e87ef07e2001c2da89510266170c3e247ef86b61c1c2bf85ce8b6b022449442838a2e3264103828321ae2e0a07cc0f922190af61038de683b306c48898465063a0af43f78d8f069207643ff85b506e11ffe3f781b1222611946c7834903760c742638911191218ac0998c031aea1f1468285c70dda208a3f7c1b122260af41f885b58b96101c2d042bd8362444c23284c7057a363c1a481d903762f5215ec1b122261194263831d19120fc442082bd03b216d215ec1b1063a0af41b581330b8635d43e2cc7b04562e4a292cd8b19d90a0e30a86010b5a18b44d989b705061e9a290c151123913ce18d88d4887b466c5b287c487f739bc2a08ea686ff43142a09020844f2f4c11390e08363317c0d842278e2616c421e41b1844e06c41fd8525044e) (q (ReplayFast.packedGroup 6 0x7ac1a98e5a83d707ac1d58003043208221d5c1eb04320eaa1a9c1eb06a608642b183ab843a02bc1d583fd0f52080c3d88d110e3e0fb21fec21d0656177a1d5c209043a02bc3d482030f6217d46884209815e080c10443538afa0d4a1b5c3fd043b08741a9c0af04a6208c25b8c9a843b07ac10e8649095e3332157c4b71435098e3248db6843b435c0fcc201015f02bc0fc81eb0876098c2a990f4815f07ac15781f9087612bc057830101320c7410e8ded04ed0abe21d81f9095e0d4c15780af09e509161ff90e10b4a17dc122836b11ed0d4e0fc81eb0876098c1d58551004a43d2157c43b075607e432780250f2a186c488833506a6158c157814d24ba1c4c3e8865b0cc90d4e32581eb087619441d581f9004a1e5471c823d06a5194627e870d0e1e1ddc3c38f44855f12bc05781eb087607e418e8e7b0ca22ed41578ed68c9f07e40f5843b04c60eac1048ea1074a193a328c1f903d612bc88a84a68c9f0eac0fc81eb0876098c10481dd18e2038c66a84b7149510ee78a864903d607e4257843b040e333474e43ab8c9e07e430381eb063a0eaa327c1f903d612bc6b782278132089a28ec0732259089e15a91d2832f065c11e8d4883f307e4113855303d60c7c25786490a39154e10390d68a3b3c8c76b44e9863e1ea465e832b0f4e1ec40e3929d0e3e39ec1a782a3029a344c43b4227896e1472104c4b7164907e60fc85531e2a48f4195864f0992089c104800309d1089e16a801718ca17dc113464f83f2154c3078f15247a0cac33387c9253a15641048bd3002d15660018f868aa712dc4fc451d83d603cc18f84af1a22125c52541f98c0e07e41d581eb095e2f0c32490d703d612bc5e1864906b610ae1958028875707ac4b18f1483f307ac18f843b03f215f41038e9c83f307ac18f81f90ffe3a720fcc42b03d60c7c78a84af17fe0c3429a8d91189a0eac01691e50bee421c0708159080607e204ac0950756104a215c1eb063e10ac74e857d0b9e46bc78a81eb095e02bc29a80e102b20d8a215c1eb063e208a0f5c1eb085510ce30d83350cca1f2494e8e3916e649720f5c1eb095e3c44324864f174d07ae0f58c971e22303c2198553002e141c1134433981e15642be82010866147415185118a22173a28ec1eb192e02b448f8dc683d707ac215d153040e15620f5cf110c9212bc5d3855903d6158c0018e5b0aa507ae21586710ca2371c341861d040e454c28e83bb1182154c474823503d510ae3288dc7072a081c8a9824b085613fc341851d077619c430e82291182151c2a987810f5a3302341c4b70972260a338c6712416081c8a986511b8e1ec466088c10aa519c6607864f8636193c10084328ca315641038d9122a5193e18e855887fb12dc51541939e2a064c87a43a39a8e08ac778427588e63fca0fccbbd03f200020ebc64703ae243c32885f10a66465c206827708063c020ebc5f10ca209d4206853281e7182418f809901e631c473d80d503ae446438585f10c9e46e405b852f04a22c3a1b5c4c70e5612920ebc1d70a0e2efc5c5836b006d075e1d183fc81e7468c10c857d03ae03cc07041d7898e0c7c30480851afe412c32c40f38ce208640eb82630132131c18f80f3032e056459a880d0806058c5b646718746409a131c2630afa0862131c26306a70ad443b4263a346349c14d920084c30c7c644417584c605d43678c630e3a09841a9433d88ee0cf2301c2b905bd1726302864d0e2622a46de8b7c805300a4071927b0de645fc91b87191b9e2df2014c4c701320c7c6388197038e00a219dc33b14d915762178a72862b133c0a8831486770cec573832b0aba2df438985c88abb180c151823d04aa284c43b855c8c070cec573832b069e1c7c302833b15ce0cac1a7871922fe4a7493d8b7d24a6038c11e814d0c06193412e8a131bea1572301c23d0aba37d4509917d047e2d2c5a7922516ba19c459345c986762b9c3e889791675157619d8ae7065629b44d480270fa2273c3df44978656026424b871922fe4a7493d8d3724a5125e62d82a31dad0cee24b855d06360cec5a38649097e2e9a19dc33b1566172427b89a88b9308642ae456186362d622aecb4b040e29b2270c61b066a395224bca6d0402284a19ec4cb09621e7c3fd8761038e442a19dc33b14da08046918a1286770cec19e892301710efe19e83be889318143b743cd901e35da1d7c4d11b022d6a1cecc5d1f6100ee01d80bb11d60e1e895808c86db180430142ab88920eba14fc48909b908c646a89be83c307346a98207137d07366a98a1080e7008401a8647224201cc0e681e102c63c0491786be843f0e0c1ce41e18d2e194432485f10bd2191c0108033006a0fbc89e83870d061a8c1ea840703c217342e382ab0d7a15841c0854100ce19841b6911f0d7107363248cd1043e0e0405b829f0d7a138424b4073804244843978021224200d40e68563079a1a5c32485f10bd2191c118928f0dd23c0403983810d3e44f43418e25061e157429e82b502be08fc4f44231839a008489082310d410f3637892ad043d07360e680212242191c01a83cd03ce07842bd82230d2e2a0c5458a890b661af42e482290d412a0e0109121006a088c34b821314772c241038a40879b192451d8b07043226040a883cc947717a42be863d03c204fc31f41cd8c56073410c83cd0c56) (ReplayFast.packedGroup 6 0x102080c03b1dce011c80880d9201610fc8098101202e16345ca8e63010234d40658f9a820300ec77380d92016012c80981c319ae3fd40e3828702022e74040807f1f36063c0958e630fa63aea080c045201e3fd42c8900b1ff632cc10f86ea81b304040239011011e0f6c11b408f80763b9c2068e6302da0d4a023c0d9202601148078047201a1054031807d00763b9c047900b10160f5410490150b9a171c7fd9017018a0a0495c9229100205a68f18e62811f404c06c8045201e011c806841508de00ec773840b081a398c05e816d10021a6435791fd02d204a47a581f91df211841d584e5011d05a66cc83dd06d50366809803b1dce03640b48d99007a0304038868d245210340c64169a32e036606c8107817a03041718e6281b301148078047201a10541bd900b01b21b5435a868d00763b9c025806300fa01c46cc8209257209e40948f4b0192041c0b4807f01722bb40de90091f360cb48e3416980763b9c805804b008a403c023900d082a0dec06c868d00e236640948f4b1cc6104c0b681f9098e1fa41d540d9a5ee0114807829f07e5011e01d804681a710d426e4047a25e0f3c26e84bf115e448c24340458db6101c73180d91f9200ec773816d0806402c0258045008e366440580d28233167418640d981b2100c022813b02321b6c4054119807601142018ee702323e6c0b5813b1b32402c02580d2823301dc022803b1dce04947a580c921b2404c0d6883b04f21b6c8068b6908c6332405d811881530aa423186bb0e6a1002022c0d9008a3f2410e9013015206247cd40a9808a3f2410e901300763b9c0b6901102d2070405486af043502a636b818a808b02a41f7804481531b6c0c0900d202204847a5845d00763b9c1ba83d307fa02a46509015083a0aba1e1c1211e9502a6806837500763b9c031804300ee032422e8359202606dc1fe8ca1078602a442b8b67029e07947fa43fd887e010c7b6872c86b31a9489b866e843b13ac80840459b3202ec022900e832300ec77381b3037208747e44045a022366401d8ee7007a31a46358407080a100c731900b07c201c4069868d02ca05b40b592291f923e6c0ef8191008a3fea12fc73d00e1021e04386ab04be3fec147825308060d621a9c35302010eae02f803b1dce010c0468ebb034e09e4576900886a700ec773804301a507e601d8ee702da010c7a580c9033a07e435780ef10021a5423887211fae299c150cebd201907e601d8ee70d3220020cec03b1dce3be481886b4808f0fbc2018407033a402c7318699245201dc05e91fd008e3e6c36d82a0808f00ec773846f0196011c73987c303f10a860c482a085e33be47a542a1a01a018c01d8ee720262da40d1811f2572330c13c8f4b037237ba10dc03b1dce059c065901116c606020cec03b1dce101c0c6c8011cc5062e6f7818b1ff637541498b76831700ec77380cb033a1b040aa84891bde062c80b814920120a640c6853f201906360ce807900c61074178418b852a0a847fd814920110606201900a82d3071c01d846f028905260628c9e826319bc8508b62825b0324154411f88b2118c0fc9010823304ec6cc404180820242080d1971b31035e80b82811ff5034e52c80bb0f7500ee069803b02623f2201dc0d701a604d46cc80c10076402c020814918c2047c7a5819f225e403440580710ad61a2c23183110e42404c27184dd037a12247cd8be314ce05a480780d9880e398a06bc0d701a631ac09a8d99018203640c5818d16d9036601d900b01a604d46cc804102ca035c731808d0d321a3c9228a59202a202c2bd8c092355035e0698149090d035615c8b811841034e0699013202200ec80580d509d63f2206ac12d023236647a583e108b615aa01dc059249a403401d901101aa404c22c835281ab00ec069c4e30792070410d403b8292121c201803b01a615f431f85ed01ad034e01d8149023e3d2c09a8d99090e493406a900c807749348068403201e0dec2068e630816052409a8d9901a601646348c6b01b2404c32c810102ca060401d8f9a81b3052439483890806035e26e84e3037a2ef206ac57d2026405423183dd0ad5034e0a488ed01a63d2c06a80d9249a403402c8c6918d60eac8088487026a36641fe80d70a5a18fa1fec635202a0f742b58463202613742018bbc875711741a9c56b07b60d4a1adc40d1cc50d4e8908d9882930d4c0a4900d249a31a46358b7f0bda17ec13e4177a44e055c6bc414986a610c48088149201621841ad414982ee3f241a99011029213ac54d901286e70f6c1b9414982ee0d4c8cb814882ef0d4c8088177081a100c731900f025a04646cc8f4b07b611741b9c73d14b105de808900b10c2447c0bb811920263e6c7a5845b169a19ba1a9c44d201604d46cc843902623f241a983e306d740542e68db886b744bc80683d30ad6117422c8f4b2276404a1a9c0c1008201c434687251b4a0e6c8068373225d0c962e58ffa855f171c80b4237a49a403210ec6ad1f3508260cf81f982523d2a0f5c3e107ca0f6c8059015046e40320c9cf4920a502be0f581f9015e064c11f82a70e1107e60fc836a832707e407b81eb0412064c0f5821d015e0d6c87a83250c360a9c38486791e71064e05782530a2e064c0f5820987fe0cd421985b11b2a1694264823d22e64a7c71c41eb83d602bc10082ae83d7))) (q (ReplayFast.packedGroup 6 0x26a020c045201e105c01e900b06ee1a2c39084cf07e500f69268014806700247e4813b232e00247e483c32022402c01d8ee70192017c21f8045201e0ddc025807d00660e7c01e86770d62081c078403d808a403c1bb803b1dce10fc025803303fa0e7a019c03b1dce032402f843f008a403c1bb804b00fa1c8c393866b0d6207ec0784015806600247e48015008a403c806837b00763b9c0908d99024a00f4808837307b6398c050840d0e4a02d4805403380123f2400a81b3201a00cc808845909c6404a019c0091f92049400ad00d00123f247a580150066117409d9010806700547a5900d0066404c0048fc900763b9c09d901106b20362019d00d008a403c1bd84151e9601041e380330d6a4bdc1fa858114ce1224914853700123f240db8047029e3fd4021870720120c3c6778f9a808700247e481b7029e3fd40218f9b061e4644804404382ca00247e4803b1dce02040bc8de91cc63fec02180bf0119011e8068045201e0dec20a8f4b00820f1c01986b525ee0fd42d9901680670114807900d1e960dec20a803b1dce0324031807d02160aa43e1902d05aa404c7cd9009009200cc1fa873f0ce607945e58ff4806702045ca80450065010601d8ee701920114807837b082a1cb439892f7226a0fd408582a90f8640b416a90131f3640240408b9500672f2c3fa40159e964034022900f00763b9c6cc803d008200cc00a84de806701040198d991e960114807900d082a0f7480a803b1dce03240048fc9008a403c03e8c6918d610342058659008e398c05d8cc91a1606ac7cd900902f607a40ef40419e9640340048fc908c600ba019c03b1dce3d2c0648045201e403420a80091f92402c40580a9005f0f2480940158e621cd489a8693013a330a004c08f002a0024022900f00763b9c038802f1cc602f440086990d2a132c8fe81ef1df201740438f4a805f023c00a80410012068c022900f00763b9c019900d020e333c01791fd0172202a019c03301ad00be00a803b1dce0104805804b0012068c022900f020e333c90b868f005d01c606b8045201e0104805837700763b9c00484170202398c019900d1fa2036a017c07109be00bc6cc4033808a31a4635803282030ddc400912b07e500ce897838f0066103c32c81831219036e00a8045201e002420b81a300fa018c08392b881af0114807804120160ddc004803b1dce3e6c24a83b90d8e0e0c47540b98252047c178409f8af6121a047d01109d6002200ac0d7002a3664150802f823e002200ac041201600541f1808e802b010403682790076402c00481c7002a4034897802f017204040a0401580763b9c025809f00e21a2c022900f082e0ec43e380151e96036c7fd85cb10ae023a080c045201e06e4434819081af027c01d8ee70082402c0258045201e035c7a581011b3204c4806880b04bd04c613c912f079e15ac01783e3174a4054804854b051a405a080c0d71e9609e4020900b00763b9c08080cb1f3602040dc879b201a15ac1e981488203035c7a580db1ff604047fa82870b96405a080c0d71e96036c7fd82790082402c004803b1dce020c2e59017051a40240df879b201a0404098814982524042080c03b1dce05940b691271cc5036e13f827b050240247fa901701062e3a06bc03b1dce3be406b8d99033a05a206bd1350d22027c020900b248a023e80a80478b9a171c06b4041838e00ec0209197028101068cb80411f36011c2448a42808f0024926900d09a2465c0208f9b008e0114807837b011e465c6cc80db202a030402e8009082e068c03e8ccf2572485c97b83c707f216cc15740478372020402340db87ba08da020cd99018200ec773805d008201148078009082e068c03e8495077247dc18886750da607541528ffb01231734442408782523662023c2790171010601d8ee702da0d6a004d013008e01148078009082a403420c90170082404401d8ee7249a402c21f808703820f3c8978c530dde00cc63e901515ea000c08b40878076071c0a24041a022493480583df010d00260209017008e404400481eb1b32024406cd197201502460209017008e404400483d307be4034043cc5320290026020901701b240240d080472022404c022900f00fa00ec77380091b3200f40608091010e1a4414286d9029e06040de8e631f36059c1a381008013010480b80d92012011c80981c70076062c0048149050a053c0e081448013011c808803b1dce017c00480631e964034926900b087e036a0c5c0c5064905268098041202e036480481a1008a403c03e803b1dce1a9c39d867d0da60604731807f009e05240b2816701363e6c12981bd01720a5426b8ffa82930684022900f00fa1cec36981488303068401d8ee702da05260a48324810f01740c540418302398c01d8ee7017a010480580d920120a342d881a1008a403c03e924d201a018c95c9229010e20ba0c5d1a1012106060208101881a402a020c0d920120a340d0804720220114807807d00763b9c21f80411b3204040048d3502d1036e022900f06ee00ec773804b07361c8c39387210d620fcc077848902ca059c06d8f9a82030114807807d008e404406c900903420a340208d9900763b9c8f18e63017a40c495c404180ba0f8406091a1008103660239011008a403c01d8ee701b2402c025843f06ee04046cc83e120ae) (q (ReplayFast.packedGroup 6 0x1c6cb9177000a081c5554005800e081c003803b000a365c59984d100ba42bc26e8861180a0c9a02ecb3308ee065a01dc0070c8a365c01d857d00ba081c506405d8402001a01dc31b1b2e45dc186919700ba2b4426e8c3b00750176081805d232e45dc4768146820715f4322405d8c8217a470f403b807608ac6e9400780ba365c0038a4d22ee288c32085e90bda3dbc2618a651ade18044dd85ad1b6e253c25c807480bb365c52b40079b2e295c0028d9722ee288c19a88d0800b001c3208d9700ba218c32285e90afa299410189bb06363f7c3de8b6d0562001202ec10300ba046c00381491b2e19142be8be50f9e095c1038b2084af03a45b5897c8237001c0718d9702360c3c58b411b9b2e001c52b80e900ba264a081c64101c60bfa003c64101c617b45bd810302ca05246cb864522ee023c2a686c3055a088c003830d003e00c41b7831b0f46122c08d85b3066a425a08dc0f709da0cd491841038206190407185ed1b2e19148bb805d0622153436182ad0446001c186801f00620dbc08d831b0f46122c2288933131616cc12b4311811e0522186c2ad000e0da20a2cd9722ee084c0048223000e007c8908cc6820710e40a486410c8a158c2f585ed1b2e45dc0578103028a084c2be89130ad629541cc830d017603dc188854d1a650c4681e858f09b90c3652a84c91fa62dbc2d48c6501ed051607481030c8a081c02e857d132101768bb805c8207040c32281450afa0bce1038196828b10e4057814480bb0c740ee910900ba17820a2c47309a238ea081c439015e1344238842302921904071860d0bd6365c17985b10b6603dc081833508d1040e0818145038e240c16c90111e2e168a179c4d116b6455c3e781030eda304c0a241498c82038c3068d970c8a45dc2be82f3143a288c50c8a2107760c3c50d830d084611cc1cc84bb088205243a742f381c619042f68b7b05e50c3e32082ff8bda2dea179c6450afa190430685e91b2e45dc1878a8f152a2a0454983bb1b6e256417f810309a211dc23682f30eb20c8c3e7926c861f19142be86410c1a17a46cb917701d218146db896112b60bc44ab842309f60eec239814905761e32186c6410bd245dc6db894085ff038c6cb917705fe286c50e8a23028a12ec0e384d108e213c43b587570b6a286217fd1770c8a03a42be820715250bce10587bd13890bc651080e912bd0ba66af8e0308c637ca171c32b15a50b7e2018c8685b701cc85942c3840227f20efc48303bd0abe2178c8d081212aa155cf2b0e9d0aa615c832f1eb608a44bb42a59b7218ec41a42a1a4a6059c93d429788ee3baa015c03100560bbc47642958572221c610428588aa231a13fc3a50c5d09ee181872e82df05bc494426f8c0a22a432682a30e26097e503826e848312c42678668847f16a454c423b87fe034c6324237849225c42b540718f5234ac3d380e300e106062df81808083186c0204095898e02520c9c54d0325087e1c482aa843b406c27941eb8bd607aa10dc46517f1082625984da83f3183c55141ef827e36120f5c5e3183907a645987c90a3e47ba0efc4790ad507062d482da83432604561819d83a2228a055c197015615f410c8a8d12ae36b407e8a808157065c055819d123e15ac2688a891f1a0f3c0e08a8b04ce068431c41c18b660b0a0d0c5b1058506765468bff002d02ae43980ab151a08644ab8dad074102ae1838fbb0c7e15ac54080af0bd611c462b80ab0a5d065e51f8197033a2a1c0d081c1157906860ef832b040200a44f3419d866a067455e81e90e024a745be823d0b2606820f4c19d157a0cd430d819705760b7c10682010f56279c58482b5137a15ec8f18834833b39dc0ef87c90fa24a7438f90f718b636740ce41df92f6077c55e80270fa2278a0efc1970342070415a89bd0b26478c14b83071b7107067df83030af608044f381b9856a26f42c991e3185d065e0cb8b0d03ce000c0d9c56b08f206ae2688f0c834338344f3419d847a0a8c43b89e6832f14640cb84b912f5065e0cb842b1579065e25785190636065c5b6864909622c020cbc5190c962c340f3860f000618bc0cb87a7253a281c2c94197866a2a1c18d8a3f0c1e000c444862f1a561e9c071929d00be25ec31884b51c2906462428b50831b3c942df850d1a31062e3039118830314342bd880482ff18742b68c6e82f311bc3158b5110bd05b62178c8d106224640bf88f682d30cd488b414f80061ea20a4c39907d104c61fd8eb6824b164407b411f804e1932085c5b305ae1f3469c41078b562a62080c5b301ed03c6526820113e9036e03382490476389206cc3d107960e4429940d7a0de08d46eb40c3874e15fa05fc61714ed02ee77d87cd170902e625d88d6816b0bcc17f40a988e2230a050c78b1f01027e195843c813b109443d408f84260022043d1af1ba901c694e805f898e0c7c04c81971be90176890801d00a20ba40a2404ba412375a023c6c3000e09ba022c58700870cac5b2403389fe16cc0194041854e0cbc79c403d840626d2019c5ab047e0b042cb4015867629fc00a402f8066213c24640159dda4252004c0091f920054020802e802b0054897838f079e00f480580331b3200ec1f183e1202a4044120809e80830054897802100763b9c0198d9900123f246348c6b008247ec52c80c31cc63fec20787b51742) (ReplayFast.packedGroup 6 0x1e492e883e814701e403e884d179e215204dc79701ed021e3cb8814806700cc44f8207108500ce01987e7108603cc100881c8067210c0198207113d00ce421800d1b5a03f444a400f90aa12d43ef400d801a003c01980870fe61c4c1de403380f201ec5f586c9246e322a007c00f001a00cc03c80770fce210c44c87970e221c4c36787d114d649b45f288951efa0462043c00d006601e403d8c8b0fcd003e0068811006622b45f586c9246e026a006c033001a22b4435800f10721e5c0b9929d01c61c646fc400f801a0804435400d8066021c006830500f201f403b8cb71d1a003c7d74087801a021c1a08c7b00f201f403b832b1f6e003c74a408780f221bc92e87130fa22f9444c400d80f2021c26480a3001a21bc92e929f179900360518087099201e403d800d04c620fa006c00d010e132405180a500f201ec8ef86170c36082c403891f10fd029603c807b0585028e04384c9001a029405180de814b003405240a3801a028c3768087021e1c64053902a821f01e403d929d1915029e1918a9b0e65028e00680a3014b04c440e40a3810e0624264807900f6477c19586170c3618647d3834103860d1414e8fa51f2e0bac0878f36810f01ec05180a7010e01dc73e818519220292098c2011085037e03c807b103a477c30c8824814f003405384d11049029e05180a7100e037c268807900f60c5c387878700fa01ec1c988f30b56166c2cc84f90b62346208cc32b10dd029e053807900f6134430b88e71131029e05180870a6e302405392cd001d029e03b807b1196150472f86610e2e39d2051c087001a181c03b92670dda04646a680a3049a0bfc05b81590946388c3128623022e302440380a7061a04c43308e650a823a4a098ce9b1d5238cc2318248814f003417f84c124ce02960c18b6c8147028c00681190dda01dc2038181100e302418640a3810e028c2038d4d001a0464376926700ee060440380a504d200340c08807194a01dc883817b014e15043308e92814f39847268e65069a32ba052c1190dda48cc2e6803507a204c429d85391cd1028e0438077001a028c08c8407014a39742758eb30302201c60482b31d6e18ec74840a5801a499c0be817b16d9028e08c86ed080e39c2043c00d0146046400680a30dda01e403b8087049e00d40fb8a25100e3024052818b014e15042038e3683172f9c03c8fb901bf134418840a797ce01e43308fb4814b3f147d085411f79021e03c8077010e101c72440878146003437680870b9e01e403b80a5080e38d405384eb1c8d029e03c80770c7638f2052c0a7001a181c03c807703021ed44038c091c6e392c2a08e428147101c527400f8c0e060c90e400d8132037c6ae807700fa01ec73c800d0d023a52006c07d01be01dc04c800d1d5a0c943308eaa801b026403b807d01be357417c8e951142290c71883251d560c442318ea3079e01dc03e800f001a028c05285370aaa39ac16c8343042d037e04c80df00ee01ec5d7818a81bf0c94450809900ee34a406f86250c460d044038c090d860d1c1868a43064d037e4508d290c0e0cb462283471996037c17f864705110d1e192809900f201dc6c4432d9142336418f889a864f0c9c18880770cc23aa42318e32864f01dc74b8e931c5a118c26788e4864b228426e431186562262187c4c1032a00640db856e861b39b475a85411d490bfe66c8d4f23190b0e41288190c42477a131c61b23bd026e3cb886a806700cc04d886b121601e403e881b0ec61c4c3cb417398ea1e5a04dc09b10aa001424288d3116e23945b587110f2d026e0028485060e026c3b187130f2e026c3af87570e9a2144424884d084e132c5af827510b2143c403409b80f201f45e790f3119d00ce0b980330136099c13142b380ee14ec29e8ea90b3a232a131cc650bda12b204dcad10c0e341c2bd880714fa0ffc13185c721c2026c2fb801d14e5098e03e807700f639e437685c70dce39aa019c2630c920b0c01982b3095e12e46b787c10fbd0ace03e807b056622ac07b42b380f201ec5fd403385862b442be82b300f201ec2b8891f015e201c5fd80f7102a00cc41f42c395a2192c002846f058616ac07b8797253a315c47942c38c96001423788150f2e4a7462b882482e719240b98811098221ac16189270f2e1c3c3c38bf1199a245a161c2c3122e21ac105821d10710b0e0b988d9102105ce43584b900f201dc30282ff10720c34326887d0da2237c0b982c31c250c3641c84b90b5616b4493891707fe092c47c8f2511920e541d388070b86237a17fc2ff11c2237a17fc07900ee29ac36492370f2d0b0e10583a7122d0ac61d987428457205c2739076809708ac025425797b22f6c32c414988ae014c7074005860e00120a3c201040e002c4f9414589863a2c228411b820600f452a4103840e0b0a05dc69700bb3b7489040058c8a040c2be800514aa45dc32085e900ba00f2002c6450afa040c00286410bd617a42f68d9722ee017405d811b114e11dc0a28213193105161e78d431179046e510819704260eec23b83cf205d02ee18686570ac608342a686c3044608942d18031016e03dc92080bb12123f4a081c6410bd245dc02e86450afa081c0cb800522ee3264100814508ee27f202ec31b0f7a3f7c6b781b505620d2201dc31d22110016322857d0009001e43080ae800b))))) (q (q (q (ReplayFast.packedGroup 6 0x15f429a8403032215f42e78e5b0682085c16d8ba706420f3c0c980952242036c2be8e5b0682173c0c9822e842f15f420585348323182411981910be244620c8c191009a14420c8c04d046617ac31e863f026e396c0ea82370a1214141e88191027e085c7a483850b960d0411c824d17aa18e4033424d86823f4c43381e50ada062c1d18c4301d2274a10bc2330be218248ad8233009a17dc32b8217094a100c29a4233809a14c2049c61d1a61005611b804d1e92075400b8309002a243c111819319a23ccc53f84032126413484b908f0b22259a00ac1d50612005c0268609068229fc00a8505009a07541848cf5046500561a08a7f195a0054314809306820f4400a4237842e182442584dc842f013432b85310a6a17dc0fcc40301a5079626881a6822716cc02141019852251206cc9791291031e0a787a521fa2d6c0218a2c80ff254c51b8101057d013603f850b009a03f42be85770b9a465c13881f711d23c5c3f6407f809a03cc2be81d503ee01fc12585331dc617dc28486571f8217341388251016e449448488f502b61a7400e8b4480ff1734296804d19ea15f407e88e903ee15dc64287ec809b15dc20685330a5603f420681f901b2103c203809700fe14cc61b80c70bee478c0eb857d0c121734582826b03ee23a406984a5042e306c089804d046a1ee2026cd5b1bd637ec6af8e0305d207940268377035a003210bc8e910ce380c11a908483f3075c304824b0822339c32c40d983aa0d048f180f30afa15dc00b8a7f01b210340fb823712e206820fbc0fd090d07ce23b877883d32b0c4c0856b03a224020eac1d5063618244de85330be22c120eac40d137907268f189bc83870a6c2e240ab815628620dec0f7137616ac3158a99097208644a741a794ae072458b81a708fa15aa0d3c1bd1666070c079899303922c5c07481a715aa075425f8b2d03a22b1a0eac1bd1666070c079899303922c5c07484bb034e2b5493d8c3f0df62cb436787510eda110c210842c8393072437e87b1037a2ccc47882d3075a3dbc23781d50ac618cc242833a83ab06f42b88b32839306f4599922501c649ea0dbc32f05721c7c3439289069d069e52b81c3034e081c59941a7834e029c0db41c394ae08044ff41b78636075c5d38b1714ae069c002846f098e2b444c989291659069e19d81bd1666069c0db8a9f03f2295c79886fd0f620f9c8af41b7834e06f4599833b038630ec2ac832306021ef40db41c391c206de4ff81b714ad069e52b833b162e06f40d38b32837b081c52b41b78c5608640db83a5037a07fc54f41bd836e0e9c4c98605029e1e9c772824b167106de58b81a78e8236b44c9418b95420dfa0c4d0cd09d63fa20bfc1a702fe2b3c0c48acb0c2e02bc68b905082ff05fc0c58ac882ff069c0c48acb194a2b3427f8c0b1df61f2c3bf8ab702fe2b120d3c4d11589062e1038a2a831328ac6c88c2c8307060c53d902b1399060e31081891466060c301418994de0d3a0c2c74b1f6203c20c1c2130402276a0c0cf2f142d05f60c0817d148208044f4418193a20804514417d9a12270c1008a1882f70adc2e74173927a02e44fb4171829e32543d3400d801a2d9a068c00d01a105ae00691ce82bb003448a4159801a1aa2098c00d0ce904b600692b88243003490c4119801a19ea087c00d0db9037e6188220819313dc4d24075866a0b04300861b08461344936847103d201d2059c63f0bd63132053c485000902968f18276814708a4832408f93e2023c49b409b96362664047c0e918a90236552808f167d022e4ce8dad1639021e12d87e080fb00348f18e8f2242465c028909f1e26021c85a8ebd214e106c03e86990dae0234858812902763dc46908fe31ada032423180bd011620bc0ea8cc920da094c1a58279056d02361ac84eb1ee204847f14087a242008404691e3232e448400e802100a2026c0438f13213e028c858813b031e131c0de918d0942104a051c46f087e0f4c6b98a39040e14d40cb409b9e26427c74781651ada05ac09d8121036e3ecc8588f7102ba09b424490ad225e429c1e9845d1025021e8908021010e023689790a6810f44840288f13232e427c01c801d0036007c8f18e8f06ea021c7f180bd011a3ecc0de815d04da12248568415070e0fca046c00d23c63a3c890801f0036465c84f80511e26021c7f180bd06ea00e4065809b216204a47b880b3011a0b5434a81a71d0e42546688008813710fc69a4087827642c41778e0880fb485c8fe866f216204a40968f7080f718943214079a3f217dc2d340779e2e07cc111405f81c6017a019c403181211aa007c4b903921354278400d801e1e9c006400f821e003c006c00d0c1e09fc006400f80661e9c03b800f253a01e447080a3253a080c0434079a53a028c03c8797109901e60068025253a1e0c5f8809b000601e468385e50bc61f8c0064079801a009494e807900f601f43ef84bb1e120c5c180848f102901f694e8796801f1e9c3c1929d001a01f40518bf10136003c01240a38f2e2162007c6470fb62d640068003253a0c6c043820b0b5a003c5c3407d8eba4a743cb80a280ef1e9c0528609001a1e9c94e87970f4a1d543ae86cb0bfe01e403e807700f6183c40d88551a0e1f7c25c8171062e071c191888d0602205441588511dca11e4268809b182208ea052d29d0f2e) (q (ReplayFast.packedGroup 6 0x31620bcc0230caa09dc09286530c1232e412b8bb30276312c0bbc19920750546092813f02662f82092d0d1024a20f45c9412582a2049432985e50db6034a0a8c15100ea20f40cb4151824a194c2f281f8824b194c30486070c1617940a8807502ee20f40bc8197072a100c20684a511d233b467b8bc108360f741bd81251af2489c101814f0ee21e9c34a87750e42236c1fa41978a4a0f841ed8cda82f320f40bb80750ca6182430585e5249a44bc1c684a521a233846bc8399162505de303860b107a23a468041518c0e182c41e88e9172504d61788a92825701d42418fe68047172c09580750c12181c011857f03b62e6c8cb912119ca00841e88cf107a6223c68240238b9a04ac30486071de63af45cd83a500460782095c60b0c0e01d40a8924d0b9a04d4243812a82a301d4303860b0b9a054467883db090e34120a8c5cd0c12181c0ed85cb1de504d61f283e119c904ae67083e31a090496304860702ed02961958904813b04d409d91e3025501ee242807a80eb029403a8f7d013902ae19584cf0c9a443c72a82410e260fbc2ea85b106262d4c09240a5814a01d46ff809c814b09840cb80ab00ea02bc0528af1160605e44f485ad02a105e60528a4102de25f4215824f157d02ae04e8075060a027404a80aa82a302a42b540ab814a02ac0a8817914822bc455f80e903a236342b54179a24602720a8c197013a448c04e80a51482082c56889e88157065c052809d0156448c52040ab813a0294303912312fa258c105831f13d101d604e8151184e05440bc807504c2065c4b284b90ad6180404e86e3031a11bc56085a91dd501d603a8261032d01d60a8817900ea05fc514860514e202741348abb01561382134c799013902ae2d4818d158101d604e80ab02f212dc53880750ad5079e28e8c7a82f305e404e8095032e18040a886e308de15ac24280af1dd505e60a8809d02f202540c681970b522a2a0bcc15102f2027404a818d13d505e60a8817904c202740cb85a9031a2bcc07b832f0052167c4bf41799aa202720a8c0a504c228ea080c6010b5a3c72052c09d02a2079c30b8101014a13fc2d9817915a228f413081971aae16a443c833f0f6e41748c5849106161df2052c09d0156029450441018c2e02940a8809d012a065c6ab826902f203dc2d4810084d3027404a8197014a16cc504426383ba3f7a080cd0d2315029604e8095032e14dc0f38101040e28a404e800506360ad42c980a51e2e0a92080c56b013a02540cb820709a202741a586170c8e079c3038d0d0cce1f4438f91190201079e0f38261812a02720a8c17902a212bc04e89b104c235bc32480a70abd09860bc8151136212bc04e8607145202540cb8d0d04c616cc07b82611a81098e2b3861719f23ce43e582290efe2f7a0d9c4fb066a0b0430b82130ace1eac4bb87010e0a2d843c0845f0a8d05e604e809505e5054604e80951c1902ae04a8196813b02740cb80ab015e162c16983ad03ee3dba055c151074a06ca04ec09d02a2189c0a787af0eda02ac2b581df124102ae101851702f2054404e8627029e1e943d383a50ad6184c50480af0c961e0c3ba81c111b613f46a083951a890276055819702a2055c055809d04c6065c13483f702a2053c3d7876d04d60744641856a84d7081c5144269832e081c6a0426384c609a425780af0c160cca134c15104c615ac45c84d106460a2c60c42638156079e45e8196813b02ac70681e7013a096c0a8814f0f5e1db489989d104c62794133c4cf2445098e0a88003013d096e26381e984c2008c76b409d82a2053c0019113222a093c4f087e3013a27920f3c6471f0605e60cb8207136102ae0a880ab03ce0864100814f0f4a43f43d3874b0a0e35041258c7902f20e5451c8441042a10846408a3c83cf0544055814f0f621c7c10c81e7136225140ea8c291451079e10c81510a0e06844988dad18f22782055c50718f202ac0a8821917fe01344d889311b5a27820d0c04d17fd02ae5ff81510a2e02ac2bb82011eba29020a8c1e703d227b40d08b07148a096c0ea8ac304c626040a881d12281098e12d81e901e627b212dc1e913da06840cb82630bba260452284c704b5098e5228605160e15ac5dc82e51c2d07a61008a4483cf06845838a8d03ce086427b8980834329140d0820113d906862b584bf03d2079c0d08a45063e096e24b8ac3049f0ad45e441a1930207a452282bb049e2c440cb85a90342197c4708af483d308640ea8d1b03d1093e10e8ac3097e15ac0d08a45049b0c7c24b4239812a2c5211bcd8301ed06160ab8184846744cc05c893b126a09d4498422f827e01f2043c7e1010e095473f41bd81ee16ac1d280f7037a241c4d642178b56080407b4193890202e20c8c3a516f2307c5eb8cbb0fad06160578512830703dc2d5892a82fb0aec10081df02e624d44998ee9127502ce3708d14812b02cc2be809504ce064448f84e3016e47840bd4095812a02ce2be8307016502562be8e5b0afa064404a891f1f1a0f3c5d8817d0492019c268863882fb02540c8857d123e2ec4654848508de0f3c8d7917919ba3e345ea818310ce061429785f702fa497a0c2c36302fb05340be4183815e2d2456b83950316069c0c287010e32060a06dc3cd034e062c6d040958afa173c72d891f03260254183863f0bd614bc8cb8802812b) (ReplayFast.packedGroup 6 0x57c41b84c902be057404681550bfa06140c88d871b29057e01281550116257c54981351199057603a848315de004a0acc47b153905560aa82f7004a478c18e8bf516aa35e444141558046131c07c831d011a022c01280750cb2258c1d2912100261cbc64d8c99084a12cc24087a9117e209c35b87a718061d740a6849f0b12057a046c0750116126c046815511c2004a0aac48315dd02360118483004a0c6c0aa8a93011a311c3d7876d0f4a43f41b341558906009462387af1b5a2dac4c8408b80ea009451080230906022c18d8aef011b212c009408b8aea022c4a6861506622de47ae815914c9022e2418023063a2bbc4b1801280e3008c0cb4063a2ea06ec253401380260254031807115b601c40318207145d018e009809501160c7403181dd060e44247ef9123055a1fbc04640638116004c03181319b6e017602e827a80c701c4517806302f101c6098807102ba004a0a8c1951d6209ca098c7ef00e2004c045831f098e2db404c8a53154e0a8c8e9410b8ace042a087c05d070101c61038013012a35e4154807102ee004a038c0230402018c0098a05011635e426e8305197e4462031c095002701c4031808b02a2004c10c8adb154a0cbc45c8b2a80c705440ab80138262022c0318151029e1e9c8bf81b10026018c04580f314b9004e0458063002605440a787a70f06000c30781c080c701c44eb8151029e1e9487e81af20ed004e0a8814f0f621c7c3d290fd0f5a1e043d3929d00060b54307807101160594087813113ae20a465e8c5b008641dc0d18281018a107c031812d059e469400981ed02aa1ce2098c10f011608641018a0504022972087c1d30351018e19591bb062e176416482c702aa1b148fb8791021e04c42de80630a8d074e0458151029e1e9c0e5d17f03630d8493d41a982a2000c038808b09d228ba0ccc7a90f621c7c3d290fd0f4e4a747678d2d197a41dc62d804303520a1c062841f059d01c6011808b063a44440cc815100e200940a787a70f06000c307808b038228220ccc7ef00e301c410c808a80e3297403882011409065e18e911080e3054404583a500e105663d487a7253a22040cb8e3882a3022c0a8821916850546011808b098e054418e865903fe089c505415195be0cac045881f141600a4531412b84260352047c39900e9022e095808f143e022c4a588ef14a5023e0478095025629747ac8f7d1bfe292452f8a530cba01d2095c08b011e0254103899902562a946bc8be8825702540e88f7d163604ac0748d8c8117022c0478a2f012a05e2047c08b10ca023c5178adf02a205640bcc20715b505660458a2f12d636b4687817e82a3022c517896b1b5a05fc00b8add029e1e9c75f8ee50b52275c56d809b809a15c2047c08f1296298c0e883a51979023e047899f03a2228c598408f8136145c0478d91074a02bc03a87a90906134c3d88027065632f440b836517ba1c7c3fb899b069e072c0e985b3050216bc0ac409b813632c46d3814e8137022c03081b11549023e1d28b511efe4892045c08f02a2086c0a787af0eda022c0ef809b0ab20c8c27a409b8136022c0a8821b011e053c3d388650a46134475f81d50b522caa04dc02301160c6c04781510436053c3d3917f01363f4c99682571912130c589409b8116023c0a8821b1a4a1562045c1510436023c0bc808b02e203f4057408b82f2026c0cc80fd0115066607b85ab136d026e04d8179914a05e41038a0482f3023c0a8821b029e1ebc3b687a7253a000c1058eaf13322cac0b882bb1a5611e4624816704ba0c6204dc08f02a2086c0a787a50eaa000c2838d9118f2026c10089f1035e08ca04dc1510436023c0a787af14a60904524408b8c96054410d808b047e16ac04d81d5126e36b44f8409b82a2086c04780030576026a0a8c08f0606029c03a8199040e05e4095800b01d2054212bd1710a45086e10d808f14c6267c15a8f5f06360c043de8fdf0646071c12b8b1f09ba489c65f8b5484af03a43e2421b903e282a019c8970a0e0c0403a836f19ea170410d8c670dda28d401941ff8416298a0cbc5b118d9023e047819703622a941d289990f5207fc3d38593253a08f471c41ff940a183c3d48e1d0f4e097494e8e38832f023c12b8197040e2d0a047c257011e065c0ea82011415023e307825703aa01d413083a504d20ae40ff808e84d30e943f289c91552120c19c426183aa141c63c807509062ffc2b182610572023e100808e84c3257446e8a9084af065c53181b114ba07544db8a1f04ae292430a83a50d3616ac07b84671bb9095e5fb8ddc84832dac03a419780ea029c18381970333294c52480af012a448c52e865d14bd065e04a820702f22cac5528da3133105e60538095163505de04a8aa482bb025452e4151812a2662095c095165504962a485470cc22f1a030c2d503620184569896d1462224c0bf847915620df43d387a50f5e1d743b682851c8a2b6a030c2d5002e01842b1862b03b60b5445d4061824a0cbc16a80170c2a18bc6748f870f4a1ec437f871f069e0a0420f832f0b02216c0d180c50b7a1e243c8815902ba018416e412585aa04940d8832f0c2a005c3178f870f4a1ec487e871f1e42133c3ec8998824b15a403a40238caa049401191e304ee04ac09280230ca6182432a91e3224209dc0288179027e04e40a88bc102ee))) (q (ReplayFast.packedGroup 6 0x23840ae40978106001c0068439046d023626c90f10b0a3e7a041c00d010602340098649074a025c04fc31b097e05e204bc4b90f521ec438f87af0eda1e9c94e917f0c562e1c04b8c290169025e25c80070f66320c2c38d650ded02361d287a90f5e1db400385ff099e33ec19181df09ea07d41714083874a003404187a90f4a43f4003808d1b5225b2046c64b0f521ebc3b687a7253a001c4a68593047a2df4191888d038e320c4c84083801a0e943d487a521fa2e1c00391531d5e08ac470896c80f3001c07b8201141d017e0038ca6801b022c006824f074a022c0a787a7253a45fc003805f09d228c2006c5ff001a02bc03c8017029e1e9c041876e80f30034057808d002601e40a781710f5e1f5c3b6847f04cd01e61d28185183e0cd467d400d800e003403c8bf502b901e603a848300f2020e5bc8b89008b053c3d3929d000e080415d8a0f008a46ea03cc817195d014e25781ac804b0c7c0bc4007840e030c077800702ae000c01285170c56020c04f84bf07fe0444792815f003a025c03c88310afe3c5c02983a90c56379c2438e0482bf12fc000823a813f055c061800701de3d64009814f0f4a1d5487e87a70eba3f4c04f850d1e4a21ec1f784271a3e127204fc09f00e90446123835e81df009412d80068187055c00380251a4a01c2003c157029e1e9c3c187750006009407b88db072a030c08880070b2626f411e8bd107de103c0bc83bf02c5001e0ab814f0f4e1dd43c180f70b52009427e800311b60e54766815f01de3254237800682bf053c941815f002504460ab8003029e1e9c3ba80f711b60e543c185a9004a13f4766831b03be03be78588171285030e01290030cae422204fc0131aaa28cc6fe81f08107053c3d290fd0102020c4228b5d1aa901c60a787a521fa000c5b2918319f616c40774025840604445048207013e00941f8809f004a01c40b489b30186004c03a814f0f4a1d544208dfd0079030e001862b07fe05b42ae8dc3161610bc79280c300620b342f5846f11ee0e1421e869d1c9d05a604f8517004a01c402d814f0f4e3b2c29484751369044630781110026027c012814f0b524a0c0afc5ff176d044604f8025000616a428b808d1c3a016a066c4a50025027e101809f02ae053c3d290fd0222145c10389af16f208ac64a409f8406055c0018207135e03344d3809f002504463d3814f02ad03ee3d2875521fa1e9c3ae8f9f09b203ec146918281f7109c47d917b056243c2077cdaf002503262398074809329a43028b3701de004c0648049134a25445dc4049966e03bc0098f6b0192057c5928a690c0a0124572831d01f61314088833d00e9057e534804915ca11c449489a5063a131c054811182be19fa064c0ef1ed6004c59b804915ca04445578169019205340ee8e8082230124572831b01de13740098b3709a20c0465f811116aa2c92088c04915ca0c04534816f04c62692077c04915ca192425f817906360732024ca6900920d2c08882bb166e35a430c8bc50cce0a8c3e487d1253a009c8dd89a5047a095443b8a1080930d2c0248b37182e228a024c08d15ca0cac59b926d0fa21c7c3e4929d02ca29a41a78351038e3b3c5be804904aa004c7b58a110bba2cdc88b814d01de13148b140ef966e49b43e7876d09a2277427740cb863a057a024c48922fe49ec1dc86c10196012426080e3029a21d450886af253a0aec302816501de085c3b7825d2375085e21c80ae83eb12c43d387a50eba1dbc87e90f30b0a2d6a0f8ca2d03ea07c20ffc0130c9206f20fac095016b28b405a81f1840e2b4a05ac0fd145a02d44b4807515b205fc6b084291b8902d60f880b50f4e4a748bf8a2d0416017c4ea41f184322b4a05acad9029e03c202fc05f24f5008e01180b483db008c14841d3804609f20e7c023071507060118ba8837b008c88c41b780461d6a0d7c023059506b601191388353008c0f84195804607d20bcc0230cb105de4a9925914b5057e0118c8882b3008c70d40f1811618ac03a8159090602bc10c815f074a005431987ad0f02065428280f101ee209c2d5817681e30e9424186330f5a1e0405780f1074a209c0bc820102e505e62d58178832f12fc00941958116364404581950a6503c646e80f0832b01d404581590906057c3158219072a18ac00a83a50c1e18b43d687810f4e1d2c0578b8301e231fc10b817701d205cc0bcc93b05ae24b20bbc62b002a03dc8fa81bc81e31eb43c087a7074a17fc078817902ee34ea0bcca9712b23b944e241778f5a1e041d2821306fa08045c284ec82bf022c125808b18562ffc045415981fa022a0aacc5b04aa46ea045c157001b022c3f8800d02aa3d5462381b70f61055619788b914a900360068075139628840ac8364801b022c03a800d00c22a7423d8b9101d71e9487e806b24d90036006808b039e005a006c08b00ea0034030895f14420b44549400d802e05540bf889d14f228c424082b9188e0df43d387a501ce03ac3a586ff00d640dc63b8bdd05c2078c26481ad0b62057c10a84d9072e00320afcd95002505560aa8a21149638bc3d290fd1af905560aa848300d6311c3d287b10dfe1c7c3ee8f41069d055618f806b0906311c3d387b1253a1c7c1a782a304bd02360118d06811705740aa860f03be022c046815f22be39143d2415f804a334a0aac0251a7a) (q (ReplayFast.packedGroup 6 0x92462889d313f601aa02dd121003a007c31d848505da465c0048063013a2dd40ad80b700b5018e1a08075188623f404c405b827604a41a091e3232e094402d8def02b612a404e85231886424a02dc1c510620582027c6251cb615ec2e385cd2242013c8f1801f1efa0c140e4814b04e209dc6428edf0c822f0c237812903d61ccc3368c39245e353403185a1013a004c4c2852307de1262027c051009e025431282d50ac615ec2e385cd1efa0c140578641025204ec04580b709c6016c5dd82f506de3c5c657808706562eaa02dc12903d6313c05b84e3027601d4028804f003a0c8c66f8299010e016c8d491a707de027c0f98a00813f027c506895513f9027e2d48f1b1081016e0ad805a81170c143128641025207ac09d846f1efa01d4027801d003e088439982fb0cda484c0e085a3010e027c1a28bc91e86056c06e809d00262614499893d011624e204fc051009e06ec1e2805b813a016a021c043141902664af82131341022e2598832810705fc067802c8053126c0e489bd0636101c20781790c921f540b1801323221e4a013c2b50636238424d8027002646445aa87d523a6101c8f18792804f1ef4446831b025e04f40a2401981360c7c801800f0002359c00c8099098a0c7c01380b906562a9c45189790546071c3e4929d02a1009e262824c8033126c27e85a9012e07c430c84d1003203940e587c91df603c40d88099063e1bcc8a68b99176e108400980ff0c922bdc18781af06510066639823d1be9003e00c808b001e027c07b80270fa2006404589790105003e00c808b065600a4007404983a205d2014c02901ed00060008048820f00040bb407f800201fa07dc001046103c6000833a81df00040f040eb80023ca2073c0010bb900fe000803e81cb000453f40d980022312065c0011ebd031e000886c8187000458c40b98002296a05ac001127d027e00089aa812f000451b40938002289a046c00114a1022e0008ae88107000459e4079800227e2038c00113bd01be000897280c30004501405f800226fa029c00112a501160008996805b00044c640198002003c00c849b135500660008019002612c400784f7156a0c043de8b3d0646356200cc649013e003e00080f7142a003c1058048801f086400080f701fa2474594800b167900362b28074800f06fc1a44003885e004a000c00f0006096c0004003805a006400680070006010e1008a6480073d7400c8003193100b600c8003001a001c6bd8a0c8007003c31582190002003c26380cb00be053c3d8871f000600042c0800707da26e4416806e801f00b40788045008600042b0800e8087053c003804500021e94001800d17da010c00782530c8e1604029888900c21ff44d089871322024c45a82050a02140c0738765023101860a787af0eda1e9c3ae917f000e45c458a927b1a7a0a1410e8012808b011400180070c5601844b68ad30f4212e40d54061829e0184021406f83f60662030c7a521fa001c6d38da8808b001c0308a9d01d600340038cc11555010e003802d0002003c078894d000e053c3d8871f14aa010c009821d185228c2021c14f0f4e1d7492c402d80020684007c0f1000e00640078a55029e1e943aa87ad0f0200345328611074a000431580750afe11ec1dd91cb005a004c27c85f90bd614ac21e854721ba0c8c1069210805b01d423d91cb00260ffc2668dc3005a25d200ccc330001003e000800f001a001c315807503b615fc0458201141a24e40c383d113fa11ec1dd90a721ba0c0409e8c9d1fd9003e10080010a0e31e400080f1029e4a0c3d78075074a160400385ff015e1e3c3a38765001e24cc5b58934801f02bc241814f0f5e1db43d687370f4e45fc0068001032603944fa882109a601c40078205066e07ec08c812d076a01bc1f54017993603a402d400d800216fc68e815c8003000407e800c800303c400b8201002e003400081d5029e1e9c8bf83a50c561d0476c81731b2200648b8817c803301d40a787ad0f0227d42bc89ee802f000400681d5029e1ebc05780f7020e26cc03a8b6b1369000600b8045029e010c3d290fd000203644a14001801a005c00c8045029e1ec438f804300f2026c0eb804d1e921e9c3ae8c2902fe211429080e1002600741668001198a364c063407981ee16ac0c18c29135d010e006804500f201342b8800d0032011400b814f00ea120c03c804d0a6a0e5429884f903f6094c32587a5074a183c5cc804302fe21c40f84043829e1e9c8bf927b0d9a338c5c680431a5a124c1dc8153138101e600b814f074a01d407e8483040205cc6c88079125e044c49d40798f4e45fc8b88da702fd01163a0800c8033005c0b88017029e4a0c2ff80af176e004c006842f1ede18ac0fb400d801a020c02d84b900f2025c041807501160234009801909860e940038b8716f20114695820113b2038c18082af0792381a046c14f096a077c1d28007170e263c3d290fd0f4e1d7404680fa80f30534045814f0f4e4a7404181df016a077c1d28f0b00f22fcc08185870f6502d61d28b791e15025e041800d074a077c05a809717ae1f5c05c8b78812f053c3d381df000e0e9404b80c30172080449c40c3800e08044f940b583be020c00680af074a06445c34097929a3b2c5254083801a001c04180971646001c4d183a50f521ec438f8c2915c6) (ReplayFast.packedGroup 6 0x6600c80fd0001009e0178808803b000c06e40198002009c077400b811e222a000c001011a002c02180b880030004014800b040201440724001803a000400c805f1746002c057876f0e320fb2000c01d005a00045d1800b015e1edc91b84490e320aec01f815500f100fe057800b17461e7c3a887b7246e112438c82bb007e3ec40aa8ed8807f0554030402d80160074057802d06561722016c02d01160072016c01d1746002c06c842b010500760bf8001001607c421180af0a35000600e817f000200740bf8ba30016008401f879f0ea21e740f8401d803a00b4046842b01c100b600e8001811e0864000401d9746002c058802d018600740058048803b03ec00e8d8d00c101260108049020d030e029805f1d7e030a016c0b100422e8c03c802d00161dbc061c71903a21bd2058c0211746002c00c808b023e00b2045c00b0042006469780190042002c074832b01ce09ba028c04300c101361098a74802b022c0f4400b802a002c1038000801708640058113001e16ac00a81150162013402840b1808a030c05881f080a30144016806f833a05fa028c423022201bc30c897900a21f2208ac01500f2018408880b48017044c00785ab0052018403c8015043203ec0054113834203940d08219002a23a42838113008a1d141ca853282270054005820101f50446074800a809303a40244013921a004a086c09f0429041e0218044820b0ae430d8b7081ff422c03a908c81e700bc7774085810a004a075c1410fd636e2072c08d01c3080403c40cb881a063a03dc0cb0ac601ec31184850c79037603f80cc81b70004103801901dd032e1d380a3000101ee03d83a703b501ee03d801b012a0b5402d80a3034e13440538c0715c223bc82f89a11f06283203dc07b012a032a03dc56300f5033e001807f08a1032e02d80a31555031e10780ab0fd902f6268806321cd01d61eb807481570f6c03a40a987c201d2051c57300e902861e98074813f11f403a40138956004a049c3ff0025022e260801280ff12f4009407d8c92004a011c023055900ce238803280d3025410c40518c0a35c2021c4b7015100e60da8bac80470a740114033896e043200cc0390b6200a404b80331ace0064021801300a209140104043865600542588e550ba6010a00cc01900a300cc6b38029002a1dbc3e48097065649b405c40398066359c00a8051001e300401c825b00424172028c029012e00cc6b380150b020cac00c8c01231500661298021003202ba021c0ab1fe100ce079805300420054014809b012e2e8c0e880a4802b192c812803909de0144014805f0b5a0004034857701e2185c00a803900861d9c87e86630b6222c4019406980a200a402f85ad00022ffc00a4051812e010c0e888a3017100560218165018e003c2d585a900be00040eb8029002a013401980e100fe10dc1668cc501e1010e02980510086003a028c5ab0b52017c07980008087191c0298043000216b40de805e8087086402940338026031c0b280430052017c2d685ab0002003c01c84f70126041c6c880f10c2e00a43b087cf0cce198c19185b100d200cc37681151ba9010e32580970656356405c403989a202e200cc01900bd008601080cb015e0e9c125800f085e43a4071864b17ee0b9c07883ef0b2a1e148a6927b01d50086000820701d5007605a81d100e1006e8cb804f002201f4176801b0b9a448400f8051003a3b448cb804f002201f4176801b0b9a448400f801d044600e48f18075012a00840218063196a049c09c808b1a963f6c83e90051d123d940f18c99017a0edc1d98211033e04140b5408b800a022c04f82a71d3e0e64570409f90822832045c17f054e27d2031c47700e9010e00283bb00c63094239817f054e010a031ced51931010e4f982071365008600880950235007611180750ac60254036846f0c7604ec2428009003a069c1098229151e2a741cc9062803b002400e83bb014500760578095003a2aac59081f301420c8c1b78ae0803b02bc00e820313e9007662083990555006e03e9197004216c402181a7003618f432285ed0266114c057801c803711bc24280af0035010e021822f00b715b403a404380fa013c01088e30b960bb40089197012a01d42b68043210208a481940438ada3264109903f07a640a2017c3bb00e90086027807d008600bc3228133232e18f42f6845300420bb4008809500ea022c031805a811733ac2e7402f85da04fc8908d63005d01f6371813f2245016e04f90cb218a0f4c85f4043834e007425780af090a07bc322401d80ea00440279197012a448400f80510446007409f86b306da010c2b9847719260a5a021c0950085007600e807c8043013c002813f2242448c00f8223045e0076116800880370ebc0d3401180360044293813f0009004600d804f232e025489091e3003e00740108051225e016c2e583c101161acc008408b8ab60d04117813f0116215c03340118782156c1a0864500c604e40938075013e432c85f8f19087e43142ad80db18e201d45ba801106f1027e1ec83df1681022e03a822f027e2d5c846405b8b9e052c13887f90386104a00dc04f232e02542bd85cd22420bb403a91e30392007c00d8051029609c46428edf1786016c0a48063011602bc0f9408b8682022c23e8b15013b081c523408ba0e608a480e406380ea)))) (q (q (ReplayFast.packedGroup 6 0xa4010832f00020b542d986170a6e10842ed821312ee2dc407b8647014e06dc275901c8003081c10082b905aa16cc2dc85bb0a6e16c41098035065e467c06a81050e06038c0e3871b069e0a8c11a80a70b9e006c00080531b3500d6007805105aa084c15c86050c2e14dc05f80891a7e088c03582fd052a1c0494e8205006a38e492981fb047a090c0d285a30dca13e40689194806b0b5415c81fb014e38e4035884709aa3d3401a8039059e3f2c0608d9a80a3003c05b4001820e0002025c2bd000101260f78000807704740004039824e000201ac123000100c609c8000805b0394000402981ba0002011c137000100860498000803f04bc000400999fa30f461a8684800f000409e8018800301840078001000e008c096805f0b8e1734004840b0dbe0a0c00f8db901ae22440108029046a0122014c6611ba5007e00380010e5e483c0164009800e000409685cd079e1cbc004801f0052374c9079243005b2a6c576810280530004003812d0b8e173406b83cf000e008c6dc8f170e5e017c33084cf09a200b40cb811b053a0094138803901d601a402a401f80ea08d483240099b9608d483140018002001e03080070046014c09483cf001236e2003c061000e131c00d872f004a007a004cc8f0011007e053800f00361cbc011802904463e3400f8031006a036c04183d1043e00b402b820300d500a600d80911b71001e011805f000d00260538028800f003c05780610012012c003806f040e0202003c0071d0601e409581a6800f008c237803b00ce023c22387490ea643f43aa871f000e01444a44007804611bc7c084d1000e0292033c94d013a23bc52a404b80fe012c50e8941012e07446c6404b840e012c54e80ed0129002603080e300ce002201ec08f1845002600480af004611bc043807f026a023c0468207007a2872046ca2301d22582043c213034e134404380a511de253a043c2a90179019e112822301f2007c597404b93223a0c4af402d81fe3722011c0e7004500a6004835d0096019a011c01b005200641e780a9011a17b4205840301a6033401184d91ba602ac8524023803200a41e780a9011a17b420680d900f21cbc6dc8f1700462fbc043802d065e271a014c0190051039e2e680e6805302342f6801b079e00a4205840301a642bc26780cc815304c46e680a9213104c605080ab1b9502f605c80e90179027e04f87ec809f005c4c44001809e0002008c011000104b672d8000800b00140f3411f800a314208cc00502f5045e0028180822b001463d4113831a0002088cca30001041e002819a8207096400040fd800a3c1a07dc005049103e6002912481e70014621406b800a01aa033c00500cd015e002805681e300146c940efa2060002073c64500010396182800081c3001419040df8c7a000206ec6370001036e31a800081b3189400040c38c46000205fc00515c502f6002896e817300140bf40b7800a227205ac005128502c6002896c814f00141a040a5800a28ca04ec0051461026e0028ae0812f001450b4095800a29e2049c63b000102363208000811700144d74089800a2762042c5d11441020e0d480de8103005c4c3407f802e256203cc00503e101ce0478cf280e30014195918680df005c4a3401d803a253a034c001000a0b34018862504420bec8ee91b080bf1214000405d89860f2c606401d800235440028001003a025402e8a33146218040d98f7d142d01760ce801d8002001404a84b903e229540e886011852029419587190b520c5400e80f680a300140f88f211439005e002806f013a08e4000400580020c1c0024007805e4922002c001012a01740038051000a017c0818147000a017c00b405d840e0012028c0610371006e00d80008077185c30c81a6800f000418e84c71b6e017401d81dd01f2001c1b8403d8c3201a2002c001000a04c40008005063a0774183837101f200ec2638db7000f0004149830700e644840038051028100160028c2700010016000803d00be001404a8a4a800b000401e809514aa25345328c15005e000425d800508de1344715924880d31344079403d8002017c0578307224601a4047800508de01c401e855714c235bc07b807d084a099201ec08f007a01fc268807880ff16b402140798002001423789bb0c3203ca038c001060e01a40478197053e102c267909c80d3000402f8a47128e12e41838069040626ca034c001000a11bc7ef87bd038e0c8c48d4061a2460002028c00106ae2db4713805100fa44b43c9405f814e0002029c225044602dc018811680a306ec2db8088809319848354045808a01246ed80a92181012605080751bbd011685e8dd9015642ea016cdc9212202ac054908d0796422a013c57b000100866e4823520c100663718000801f0254000c00f01b6026c000400f81b600640138001012e181403881f117ee01a401680f10042136405f800e807f02040424027804e00b606d800100fe01f400c806902b1009e01680270b56003e00780db00020064034864709860562013c00100c2186426c80db17ee01a407880b5017a018c3b58757004d00b602480db065600fc05c8605005a01a4022403f865624941aa8605007e014a024c021007f01a406d402d8c9a1c4c3c7914d05422412014cdd1213601d4851401d8986000c04980d301260072009c07f0025) (q (ReplayFast.packedGroup 5 0xa42e6827103b2065401b4003803600a426180fb00c6002403e8003007e033c0e79293172e06a40fc84d110a5002600d919701f6018c265829f00363fbc0048f2d028632ac7e18167019603ca004c0fb00c6340c014803b2526112c7018853036e07b411a854f0011006e01484c3014e113c22b85f30bf6000c949829f003603ec03184cb1c06434c03a81d321b5006e0e980448027029c01080290986004c22784570be617ec0e9801a8027493401084c3014e012400e8003019e03bc07a84030025007614f84d91bc2432405590c280374a4c0224005806a186c2d8801b00320444002846f00be0db4057802500860cbc00e80f70b523a1452380a300e5010e05780790172023c1ce40258036006402f80af06da11bc0028111006a186c2d88025013a02fc03c80b90572134421184ef0ed246542c18eea804b0064237832f003a1de452a401d865e009c06182b90b9e0a8c1a7871b0e06450c106855b0bde074a00dc0350002006c532809b03ca0aa200dc00100a600d42d88001008600942d48253040e03dc3238077037a007402780010b6207f400d82a31eb62ff4384401b8b9e006c010809e804b180430d800100aa0cbc103885d004a1edc78f8689120a43f437f8281018a107c0d1812123fa3e04114914305ba0b140844025895e029c02b810f0049015e00e804f0976253a02ac00100a7081c05240438002081c10189ba806b000401a803d9556044400c80951442017c0028a9d1526010c0768c1f037a257a01ac001006a081c51140358032044402f820701ee287450d85a90085000600785b3000200b401a803c80a30084177851505bd00d62d88537005a00d4028806500ee01b401085cd018d014629b83cf0036003c01680010b6600f401680010a6e16c40298095193234fc11180a706560142029c02d0002081c64c85370b6234fc11180a700e201466ed85411b3500d60168034807b28245564035814e14dc1e780351f1a0cac0c5402f805e437201ac0350002003c30b8079005e02e4064802d012a02bc01e40358a6e0f3c03c802f00b6017c008c06321b9000601a80010b6603dc2d8800d801e027400682d50c2e14dc08b8203011634fc11180a700e2408417e80210e0a40743c08c5f015600446cd4039805e01e201ac2d5000216cc07b803504a60cbc00780390ac6185c82f85e70406084c38d8a550e061dfc0178124807314dc2d88f8d0232173c14782930b4a30240c540358b6200d42e782a3015900d600085b30b6200d430b821300420cbc16a853701ee003c4dc8d3f0446029c80e82c112ee13ac5b840358c0213ec01a82c10c2e4654380919e806b) (ReplayFast.packedGroup 4 0x145c00280070146002c0068d390f921f2c3e887750e961dfc38f8b9f149a023c46d80f700062934003810d1e4200544a7400d8a2e00140018a1b011e000c50d8033143900260018517000a002c00380af001a002408089ba801b001c10189b5135a00447c0400b8146080c00c846f0226003400180af01ee16a400589b2801b000c00c8023015e028c08980f70b521804003876f19e61c640478df900dd001e003800f0139001e07e800f013a004c08980a500020074003802d012e171c0064007813a044c052856709f6001c00d874f0f023e3c0168096800f000c05c8079079e001a00ec003011e02e2009c003013a03dc05180b9011e236c3bd87510036006405280f10025006e00180b908de08540ff80b509763ec403c40138006027405180b9011e236c3b9871509fa185c01c854280231f345cf4009866a288a003c0c9005d000e01680090006001c0e380a700be00c400f80cf00ba007405981a68013000c07d8007023e018c02f801f00ba033c14f8cfe8007017c00180df0186017426185ed089e029c0fc807b001203ec08f80108013062486540038986029c00d8003002601e40048049028632ac76080cb081a003c00c80511ca6069c4ca89910216256a004c01b0986100c08a81790052073c22583a701de0384015840d00b2))) (q (ReplayFast.packedGroup 3 0x3c0168013000e002429b800b0132257c15c80012459002e0168007001a002430b80010016000c0ff8a93099e198c3e4875d04120fbc08a81bc802b15142a485d70886028422240138006005c0038009002645fc92a802d0006003c00b80ed1539004e000800f000e00243e48d39005a2a7400180ed002d0036007800d005a3262008c00f005a0252006c009000e000415c8213245a0804007808880170ae4197804c8013081c003c0070012003c5328019005a00140064007801e016c0038537001200040168a21010a0cbc005400d8012001c510804100ce012c4dc400b9a7229d43e585d911fd002601680030012) (q (ReplayFast.packedGroup 2 0x8a49164001800200f2001c007040e000404d80270006000404d802d0186037c002807908de02bc1d74001805a0034000800b0012003c04a82130a6e0c7c02380bb0379000600780030022001c00580b9001202c425d80e924aa1be437d87810ea2000c05c80010426187c02d80148023002c00480108017) (ReplayFast.packedGroup 0 0x1e00b40038003000a002400082b91f3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37581 : (runProg 6 (evenMask 217) (s37581,get4 s37581 0) p37581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h18 h20 h28 h29 h30 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37581 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4099,Z7581,(R u1 Z4 1)⟩,⟨(R u20 (R u18 Z875 18) 20),(R Z5281 u107 107),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R Z1923 u103 103),Z6202,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6873,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4348,Z7716,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5444 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2256,Z6448,Z2256,Z2256⟩,⟨Z3331,Z6983,Z3331,Z3331⟩⟩,⟨⟨(R Z491 u90 90),Z4630,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u76 Z1426 76),(R Z5681 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2521 57),Z6690,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3574,Z7121,Z3574,Z3574⟩⟩,⟨⟨Z684,(R Z5000 u100 100),Z684,Z684⟩,⟨(R u1 Z1677 1),(R Z5992 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2719,Z6782,Z2719,Z2719⟩,⟨Z3789,Z7276,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4213,Z7603,(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R Z5321 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,Z6245,Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z6895,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4448,(R Z7747 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z5477 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2336,Z6512,Z2336,Z2336⟩,⟨Z3384,Z7014,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z577 76),Z4703,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5774,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u18 Z2567 18),Z6722,(R u18 Z2567 18),(R u18 Z2567 18)⟩,⟨Z3620,Z7152,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z713 7),Z5042,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1743 102),Z6028,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2766 u118 118),Z6812,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3840,Z7329,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4256 u90 90),Z7630,(R u1 Z39 1)⟩,⟨Z1036,(R (R Z5358 u90 90) u100 100),Z1036,Z1036⟩,⟨Z2157,Z6292,Z2157,Z2157⟩,⟨(R Z3120 u128 128),Z6924,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4495 u100 100),Z7778,(R u7 Z339 7)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5594 u100 100),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u126 Z2384 126),(R Z6562 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,Z7055,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z593 76),(R Z4937 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5824,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2632,Z6742,Z2632,Z2632⟩,⟨Z3666,Z7194,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z749 71),Z5209,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,Z6086,Z1788,Z1788⟩,⟨(R u120 Z2855 120),Z6833,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3878,Z7387,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4295 u90 90),(R Z7688 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u18 Z1089 18),(R Z5393 u90 90),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z2204,Z6344,Z2204,Z2204⟩,⟨(R u63 Z3231 63),Z6960,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z436,Z4584,Z7831,Z436⟩,⟨(R Z1364 u28 28),Z5638,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6614,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3506,Z7078,Z3506,Z3506⟩⟩,⟨⟨(R Z650 u93 93),Z4961,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1643,Z5954,Z1643,Z1643⟩,⟨Z2665,Z6761,Z2665,Z2665⟩,⟨Z3739,Z7241,Z3739,Z3739⟩⟩,⟨⟨Z811,(R Z5248 u100 100),Z811,Z811⟩,⟨Z1833,Z6154,Z1833,Z1833⟩,⟨(R u121 Z2950 121),Z6853,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4060 u90 90),(R Z7449 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4104,(R Z7588 u28 28),(R u1 Z9 1)⟩,⟨(R u18 Z881 18),Z5288,(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u102 Z1957 102),Z6212,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6882,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z261,Z4355,Z7729,Z261⟩,⟨(R u7 Z1146 7),(R Z5449 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,Z6464,Z2295,Z2295⟩,⟨Z3341,Z6988,Z3341,Z3341⟩⟩,⟨⟨(R Z515 u12 12),Z4642,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5693 u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2541 121),Z6704,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z7128 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z692,Z5016,Z692,Z692⟩,⟨(R u65 Z1694 65),Z6002,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2725,Z6786,Z2725,Z2725⟩,⟨Z3811,Z7295,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4221,Z7610,(R u65 Z27 65)⟩,⟨(R u20 (R u18 Z971 18) 20),(R (R Z5340 u90 90) u100 100),(R u20 (R u18 Z971 18) 20),(R u20 (R u18 Z971 18) 20)⟩,⟨(R u57 Z2097 57),(R Z6256 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6900,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4455,(R Z7753 u28 28),(R u7 Z315 7)⟩,⟨(R u20 Z1194 20),Z5484,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2345,Z6528,Z2345,Z2345⟩,⟨Z3390,Z7021,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z581 76),Z4716,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u29 Z1556 29),Z5784,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u18 Z2579 18),Z6727,(R u18 Z2579 18),(R u18 Z2579 18)⟩,⟨Z3641,Z7161,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z720 7),Z5049,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1756 102),Z6040,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u62 Z2777 62),Z6817,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3860,Z7337,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4267 u90 90) u100 100),Z7637,(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1070 u93 93),(R Z5374 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2164,Z6308,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6929,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4507 u100 100),Z7791,(R u1 Z389 1)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5611,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2401,Z6572,Z2401,Z2401⟩,⟨Z3451,Z7059,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4943 u90 90) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5833,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2638,Z6747,Z2638,Z2638⟩,⟨Z3707,Z7216,Z3707,Z3707⟩⟩,⟨⟨(R u48 Z762 48),Z5214,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6096,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u120 Z2911 120),(R Z6839 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3882,(R Z7413 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4306 u90 90),(R Z7693 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5406 u90 90),Z1105,Z1105⟩,⟨Z2212,(R Z6410 u28 28),Z2212,Z2212⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6964,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z459,(R Z4598 u107 107),Z7852,Z459⟩,⟨Z1372,Z5648,Z1372,Z1372⟩,⟨(R u48 Z2458 48),Z6628,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3524,Z7099,Z3524,Z3524⟩⟩,⟨⟨Z654,(R Z4982 u107 107),Z654,Z654⟩,⟨(R Z1654 u128 128),Z5962,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2674,Z6766,Z2674,Z2674⟩,⟨Z3759,(R Z7248 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z825 1),(R Z5253 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1842,Z6170,Z1842,Z1842⟩,⟨(R u121 Z2954 121),Z6857,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4076 u100 100),Z7459,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4115,(R Z7593 u28 28),(R u1 Z14 1)⟩,⟨(R u20 Z922 20),Z5301,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1968 102),Z6226,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z3020 57),Z6886,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4422 u100 100),(R Z7737 u28 28),(R Z271 u38 38)⟩,⟨(R u71 Z1161 71),Z5465,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2306,Z6484,Z2306,Z2306⟩,⟨Z3355,(R Z7000 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z520 76),Z4675,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u29 Z1464 29),(R Z5703 u100 100),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u121 Z2548 121),Z6713,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,(R Z7134 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z700,(R Z5023 u107 107),Z700,Z700⟩,⟨(R u65 Z1701 65),Z6013,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z6791,Z2735,Z2735⟩,⟨Z3823,Z7300,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4235,Z7615,(R u65 Z31 65)⟩,⟨(R u20 Z977 20),(R Z5346 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u121 Z2117 121),Z6268,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6911,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4474 u100 100),(R Z7764 u28 28),(R u71 Z325 71)⟩,⟨(R u120 Z1212 120),Z5499,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6542 u28 28),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3417,Z7032,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z585 76),(R Z4925 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u29 Z1564 29),(R Z5794 u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2608 u82 82) u118 118),Z6731,(R (R Z2608 u82 82) u118 118),(R (R Z2608 u82 82) u118 118)⟩,⟨Z3647,Z7170,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5196 u90 90) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,Z6060,Z1765,Z1765⟩,⟨Z2825,Z6822,Z2825,Z2825⟩,⟨Z3864,(R Z7359 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4279 u90 90) u107 107),(R Z7648 u28 28),(R u65 Z63 65)⟩,⟨(R Z1075 u93 93),(R Z5380 u90 90),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2185,Z6316,Z2185,Z2185⟩,⟨(R u126 Z3199 126),(R Z6936 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4556 u107 107),Z7799,(R u1 Z402 1)⟩,⟨(R u18 Z1296 18),(R Z5617 u107 107),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6588,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3458,Z7064,Z3458,Z3458⟩⟩,⟨⟨(R u29 Z609 29),(R Z4948 u90 90),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5874,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6752,Z2652,Z2652⟩,⟨Z3713,Z7220,Z3713,Z3713⟩⟩,⟨⟨(R u48 Z774 48),(R Z5235 u100 100),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6112,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z2939 57),(R Z6844 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3886,Z7420,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4322 u100 100),Z7699,(R Z163 u12 12)⟩,⟨(R (R Z1125 u82 82) u118 118),(R Z5431 u100 100),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u48 Z2243 48),Z6420,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3320,Z6970,Z3320,Z3320⟩⟩,⟨⟨(R Z464 u12 12),(R Z4604 u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1384,(R Z5667 u100 100),Z1384,Z1384⟩,⟨(R (R u48 Z2477 48) u64 64),Z6646,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3550,Z7105,Z3550,Z3550⟩⟩,⟨⟨(R Z676 u30 30),Z4987,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1658 u128 128),Z5970,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u20 Z2681 20),Z6770,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3764,(R Z7255 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u65 Z851 65),Z5269,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,Z6184,Z1885,Z1885⟩,⟨(R u121 Z2958 121),Z6863,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4086 u107 107),Z7485,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4195,Z7598,(R u65 Z19 65)⟩,⟨Z954,(R (R Z5315 u90 90) u100 100),Z954,Z954⟩,⟨(R u7 Z1993 7),Z6234,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6891 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4435 u107 107),(R Z7741 u28 28),(R u102 Z293 102)⟩,⟨(R u71 Z1169 71),Z5471,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2316 u61 61),(R Z6496 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3375,Z7007,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z573 76),Z4688,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5759 u107 107),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2561,Z6718,Z2561,Z2561⟩,⟨Z3615,Z7143,Z3615,Z3615⟩⟩,⟨⟨Z704,Z5030,Z704,Z704⟩,⟨Z1726,Z6020,Z1726,Z1726⟩,⟨(R Z2743 u61 61),(R Z6808 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3833,Z7321,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z35,Z4247,Z7621,Z35⟩,⟨(R u20 (R u18 Z986 18) 20),(R (R Z5353 u90 90) u100 100),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2136,Z6281,Z2136,Z2136⟩,⟨Z3107,Z6920,Z3107,Z3107⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4490 u100 100),(R Z7768 u28 28),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u57 Z1239 57),(R (R Z5589 u100 100) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z6554 u28 28),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3427,Z7037,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z589 76),Z4931,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5807 u107 107),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2619,Z6737,Z2619,Z2619⟩,⟨Z3658,(R Z7178 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z742 71),(R Z5202 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,Z6070,Z1771,Z1771⟩,⟨(R u63 Z2842 63),(R Z6829 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3874,Z7369,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4291 u90 90),Z7663,(R u65 Z70 65)⟩,⟨Z1080,(R (R Z5386 u90 90) u107 107),Z1080,Z1080⟩,⟨Z2194,Z6334,Z2194,Z2194⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6940,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4571,Z7822,(R u65 Z422 65)⟩,⟨Z1358,(R Z5623 u107 107),Z1358,Z1358⟩,⟨(R u63 Z2413 63),Z6600,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3472,Z7073,Z3472,Z3472⟩⟩,⟨⟨Z632,Z4956,Z632,Z632⟩,⟨Z1635,Z5902,Z1635,Z1635⟩,⟨Z2661,Z6756,Z2661,Z2661⟩,⟨Z3722,Z7225,Z3722,Z3722⟩⟩,⟨⟨Z787,Z5241,Z787,Z787⟩,⟨Z1826,(R Z6130 u28 28),Z1826,Z1826⟩,⟨(R u57 Z2946 57),Z6848,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4055,Z7438,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4334 u107 107),Z7706,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5437,Z1129,Z1129⟩,⟨(R u48 Z2248 48),Z6428,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3324,Z6976,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z477 76),(R Z4615 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1390,(R (R Z5674 u100 100) u107 107),Z1390,Z1390⟩,⟨Z2507,Z6660,Z2507,Z2507⟩,⟨Z3568,Z7112,Z3568,Z3568⟩⟩,⟨⟨Z680,(R Z4994 u100 100),Z680,Z680⟩,⟨(R u1 Z1668 1),Z5980,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2694,Z6775,Z2694,Z2694⟩,⟨Z3780,Z7265,Z3780,Z3780⟩⟩,⟨⟨(R Z859 u82 82),Z5275,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1897,(R Z6194 u28 28),Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z6868,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4090,Z7576,Z4090,Z4090⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4100,Z7582,(R u1 Z5 1)⟩,⟨(R u20 (R u18 Z877 18) 20),(R Z5283 u107 107),(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6204,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6878,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4350,Z7719,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5445 u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2259 48),Z6452,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3333,Z6984,Z3333,Z3333⟩⟩,⟨⟨Z493,Z4631,Z493,Z493⟩,⟨Z1427,(R Z5682 u100 100),Z1427,Z1427⟩,⟨(R u57 Z2522 57),Z6692,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3575,Z7122,Z3575,Z3575⟩⟩,⟨⟨Z686,(R Z5012 u107 107),Z686,Z686⟩,⟨(R u1 Z1678 1),Z5996,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2720,(R Z6783 u28 28),Z2720,Z2720⟩,⟨Z3803,Z7287,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4216,Z7604,(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R Z5322 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2086 57),Z6248,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z6897,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4450,(R Z7750 u28 28),(R u7 Z308 7)⟩,⟨Z1182,(R Z5479 u107 107),Z1182,Z1182⟩,⟨Z2339,Z6518,Z2339,Z2339⟩,⟨Z3385,Z7016,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z578 76),Z4704,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1553,Z5775,Z1553,Z1553⟩,⟨Z2572,Z6723,Z2572,Z2572⟩,⟨Z3632,Z7154,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z714 7),Z5043,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1744 102),Z6032,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2767 u118 118),Z6814,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3854,Z7332,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4263 u90 90),Z7631,(R u1 Z40 1)⟩,⟨Z1046,(R (R Z5359 u90 90) u100 100),Z1046,Z1046⟩,⟨Z2159,Z6298,Z2159,Z2159⟩,⟨Z3121,Z6925,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z340 7),(R Z4496 u100 100),Z7779,(R u7 Z340 7)⟩,⟨(R u57 Z1250 57),(R Z5596 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6564 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3446,Z7056,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z594 76),(R Z4939 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5826,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2634,Z6744,Z2634,Z2634⟩,⟨Z3668,Z7196,Z3668,Z3668⟩⟩,⟨⟨(R u71 Z751 71),(R Z5210 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1789,Z6088,Z1789,Z1789⟩,⟨(R u120 Z2858 120),Z6835,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3879,Z7392,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4296 u90 90),(R Z7689 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1092,(R Z5395 u90 90),Z1092,Z1092⟩,⟨Z2207,Z6348,Z2207,Z2207⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6961 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,(R Z4590 u107 107),Z7837,Z440⟩,⟨(R Z1365 u28 28),Z5639,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6620,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3519,Z7095,Z3519,Z3519⟩⟩,⟨⟨(R Z651 u93 93),Z4962,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1644,Z5956,Z1644,Z1644⟩,⟨Z2666,Z6762,Z2666,Z2666⟩,⟨Z3741,Z7242,Z3741,Z3741⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R (R Z5249 u100 100) u107 107),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1834,Z6160,Z1834,Z1834⟩,⟨(R u121 Z2951 121),Z6854,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4062,(R Z7451 u28 28),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4108,(R Z7589 u28 28),(R u1 Z11 1)⟩,⟨(R u18 Z882 18),Z5290,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6218,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6883,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z268,Z4356,(R Z7733 u28 28),Z268⟩,⟨(R u7 Z1148 7),(R Z5450 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2297,Z6468,Z2297,Z2297⟩,⟨Z3351,(R Z6992 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z517 u12 12),Z4643,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u29 Z1458 29),(R Z5694 u100 100),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u121 Z2542 121),Z6708,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7129 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z695,Z5017,Z695,Z695⟩,⟨(R u65 Z1695 65),Z6004,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2726,Z6787,Z2726,Z2726⟩,⟨Z3813,(R Z7297 u28 28),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4224,Z7611,(R u65 Z28 65)⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z5342 u90 90),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u57 Z2099 57),Z6260,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,Z6901,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),Z4462,(R Z7755 u28 28),(R u7 Z316 7)⟩,⟨(R u20 Z1199 20),Z5494,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2346,Z6532,Z2346,Z2346⟩,⟨Z3412,Z7024,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z582 76),(R Z4921 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5790 u107 107),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2581,Z6728,Z2581,Z2581⟩,⟨Z3642,Z7162,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z722 7),Z5052,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1757 102),Z6044,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u62 Z2781 62),Z6818,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3861,Z7347,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4274 u90 90),Z7639,(R u1 Z44 1)⟩,⟨Z1072,(R Z5376 u90 90),Z1072,Z1072⟩,⟨Z2171,(R Z6310 u28 28),Z2171,Z2171⟩,⟨(R u62 Z3191 62),Z6931,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4508 u100 100),Z7792,(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z5612,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2402 48),Z6576,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3452,Z7060,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z598 76),(R Z4944 u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1606,Z5855,Z1606,Z1606⟩,⟨Z2645,Z6748,Z2645,Z2645⟩,⟨Z3708,(R Z7217 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u48 Z768 48),Z5216,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6100,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6840 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3883,Z7414,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4307 u90 90),(R Z7694 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R Z5408 u90 90),Z1110,Z1110⟩,⟨Z2213,(R Z6412 u28 28),Z2213,Z2213⟩,⟨Z3317,Z6965,Z3317,Z3317⟩⟩,⟨⟨Z460,(R Z4600 u107 107),Z460,Z460⟩,⟨Z1373,(R (R Z5663 u100 100) u107 107),Z1373,Z1373⟩,⟨(R u48 Z2461 48),Z6632,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3525,Z7100,Z3525,Z3525⟩⟩,⟨⟨Z657,Z4983,Z657,Z657⟩,⟨(R Z1655 u128 128),Z5964,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u20 Z2675 20),Z6767,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3760,(R Z7250 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u1 Z827 1),(R Z5254 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1843 u40 40),Z6172,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 Z2955 121),Z6859,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4082,Z7471,Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4116,(R Z7594 u28 28),(R u1 Z15 1)⟩,⟨(R u20 Z926 20),Z5305,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6228,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3021 57),Z6888,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z272 u38 38),Z4430,(R Z7738 u28 28),(R Z272 u38 38)⟩,⟨(R u71 Z1163 71),Z5467,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2308,Z6486,Z2308,Z2308⟩,⟨Z3359,Z7002,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z522 76),Z4676,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5753 u107 107),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u121 Z2550 121),Z6714,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3596,(R Z7135 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z701,(R Z5024 u107 107),Z701,Z701⟩,⟨(R u65 Z1704 65),Z6014,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,Z6792,Z2738,Z2738⟩,⟨Z3824,Z7301,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4238,Z7616,(R u65 Z32 65)⟩,⟨(R u20 Z980 20),(R Z5347 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u121 Z2119 121),Z6272,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6916,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4478 u100 100) u107 107),(R Z7765 u28 28),(R u71 Z327 71)⟩,⟨(R u120 Z1217 120),Z5501,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2354 62),(R Z6544 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3422,Z7033,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z586 76),Z4927,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u29 Z1565 29),(R Z5802 u107 107),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2611 u82 82) u118 118),Z6732,(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,⟨Z3649,Z7172,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z736 71),(R Z5198 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1767,(R Z6062 u28 28),Z1767,Z1767⟩,⟨(R u63 Z2836 63),Z6823,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3866,(R Z7360 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4282 u90 90),(R Z7650 u28 28),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z5382 u90 90) u107 107),Z1076,Z1076⟩,⟨Z2186,Z6320,Z2186,Z2186⟩,⟨(R u126 Z3205 126),Z6937,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4559,Z7812,(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5619 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6592,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3469,Z7070,Z3469,Z3469⟩⟩,⟨⟨(R u29 Z618 29),(R Z4950 u90 90),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5886,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z6753,Z2657,Z2657⟩,⟨Z3715,Z7221,Z3715,Z3715⟩⟩,⟨⟨(R u48 Z778 48),Z5237,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1820,Z6118,Z1820,Z1820⟩,⟨(R u57 Z2940 57),(R Z6845 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3898,Z7421,Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4324 u100 100),Z7701,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R Z1126 u118 118),Z5433,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2244,Z6422,Z2244,Z2244⟩,⟨Z3321,(R Z6972 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z467 76),(R Z4607 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1385,(R Z5668 u100 100),Z1385,Z1385⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),Z6648,(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,⟨Z3563,Z7106,Z3563,Z3563⟩⟩,⟨⟨(R Z677 u30 30),Z4989,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1659,Z5972,Z1659,Z1659⟩,⟨(R u20 Z2682 20),Z6771,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3775,Z7258,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z853 65),Z5271,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1893 u38 38),Z6188,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2959 121),Z6865,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4087 u107 107),Z7567,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4196,Z7599,(R u65 Z20 65)⟩,⟨Z958,(R Z5317 u90 90),Z958,Z958⟩,⟨(R u7 Z1995 7),Z6236,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6892,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z294 u72 72),Z4438,(R Z7744 u28 28),(R Z294 u72 72)⟩,⟨(R u71 Z1171 71),(R Z5473 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2318 u61 61),Z6500,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3376,Z7008,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z574 76),Z4695,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1541 126),Z5762,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2563,Z6719,Z2563,Z2563⟩,⟨Z3616,Z7145,Z3616,Z3616⟩⟩,⟨⟨Z705,Z5031,Z705,Z705⟩,⟨(R Z1734 u38 38),Z6022,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2744 u61 61),Z6809,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3835,(R Z7322 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4248,Z7622,(R u1 Z36 1)⟩,⟨(R u20 Z989 20),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2141,Z6284,Z2141,Z2141⟩,⟨Z3117,Z6921,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z335 7),(R Z4491 u100 100),Z7769,(R u7 Z335 7)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5590 u100 100),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u62 Z2367 62),(R Z6556 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3430,Z7040,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z590 76),Z4932,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1584,(R Z5809 u107 107),Z1584,Z1584⟩,⟨Z2620,(R Z6738 u28 28),Z2620,Z2620⟩,⟨Z3661,Z7180,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z745 71),(R Z5203 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,Z6074,Z1773,Z1773⟩,⟨(R u63 Z2843 63),Z6830,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3875,Z7370,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z88,(R Z4292 u90 90),Z7669,Z88⟩,⟨(R u18 Z1082 18),(R (R Z5388 u90 90) u107 107),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2196,Z6336,Z2196,Z2196⟩,⟨(R u63 Z3228 63),Z6942,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4576,Z7827,(R u65 Z424 65)⟩,⟨Z1361,Z5626,Z1361,Z1361⟩,⟨(R u63 Z2415 63),Z6602,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3501,Z7074,Z3501,Z3501⟩⟩,⟨⟨(R Z646 u93 93),(R Z4957 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1637,Z5906,Z1637,Z1637⟩,⟨Z2662,Z6757,Z2662,Z2662⟩,⟨Z3733,(R Z7228 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u76 Z790 76),Z5242,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1827,(R Z6132 u28 28),Z1827,Z1827⟩,⟨(R u57 Z2947 57),Z6849,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4056,Z7440,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4336 u107 107),Z7708,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5438,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2250,Z6434,Z2250,Z2250⟩,⟨Z3325,Z6978,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z479 76),(R Z4616 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1391,(R (R Z5675 u100 100) u107 107),Z1391,Z1391⟩,⟨(R u57 Z2509 57),Z6664,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,Z7116,Z3569,Z3569⟩⟩,⟨⟨Z681,(R Z4996 u100 100),Z681,Z681⟩,⟨(R u1 Z1672 1),Z5984,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2697 120),Z6776,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3782,Z7266,Z3782,Z3782⟩⟩,⟨⟨(R u20 (R u18 Z866 18) 20),(R Z5277 u107 107),(R u20 (R u18 Z866 18) 20),(R u20 (R u18 Z866 18) 20)⟩,⟨(R u102 Z1902 102),(R Z6196 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2963 121),Z6870,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4092,(R Z7578 u28 28),Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4102,Z7584,(R u1 Z6 1)⟩,⟨(R u20 (R u18 Z878 18) 20),Z5286,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6206,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6879,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4352,Z7727,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5446 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2284 76),(R Z6456 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3337,Z6985,Z3337,Z3337⟩⟩,⟨⟨Z509,Z4632,Z509,Z509⟩,⟨(R u76 Z1430 76),(R Z5683 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2535 121),Z6694,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3577,Z7126,Z3577,Z3577⟩⟩,⟨⟨Z687,Z5013,Z687,Z687⟩,⟨(R u65 Z1689 65),Z5998,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2722,Z6784,Z2722,Z2722⟩,⟨Z3805,Z7288,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4219 u107 107),Z7606,(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R Z5323 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2089 57),Z6252,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z6898,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4452,(R Z7751 u28 28),(R u7 Z309 7)⟩,⟨(R u20 Z1187 20),Z5482,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2342,Z6520,Z2342,Z2342⟩,⟨Z3386,Z7019,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z579 76),Z4714,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u29 Z1554 29),Z5777,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u18 Z2573 18),Z6724,(R u18 Z2573 18),(R u18 Z2573 18)⟩,⟨Z3633,Z7155,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z716 7),Z5045,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,Z6036,Z1746,Z1746⟩,⟨(R Z2769 u118 118),Z6815,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3858,(R Z7333 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4264 u90 90),Z7632,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1053,(R (R Z5361 u90 90) u100 100),Z1053,Z1053⟩,⟨Z2161,Z6300,Z2161,Z2161⟩,⟨(R Z3123 u128 128),Z6926,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4498 u100 100),Z7780,(R u7 Z342 7)⟩,⟨(R u57 Z1251 57),(R Z5608 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2393 126),(R Z6568 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z7057,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4940 u90 90) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5828,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2635,Z6745,Z2635,Z2635⟩,⟨Z3670,Z7199,Z3670,Z3670⟩⟩,⟨⟨Z754,Z5212,Z754,Z754⟩,⟨Z1790,Z6092,Z1790,Z1790⟩,⟨(R (R Z2877 u103 103) u127 127),Z6837,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3880,Z7396,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4298 u90 90),(R Z7690 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u18 Z1095 18),(R Z5403 u90 90),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2209,Z6404,Z2209,Z2209⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6962,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z446,(R Z4591 u107 107),Z7849,Z446⟩,⟨(R Z1366 u28 28),Z5641,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6622,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3521,Z7096,Z3521,Z3521⟩⟩,⟨⟨Z652,(R Z4979 u100 100),Z652,Z652⟩,⟨Z1646,Z5958,Z1646,Z1646⟩,⟨Z2669,Z6763,Z2669,Z2669⟩,⟨Z3756,Z7244,Z3756,Z3756⟩⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R Z5250 u100 100),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1838,Z6162,Z1838,Z1838⟩,⟨(R u121 Z2952 121),Z6855,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4064,Z7455,Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4113,(R Z7590 u28 28),(R u1 Z12 1)⟩,⟨Z917,Z5298,Z917,Z917⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6222,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3018,Z6884,Z3018,Z3018⟩⟩,⟨⟨(R Z269 u38 38),Z4362,(R Z7734 u28 28),(R Z269 u38 38)⟩,⟨(R u7 Z1149 7),(R Z5452 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2302,Z6472,Z2302,Z2302⟩,⟨Z3352,(R Z6995 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z518 u12 12),Z4644,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u29 Z1459 29),(R Z5696 u100 100),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u121 Z2544 121),Z6710,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3593,(R Z7130 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z696,Z5019,Z696,Z696⟩,⟨(R u65 Z1698 65),Z6006,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2729,Z6789,Z2729,Z2729⟩,⟨Z3816,Z7298,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4229,Z7612,(R u65 Z29 65)⟩,⟨(R u20 (R u18 Z974 18) 20),(R (R Z5343 u90 90) u107 107),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z2105,Z6262,Z2105,Z2105⟩,⟨(R Z3092 u64 64),Z6908,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4463,(R Z7757 u28 28),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),Z5495,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2347,(R Z6536 u28 28),Z2347,Z2347⟩,⟨Z3413,Z7026,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z583 76),Z4922,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1558,(R Z5791 u107 107),Z1558,Z1558⟩,⟨Z2589,Z6729,Z2589,Z2589⟩,⟨Z3644,Z7167,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z723 7),(R Z5193 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,Z6052,Z1758,Z1758⟩,⟨(R u62 Z2790 62),(R Z6819 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3862,(R Z7353 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4275 u90 90),(R Z7643 u28 28),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1073 u93 93),(R Z5377 u90 90),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2177,(R Z6312 u28 28),Z2177,Z2177⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6933,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4554 u107 107),Z7794,(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),Z5613,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2403 48),Z6580,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3454,Z7061,Z3454,Z3454⟩⟩,⟨⟨Z599,(R Z4946 u90 90),Z599,Z599⟩,⟨Z1614,Z5858,Z1614,Z1614⟩,⟨Z2646,Z6749,Z2646,Z2646⟩,⟨Z3710,Z7218,Z3710,Z3710⟩⟩,⟨⟨Z772,Z5217,Z772,Z772⟩,⟨(R (R Z1815 u100 100) u107 107),Z6106,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 (R u104 Z2923 104) 120),(R Z6841 u28 28),(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3884,Z7416,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z141,(R Z4308 u90 90),(R Z7695 u28 28),Z141⟩,⟨Z1116,(R Z5410 u90 90),Z1116,Z1116⟩,⟨Z2214,Z6416,Z2214,Z2214⟩,⟨Z3318,Z6968,Z3318,Z3318⟩⟩,⟨⟨(R Z461 u12 12),(R Z4602 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1375,(R Z5664 u100 100),Z1375,Z1375⟩,⟨(R u48 Z2467 48),Z6638,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3545,Z7101,Z3545,Z3545⟩⟩,⟨⟨Z663,Z4985,Z663,Z663⟩,⟨(R Z1656 u128 128),Z5968,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u20 Z2676 20),Z6768,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3762,(R Z7251 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u1 Z828 1),(R Z5256 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1844 u40 40),Z6176,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2956 121),Z6860,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4083,Z7472,Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4191 u90 90),(R Z7595 u28 28),(R u1 Z16 1)⟩,⟨Z928,Z5308,Z928,Z928⟩,⟨(R u7 Z1990 7),Z6230,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z6889,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u102 Z291 102),Z4431,(R Z7739 u28 28),(R u102 Z291 102)⟩,⟨(R u71 Z1165 71),Z5468,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,Z6488,Z2310,Z2310⟩,⟨Z3372,Z7003,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z525 76),Z4680,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5755 u107 107),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u121 Z2551 121),Z6715,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,(R Z7136 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z702,(R Z5025 u107 107),Z702,Z702⟩,⟨Z1712,Z6016,Z1712,Z1712⟩,⟨(R Z2740 u61 61),Z6806,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3825,Z7303,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4240,Z7619,(R u65 Z33 65)⟩,⟨(R u20 (R u18 Z982 18) 20),(R Z5348 u90 90),(R u20 (R u18 Z982 18) 20),(R u20 (R u18 Z982 18) 20)⟩,⟨(R u121 Z2126 121),Z6278,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3105,Z6917,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z328 71),(R Z4482 u100 100),(R Z7766 u28 28),(R u71 Z328 71)⟩,⟨(R u120 Z1223 120),Z5504,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2358 62),(R Z6546 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3424,Z7035,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z587 76),(R Z4928 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5803 u107 107),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2612 u82 82) u118 118),Z6733,(R (R Z2612 u82 82) u118 118),(R (R Z2612 u82 82) u118 118)⟩,⟨Z3651,Z7173,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5199 u90 90) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1768,(R Z6064 u28 28),Z1768,Z1768⟩,⟨(R u63 Z2839 63),Z6825,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3868,Z7363,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4283 u90 90),(R Z7651 u28 28),(R u65 Z66 65)⟩,⟨(R u18 Z1077 18),(R (R Z5384 u90 90) u107 107),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z2187,Z6324,Z2187,Z2187⟩,⟨(R u126 Z3206 126),Z6938,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4568,Z7813,(R u65 Z418 65)⟩,⟨Z1341,(R Z5620 u107 107),Z1341,Z1341⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6594,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3470,Z7071,Z3470,Z3470⟩⟩,⟨⟨Z621,Z4953,Z621,Z621⟩,⟨Z1633,Z5890,Z1633,Z1633⟩,⟨Z2658,(R Z6754 u28 28),Z2658,Z2658⟩,⟨Z3716,Z7223,Z3716,Z3716⟩⟩,⟨⟨(R Z779 u12 12),(R Z5238 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1821,Z6120,Z1821,Z1821⟩,⟨(R u57 Z2941 57),(R Z6846 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3899,Z7428,Z3899,Z3899⟩⟩⟩,⟨⟨⟨Z194,Z4330,Z7703,Z194⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z5434 u107 107),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2245,Z6424,Z2245,Z2245⟩,⟨Z3322,Z6973,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z470 76),(R Z4608 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1388,(R Z5670 u100 100),Z1388,Z1388⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),Z6652,(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,⟨Z3564,Z7107,Z3564,Z3564⟩⟩,⟨⟨(R Z678 u30 30),(R Z4992 u100 100),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1663 1),Z5977,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2686 20),Z6772,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3776,Z7261,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z854 65),Z5272,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u38 38),Z6190,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2960 121),Z6866,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4088 u107 107),(R Z7568 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4203,Z7601,(R u65 Z21 65)⟩,⟨Z961,(R (R Z5318 u90 90) u107 107),Z961,Z961⟩,⟨(R u7 Z1996 7),Z6242,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z6893,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4445,(R Z7745 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z5475 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2319 u61 61),Z6504,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3378,Z7009,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z575 76),Z4696,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1542 126),Z5764,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u18 Z2564 18),Z6720,(R u18 Z2564 18),(R u18 Z2564 18)⟩,⟨Z3618,Z7148,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z707 7),Z5032,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1735 u38 38),Z6024,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2761,Z6810,Z2761,Z2761⟩,⟨Z3837,Z7324,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4254 u90 90),Z7627,(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5355 u90 90) u100 100),Z1023,Z1023⟩,⟨Z2145,Z6286,Z2145,Z2145⟩,⟨(R Z3118 u128 128),(R Z6922 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4492 u100 100),Z7772,(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),(R Z5592 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2380 126),(R Z6558 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,Z7050,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z591 76),Z4933,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1585,(R Z5812 u107 107),Z1585,Z1585⟩,⟨Z2623,Z6740,Z2623,Z2623⟩,⟨Z3663,Z7181,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z746 71),(R Z5204 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1779,Z6076,Z1779,Z1779⟩,⟨(R Z2848 u56 56),Z6831,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3876,Z7380,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4293 u90 90),Z7675,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u18 Z1083 18),(R Z5391 u90 90),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2198,Z6340,Z2198,Z2198⟩,⟨(R u63 Z3229 63),Z6945,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4582,Z7828,(R u65 Z430 65)⟩,⟨(R Z1362 u28 28),Z5628,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z6604,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3503,Z7075,Z3503,Z3503⟩⟩,⟨⟨Z647,Z4958,Z647,Z647⟩,⟨Z1638,Z5942,Z1638,Z1638⟩,⟨Z2663,Z6758,Z2663,Z2663⟩,⟨Z3735,Z7232,Z3735,Z3735⟩⟩,⟨⟨(R u76 Z796 76),Z5243,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1828,Z6136,Z1828,Z1828⟩,⟨(R (R u57 Z2948 57) u61 61),Z6850,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4058 u90 90),(R Z7444 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4340,Z7714,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5439,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2253 48),Z6440,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3326,Z6979,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z481 76),Z4626,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1392,(R (R Z5676 u100 100) u107 107),Z1392,Z1392⟩,⟨(R u57 Z2512 57),Z6666,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,(R Z7118 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z682,(R Z4997 u100 100),Z682,Z682⟩,⟨(R u1 Z1674 1),Z5988,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 Z2703 120),Z6780,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3784,Z7270,Z3784,Z3784⟩⟩,⟨⟨(R u20 (R u18 Z868 18) 20),(R Z5279 u107 107),(R u20 (R u18 Z868 18) 20),(R u20 (R u18 Z868 18) 20)⟩,⟨(R u102 Z1903 102),Z6198,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2964 121),Z6871,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4097,Z7579,Z4097,Z4097⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4103,Z7586,(R u1 Z7 1)⟩,⟨(R u20 (R u18 Z879 18) 20),Z5287,(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6208,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6880,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z247,Z4353,Z7728,Z247⟩,⟨(R u7 Z1145 7),(R Z5448 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6460,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3339,Z6986,Z3339,Z3339⟩⟩,⟨⟨(R Z514 u12 12),Z4636,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5685 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2538 121),Z6700,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3579,Z7127,Z3579,Z3579⟩⟩,⟨⟨Z690,Z5015,Z690,Z690⟩,⟨(R u65 Z1692 65),Z6000,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2723,Z6785,Z2723,Z2723⟩,⟨Z3806,Z7294,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4220 u107 107),Z7608,(R u65 Z26 65)⟩,⟨Z969,(R Z5325 u90 90),Z969,Z969⟩,⟨(R u57 Z2095 57),(R Z6254 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z6899,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4454,(R Z7752 u28 28),(R u7 Z310 7)⟩,⟨(R u20 Z1193 20),Z5483,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2344,Z6524,Z2344,Z2344⟩,⟨Z3388,Z7020,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z580 76),Z4715,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u29 Z1555 29),Z5781,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u18 Z2576 18),Z6725,(R u18 Z2576 18),(R u18 Z2576 18)⟩,⟨Z3637,Z7156,Z3637,Z3637⟩⟩,⟨⟨(R u7 Z719 7),Z5047,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1755 102),Z6038,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2770 u118 118),Z6816,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3859,Z7334,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4266 u90 90) u100 100),(R Z7633 u28 28),(R u1 Z42 1)⟩,⟨Z1056,(R (R Z5373 u90 90) u107 107),Z1056,Z1056⟩,⟨Z2162,Z6304,Z2162,Z2162⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6928,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z387,(R Z4506 u100 100),Z7781,Z387⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5609,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6570,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3449,(R Z7058 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u76 Z596 76),(R Z4942 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1604 u127 127),Z5830,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2637,Z6746,Z2637,Z2637⟩,⟨Z3703,Z7200,Z3703,Z3703⟩⟩,⟨⟨Z758,(R Z5213 u107 107),Z758,Z758⟩,⟨Z1791,Z6094,Z1791,Z1791⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6838,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3881,Z7412,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4300 u90 90),(R Z7691 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1104,(R Z5404 u90 90),Z1104,Z1104⟩,⟨Z2210,Z6408,Z2210,Z2210⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6963,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z450,(R Z4592 u107 107),Z7851,Z450⟩,⟨Z1369,Z5645,Z1369,Z1369⟩,⟨(R u48 Z2455 48),Z6626,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3522,(R Z7097 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z653,Z4981,Z653,Z653⟩,⟨Z1649,Z5960,Z1649,Z1649⟩,⟨(R u20 Z2670 20),Z6764,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3758,Z7245,Z3758,Z3758⟩⟩,⟨⟨(R u1 Z823 1),(R Z5252 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u40 40),Z6168,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2953 121),Z6856,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4071,Z7457,Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4114,(R Z7591 u28 28),(R u1 Z13 1)⟩,⟨(R u20 Z919 20),Z5299,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6224,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6885,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z270 u38 38),Z4364,(R Z7735 u28 28),(R Z270 u38 38)⟩,⟨(R u71 Z1158 71),(R Z5464 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2304,Z6478,Z2304,Z2304⟩,⟨Z3353,(R Z6999 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z519,Z4674,Z519,Z519⟩,⟨(R u29 Z1461 29),(R Z5700 u100 100),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u121 Z2547 121),Z6712,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,(R Z7131 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z699,(R Z5021 u107 107),Z699,Z699⟩,⟨(R u65 Z1700 65),Z6008,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2731,Z6790,Z2731,Z2731⟩,⟨Z3817,Z7299,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4234,Z7614,(R u65 Z30 65)⟩,⟨(R u20 Z976 20),(R Z5344 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 Z2115 121),Z6264,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6909,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4464,(R Z7763 u28 28),(R u71 Z324 71)⟩,⟨Z1210,Z5497,Z1210,Z1210⟩,⟨Z2348,(R Z6538 u28 28),Z2348,Z2348⟩,⟨Z3415,Z7031,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z584 76),Z4924,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u63 Z1560 63),(R Z5792 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2607 u118 118),Z6730,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3645,Z7168,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z725 7),(R Z5195 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1762 u100 100),Z6056,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6820,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3863,(R Z7356 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4278 u90 90) u107 107),(R Z7646 u28 28),(R u65 Z62 65)⟩,⟨(R Z1074 u93 93),(R Z5378 u90 90),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2183,Z6314,Z2183,Z2183⟩,⟨(R u126 Z3198 126),Z6934,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4555 u107 107),Z7796,(R u1 Z398 1)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5615,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6586,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3456,Z7062,Z3456,Z3456⟩⟩,⟨⟨(R u29 Z605 29),(R Z4947 u90 90),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5864,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2649,Z6751,Z2649,Z2649⟩,⟨Z3712,Z7219,Z3712,Z3712⟩⟩,⟨⟨(R u48 Z773 48),Z5218,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6108,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6842 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3885,Z7417,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4319,(R Z7696 u28 28),(R u20 Z160 20)⟩,⟨(R (R Z1124 u82 82) u118 118),(R Z5413 u90 90),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨Z2242,Z6418,Z2242,Z2242⟩,⟨Z3319,Z6969,Z3319,Z3319⟩⟩,⟨⟨(R Z462 u12 12),(R Z4603 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1378,(R Z5666 u100 100),Z1378,Z1378⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),Z6644,(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,⟨Z3546,Z7104,Z3546,Z3546⟩⟩,⟨⟨(R Z675 u30 30),Z4986,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1657 u128 128),Z5969,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2680,(R Z6769 u28 28),Z2680,Z2680⟩,⟨Z3763,(R Z7254 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z849 65),(R Z5268 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6182,Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z6862,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4084,Z7483,Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4192 u90 90),(R Z7596 u28 28),(R u1 Z18 1)⟩,⟨Z943,(R Z5314 u90 90),Z943,Z943⟩,⟨(R u7 Z1992 7),Z6232,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6890,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4434 u107 107),(R Z7740 u28 28),(R u102 Z292 102)⟩,⟨(R u71 Z1167 71),Z5469,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2313,Z6492,Z2313,Z2313⟩,⟨Z3373,Z7006,Z3373,Z3373⟩⟩,⟨⟨(R Z545 u107 107),Z4687,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5756 u107 107),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2560,Z6716,Z2560,Z2560⟩,⟨Z3614,Z7139,Z3614,Z3614⟩⟩,⟨⟨Z703,(R Z5027 u107 107),Z703,Z703⟩,⟨Z1714,Z6018,Z1714,Z1714⟩,⟨(R Z2741 u61 61),Z6807,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3830,Z7320,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4246,Z7620,(R u65 Z34 65)⟩,⟨(R u20 (R u18 Z983 18) 20),(R Z5350 u90 90),(R u20 (R u18 Z983 18) 20),(R u20 (R u18 Z983 18) 20)⟩,⟨(R u121 Z2128 121),Z6280,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3106,Z6919,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z330 71),(R Z4483 u100 100),(R Z7767 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5588 u100 100),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6548 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3425,Z7036,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z588 76),Z4929,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5805 u107 107),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2613,Z6735,Z2613,Z2613⟩,⟨Z3656,Z7176,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z740 71),(R Z5200 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1770,Z6068,Z1770,Z1770⟩,⟨(R u63 Z2840 63),Z6826,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3873,Z7364,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4284 u90 90),Z7654,(R u65 Z68 65)⟩,⟨Z1079,(R (R Z5385 u90 90) u107 107),Z1079,Z1079⟩,⟨Z2188,Z6328,Z2188,Z2188⟩,⟨(R u126 Z3209 126),Z6939,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4570,Z7817,(R u65 Z421 65)⟩,⟨Z1355,(R Z5621 u107 107),Z1355,Z1355⟩,⟨Z2412,Z6596,Z2412,Z2412⟩,⟨Z3471,(R Z7072 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z629,(R Z4954 u100 100),Z629,Z629⟩,⟨Z1634,Z5894,Z1634,Z1634⟩,⟨Z2660,Z6755,Z2660,Z2660⟩,⟨Z3719,Z7224,Z3719,Z3719⟩⟩,⟨⟨(R u76 Z785 76),Z5239,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1822,Z6128,Z1822,Z1822⟩,⟨(R u57 Z2945 57),(R Z6847 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3939 u107 107),Z7437,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4332,Z7705,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1128 u82 82) u118 118),Z5435,(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨(R u48 Z2247 48),Z6426,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3323,Z6975,Z3323,Z3323⟩⟩,⟨⟨Z473,(R Z4614 u107 107),Z473,Z473⟩,⟨Z1389,(R (R Z5672 u100 100) u107 107),Z1389,Z1389⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),Z6658,(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,⟨Z3566,(R Z7108 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z679,(R (R Z4993 u100 100) u107 107),Z679,Z679⟩,⟨(R u1 Z1666 1),Z5978,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2693 120),Z6773,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3778,Z7262,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z856 65),Z5273,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1895 u38 38),Z6192,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2961 121),Z6867,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4089,Z7572,Z4089,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4206 u100 100),Z7602,(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R Z5319 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),Z6244,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6894,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4447,(R Z7746 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R Z5476 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2320 u61 61),Z6508,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3382,Z7012,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z576 76),Z4702,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1546 126),Z5766,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2566,(R Z6721 u28 28),Z2566,Z2566⟩,⟨Z3619,Z7150,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z710 7),Z5034,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1737 u38 38),Z6026,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2764,Z6811,Z2764,Z2764⟩,⟨Z3839,Z7326,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4255 u90 90),Z7628,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u29 Z1032 29),(R (R Z5357 u90 90) u100 100),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2151,Z6288,Z2151,Z2151⟩,⟨(R Z3119 u128 128),Z6923,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4494 u100 100),Z7774,(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R Z5593 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6560 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3443,Z7051,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z592 76),Z4935,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1600 u93 93),Z5823,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2625,Z6741,Z2625,Z2625⟩,⟨Z3665,Z7182,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z748 71),(R Z5206 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,Z6080,Z1787,Z1787⟩,⟨(R u120 Z2852 120),Z6832,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3877,Z7385,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4294 u90 90),Z7676,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u18 Z1088 18),(R Z5392 u90 90),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2200,Z6342,Z2200,Z2200⟩,⟨(R u63 Z3230 63),Z6959,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4583,Z7830,(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),Z5630,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6606,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3505,Z7076,Z3505,Z3505⟩⟩,⟨⟨(R Z649 u93 93),Z4960,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1640,Z5950,Z1640,Z1640⟩,⟨Z2664,Z6760,Z2664,Z2664⟩,⟨Z3737,Z7240,Z3737,Z3737⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z5245,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1832,Z6138,Z1832,Z1832⟩,⟨(R u121 Z2949 121),Z6852,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4059 u90 90),(R Z7447 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4347,Z7715,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5441,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2254 48),Z6444,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3327,(R Z6982 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z484,Z4628,Z484,Z484⟩,⟨Z1393,(R (R Z5678 u100 100) u107 107),Z1393,Z1393⟩,⟨(R u57 Z2518 57),Z6672,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,Z7120,Z3572,Z3572⟩⟩,⟨⟨Z683,(R Z4998 u100 100),Z683,Z683⟩,⟨(R u1 Z1675 1),(R Z5990 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6781,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3787,Z7275,Z3787,Z3787⟩⟩,⟨⟨(R u18 Z873 18),(R Z5280 u107 107),(R u18 Z873 18),(R u18 Z873 18)⟩,⟨(R u102 Z1905 102),Z6200,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6872,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4098,Z7580,Z4098,Z4098⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37581 ok37581)
