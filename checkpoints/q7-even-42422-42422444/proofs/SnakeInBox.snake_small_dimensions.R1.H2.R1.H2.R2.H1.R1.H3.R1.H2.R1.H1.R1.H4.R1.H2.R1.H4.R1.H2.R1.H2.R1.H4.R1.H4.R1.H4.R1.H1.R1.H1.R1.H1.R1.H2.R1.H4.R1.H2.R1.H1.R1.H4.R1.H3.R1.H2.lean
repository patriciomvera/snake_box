import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s23493 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 9371900847131911159852) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 101717107957927) (lf 828747002958528520) (lf 101717107957927) (lf 101717107957927)) (lf 1859747) (lf 3539327)) (node (node (lf 927837191354269830) (lf 1144050653250650164) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 5033746499) (lf 828753600833699860) (lf 5033746499) (lf 5033746499)) (lf 2023603) (lf 136348502523976)) (node (node (lf 12684845205) (lf 1116998268758032448) (lf 12684845205) (lf 12684845205)) (node (lf 16040730831) (lf 7674737337554715590692) (lf 16040730831) (lf 16040730831)) (lf 2105569) (lf 9150539907251877609496)) (node (node (lf 1333091880732491784) (lf 9371981933915436531796) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 122610245066955) (lf 3342663) (lf 1008922871206674472))) (node (node (node (lf 7158066364012550996100) (lf 918834384642424884) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 136352328261814) (lf 6494001586253917896712) (lf 136352328261814) (lf 136352328261814)) (lf 2040039) (lf 105562176487464)) (node (node (lf 10403111059) (lf 1116992771199664182) (lf 10403111059) (lf 10403111059)) (node (lf 97926090784102505085681668) (lf 7674737328758622568468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8523800631) (lf 83566373699608)) (node (node (lf 4362346521) (lf 1144030862041055304) (lf 4362346521) (lf 4362346521)) (node (lf 6107586627) (lf 936853188446388286) (lf 6107586627) (lf 6107586627)) (lf 3277079) (lf 918828887084204072)) (node (node (lf 11068532859376786292748) (lf 9371981940512506298464) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 15101305045) (lf 3490139) (lf 1117019159478976552))) (node (node (node (lf 7231862348606289805445) (lf 119852807815220) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 69823350956087) (lf 909828288926007304) (lf 69823350956087) (lf 69823350956087)) (lf 1958063) (lf 1008900883859898412)) (node (node (lf 30238247673875) (lf 1116992771199893558) (lf 30238247673875) (lf 30238247673875)) (node (lf 1477224663142154308) (lf 101166075904032) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 2040055) (lf 819738698689445912)) (node (node (lf 15235113123) (lf 8043735291414593568844) (lf 15235113123) (lf 15235113123)) (lf 12544308434414017740820) (lf 3244331) (lf 139646432870440)) (node (node (lf 11879702695) (lf 16443179040) (lf 11879702695) (lf 11879702695)) (lf 140202833862863) (lf 3359079) (lf 8043600165833586163756))) (node (node (node (lf 1155085) (lf 1035944469373550644) (lf 1155085) (lf 1155085)) (node (lf 175926223028272) (lf 7674512144379207122956) (lf 175926223028272) (lf 175926223028272)) (lf 1712305) (lf 954863185889493046)) (node (node (lf 1261021641035644936) (lf 9150503900445091135552) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 100344827939109294114947140) (lf 122058139484192) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1720444884026638398) (lf 8043645190834743672856)) (node (node (lf 30239321546787) (lf 9150621000632472748108) (lf 30239321546787) (lf 30239321546787)) (lf 1843413) (lf 3522871) (lf 1144019866924613672)) (node (node (lf 105564995961004) (lf 6493884492663606050824) (lf 105564995961004) (lf 105564995961004)) (lf 1585320401457250336) (lf 3506553) (lf 1008900880974020652)))) (node (node (node (node (lf 1335429) (lf 9150566939844758159404) (lf 1335429) (lf 1335429)) (node (lf 105015642742935) (lf 792708304429383688) (lf 105015642742935) (lf 105015642742935)) (lf 13134604257418382426180) (lf 83572212269080)) (node (node (lf 663565) (lf 8043645207327418089526) (lf 663565) (lf 663565)) (node (lf 15235326147) (lf 7231916391796985692180) (lf 15235326147) (lf 15235326147)) (lf 1108019663920054450) (lf 981896878281670732)) (node (node (lf 103364428988556) (lf 9372062987713613070400) (lf 103364428988556) (lf 103364428988556)) (node (lf 16040714439) (lf 936849888703545382) (lf 16040714439) (lf 16040714439)) (lf 3195139) (lf 9150566928849641881624)) (node (node (lf 11611234467) (lf 9150593986731289870426) (lf 11611234467) (lf 11611234467)) (lf 990912328639266970) (lf 3293515) (lf 1144030862041055272))) (node (node (node (lf 4630683653) (lf 1116992771199516724) (lf 4630683653) (lf 4630683653)) (node (lf 136352328261784) (lf 7674593206973476683784) (lf 136352328261784) (lf 136352328261784)) (lf 15973761226) (lf 123154362794024)) (node (node (lf 1220629) (lf 8265060179407863906358) (lf 1220629) (lf 1220629)) (node (lf 954875284410613892) (lf 936831191234117654) (lf 954875284410613892) (lf 954875284410613892)) (lf 16712130743) (lf 954846689523728408)) (node (node (lf 2885984291) (lf 1117012562409111624) (lf 2885984291) (lf 2885984291)) (node (lf 14295916739) (lf 1071964475802632260) (lf 14295916739) (lf 14295916739)) (lf 3490073) (lf 94564711235624)) (node (node (lf 103915728511147) (lf 9372063008604333998182) (lf 103915728511147) (lf 103915728511147)) (lf 1810645) (lf 3342687) (lf 94562832252972))) (node (node (node (lf 1630343) (lf 136347495497780) (lf 1630343) (lf 1630343)) (node (lf 140200686117047) (lf 7231979435594699227144) (lf 140200686117047) (lf 140200686117047)) (lf 17114718439) (lf 1144008872681259052)) (node (node (lf 87421443301523) (lf 9372062982216054931510) (lf 87421443301523) (lf 87421443301523)) (node (lf 181425458995266) (lf 101166210138144) (lf 181425458995266) (lf 181425458995266)) (lf 208914994790492) (lf 954846689523826712)) (node (node (lf 55528357437477) (lf 9371900864724097204300) (lf 55528357437477) (lf 55528357437477)) (lf 14295916693) (lf 3440941) (lf 981884780365135912)) (node (node (lf 12819226795) (lf 134702523777060) (lf 12819226795) (lf 12819226795)) (lf 14967070879) (lf 3342703) (lf 864785691287486508))) (node (node (node (lf 112711552835717) (lf 119853479051316) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115691389105) (lf 936825693675978764) (lf 106115691389105) (lf 106115691389105)) (lf 974931) (lf 1144014369970962486)) (node (node (lf 10268876937) (lf 954868680830386240) (lf 10268876937) (lf 10268876937)) (node (lf 112713566560397) (lf 936857579513495584) (lf 112713566560397) (lf 112713566560397)) (lf 1153061708850118878) (lf 918817891968155672)) (node (node (lf 819750800901554310) (lf 981901273710936148) (lf 819750800901554310) (lf 819750800901554310)) (lf 1843353) (lf 3506491) (lf 123151745351720)) (node (node (lf 450611) (lf 6493920521460625080328) (lf 450611) (lf 450611)) (lf 15101321425) (lf 3375485) (lf 1144008871808401452)))) (node (node (node (node (lf 1335431) (lf 9150593961442522431532) (lf 1335431) (lf 1335431)) (node (lf 9076626847213796245654) (lf 891787497707929608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 13134604257418382180388) (lf 981868290710913048)) (node (node (lf 401441) (lf 9150449851752004452406) (lf 401441) (lf 401441)) (node (lf 14161633475) (lf 882806691967041556) (lf 14161633475) (lf 14161633475)) (lf 958517) (lf 1008922874092453972)) (node (node (lf 990895282450497676) (lf 112156897542216) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 6510223433) (lf 828759099868315690) (lf 6510223433) (lf 6510223433)) (lf 3547567) (lf 1116976278525476888)) (node (node (lf 26941055131685) (lf 1144034160576069722) (lf 26941055131685) (lf 26941055131685)) (lf 6241869901) (lf 3391829) (lf 1117012562409111592))) (node (node (node (lf 11074084997) (lf 954868679756480564) (lf 11074084997) (lf 11074084997)) (node (lf 172627486654490) (lf 828759097586614280) (lf 172627486654490) (lf 172627486654490)) (lf 7315693645) (lf 136348502523944)) (node (node (lf 10182981044251920580612) (lf 8043735279319965663286) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 116561924366468) (lf 936849887629803542) (lf 116561924366468) (lf 116561924366468)) (lf 2023655) (lf 1035911484024356888)) (node (node (lf 11208532131) (lf 1117015860944044104) (lf 11208532131) (lf 11208532131)) (node (lf 1728659) (lf 1071965575314260038) (lf 1728659) (lf 1728659)) (lf 3359011) (lf 105557411659816)) (node (node (lf 97318390243469) (lf 134702523547656) (lf 97318390243469) (lf 97318390243469)) (lf 192420978090074) (lf 3490145) (lf 1008900880973856812))) (node (node (node (lf 40134926082057) (lf 1008918473160097844) (lf 40134926082057) (lf 40134926082057)) (node (lf 140200551833759) (lf 7674728314962298044424) (lf 140200551833759) (lf 140200551833759)) (lf 2105583) (lf 116557561364532)) (node (node (lf 12282159251) (lf 1008911876090298432) (lf 12282159251) (lf 12282159251)) (node (lf 14698520779) (lf 882802288551657504) (lf 14698520779) (lf 14698520779)) (lf 2007229) (lf 1035911484024455192)) (node (node (lf 88255274378863047984037892) (lf 9150566957436944203852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9003002017000365523092) (lf 3391797) (lf 105557948629032)) (node (node (lf 16040583343) (lf 134703463465030) (lf 16040583343) (lf 16040583343)) (lf 17114587295) (lf 3424627) (lf 8265006130714777223212))) (node (node (node (lf 1433739) (lf 123152013983796) (lf 1433739) (lf 1433739)) (node (lf 9445602264933595545776) (lf 855785093665898508) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 679987) (lf 112159246352456)) (node (node (lf 1269787) (lf 8265123235300205346880) (lf 1269787) (lf 1269787)) (node (lf 121509793800333) (lf 828759099465662500) (lf 121509793800333) (lf 121509793800333)) (lf 1148553160883421374) (lf 1116976278525247512)) (node (node (lf 8486322024707295297670) (lf 1008922871475208276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16711852185) (lf 3408193) (lf 139646433034280)) (node (node (lf 1387172460461703204) (lf 7674512142180183867400) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 17248821457) (lf 3473789) (lf 918828888695078956)))) (node (node (node (node (lf 1597579) (lf 9150620983040286703660) (lf 1597579) (lf 1597579)) (node (lf 136902151184567) (lf 828752500516749320) (lf 136902151184567) (lf 136902151184567)) (lf 13208400238163494748198) (lf 1116976279532273688)) (node (node (lf 1812111379) (lf 981884780365283382) (lf 1812111379) (lf 1812111379)) (node (lf 46734412161093) (lf 1071957876316946452) (lf 46734412161093) (lf 46734412161093)) (lf 8523817079) (lf 1117012563684425818)) (node (node (lf 14966579355) (lf 1008922871206674504) (lf 14966579355) (lf 14966579355)) (node (lf 123159329751244) (lf 1071957878195994672) (lf 123159329751244) (lf 123159329751244)) (lf 3227925) (lf 94561490010152)) (node (node (lf 59926403964965) (lf 1035951066443448416) (lf 59926403964965) (lf 59926403964965)) (lf 15101305051) (lf 3539285) (lf 1117015860944044072))) (node (node (node (lf 13221601413) (lf 1035933474257109044) (lf 13221601413) (lf 13221601413)) (node (lf 1548461) (lf 7674638242969750470664) (lf 1548461) (lf 1548461)) (lf 24562753638) (lf 94567060275244)) (node (node (lf 14295441557) (lf 8265123229802647207990) (lf 14295441557) (lf 14295441557)) (node (lf 44535120453701) (lf 891813891624452122) (lf 44535120453701) (lf 44535120453701)) (lf 206716307161204) (lf 774702703623634968)) (node (node (lf 11476983971) (lf 139646433263688) (lf 11476983971) (lf 11476983971)) (node (lf 46734814781461) (lf 7674728344649111994430) (lf 46734814781461) (lf 46734814781461)) (lf 3424553) (lf 119852807651368)) (node (node (lf 846773498580123788) (lf 1103503963624030216) (lf 846773498580123788) (lf 846773498580123788)) (lf 123710025195679) (lf 3424613) (lf 7084369473998944649260))) (node (node (node (lf 1155211) (lf 1144026463994478644) (lf 1155211) (lf 1155211)) (node (lf 1144019871287591070) (lf 7674737322161552801800) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 17248936113) (lf 136348502523956)) (node (node (lf 18143619768341) (lf 7822338327135587500096) (lf 18143619768341) (lf 18143619768341)) (node (lf 8043708269824413548682) (lf 107764488110112) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69826438225983) (lf 8043600154838469885976)) (node (node (lf 11074289796) (lf 9371954907919625748556) (lf 11074289796) (lf 11074289796)) (lf 1826967) (lf 3522869) (lf 1008911876090232872)) (node (node (lf 106114751783085) (lf 1103496271069052996) (lf 106114751783085) (lf 106114751783085)) (lf 53332689952801) (lf 3408249) (lf 9371810775139363586092))) (node (node (node (lf 1695879) (lf 136347495727156) (lf 1695879) (lf 1695879)) (node (lf 1153027620096901296) (lf 101165002129428) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 2007251) (lf 123154362794056)) (node (node (lf 14698111123) (lf 1008911876358930496) (lf 14698111123) (lf 14698111123)) (node (lf 990906280989720716) (lf 936849888569327652) (lf 990906280989720716) (lf 990906280989720716)) (lf 17249067201) (lf 918817893578801176)) (node (node (lf 26940786647049) (lf 1035944469373681748) (lf 26940786647049) (lf 26940786647049)) (lf 52232909840411) (lf 3547567) (lf 112156897542184)) (node (node (lf 1499191) (lf 7231799291609604079624) (lf 1499191) (lf 1499191)) (lf 1892579) (lf 3383707) (lf 8265096202707324796972))))) (node (node (node (node (node (lf 1106053) (lf 8265123224305089069100) (lf 1106053) (lf 1106053)) (node (lf 105015777091751) (lf 738665108095631368) (lf 105015777091751) (lf 105015777091751)) (lf 59930162520133) (lf 83571943735320)) (node (node (lf 106505) (lf 864791188845625398) (lf 106505) (lf 106505)) (node (lf 13356277955) (lf 7305658332095684329492) (lf 13356277955) (lf 13356277955)) (lf 1859795) (lf 139647037456456)) (node (node (lf 12684845197) (lf 1144019866924908608) (lf 12684845197) (lf 12684845197)) (node (lf 13893198023) (lf 828759099599880230) (lf 13893198023) (lf 13893198023)) (lf 2105537) (lf 8265123213309972791320)) (node (node (lf 1400875) (lf 9372062998708729348180) (lf 1400875) (lf 1400875)) (lf 999920078253867210) (lf 3457353) (lf 116554944118824))) (node (node (node (lf 1089541) (lf 954863182198259764) (lf 1089541) (lf 1089541)) (node (lf 1116998273120780440) (lf 828753600028393480) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 2031846) (lf 9060286504)) (node (node (lf 14161207443) (lf 1144014369366540342) (lf 14161207443) (lf 14161207443)) (node (lf 117111747289283) (lf 8191246162823429537812) (lf 117111747289283) (lf 117111747289283)) (lf 7986798647) (lf 864774695634141208)) (node (node (lf 53330676293657) (lf 1008926169741606984) (lf 53330676293657) (lf 53330676293657)) (node (lf 6107586579) (lf 891820490707484740) (lf 6107586579) (lf 6107586579)) (lf 3326231) (lf 954857684640038952)) (node (node (lf 11068532857727317475340) (lf 9372063005305799114848) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 15101305037) (lf 3539291) (lf 1144050653250650152))) (node (node (node (lf 1122439) (lf 123151745351732) (lf 1122439) (lf 1122439)) (node (lf 8523341879) (lf 936849886690279432) (lf 8523341879) (lf 8523341879)) (lf 17114718439) (lf 94567060504620)) (node (node (lf 1252030384833749010) (lf 1144014369366769718) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1477224663142137864) (lf 882795691481792544) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 2105593) (lf 864774695634239512)) (node (node (lf 8338730055520019054755) (lf 8265096220299510841420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 102762974726246480931749908) (lf 3260715) (lf 864791188308672552)) (node (node (lf 12819243183) (lf 134703462531104) (lf 12819243183) (lf 12819243183)) (lf 140202833862815) (lf 3457383) (lf 819749696892747820))) (node (node (node (lf 5167751181) (lf 1117009263874179124) (lf 5167751181) (lf 5167751181)) (node (lf 175926223028256) (lf 675616912067182604) (lf 175926223028256) (lf 175926223028256)) (lf 17248690353) (lf 981884783653765174)) (node (node (lf 1261025489527668744) (lf 9371864829330008408128) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 114912724082885) (lf 891820483057057824) (lf 114912724082885) (lf 114912724082885)) (lf 140204310388959) (lf 8265006119719660945432)) (node (node (lf 56627600613411) (lf 9371981929517390020684) (lf 56627600613411) (lf 56627600613411)) (lf 2040021) (lf 3359035) (lf 112155286896680)) (node (node (lf 1466419) (lf 828739306377019400) (lf 1466419) (lf 1466419)) (lf 1585320401323032608) (lf 3539321) (lf 94564711465004)))) (node (node (node (node (lf 1597573) (lf 9371927868729675431980) (lf 1597573) (lf 1597573)) (node (lf 7010591510958326464662) (lf 101164196823048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13134604257418382426148) (lf 819738704125280280)) (node (node (lf 270345) (lf 8265006136212335362102) (lf 270345) (lf 270345)) (node (lf 13624729795) (lf 7305703368091958116372) (lf 13624729795) (lf 13624729795)) (lf 991349) (lf 112159246549068)) (node (node (lf 120956615032972) (lf 954875276826345544) (lf 120956615032972) (lf 120956615032972)) (node (lf 16040845519) (lf 999900283486847014) (lf 16040845519) (lf 16040845519)) (lf 3260675) (lf 1008889886126374936)) (node (node (lf 11745452195) (lf 9371954915616207143002) (lf 11745452195) (lf 11745452195)) (lf 1810525) (lf 3391821) (lf 1008926169741606952))) (node (node (node (lf 4630814725) (lf 1144014369366392884) (lf 4630814725) (lf 4630814725)) (node (lf 4228276251) (lf 6494019600652427411464) (lf 4228276251) (lf 4228276251)) (lf 15973761194) (lf 9060515880)) (node (node (lf 46732801122323) (lf 918834386253217846) (lf 46732801122323) (lf 46732801122323)) (node (lf 112163408068740) (lf 855785094336987158) (lf 112163408068740) (lf 112163408068740)) (lf 17114783975) (lf 981868287690604568)) (node (node (lf 2886000675) (lf 1144034160575987784) (lf 2886000675) (lf 2886000675)) (node (lf 14295916691) (lf 909835988728627270) (lf 14295916691) (lf 14295916691)) (lf 3195163) (lf 1116987273641295912)) (node (node (lf 97318390292621) (lf 1103463281693196296) (lf 97318390292621) (lf 97318390292621)) (lf 1810637) (lf 3375457) (lf 918828887084269612))) (node (node (node (lf 1122313) (lf 139646433034292) (lf 1122313) (lf 1122313)) (node (lf 140200686117039) (lf 7305766411889671651336) (lf 140200686117039) (lf 140200686117039)) (lf 16040911055) (lf 105562444922932)) (node (node (lf 100615582834835) (lf 918839882200711232) (lf 100615582834835) (lf 100615582834835)) (node (lf 120410416455883) (lf 882796790993436704) (lf 120410416455883) (lf 120410416455883)) (lf 2105565) (lf 981868287690702872)) (node (node (lf 55528894308389) (lf 8265123241897275113548) (lf 55528894308389) (lf 55528894308389)) (lf 14832804037) (lf 3457325) (lf 1008906378532012072)) (node (node (lf 16040452267) (lf 1103489671851704356) (lf 16040452267) (lf 16040452267)) (lf 140202699612367) (lf 3482023) (lf 7527136367765052981292))) (node (node (node (lf 13758734477) (lf 1035947767908483124) (lf 13758734477) (lf 13758734477)) (node (lf 106115557171377) (lf 828752500785184780) (lf 106115557171377) (lf 106115557171377)) (lf 974899) (lf 105562176553024)) (node (node (lf 12416393365) (lf 8486457142587358347328) (lf 12416393365) (lf 12416393365)) (node (lf 121510062301381) (lf 828753601907441700) (lf 121510062301381) (lf 121510062301381)) (lf 1153061708850118846) (lf 954846689523990552)) (node (node (lf 1035923583015338118) (lf 8486484175180238897236) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 2039961) (lf 3522875) (lf 6711476264)) (node (node (lf 12282388643) (lf 828743704423596040) (lf 12282388643) (lf 12282388643)) (lf 17248821471) (lf 3391869) (lf 7822338316140471222316)))) (node (node (node (node (lf 1597575) (lf 9371954890327439704108) (lf 1597575) (lf 1597575)) (node (lf 9076653869361651826838) (lf 909801896485847048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892455) (lf 1008889888475185176)) (node (node (lf 663585) (lf 9371810780636921724982) (lf 663585) (lf 663585)) (node (lf 15235375299) (lf 891813891221798932) (lf 15235375299) (lf 15235375299)) (lf 2040053) (lf 116557293060180)) (node (node (lf 120958896734348) (lf 1117004865827602504) (lf 120958896734348) (lf 120958896734348)) (node (lf 14027448525) (lf 855785096081817648) (lf 14027448525) (lf 14027448525)) (lf 3383707) (lf 1143997876692353048)) (node (node (lf 26941055131661) (lf 9150621008329054142554) (lf 26941055131661) (lf 26941055131661)) (lf 6510321749) (lf 3424597) (lf 1144034160575987752))) (node (node (node (lf 13221568645) (lf 981890277923356724) (lf 13221568645) (lf 13221568645)) (node (lf 172626681348122) (lf 7010555456314998652936) (lf 172626681348122) (lf 172626681348122)) (lf 7315693613) (lf 136348770959400)) (node (node (lf 10268876947) (lf 8265096208204882935862) (lf 10268876947) (lf 10268876947)) (node (lf 179227241013314) (lf 7674728322658879438870) (lf 179227241013314) (lf 179227241013314)) (lf 16577781943) (lf 1116976278524985368)) (node (node (lf 11476967587) (lf 1144037459110920264) (lf 11476967587) (lf 11476967587)) (node (lf 14698569923) (lf 936859785516154954) (lf 14698569923) (lf 14698569923)) (lf 3227941) (lf 4832264232)) (node (node (lf 103915728511117) (lf 1103489669972656136) (lf 103915728511117) (lf 103915728511117)) (lf 15101321435) (lf 3514795) (lf 94564711301164))) (node (node (node (lf 9195012228) (lf 112156897542196) (lf 9195012228) (lf 9195012228)) (node (lf 864796144030826654) (lf 8191237149027105013768) (lf 864796144030826654) (lf 864796144030826654)) (lf 1958097) (lf 119856096297012)) (node (node (lf 12282224791) (lf 105559827742784) (lf 12282224791) (lf 12282224791)) (node (lf 13893198019) (lf 891809487940616224) (lf 13893198019) (lf 13893198019)) (lf 1810621) (lf 1116976278525083672)) (node (node (lf 94569074278532) (lf 9371927886321861476428) (lf 94569074278532) (lf 94569074278532)) (lf 1827027) (lf 3424565) (lf 918839882200645672)) (node (node (lf 1450033) (lf 134704134553680) (lf 1450033) (lf 1450033)) (lf 9371954918371161129118) (lf 3506547) (lf 864785693166534700))) (node (node (node (lf 1695883) (lf 1035951066443415604) (lf 1695883) (lf 1695883)) (node (lf 1153027620231151800) (lf 882806691430170636) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13651122103079349665842) (lf 112159514787912)) (node (node (lf 155037179535378) (lf 981890278594658368) (lf 155037179535378) (lf 155037179535378)) (node (lf 990906280989769924) (lf 855785095276511268) (lf 990906280989769924) (lf 990906280989769924)) (lf 17249067257) (lf 1143997876692123672)) (node (node (lf 26940786663461) (lf 8486511196778003169364) (lf 26940786663461) (lf 26940786663461)) (lf 16711950489) (lf 3440961) (lf 954875276826345512)) (node (node (lf 1387172460461703188) (lf 675614713043927048) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1153045214564942032) (lf 3506557) (lf 9150503889449974857772)))) (node (node (node (node (lf 1335443) (lf 9371981911925203976236) (lf 1335443) (lf 1335443)) (node (lf 136901614297241) (lf 7231862342004387381256) (lf 136901614297241) (lf 136901614297241)) (lf 16040911015) (lf 1116976279800709144)) (node (node (lf 1812127763) (lf 1008906378532159542) (lf 1812127763) (lf 1812127763)) (node (lf 55530505183301) (lf 7305793440084505690132) (lf 55530505183301) (lf 55530505183301)) (lf 8121147495) (lf 136348770959460)) (node (node (lf 12819095703) (lf 116554944118856) (lf 12819095703) (lf 12819095703)) (node (lf 1728595) (lf 7674728336952530599984) (lf 1728595) (lf 1728595)) (lf 3162391) (lf 819749693805658152)) (node (node (lf 26941055082509) (lf 1117015860944076896) (lf 26941055082509) (lf 26941055082509)) (lf 14832853205) (lf 3359067) (lf 1144037459110920232))) (node (node (node (lf 11074183301) (lf 1116998268757737524) (lf 11074183301) (lf 11074183301)) (node (lf 1564735) (lf 855785093397463048) (lf 1564735) (lf 1564735)) (lf 1958119) (lf 954857688062918700)) (node (node (lf 14295408773) (lf 981884781036519478) (lf 14295408773) (lf 14295408773)) (node (lf 40136939708425) (lf 936849887898239002) (lf 40136939708425) (lf 40136939708425)) (lf 206716307161204) (lf 8043555118842196099096)) (node (node (lf 12013854883) (lf 1117019159478976584) (lf 12013854883) (lf 12013854883)) (node (lf 51132995510293) (lf 7674737351848366751806) (lf 51132995510293) (lf 51132995510293)) (lf 3457321) (lf 123151745187880)) (node (node (lf 846771849111306380) (lf 1103489670777962516) (lf 846771849111306380) (lf 846771849111306380)) (lf 15101321423) (lf 3457381) (lf 819749695013699628))) (node (node (node (lf 1269899) (lf 981901273039798324) (lf 1269899) (lf 1269899)) (node (lf 9371810785588483047582) (lf 8191291192222633558024) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16040730801) (lf 136348770959412)) (node (node (lf 13745439023113) (lf 8043699256020504772672) (lf 13745439023113) (lf 13745439023113)) (node (lf 1679437) (lf 108863999754272) (lf 1679437) (lf 1679437)) (lf 1720444884563640414) (lf 819738701776470040)) (node (node (lf 94569074278532) (lf 1035940071327170636) (lf 94569074278532) (lf 94569074278532)) (lf 1630359) (lf 3359031) (lf 105559827677224)) (node (node (lf 11879702701) (lf 5460866824533992112136) (lf 11879702701) (lf 11879702701)) (lf 1585320401457348688) (lf 3424633) (lf 918828887084433452))) (node (node (node (lf 1433759) (lf 139646433263668) (lf 1433759) (lf 1433759)) (node (lf 1597507) (lf 891794094777696276) (lf 1597507) (lf 1597507)) (lf 2007219) (lf 9060515912)) (node (node (lf 120407194820755) (lf 8486511185782886891584) (lf 120407194820755) (lf 120407194820755)) (node (lf 14027448523) (lf 1071957877390688292) (lf 14027448523) (lf 14027448523)) (lf 2105593) (lf 9150503878454858579992)) (node (node (lf 1333091880732508196) (lf 1117009263874310228) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 12765570287955625001034) (lf 3178821) (lf 1117004865827602472)) (node (node (lf 34638307581975) (lf 7305586267904576503816) (lf 34638307581975) (lf 34638307581975)) (lf 15504007363) (lf 3408255) (lf 954857685714108460))))) (node (node (node (node (node (lf 1138821) (lf 981879283478380588) (lf 1138821) (lf 1138821)) (node (lf 105015777091735) (lf 747672307484590088) (lf 105015777091735) (lf 105015777091735)) (lf 59930162520101) (lf 83572212170776)) (node (node (lf 270349) (lf 7527136373262611120182) (lf 270349) (lf 270349)) (node (lf 13624713411) (lf 7674593213570546450452) (lf 13624713411) (lf 13624713411)) (lf 1859763) (lf 954875280248963148)) (node (node (lf 12684796045) (lf 9150620994035402981440) (lf 12684796045) (lf 12684796045)) (node (lf 14966972619) (lf 855785095410728998) (lf 14966972619) (lf 14966972619)) (lf 17248821441) (lf 981868288362102808)) (node (node (lf 163830185680930) (lf 1008926170010091610) (lf 163830185680930) (lf 163830185680930)) (lf 999920078253867162) (lf 3490121) (lf 1035944469373550632))) (node (node (node (lf 1409359877) (lf 1008906378532012084) (lf 1409359877) (lf 1409359877)) (node (lf 136351858475160) (lf 7231871349203642138632) (lf 136351858475160) (lf 136351858475160)) (lf 16040878283) (lf 112159246352424)) (node (node (lf 12013756563) (lf 7822338321638029361206) (lf 12013756563) (lf 12013756563)) (node (lf 117111747289221) (lf 101165136347158) (lf 117111747289221) (lf 117111747289221)) (lf 17114800375) (lf 83567715876888)) (node (node (lf 6510092321) (lf 119853479051336) (lf 6510092321) (lf 6510092321)) (node (lf 1745107) (lf 936856486981271620) (lf 1745107) (lf 1745107)) (lf 3408153) (lf 981879282806915112)) (node (node (lf 11068532859376786243596) (lf 1117019159478976612) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1843421) (lf 3211615) (lf 819749693805723692))) (node (node (node (lf 1237127) (lf 6711476276) (lf 1237127) (lf 1237127)) (node (lf 106115691372719) (lf 999900281473581064) (lf 106115691372719) (lf 106115691372719)) (lf 17114718415) (lf 94567328940076)) (node (node (lf 152833727062034) (lf 9150620988537844842550) (lf 152833727062034) (lf 152833727062034)) (node (lf 1663051) (lf 891802890870751264) (lf 1663051) (lf 1663051)) (lf 2039993) (lf 83567715975192)) (node (node (lf 1351717) (lf 954875277900152908) (lf 1351717) (lf 1351717)) (lf 12544308438262509764628) (lf 3326251) (lf 100060390408232)) (node (node (lf 16040468655) (lf 134704133701664) (lf 16040468655) (lf 16040468655)) (lf 14967070927) (lf 3285391) (lf 9150404810258172526636))) (node (node (node (lf 11610988677) (lf 1144030862041055284) (lf 11610988677) (lf 11610988677)) (node (lf 175926222913568) (lf 792710503452639244) (lf 175926222913568) (lf 175926222913568)) (lf 140753461969072) (lf 1008906381418037302)) (node (node (lf 10268893333) (lf 8043735284817523802176) (lf 10268893333) (lf 10268893333)) (node (lf 121510062301387) (lf 936856480001851424) (lf 121510062301387) (lf 121510062301387)) (lf 140204310388927) (lf 864774698050256920)) (node (node (lf 56628540153895) (lf 9372062994310682837068) (lf 56628540153895) (lf 56628540153895)) (lf 1745049) (lf 3391803) (lf 116553870278696)) (node (node (lf 3691421747) (lf 7305541231908302716936) (lf 3691421747) (lf 3691421747)) (lf 15101321437) (lf 3187075) (lf 1035922479140896812)))) (node (node (node (node (lf 1138823) (lf 1008900881242652716) (lf 1138823) (lf 1138823)) (node (lf 9076653869361651925158) (lf 855758700152094728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13134604253569890156580) (lf 83571943997464)) (node (node (lf 401417) (lf 864791190724673590) (lf 401417) (lf 401417)) (node (lf 14161600707) (lf 7674638249566820237332) (lf 14161600707) (lf 14161600707)) (lf 958565) (lf 112159514984524)) (node (node (lf 120958896783508) (lf 981896874993221704) (lf 120958896783508) (lf 120958896783508)) (node (lf 1712209) (lf 7674728331454972461094) (lf 1712209) (lf 1712209)) (lf 3449251) (lf 8486511163792654336024)) (node (node (lf 783720904639398026) (lf 1035947767908565082) (lf 783720904639398026) (lf 783720904639398026)) (lf 6510321755) (lf 3457357) (lf 119853479051304))) (node (node (node (lf 9463472261) (lf 105557948629044) (lf 9463472261) (lf 9463472261)) (node (lf 172627486720042) (lf 828755799051681800) (lf 172627486720042) (lf 172627486720042)) (lf 15973564586) (lf 9328951336)) (node (node (lf 46732801155093) (lf 9150503894947532996662) (lf 46732801155093) (lf 46732801155093)) (node (lf 116561454579844) (lf 882806692101259286) (lf 116561454579844) (lf 116561454579844)) (lf 2089207) (lf 1008889885857480728)) (node (node (lf 3422871587) (lf 123152013983816) (lf 3422871587) (lf 3422871587)) (node (lf 1794259) (lf 936857586492899398) (lf 1794259) (lf 1794259)) (lf 3244315) (lf 1144008871808172072)) (node (node (lf 95119232770189) (lf 134699301470216) (lf 95119232770189) (lf 95119232770189)) (lf 1826911) (lf 3408225) (lf 954857684640104492))) (node (node (node (lf 2751668233) (lf 954875276826345524) (lf 2751668233) (lf 2751668233)) (node (lf 140200686117023) (lf 7674701293364533772296) (lf 140200686117023) (lf 140200686117023)) (lf 16040911023) (lf 9060286516)) (node (node (lf 10268893331) (lf 954868679756546112) (lf 10268893331) (lf 10268893331)) (node (lf 13893214411) (lf 891803990382395424) (lf 13893214411) (lf 13893214411)) (lf 2105533) (lf 1008889885857579032)) (node (node (lf 29140078338053) (lf 981896875664425036) (lf 29140078338053) (lf 29140078338053)) (lf 14832803989) (lf 3522861) (lf 100062269456424)) (node (node (lf 12819226791) (lf 1103496268921569316) (lf 12819226791) (lf 12819226791)) (lf 140202699612319) (lf 3359091) (lf 7822284272944942678060))) (node (node (node (lf 918828891447050372) (lf 1117012562409111604) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 141300197695665) (lf 828753600296828940) (lf 141300197695665) (lf 141300197695665)) (lf 811091) (lf 918839886428602432)) (node (node (lf 12416393353) (lf 9150539929242110165056) (lf 12416393353) (lf 12416393353)) (node (lf 114912724033677) (lf 7674593222366639472676) (lf 114912724033677) (lf 114912724033677)) (lf 1153061708849987774) (lf 981868287690866712)) (node (node (lf 1035927981061849222) (lf 9150566961834990714964) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16711950549) (lf 3350935) (lf 126450682888232)) (node (node (lf 12282388627) (lf 7231790284410349322248) (lf 12282388627) (lf 12282388627)) (lf 141302345490641) (lf 3416479) (lf 8043699245025388494892)))) (node (node (node (node (lf 1204363) (lf 1116987273641754668) (lf 1204363) (lf 1204363)) (node (lf 9076653868811560468630) (lf 936823494652723208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61029808136231) (lf 83571944226840)) (node (node (lf 663601) (lf 918834384642572342) (lf 663601) (lf 663601)) (node (lf 1613893) (lf 909828289731313684) (lf 1613893) (lf 1613893)) (lf 2007253) (lf 1117009265149542484)) (node (node (lf 10671579287) (lf 1144026463994478664) (lf 10671579287) (lf 10671579287)) (node (lf 15101206735) (lf 882806693846089776) (lf 15101206735) (lf 15101206735)) (lf 3178773) (lf 9150620972045170425880)) (node (node (lf 59926672416811) (lf 9371981937213971415130) (lf 59926672416811) (lf 59926672416811)) (lf 6510321741) (lf 3473749) (lf 123152013983784))) (node (node (node (lf 10000375941) (lf 1008911876090232884) (lf 10000375941) (lf 10000375941)) (node (lf 12953559213) (lf 7231916385199915925512) (lf 12953559213) (lf 12953559213)) (lf 7315497005) (lf 94567328546860)) (node (node (lf 14295408787) (lf 954863183272247350) (lf 14295408787) (lf 14295408787)) (node (lf 15503843527) (lf 7674737329858134196246) (lf 15503843527) (lf 15503843527)) (lf 2023607) (lf 1143997876691861528)) (node (node (lf 12013838499) (lf 126450683117640) (lf 12013838499) (lf 12013838499)) (node (lf 14698569875) (lf 999913478834339920) (lf 14698569875) (lf 14698569875)) (lf 3211559) (lf 112155286732840)) (node (node (lf 103915460010125) (lf 1103490769484300296) (lf 103915460010125) (lf 103915460010125)) (lf 123710025195727) (lf 3375461) (lf 1116987273641361452))) (node (node (node (lf 83572078723204) (lf 1035940071326974004) (lf 83572078723204) (lf 83572078723204)) (node (lf 1144019871287656622) (lf 8781532959386884407304) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1958065) (lf 123154631229492)) (node (node (lf 6715326495144419672198) (lf 1116998268757803072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 14698537163) (lf 936845484885409824) (lf 14698537163) (lf 14698537163)) (lf 140753864720572) (lf 1143997876691959832)) (node (node (lf 11544076450) (lf 1008918473428697164) (lf 11544076450) (lf 11544076450)) (lf 1728663) (lf 3473717) (lf 954868679756480552)) (node (node (lf 35737416605737) (lf 134705074077790) (lf 35737416605737) (lf 35737416605737)) (lf 1843297) (lf 3252619) (lf 8486367059599694495788))) (node (node (node (lf 1302663) (lf 1117015860944044084) (lf 1302663) (lf 1302663)) (node (lf 1153027620231151792) (lf 828744804740546580) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 2023669) (lf 116557292929096)) (node (node (lf 10671579283) (lf 8486484164185122619456) (lf 10671579283) (lf 10671579283)) (node (lf 990906280989769868) (lf 882806693040783396) (lf 990906280989769868) (lf 990906280989769868)) (lf 2105599) (lf 7822338305145354944536)) (node (node (lf 22542605918217) (lf 9150593983432754987092) (lf 22542605918217) (lf 22542605918217)) (lf 136354475966616) (lf 3506497) (lf 981896874993221672)) (node (node (lf 11363716796102272647188) (lf 6493929528659879837704) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1859683) (lf 3539325) (lf 9371864818334892130348)))) (node (node (node (node (lf 1597587) (lf 9372062976718496792620) (lf 1597587) (lf 1597587)) (node (lf 136902151184537) (lf 7305649318299359805448) (lf 136902151184537) (lf 136902151184537)) (lf 15503777959) (lf 1143997877296545816)) (node (node (lf 10134659219) (lf 100062269603894) (lf 10134659219) (lf 10134659219)) (node (lf 55531042054213) (lf 7674728321559367811092) (lf 55531042054213) (lf 55531042054213)) (lf 8121147447) (lf 1117019160754192486)) (node (node (lf 14966841503) (lf 1035944469373550664) (lf 14966841503) (lf 14966841503)) (node (lf 6107603027) (lf 882809992917844030) (lf 6107603027) (lf 6107603027)) (lf 3211543) (lf 864785690750451752)) (node (node (lf 59926672416805) (lf 1144037459110953056) (lf 59926672416805) (lf 59926672416805)) (lf 14832853197) (lf 3391835) (lf 136347495727144))) (node (node (node (lf 13221666949) (lf 112155286896692) (lf 13221666949) (lf 13221666949)) (node (lf 4362592311) (lf 882806691161735176) (lf 4362592311) (lf 4362592311)) (lf 2089199) (lf 954857688331354156)) (node (node (lf 954846693886673028) (lf 9371954895824997842998) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 44535120453641) (lf 747687700647411744) (lf 44535120453641) (lf 44535120453641)) (lf 206716307161204) (lf 774702705502683160)) (node (node (lf 15235080355) (lf 1144040757645852744) (lf 15235080355) (lf 15235080355)) (node (lf 12544308438262509879364) (lf 8191291225207982391364) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3522857) (lf 6711312424)) (node (node (lf 846773498580074636) (lf 134701180551200) (lf 846773498580074636) (lf 846773498580074636)) (lf 17114603743) (lf 3506533) (lf 7527091331768779194412))) (node (node (node (lf 1400971) (lf 1008922871206674484) (lf 1400971) (lf 1400971)) (node (lf 1144019320927797406) (lf 8781587002582412951560) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 2105553) (lf 864791193073483830)) (node (node (lf 18143619768329) (lf 8265060184905422045248) (lf 18143619768329) (lf 18143619768329)) (node (lf 44535388921925) (lf 111063023042592) (lf 44535388921925) (lf 44535388921925)) (lf 1720444884563640382) (lf 9150404799263056248856)) (node (node (lf 11544076420) (lf 1117004865827799116) (lf 11544076420) (lf 11544076420)) (lf 14967005383) (lf 3408183) (lf 1035933474257109032)) (node (node (lf 12953460911) (lf 5534653800828964536328) (lf 12953460911) (lf 12953460911)) (lf 1585320401457348640) (lf 3449251) (lf 954857684640268332))) (node (node (node (lf 1695903) (lf 1117019159478976564) (lf 1695903) (lf 1695903)) (node (lf 4765294659) (lf 828752501322055700) (lf 4765294659) (lf 4765294659)) (lf 2023651) (lf 9328951368)) (node (node (lf 981871590588432522) (lf 9150593972437638709312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14027448519) (lf 7305793448880598712356) (lf 14027448519) (lf 14027448519)) (lf 17249018081) (lf 8043735262827291246616)) (node (node (lf 1333088032240467976) (lf 1144030862041186388) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 12765570287955625000986) (lf 3211591) (lf 1144026463994478632)) (node (node (lf 11437512784544503578662) (lf 7674521149379438624776) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15504007331) (lf 3441023) (lf 8486457131592242069548))))) (node (node (node (node (node (lf 1204357) (lf 8486484153190006341676) (lf 1204357) (lf 1204357)) (node (lf 101717107859607) (lf 765686706262507528) (lf 101717107859607) (lf 101717107859607)) (lf 59930162274341) (lf 83571943833624)) (node (node (lf 401421) (lf 7822284278442500816950) (lf 401421) (lf 401421)) (node (lf 14161584323) (lf 828759098391920660) (lf 14161584323) (lf 14161584323)) (lf 1728691) (lf 954875280517398604)) (node (node (lf 14832279693) (lf 9371981922920320254016) (lf 14832279693) (lf 14832279693)) (node (lf 16040714443) (lf 882806693175001126) (lf 16040714443) (lf 16040714443)) (lf 3162371) (lf 8486484142194890063896)) (node (node (lf 11745468587) (lf 8486511200076538052698) (lf 11745468587) (lf 11745468587)) (lf 999920078253801626) (lf 3195211) (lf 1117009263874179112))) (node (node (node (lf 2483200005) (lf 100062269456436) (lf 2483200005) (lf 2483200005)) (node (lf 1116998273120780440) (lf 7305658325498614562824) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16040681643) (lf 116557292929064)) (node (node (lf 7748434236364146507923) (lf 8043699250522946633782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 116561924366530) (lf 882787994900365334) (lf 116561924366530) (lf 116561924366530)) (lf 2040055) (lf 918817891967893528)) (node (node (lf 2617548835) (lf 1035947767908483144) (lf 2617548835) (lf 2617548835)) (node (lf 14698586323) (lf 999906881764573252) (lf 14698586323) (lf 14698586323)) (lf 3424537) (lf 1008900880973791272)) (node (node (lf 97318390292645) (lf 1144050653250650212) (lf 97318390292645) (lf 97318390292645)) (lf 14832804045) (lf 3318163) (lf 864785690750517292))) (node (node (node (lf 1368199) (lf 126450682888244) (lf 1368199) (lf 1368199)) (node (lf 106115691372703) (lf 1071957875511640072) (lf 106115691372703) (lf 106115691372703)) (lf 17114718383) (lf 1116987274916986924)) (node (node (lf 152835740327954) (lf 9371981917422762115126) (lf 152835740327954) (lf 152835740327954)) (node (lf 181424519471170) (lf 792724797103849504) (lf 181424519471170) (lf 181424519471170)) (lf 893021) (lf 918817891967991832)) (node (node (lf 29140078370853) (lf 9150539935839179931724) (lf 29140078370853) (lf 29140078370853)) (lf 14295916741) (lf 3391789) (lf 954863182198259752)) (node (node (lf 11745452199) (lf 1103478676735262756) (lf 11745452199) (lf 11745452199)) (lf 17114587355) (lf 3309935) (lf 9371765739143089799212))) (node (node (node (lf 13758472325) (lf 1008926169741606964) (lf 13758472325) (lf 13758472325)) (node (lf 106115691421881) (lf 891789696731185164) (lf 106115691421881) (lf 106115691421881)) (lf 974947) (lf 100064887078966)) (node (node (lf 10268893321) (lf 8265096213702441074752) (lf 10268893321) (lf 10268893321)) (node (lf 114912724082829) (lf 1071964470836232224) (lf 114912724082829) (lf 114912724082829)) (lf 140203773386943) (lf 9150449835259330035736)) (node (node (lf 1324114368224616482) (lf 8265123246295321624660) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 2040033) (lf 3440955) (lf 119852807815208)) (node (node (lf 434227) (lf 666607513789169672) (lf 434227) (lf 434227)) (lf 123710025212113) (lf 3219847) (lf 1116987273641525292)))) (node (node (node (node (lf 1204359) (lf 8486511174787770613804) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925142) (lf 882780298318970888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 107598678076771388835266596) (lf 954846692946640920)) (node (node (lf 663561) (lf 8486367065097252634678) (lf 663561) (lf 663561)) (node (lf 15235342531) (lf 855785094202769428) (lf 15235342531) (lf 15235342531)) (lf 958549) (lf 1117004867103031372)) (node (node (lf 120958896783500) (lf 1008918473160097864) (lf 120958896783500) (lf 120958896783500)) (node (lf 53331750395977) (lf 7674737338654227218470) (lf 53331750395977) (lf 53331750395977)) (lf 3514795) (lf 9150593950447406153752)) (node (node (lf 1417261) (lf 1117012562409193562) (lf 1417261) (lf 1417261)) (lf 6241869909) (lf 3375445) (lf 1035947767908483112))) (node (node (node (lf 10000343173) (lf 918839882200645684) (lf 10000343173) (lf 10000343173)) (node (lf 172627486720026) (lf 7305676339897124077576) (lf 172627486720026) (lf 172627486720026)) (lf 15168258218) (lf 126452897726504)) (node (node (lf 46732801122309) (lf 9371864823832450269238) (lf 46732801122309) (lf 46732801122309)) (node (lf 954875284410613892) (lf 891813891356016662) (lf 954875284410613892) (lf 954875284410613892)) (lf 17114783927) (lf 83569594925080)) (node (node (lf 87650737709102135901454371) (lf 1035951066443415624) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1728707) (lf 999907981276201030) (lf 1728707) (lf 1728707)) (lf 3277083) (lf 100059182432296)) (node (node (lf 103915460059277) (lf 1103478674856214536) (lf 103915460059277) (lf 103915460059277)) (lf 69825498701915) (lf 3440993) (lf 981879282806980652))) (node (node (node (lf 4899282953) (lf 981896874993221684) (lf 4899282953) (lf 4899282953)) (node (lf 140200551833775) (lf 7305793433487435923464) (lf 140200551833775) (lf 140200551833775)) (lf 17114718415) (lf 112159514787892)) (node (node (lf 12282175639) (lf 981890277923422272) (lf 12282175639) (lf 12282175639)) (node (lf 13758980291) (lf 101166881308704) (lf 13758980291) (lf 13758980291)) (lf 2007261) (lf 83569595023384)) (node (node (lf 55528894341157) (lf 8486484170782192386124) (lf 55528894341157) (lf 55528894341157)) (lf 14295802005) (lf 3375413) (lf 1144014369366392872)) (node (node (lf 16040452263) (lf 134702926594110) (lf 16040452263) (lf 16040452263)) (lf 17114587343) (lf 3391859) (lf 8043645201829859950636))) (node (node (node (lf 1302667) (lf 1144034160575987764) (lf 1302667) (lf 1302667)) (node (lf 869299194305118384) (lf 828755799320117260) (lf 869299194305118384) (lf 869299194305118384)) (lf 811059) (lf 1144019867529101376)) (node (node (lf 828746454143238280) (lf 9371900858127027437632) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 121510062301325) (lf 828755800930730020) (lf 121510062301325) (lf 121510062301325)) (lf 1153061708313116862) (lf 83569595187224)) (node (node (lf 1035927981531652230) (lf 9371927890719907987540) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15101239449) (lf 3375425) (lf 136347495497768)) (node (node (lf 100067571941522) (lf 7305577260705321746440) (lf 100067571941522) (lf 100067571941522)) (lf 15101305041) (lf 3441021) (lf 8265060173910305767468)))) (node (node (node (node (lf 1335435) (lf 1144008871808630828) (lf 1335435) (lf 1335435)) (node (lf 106115288719513) (lf 6493992579054663139336) (lf 106115288719513) (lf 106115288719513)) (lf 13208400242012121219110) (lf 1035911486239457304)) (node (node (lf 1543675923) (lf 954863182198407222) (lf 1543675923) (lf 1543675923)) (node (lf 46734143692867) (lf 936849887495585812) (lf 46734143692867) (lf 46734143692867)) (lf 2023543) (lf 119856096378970)) (node (node (lf 12819095707) (lf 981901273039798344) (lf 12819095707) (lf 12819095707)) (node (lf 15101206733) (lf 891813893100847152) (lf 15101206733) (lf 15101206733)) (lf 3195157) (lf 9372062965723380514840)) (node (node (lf 24741897609229) (lf 9372063002007264231514) (lf 24741897609229) (lf 24741897609229)) (lf 6241820749) (lf 3490133) (lf 1035951066443415592))) (node (node (node (lf 11074117765) (lf 105559827677236) (lf 11074117765) (lf 11074117765)) (node (lf 1581245) (lf 7453277314084833198088) (lf 1581245) (lf 1581245)) (lf 1957999) (lf 819749699509993516)) (node (node (lf 10268876933) (lf 9371900852629469298742) (lf 10268876933) (lf 10268876933)) (node (lf 1035941177349128326) (lf 101165404782618) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2039929) (lf 774702702281457688)) (node (node (lf 15235063971) (lf 136347495727176) (lf 15235063971) (lf 15235063971)) (node (lf 1744981) (lf 7305793463174249873470) (lf 1744981) (lf 1744981)) (lf 3408169) (lf 116553870114856)) (node (node (lf 846773498580123812) (lf 1103496267042521096) (lf 846773498580123812) (lf 846773498580123812)) (lf 140202833862875) (lf 3391845) (lf 1144008871808237612))) (node (node (node (lf 10201669766) (lf 1117004865827602484) (lf 10201669766) (lf 10201669766)) (node (lf 1144019871287656606) (lf 7453376393276635529224) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 17248936145) (lf 9328951348)) (node (node (lf 1253401) (lf 1144019866924679232) (lf 1253401) (lf 1253401)) (node (lf 14698504387) (lf 104465953177632) (lf 14698504387) (lf 14698504387)) (lf 2089087) (lf 819738699897421848)) (node (node (lf 94569074278532) (lf 9150593979034708475980) (lf 94569074278532) (lf 94569074278532)) (lf 1827015) (lf 3506485) (lf 981890277923356712)) (node (node (lf 4362477613) (lf 134706147819630) (lf 4362477613) (lf 4362477613)) (lf 53332690051105) (lf 3375481) (lf 9150449846254446313516))) (node (node (node (lf 1433735) (lf 1144037459110920244) (lf 1433735) (lf 1433735)) (node (lf 1153027620231119024) (lf 7305586274501646270484) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 2007267) (lf 119855827861576)) (node (node (lf 14698143899) (lf 9150566950839874437184) (lf 14698143899) (lf 14698143899)) (node (lf 990904631520952460) (lf 891813892295540772) (lf 990904631520952460) (lf 990904631520952460)) (lf 17249067233) (lf 8043699234030272217112)) (node (node (lf 26940786663433) (lf 9371954912317672259668) (lf 26940786663433) (lf 26940786663433)) (lf 1794139) (lf 3522881) (lf 1008918473160097832)) (node (node (lf 1387172460461588500) (lf 828744803935240200) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 6913040483) (lf 3359103) (lf 8043735273822407524396)))) (node (node (node (node (lf 1597603) (lf 100060390408244) (lf 1597603) (lf 1597603)) (node (lf 105565532897432) (lf 7674584199774221926408) (lf 105565532897432) (lf 105565532897432)) (lf 9076870067985174806694) (lf 94567328481320)) (node (node (lf 10403094675) (lf 1035927976699035702) (lf 10403094675) (lf 10403094675)) (node (lf 55531042086981) (lf 8191237155624174780436) (lf 55531042086981) (lf 55531042086981)) (lf 8523800679) (lf 774702701744554008)) (node (node (lf 999903581552459926) (lf 1117009263874179144) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5704933443) (lf 891817192172601406) (lf 5704933443) (lf 5704933443)) (lf 3227927) (lf 94562832187432)) (node (node (lf 11068532859376786292772) (lf 9150621011627589025888) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1810651) (lf 3440987) (lf 139646433263656))) (node (node (node (lf 13221798021) (lf 116553870278708) (lf 13221798021) (lf 13221798021)) (node (lf 8523358271) (lf 891813890416492552) (lf 8523358271) (lf 8523358271)) (lf 1958095) (lf 981879286095626284)) (node (node (lf 1237015) (lf 1035927976699265078) (lf 1237015) (lf 1237015)) (node (lf 44535120437257) (lf 792723697592205344) (lf 44535120437257) (lf 44535120437257)) (lf 25233924212) (lf 9150359763266782461976)) (node (node (lf 12013887651) (lf 1144050653250650184) (lf 12013887651) (lf 12013887651)) (lf 12544308438262509879316) (lf 3195179) (lf 136347495333928)) (node (node (lf 11879702699) (lf 134701985955872) (lf 11879702699) (lf 11879702699)) (lf 15101321375) (lf 3539301) (lf 7822239236948668891180))) (node (node (node (lf 1663115) (lf 116554944118836) (lf 1663115) (lf 1663115)) (node (lf 1581121) (lf 6493920523659648335884) (lf 1581121) (lf 1581121)) (lf 2105521) (lf 100064618414134)) (node (node (lf 18143619751945) (lf 918839883811356736) (lf 18143619751945) (lf 18143619751945)) (node (lf 59928820162635) (lf 114361557975072) (lf 59928820162635) (lf 59928820162635)) (lf 1720444884563509310) (lf 864774696171208728)) (node (node (lf 1368103) (lf 1144026463994675276) (lf 1368103) (lf 1368103)) (lf 1108007568218308758) (lf 3424567) (lf 1116998268757737512)) (node (node (lf 12953460909) (lf 630578716770140168) (lf 12953460909) (lf 12953460909)) (lf 12986944728738600452128) (lf 3473785) (lf 981879282807144492))) (node (node (node (lf 1695919) (lf 1144040757645852724) (lf 1695919) (lf 1695919)) (node (lf 5033730115) (lf 7674584206371291693076) (lf 5033730115) (lf 5033730115)) (lf 2023635) (lf 126452897726536)) (node (node (lf 10403094669) (lf 9371954901322555981888) (lf 10403094669) (lf 10403094669)) (node (lf 14966989007) (lf 7674728330355460833316) (lf 14966989007) (lf 14966989007)) (lf 17249018049) (lf 954846690597830680)) (node (node (lf 1333091880732508168) (lf 9150621005030519259220) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 12765561280206010400794) (lf 3260743) (lf 981901273039798312)) (node (node (lf 11437512784544503578646) (lf 693629111553441800) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1859779) (lf 3506559) (lf 9150539918246993887276))))))
set_option maxRecDepth 524288 in
private def p23493 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xab261ac26b09a930ce25684f7077a13b222cc45909a930c622784e8985f10f42164c2d80fe0c62615c4f909d530a608e8252984f0e9c26a4c25898a0dd2231c46309a9308e0e18b6d823a3012299c11d16d9054609481850a660542610c3f9085d307e21f8080983b08e40dd45d38ba60ab260dc39709912db60e88b6c980f079c1164b8b97a604f411645f9803e0562290c1f10aa215c41304001818a148400045f5820e04142f9451f803e0aaa28dc0c50a3e03ca28ac0b10a3614522f7c5ef04a517ce22e84d48be304d40ad45ef83a213a22f6c4ad09d1179e04d80c48bbb2dc420745d5899215dc13145d385120a1c244454189ee12b41de84e88a37146c06245338a6615022e8c5eb0b620f6a2e5c4b50429082e105848104250c8624e8b8a85430c8415040538086014a2e4c049180d171e01d8152881b1234206440f891a103a0fac49103e907ce24881f283ef12440fb4341891e0d021a2c48f06890d0e2478342867f123c19f41f1892207c219ec48f06791046246841088131234204440b891a102a2dcc5dd0ba1157e2ee855e8a4f177429345b38bba16e22c5c5ed0ba515e62f6858a8a8f17b42a345338baa14ca28cc5d50a3115de2bc85768ad715e42b545598af215622a6c5790a9914f62bc853c8b6316cc2d845a18b6616822cbc5b30b2d16162d985848b87172c2e1458d8b9616322c1c5cb0b0516ee2e585ba8a1717e4285412f8bf204ba2e0c5f90b8115b62b685c88b5315b42d445a78b4e171a284c5e70a1113262fa84c88bd717cc26445d38bd613222e6c5f1099114c62f784c888e7174c239450b8b9a11ca097c531025d000628580008a1314240004c198136030a016c02d16ed2fae0238bea97a712445e9432380ba0c8a16cc05f05b101b602c806c82d3011c0b44171808e05c20b6c04702d905ae023816a82df011c0b7418d80ba06325a9c05d16a50ade02482b681ab011406a4351892a0d4260bc03116c52d060238b40982b0ffc010454b8b96152a609c235036d042e22884d48213042c269810898230f4c607c32d0711150e21e852f89ea13ba13bc5430a5d09be13b84cd04dd303604b80d90185302e02d81191809032e06580a698130bfc2324c0785fa0202602c2ff010115f62be85878bce161a601c08100b2043a2e7c5ed0b9e11ca600c06b0375147e28f852c97ff05540ac8bfd826606e22c0c56d0b0106b601b81ad0266054a5fdc1df03712fe60e182589743122c5d0453b8a76177a5fbc1d504c92e3e01d8037022514e65c7853897eb08fc13045c58bf615962f685648a8717142a14bf3807604c40ef815297e313141144bef8bb615ca5f6c23f17812fae0e08168897712ec5f4c4c90bb217b42f5453b8b9614ec0bd4be78aaa2f962e5853a97c700b40894be181d609ca25ec48b0979143e287859697bf17ec2cec5ed0b392e5628f85408ac72e542b145db8bba176a5eec48b093212f625e831d071e176419f85918bda16425edc49103ce07ca5ecc1e7045d2f5e1308b9d973a158a5eac31708c92f4e0f381f097a3045c12e4bcf83d2090c11745f78bf217dc5d54b8b8916079c5c54bcd86160f4a5e5c0eb02192f2608b810c978312445e04bc7806e043a5e0c1e717812f160188b7680af010c02b4bc3823a020202ac043005e01525e0c1f1027a08ba5dbc5f90ac514fe03e825c8a6b2edc26f45138a2617dc26f41678256059c0c285350bce14fa0b3c12b02cd179602f82fb0101147e2ea851e8a37179428d4053805a014a295c1cd0421145e2f3852a82bb179c28b415582aa00240ae40fd80b6028407e4bbf808e0734098816a977b12645d384dc977700cc5b14bb989ba2ede2fb85130bd317a4264425780b603f212ac25700f609525d8c07d04b1158627a844309d514462888560971708bc5d88562827b2e2c2b1413b827604f4244450f8a1e17825dacb99174f17dc2898ba69767125426a4bb18a26175c25e4baf819e08425d6c49b09712eae24c84de97032e042b14ba98bb215462f685508a1b176c286857304c12e9e2eb84b8974b074c1304ba38b62143c2ba82629743126425e4b9f826a00825cec5130add2e6e01b81569733128426f4b978246098a5cac5130ade098a5c9c56f0ab717e42ad4b9187b616442f685ac8aa7154c1318b8f8a1a15ca5c6c5f7171717e42a74b89875213525c3c1f316df13245b78552970b0e7426a45d18ba211ca2c9c5dd0b252e0e25284ea8a53143c294459b8bf2166a5c0c5f90bad2dfe286855f03fd2df62ee855296b30774040457b88ee2d62283c23709a90c8e0e4818c85430c7419182a1000215ec2f2850696f70e7416882f296f30f6c2ed85dd0b5d2dde021805496cf0a2c5b34b7589f22dce11a84d48aff15fc290c5c50a412dc626485b916df17742f74135826a04dc2444b6d861602025b5c3a305e90f7e1d783de96d30e8c17c4b6780be0c0c16c43ed87da0f9c26a4b6580920a0c15b4b638086014a5b0c4c904c217ac2f6857096bf0eac5aec23909a92d6e23c8b59846e2d5e1d584d496ab0dec264859b0bf217a25a9c13903192d4624584bb08162d3e2ec85b78bda16da5a6c3a309a92d2e1c6837c969317e42fb44bf891612fa5a3c48b168b127425e432b86520cac0104b4383d208f41164b418272071c0b84b3f82ca05ea25cc48b0971) (q (ReplayFast.packedGroup 6 0x1882317c049008a010c5578a3f01ba2b6a310c36b0092011c02180130006004415681590c422cb45848a43164a2be415d81750c4518860018011094a056421084f30926010c2298461170613a41a9862f04921884565862b143205cc5184acb808e010c5118b0302f22baa317c07906320044007862f03de15ec244462f80ee01d412946218c42180a315c17702ea2bc2310c01300060ab402480470c52188c313862b0c5e188414e812315ce2b2c20a8ae2962f05dc58b4cf7800600440ac4ced808e0114124820a99bb134466e403380662dda184c309056d169e27a8c308b1312bc2754439858e10e42d385888adb0cbc14984888a370e7416581fa8137026c06c851a8a8b06142a2856d087133a60918ce397de12fa66fc0f1045d30f62ec85b70811110e22184ab09d130861928b73896a1222537c43114dd0d062828b7285630a74158834108da11c42078cf103e50ac62ca85990b7615641584c0388d211ac6744b45874a0fca598c4af0492337a594c32d070632341af4a6f8536102234ac46d0672103a347c2d105ed1a361c683af06f5194611c806b0371193e02f805d184118f65948a4705762cc2319c49119c115862df853d02f5018e5fd800c803314c45be81f0801b003431e86510032066c347864700b2001400b869b0cb6056c0a7806314d5066e1d3864e8033006402f805903361902157c4ab0ac1066e02f805d08a610b200cc00d0c7a194400c4157833629ba00cc6330d1e1a543238019000a005c34d82af02ae0a7c0a48af48d0f0524208463d846e194427f807100de017c02e842d19ae115412e82708c6b32ac1ee400d8c6a18f4006466587461a32006cccf0cca1984006447388e6199e2cb833c8cc7016400a800500b602f4088463d8c6a18f4330c3a90c9f08dc67d463d801a18f2320c3ab05e900360f4848b00e601c4037800d00b2016c11b810f0212300c1c5839f0152193c0f98559099210d4343463d8916016402d8667046e18f433083930bd6165c0878109073e02a4331463d846e016402d8c3c8c6f10dc26e46358c6e18d4320863c8d130e643444641893a08dc6678cf70c8118d631b83a90916016402d8237022202a45a286350d3317642a88bda8ca3338c34c865117f633b267dc49518c933e665f81f299db18dc24e8237199e33b4320863d19ef0e4c25c85d90b22016402d810f02120e7c0548cd90c7d33d602c800500ba005c66e4cf380b201740dc4cf18b7615525fdc23517f533be0f281f299db016402d83a9022202e41124ccf846e333a675cb7d17a5194667186510d3133865b78bd298d317642a88bd28d1b017c02c831705e91a2602f805b076e0e1a343c4330d19194611b807300e201bc006805900b60894084810f180602a405c838b073e193c5ed85570ab2165c328868719b21a22328c48b19c1193e245864f0ca2194c21a8c6899c7087411b8c3e99c310d42644cd9863a0cfa331c33f063a198a34cc69919c6338466c864699c3016400b805b031e171c084469980b2016c670864719c60e2c1d483ab073e1a543478699091e33ac67680a9021133b618e8343053e1a6a675c435190933a619f8ce783e633962ac8598987f016400a800500b630fc0844ce3846e016402d810e99c308dc0ddc05900ba06ea66fc4f909d933760ac81ba99b7001400b815899b3134c5fdc05900ba2fea66bc05f00ba30ba5bfc49d19a917f65bf85fc83ff14440ff4cbf8ab232fa66ac1ff0972144628885e28ccf10cc3334cd3875e0df2668c23704e5333e02c805b074a043a666c05900b60422665c5b90bf9332611a81df04f131a618e8c690a61331e642833c998b134c13c4cc3887a1192660c48b097532fe2f184b8997b071c09c816a826307040984cbb8f061dcc14d8764997317a45db822c996f04fc0a08488826304c40b5457d847201b2164c281056615f41644cb5882a0aca659c0870122277a0d3c1bf034e04cc0c645f78bee175a345ccb30ce20a743454cb3853e0a6433d4cb189162fa45a34caf861213a2656c03b017932ae2d885ea99530174653c1c9010132960e182529947029412b4ca189ee13a2646c3031919327e08b81c904a5318e1c98c6307b532765be8572976b090c5da4c9b875601ac0894c998386097264bc3f7081517062e085b4992b16c42ff4c9389fe1352648c3a109a9323e2498c88991b0a2c15b4c8b80d606f2158c1f508de103a153c2a700160ac2644c4fb09a9321e0f2855903e132162cb85ea990716442db8409190311b419e4c7f864e0d4263ec0cf18f712d41af4c79896a083a63bc1e5048207fa63ac2d1188131ce2b38b7d17b531c628084d498df0eb41c24c6d873a0b441c14c4b989616ba635c5970bc212e2634c593067d319e2ec84b898cb140c26a4c638b5a16bc2c885db067e11a425c4c6181760d4262fc30d07b5317619f80a90225316e196838498b3076c0404c57862e0fca62ac447088a02025f7cbef04c5314e11d826298a310f42754c4f83ce08ca626c59f1897176c25c4bd183922f42601c3ab046e300a624c39d0711311e01d8158988b0fe42144c43874a044a0fdc3c5065a0e0a061c1fb01853106196839907660e0a60ac40118290a3e0d984d4851b0a3c146848885fb0bf415b4c3f817a30f61d4810e987716e42cf837a98730c741bd4c37869e) (ReplayFast.packedGroup 6 0x9b461a49db808627c417689db0086118404389e88a4f27bc15e852693df01245428a8315420124021808f13dd2a0e54189b8950f143c25f4a8593722a0c0218049151227ba52dc55903ed26e668789b9069e010c4f5808d08c22a1a4dcc0490086343c1a789eb15260af454b46938026000c57346318866053c0fb861d99e210422fbc5f71741171e1d182a8832f065c51543eb8026000c24a82ac86230c4430e80430b8e0fac1f483ef148a010c4dc8d05098a18c21f5c5c70c3a010c55a83eb14b6291415c80eb150a294a1f5c61d0622171c55a804307ca0fac34982b9158603ac61bc09314152b0e0218ac3150a28f2561cb0709aa13145614b07801e000c24a80bc8d27171c021861d0622184c52146858d161a1414d8692956b171c1888ab50c392b8e1c78cd8956b010c0248a3f0c2703ac26045c786221874309836105760afc14a8049156a0fa42e38b2e956b0124007800314fe34a2309c3110c3a012400980030c260fa455a80eb06de0ab45528b24956b187418884c186c21302551ccbf17b52a7e56f82bd15b52a2e57182bd15c92a161a784c095070d3c2e34a81869e29fe07580bc8c270d846878b270b8f03ac26043118c3a004c0018c37062218745408613008e010c53f8a23147a0ae45218461146218a40b985c694ff084c30e80eb14fe0dd2309c013000630dc15d82bd0092011c31480510c2603ac6948b0708c2318a540c61d1502084c024804306ea03ac6918a3e95032a04188836515092a0630e834d092a084c0248043147e03ac55a4a7f869a125455a4a778bb21544677461d8c3a29fc024804313de0c445428a7f00922a0455083651a1e27b230eca7f0092010c4f78a8115420afc4f6861d06de343a30ec043009227bc0228a77154629ec06e8a93098a18641b0860f077a0ecc30e861117420e3c2ec859106892a060248a7f15460fa41888a7f008601244f780471506118454f8a8a94ff345c15d8311150229fc4dd8606953f05dc3144a7f857a29fa542c61300a218a253fca7f008e2a140ba86289503345c15d82bd06c22a046878a9e95030d841f48a809a2f010c68b804319ef33dc4f34d1793ce024c4f845278086024c4f344398972142c2eb431180860f5418884390a4e279c02189f119ef010c230809113d12c3e04289da8a4f0f542934b0d869a2ad66828228956715545f2817c8b8f33dc50c452788720c4410985c700860f842d785db0a4e038c55980eb14152ace25f86188c6303ac11445c78872171c1098461156603ac1ba8495069a18c42f94ab3808602445184631820a08dc1148043010a278a301c4bf058616142f045c780860c4452189b7042603ac1ba834d012228e4135c45f09aa09ac11444398622084c0238045087218c468b80eb06ea0d342e38ab5057634bc5878b0d0c062aca587c49504262c3a697c2131a2e2b94568c461011a2b4255ac21301d60dd41a68ab500922ba410980eb06ea0d3424a804908c217cc5698105010e299a55ac49504262ad4587c5f3158708dc1144ab58092011c0228b0f156a180e0ba80dd0c05171e3188213087203ac1ba834d092a004456182bb0b8e01240458ac4958718c410984391a2e34bc0458ac29a5f18c4109843901d60dd41a68495042600442e3c5c71a5b08a4695c23518c92a661fb8408952b15440fb4631862218c40248aa1151311840468a8a8c630c4415d89bb0c0e18c453fccf714fd18c60238a85042605d431884bf0bc216c404583e09503343c54e49bb8026000c24a82ad1375181e03c831908a6181c317c461011a2a22303c2e305d617cc11c8077002206342164439862201e402480470c0e2a5c5498a8106320aec16d8a9105c6114c54a84391531181e10980450c0e035c31782bb06ea0d3c313caad01ba2b62303c2130c4e181a694cb2d1a4f0aec59246278622004c00183651a460aec31382ad1649189e15d80470c4e11846878d25960e318e0bb8b148c4f0c44109863118c6189a691c0491a43022c56d4d11873a344268fc49909b534761fc841e9a370b4421446078c3212fc2ec855117b6181a68cc06b05f1345e075834f06e9345625f85d71692344e11f8baa8873105414084389a2301d400782569a1f004c00182ac9a1b1764685c55103e134260a58bd28d331a6425f4d07829e10cc2084d058a06141a67fcaa5147d2a6e1c983dc842713141b18213001e000c1b580bc8d0f10cc343421399fe0dac54d82130092004c001860d057a0afc1568b2299ff2a6c022804319fe340e077860c99ff2a6c021801300060dac30782ad19fe185254dc00f0006035c2628363017a185a4f6c04913da0af415f8a9a93db012402189ef057227b230bc0450086185a680c38d0a6933fe14e8a3c954b0af415f8b2294f302b41a2452183ca148253accf103e1084e02280430426035c1b184c50982185e2d5861713d60114021862181b227da30bc0450b56182e0218a0a8b5716ac06e80df14e916ae53c80db1549130600780030179084e30b84c1098a188402380450026000c1b583630c261874306860f093e0e4c1ed85ab1692137c11d82130c16180c30a82ad02ca0a74583461786d6108430b4cfd84822e641308cfb8aee180264dc23919352c2633c860d024619aa310c4c50c412b9e1d483ab05512b2e1cf84d4955f33945ed462186c6))) (q (ReplayFast.packedGroup 6 0x1d404b80c506c2148c1b3860f0b5218641d8826d097d0226009807502a616040218003011203641a683eb07e20fbc4d684611412135431d804319650fae0a98013011203644ed4089802601d42c0815301120d3661280a9069509f61d48350811301d404483670c31022603a801302a6025c13f83610c1e12fc2ec859101120ae418883d5008618441d9862f14a5022603a84bf0bbe160c1b0860f05860a7430a401380ea16040a982950112131400980d90c32180c04580138026000c1568581098a01d40a9808904fa0a541a6860705850d360a9802506c2054c2c08075011209f426282a886230e3c18e833c8553025c1ba83370a2909f602180db142a065c23089b284db17641c7831d1369099e5d384da8113024c13f82bd07d61604021808913be0aa41368095141101d603a83651a1d06b628684be818732ac1f140758d2609f42bf8075018606b403c826706310a0623c847506bd06b6061836f035a1a14133c2e70086024404289e0835b010c0d640c38086000c4d68a09018632cc173857c818701e41a6831905ca17ca03ac27f0d2609f406b8153008601d41338281018626ba0d6c0911469030e04b8047008600a42968a0514122834061851d196614241888127140e06b4501452d8052025c0238043012228cc51080c30a3a14241888085024e28ac4f081ad142d099e021826680eb1a4c13e804300ea099e5098091146d01d62c0827f0d2615fc13e80d702a601dc03a804300060a0429682671356040c2be82db04a607e44dd851d181a30644ff49bb8b0e0b1a4d5c4d300f2010c17b831906de26ac4d7ca350122283a4d5c4d3135514b6349857f04fa054c03c852d135e0c644dcc3ab05ed26ce6598a08935f0fbc1f8836f09aa010c4d989ab85ee1a12296c043137226ac03c8043063226ec04889af0a5926ee02189ad0a5926e6054807913720c64177810c9373010c4d5c34d0c1726b404889ae8aff09fc349804304fa182c04889da856713d4274427d80861a4c23089db04fa024c528427d84fe010c349815308c211544dc89ab082a035c04b827d018a15fc15949b994ba0ae452a49ab808e010c4d58a248d2709fc15d8693011626e40cb8ad093731a4c230808b01060234532419787d6065a349c27f0b021a4c04582bb057a190c4dc808314d126e6136808d15a91a4e13f82bb0092022c3498a8a936b164419e464387d6276231ec4f509a918962d885748b03054c05486170c4a010c2c08c37148516063128643136a148c2c0827f008628f413e8047144601242298cb50c7926d6021862502a601142fa89f68c87010c31289b1032e18a64f180851415065e03c800305da0c642be8501032e1352312c08b011a2b3c230808b00922a7a178c01300060aaa154c01300060bc415445f5812e03121a5c3a9051d09fe13f8049008e0d2c56d8acd0bea2b4c32189b9136a06c456281750092270c03c826d0c4a0e9418c8629061e2ba24dac049138626d24dcc0491386000c03689b5875609b2321c0490106299a2fac08d04fd0d2e045827e85530d2c15445c7873a0bd2296cd110be51466267811289830bbc2f9434d87de190a13fc0490086000c4da8a1104fe024c52c83ef010a279431d864284ff010c024804513f6054c508809701b2031428e827f0126296213fc0790632010c024804513f6284404b8047144e02a403b8011193602144f282ed05ce293c52b802904fe0c440c68a2e862304ac28441b58a3214b20cbc01300060e842e34153862213040a98197036a0eb402189bb19ed0d261d3828f864a0d420dac1970982010c4d889eb08c228c404385f513c5065e260828f0092010c0cb8a3f147a0ae45214197851e13040da819701d613141a68311075a0124022815306ea0d244dc49db8092010c5078a15057228424d5c2b91451182e51a82b91471054e26081530c16010c4f3819713b5182e0a984c10c15054e260828f0092010c0a989b113d628fc51e82b914860fbc04289e3020a190e1f884d482a70e940a94613808a010c4fc82b913f9054e188828f0982065c0a984d507e2184c0dac04313da27c20cbc043001e000c24a8a7f1355054e0cb815309a2010c4ed8b0e82a7000c00881b502a5065e1d684d3099a0fcc00181970c770c5c2be419789a613341f9809108c201dc0218011146a285c4f082390c7606340cb463b86c218ec14e864289831304045804914f62b6c4e189da93d30eac1a849bb81d626ea1a6c34d074a0dd24edc4c501d6003c0018b0d0179181e2c186190bbe12fa260c2bd05760a3c02484c11a521184293c08d1629130614782bb057a130407583690c0d1306188828f05760af429383ad13b60c5c2608a9c93b7181c4ddcb0700920114262837506920d344dcc35f1a0a12d411146079376181c54e462f818a0ec42d485228a4f0af415d828f00f20124317852701d60da418c8d288c5f18bc54e4527857a0aec147852701162b92293c07909820c62147c01300060a3c15483650006004c14789b9098a0aa41a38311075a0124022835f096a0892147c9b9001e000c540852713b6010c147831713e10a3e4dc852713b60e8c1f589e9010627bc176828e93df023452f49e984da11840418a6093b7149c4dc83eb052a276c303808314c20bc4136828f811a2a32136c07704da078422f828e84db) (q (ReplayFast.packedGroup 6 0x296a6d1c295081d36861c98c62971b18445c68ac49b3f0e4c1c689689b3b0e4c1c689169b370e4c1c6885a9b3305243504d97853a0c426cacb971b2732740f9441782ca105a00cc14f003136462cf8b4a98a7048c6294d8f828e1daa6c6c14f0561362e14e883c9b13048c35e4d878f9e05243ab4d85806a02f26c1c1e519cd36060568b829aff01f418c45238396148a6bec48b13552b960918ae5099135ee19784888c6b048c31a4b9185320c3c5c883108b3f167c2c983109af300e40884ce7815a339c57140c3861e030a6bbc39f191d35d614c8ad49ae70eac6474d71872a0e4c4264d6f8b1617ec2704d6d861a0eb41ed4d6b81e204326b4c0ad15c5259e1d684ec9297252c4b34d6785320c3c19e82e10b1a1652635c49d18d535961d6844298d731ac1884d6385320c425bccb790971358605686f096970c745a545cb819e172a4b3c967072a0e344a0496792860e444b34d0388d22b5225dc4c90ab207c423584ba99a70c7466946178c2e004c6814d5f83ca12740fe498987260e3c4c44d5d893621fa6adc1d504c135661c9838f11e1355e02980ee8c1b004c3064d55871a25b26a9c499093a126c4634d51872a0e344274a7f864a29fa5c3c491170d353e1ca838d0ded353624c8cf894af0c6c2388a569a97051c0f849df8152277a6a4c4351355295e52b83509a8f03c41bf4d45828e2b1254ac49d15292b462798ad09a872e845a8cb510bb211bc6854d4188d629d269fc49908623302509ca13097d34f66788c969a7710cc0444d39829e201a69bc395071a253269ac14f02961c9a699cd3307220e344ab4d3393120e544a84d3189660ff42444d2f931e0e344cd4d29829e052c3954d2390a20e444334d198bb62eb2071c05101c5345e1d38067054a0be2688c48b1055262e2818b4492a7262c1c6839512a5262e4ac83911315343e18783da9a1b25541c8898499ef053c3924ce5815233ba664c1470f29331e1b28710997f26741ca895e996b0e6c1938cb3807e00ec1a84ab589222ad2655c1d516c1324e4b887f90b021e02643cb7d15893216458838d1165318e3fb838d0ff13186248858a8a1b143425c4c5d829e09042904c4d8866162a333c6670b791c760a7814b0e39312e1c78397129930f61c78397109d30de056833e986b10c414f8ad498570a7419e4c258b6615ca610c03f0559306618e8ad48873079421c4c0d853e320a5f4c38f0726219a4a5c38f072e0e4c4a54bd7871e0e4c4c54bb5815a26ca5d4ca75192d2e9e2488018974b051c3c14b8399ce0d125a9c14b0e592cf60048bea963712a410c820c961f10cc0a78b0d87ee126c5a84ae983ca128c2854ae784762e92061c12301852b962bb8bf695ab123c6634ad3829e2a265448b4695a312942744acf861a10dc2324acd829e2b160f281f094b7296c2644ac38a6216cc0624ab5990e1322554c1d3036d26ce60189b2954f0cb463d4aa185f60c1c2324a9d8296325a4d7c43101110d0e4d78342952b124425d4a8d990a0d12545cb7108152a260f28d0c950b12c42444a8388d2137a540cc4b07b929fe256848894f70e9c1528c6094ef08d44f84a698916123443c4a67847a27924ddc4f31375299600986808cd7004c3354a638482279232cc48b09221962312c62504c929860788c4e94bf007400580bc94bb006c12b4a5981e2043a52bc0a903e5295605681f2897b02b425e4a4f949e12fa529c4a104821372528c0a901e20442527c3ab0bb2164462e4a3998b2119251bc4f909d128d6258841e827b04f46034a33847e2e845c08c06945f165c2de4a2b97b62ea45d04a29971a13724d9c4b90bb215442c889b2944f11c419f4a259a1a12fa510c5d9097d285e6428342942b13145054a13952a1762508c31d0d19283e18e868d09323132506c3310911281e050835e93ff320c2ec49fd81a20cc405349fb801605624fac50107e527ce23a84d493e3124c64949ef97ae301a03bc077004127b601f82f893cf29dc5a349e597de2d1a4f1c48b091e218a4f0c1df04fd277e0a281f693bb085c10549db802619324ecc34519ca07da4e1c0130ce926ee25284ec936b04cc0ac49b3867e26be23881f29357126425d482b97d212fa349c499093a20aa347c4b1196d190e2508bb48c7700fc155462f873a1a3a30cc49518410f7e1c683de8c2b0eac68c46138a063322308c241173116a627c85a8888713d4221460f89e62e0a303c1c716a5180e18581cb0101068e0a781a28b5309242c44581829210cc64b457f838205ba2bec149086605f464b85b70a6d14b600d800702b1148e2568c2a8a2b121c10844db8616047427383d287e30f1c62d43ef89ee13b21f5c29f053a1d8a1f2c97f053e25821a6c32707090aa61fe802084cf1264133427f8a061192136c3ff059e10a2135c3a5047231c20cbc23702a713e413940c588621022044c49b07ee30f425c407587ee10e2012c3ab0225004e009827f008a010c01282950576184c4f98461012227d2012c0450086004c13f802513e627e404989fd032e02144ee4025808a0af4012808b15510096022808b154e065c0418a62802700942c0827f01120aec15e801304da13143218075011a031458d8b3d07ca09aa012c581011213140a980db004a01d4154426d811209fc15d801301162b42062c3d502a6022406d827f0576) (ReplayFast.packedGroup 6 0xe6c1f843fb96a2119c1fd4b5196a212e221cc4910871056e01f815a9997123466084671515169666584de8a2f0c1416c43b1876203cc28b85a4887f2a8421f842884df091c1374dc185ae0e0a6d4c23503be3702695c03f1c6517f625085fd173133ee09d816c96db010c5b64099813203ca0a0c18d028210a21f4c3e91c2533b610b8cec92cf34ac2b8465d887a10aa1a6c39b0699125e11d8966874f0e4c4d942678c2233ec712407984ce01e4335865d0cf2004c24b83a71b51125e1cf849713b612e42ec85650cba0eb423f838501e23a1c11e8bd89d0f004c25a865e9b5312b43414cdf83d2337a337c5e30aee17842d8812507c219a604a82648cbb01e425a84ad0cd21974321866e8cd312d42568da9047a08fc3344da9802617dc3414d49858a10a2695c56517b12776023804513b919660f481fc869303c45e742f18752141a03cc07904cf129c53240798962004c33f84b51b52276c00984970cbe07941788079069202a467c40799b52129c256865900261a0c33c847500f20c6433883951a9218e411a850313c2135421b839b04ce0e9e1d7867685e311d4178829500260e9c33d8089086634ac31c4a8187262a026d4c4a714ca276c25a80130cbe125c25c85d90026129c32c84b103ca3a1c7448e8b0cea0c746d4867a9d17004c33b4e89846e11d41cf8c649d0f004c33f4e85895a0124022832d078e0d7a52bc55103ce142c2c5838b14ad3a0e5118415147d10662e084189d0307a411e81fc9cff05140c181b68cf3004c33c45f581b217d24dcc06b137130f61cc8c3c9bc70e7c6f14a69892229a203ac48d00e931362468c4c992b0f6c64a84de951b123c5464e7d891a162a0ecc1d9010139de1d28e771cf713dc1de83f29cf30e442984e7788a6150273ac3c307e52fbe5f784b89ce70f042d34e71849a092c0404d939b263892737c3af173139b62158607083d39ae02c805f05ed39a602d805f0711399e0688210941b38545064e65890e31e26a8c1e7047e154a691cd511a4537be1cf8dee98330e3c60c407780e201da621c2371885398e08e82589bdf37bc1c481fb02320202730c2fb0631027e089810f013e32b2484c1ed04ad23264648908960b2c140ba8a3a9af712d46bd40cb8166032a508c85d0622219a2cfc59f142128a611f8a2917a506fe22081bf08c9397e220842a987b0ecc62d4621987a216c1c8884c8b5716ac505862113d539760f38e4296d30c5c5b44e5b86221f3a711c1471c4539660c882609caf10ec2154e5588d6137a729cbd31ca3064460344e1886e0eb42704e4f8176044a726c183180d38ae0c18e2a9c9708fc7114e49899a044a723c23f1ab52c465888975072a251a588c393072e255a577c0b70081055e588815715dd297652e818c9c1338244bb839712b138ce02f8e329c8b0e4c3c44e43847e08ba720c7cd07261f4271fc39307c538f61c9839511b138ee03881e0841b08342e582289bc703e46f14b73865a2dca608cc11070d071603f81e0837f06fc0e2842a9c7306fc0c64e3780f60782050c1150142035271ac11704ad38ce14280209c63077c0de4e2f8aca301a716c29105b1154e2a981f09bfb137c5cc8dfc9c5710dc21549e38922278a714c55917a5389e07a810c98ef128463b48c9847a2322712c23f04c5388e6ad8c9d17a52a7e54f8a0a9c4303dc1c24e1f802618ac31141ff893207fc5d04e1d896638542444891847e22423b0c74f047a1d82061c39501852c0e121823f0e8518ae5818a190c562baa70dc499174217642a8823f14662f4c0c8850c9c33051c5e94dab847e23b25ebcdab17ad283625a8a0c9c2f10bc220818c9c2b07ac70a4e07865a37ba581ce07160538560f680209c270bfc18c4e118026188a707c1cf02d53836234833c9c17048c1ca8e0a9123090c4484e0b861e0f8a704c393072a2522703c17902e6288a702c30f0585380e11f8ce89c0312d419881ed091137fe1d68266975f12d45d7464180d619026fec49f118937ee11f8bbc9bf308fc1164b03960618ac5184df7807a02f26fac243110d37ce1cf80f7071131ee0698c7a9be323dc1d788fc9bdf0e7c1c1413d97a608fc09e4ded98d22e826f5c0d3023d37a60f38a249bcf31a425c4de5874a31c26f1c3350709357625c8ba11ab9378611e85209bbf0e941a04ddd8c3a07c26edc0130c71376638483910df5375e114820a9bab20640a7887c9aa7354c25c4dd38386096a6e8c24104c1373e1d28c8e9b9b37341c78391128d37364b6839712a127d61d689f49b970a743434dc985361a1a6e3c3c109dd371627b8c5509d1370e1d685129b83140c13a4dbf871e22e26a0c50316b209e200cc48d00310fee6a0840a85530fec15449ab891a26aa6d1c4331b4512ee24684ba935710cc4d54dbd87261dfa6a1c4990866053c6a14da3891a053c29885b316fa07dc0f880a908de368c1a84dbb858a0dea6dcc1e5094216e26dbc1d3033d334e2a3857097bf0e4c1d78cd317be2e626dac3af0e1120ae1c9848d105536ce27a84ec8977053c25d4db189ea13aa6d7c4f50b1110e624e843897af2f5c4bb4dad80ce009252ac1e514a92d4e0a78b5299ef052c67b4c87829e321a6d5c393071a25ba2d7c5b30b5d2d4e5a987b69b530fdc2e74da7829e36960ea819e944f02b42988b870b26289a52dc393015a)))) (q (q (ReplayFast.packedGroup 6 0x35d61cb8d749da30fdc20b4ecd898a184a5b8c48d07ee10c45b88a6e9c570fdc5374cb5847e338a648c0f11879315e24a8c908be314041d18c5682b732d42f8403f807e056a707c2a7055a00e45b54a5781120a545d685d914ae175a672ced11475314e6f782d5136e0202514c44918890fb61f684d505de06f2146c48d091e246a0c9c34f032507de766828c83eb1c7c3d481f70f7607940548a290aaa2f9421087e30fca052c0b281f5011a05ea514c7a903ee33943dd41f783ee1f2421087e30fca1c7c11b8f0283ef07dc3f48eff0f52108438f87e30fca052c24f813d1c5628a20fbceff01520dac35c84f309521ea431c81f70fc239cc628865d04a232a20fbc71f09e612a43f1814b03ed083e2548219166216a4124842106b2083c10581eb1c1d07de0fb85510ae23bbc6288c530f913bfe24284830952124c780821b01ca108477f4f01898a3c02781c7a90152052c0fb85550b76325c2188d730fb53c0638f87a90d7201543f1814b009b013450c4eff841e08440e68ed89dfb07340b849e987ee27a2312c3ad0c492e4e5c981fc9df714dc0be4ef98296343a2e7c1e90b9d3bde1e38ee3865a31b2687c4910b9a13242dd85591a1d398e219814f0b6e1544687cec3081518de1fa84670c6e10aa2fecee309063a2a1ebc23f1afa2e842fb85e307ae15dc712409b8bfa17ec30085510aca15dc5ed8e250136390a52dc49114b52f361c98a278922289a5d7cb590a063b8226dcc15085d096626d8258960f0a7c6ee4533872a343a26dc1d1023a139c26d8533046e044c12e8d05008e11ec5838217175d14ce0e884e71cc5136e1cf83a509b50966273811d03a214cc02d82591d1e333c1cf8bcc9bbb079c6ee4cbb9ce203a462a43eb87d632ec3bc4193807a297c156415780c2064c0ab4ef5908a20f4779c29f107d32ee65d83eb05321daa1f5c3eb1975174e01c85d29de3085c1394eef887a16a22f7c5ef09d93bb611e824311ad0bee17d82d8806b043c01a810c9b6308d474b4ac7887a2afe2568db0957b10d4218880487730ee42e44a09803e06340e5826c940b12ac252842294070b446174179940605e45048175158d05e60bc81731409280e55f8a0302ee2af2775c14b1bcd2d362808b4c992314046484ee989222d8260fc441183d27a614f80c4854b0a944f44ee784720432772c11904ad33462828cd085130a242144277955e0d12079ce93179e061413b80f298df2f3c12180f118de17da771c2d1085d3556151827c931326246aa89749dc308dc13a4e498996392276fc0391c653b761668c449db304ec0b54b3d967a2d8a0b3c1730322059a639cc7317b13a366ad8c9d1a95302627a808118aa30242d34e27886610c43fa48c7847e2402447c88f047a231a710c8c3047a240a63cc23f04862232464c23f111d1ee646487b904861f62464c23f047a1f1a448c89111912f8e5a388c2938b090c44549b7879217224d6c3ab05f1189e70a8c788b930e7c71040e989ea3a72066c3ab05e502ce3138a3c811f02cc066808f135903360598461019a023e047849501d2133c2688be316c5076e00582b681d303a474640cd812626da059c4610b91023e24981df011e03340598228819b3b6404589c0811f3b640ef8493019a08a4230808f13a5033606684d1099e389a066ced903b603342e4c08f01162712066c00f002a11d423c85c9180a03341af4ed9800e2d8c76c4edb82961e6276cced908c226da76cc09313593b5e14282ac9c2715fc09c8e5685df0bbc7094e5b88660a7472d4d8d815a10cc6c643d387a601bc0404ed5916e08f44774ed38e621c743ad4ce18b021cca60ec4310fb51896091862507b9056e156801f02b53046004801f05592a161928a8497032d1c5c08b4280e7122c670405980b2017460e406f80e601bc02f805b18213b4656b80dd15552a3e06d8a8e9b27079c6c94ecf80e201bc006825295670ebc52241f5956607d2766c01f003a07ba765c4c71d413b261e385ec9d8f126c3684cdd99ba218a762c2cd0851337614f8856802f005c02e800500b233740064d0b8b6e342c237840c939b10c41fd412d824e04b40f849c7939a11844e34d358e7621c40a487b08bf300fc2fc82ac999334d4664880c9d8711bc0f84ec1892a25c43c0814b10b938a671485be9d7f126c6f34ebd9d521a9275dc317054d3ae62198ea29cbf11dc72f4eb7879e169a75ac05d00be10ba759c6d3029e1c42758c4931d5f1c54056887c9d5b12cc10a4eab87f210aa754c14b1bd9105e25184169d4f0fe4224842a955308f45a1826103062aa2752c49504722e225c5c1e717153a8e0a783fa9907320c633451f8012147a750c14b07f53a7e22485a8941b28340104e9d895a0f4427645118486127432c851117413a6e185830518893a661968e2c8cb3059432c4e97892a0e6c26a4c2395a2308c3074d1f875e347a74ac4d303713a4e12181e90459395e1fc8e56920f10ec622488f920e090c4474e918f3a1cfc0a7872a8f4b051c0a48878889b113441381470f8511360a581490f49062e226818b08553a3e11b810e9b9f32dc0c6428985120aaa67dccb70645071e00381c6845f07a411741c7803a0aaa0b4c2391b9d04e609c81c702d1028e67d816f014601ec06a4e8d805e02f2745c2d118913a261cc83b707093a1e0e7816e96a3) (q (ReplayFast.packedGroup 6 0x124c27a843d07ce2b4405e84bd14ee08d40ef8f2f13c20fb41778c470a5a3c82008c63908d6242c00188cb121a0e3c33984a5092613d421e83e715a208ec08e80bd039212f42a0890f022a0dac62c86e908ca048c18680108a83000c27a8e73180a28e225ec1c9028212f467d446b8c720a34235891712360e44218843d15a202f40c184a507ce08ec65c81e7107d11ae31c828d08d60a7c252843d0c1a0f9c568823b017a060c2dc85b50a822edc60388408b730a7c2188a9908221db40a588468a8316f42cb831088d70e5c4698925094a10f41f38ad104760eb405e81830b7211ac116856906d615042d886ef153624b22dcc43d15a20eb425283e704760c7432f85b9045a0fd42b484290b4236ea32fc1e7108902f661780bd0cb918e6211860d8006110c157811d1cae3a6c65445b98b7230ec2b382c5045a060c61745c388fa0f9a28acc0d144112f623f8e2d070230c225dce0f16f5105e27a8cae8667000c1998dc100410f8e1cc83b7090611f41c1842504250cfe25d87e084cb122410ec0031829084e1db8ca0832f0a7c46640bd87fe145a023cb5b18d90116124819680232e8c1f1400380060d9c02280110005011600183630425010e2188e78802705146f6400380063842007c505046e09e2001ca65008a004c02380d7001e000c11280bd0085004e00980470cbe2d1c2ec8551043a376c6a289da843b099403cc5031d49011e022804704ca276c03c84f9092a0bc4132407980261a0c754867a808f004c06b89c306ea011c619868313b61264024c0ad1545011e00982650476092434184990bee0eb45538677097a276a022c60d06d2183456182650092011c022801300f2197c10b89dd19da145463e823b1bfa1a0a03cc67913860e4c0098049008a2d1c2ec85510b2208744ed80791a8a18e419f835f01d60c6c64d867506790cfe1328679072608dc5a385d90b3a164424e8013075a2de419f8e850cee0c741888cd906f60eac16e8670867f0eb43218682843b2d1c2eb855b0bbe170c2ec8591093a270c1c9801315d62b8c19f8677063611b42388e850d0608741d68b7901262a0210ec49d00260124023804506be12c433f8165082e08745854aeb8152010a561c3650c192a9e0248045154d14ae1c983af19b1087626c81fc8427099410e821900260124022821300f20eb41af89c30cbe276c306832d1b0619da132c2650a562fc21cdc39b18fd1a060788e2087c3048c1f04623847a39645a1452b8026188c4ed852b029619ea295c2650a56086c02480470d0212cc21d8d1c8d03276c0098a651d7e19fa295c0130a561a0426282648d0b11b4206466b8862320a295c52b04c9193621883f71585099602180a900222994007800313b609944e1864d0179099633589db00222994009836106ca2c2434282650cbd1a160238045041608ec6714265968e178c2bb8a8904ca05140e986848c9b26cc1c983690cf1185e1a78df68087011402186168023004c32680470026188c02480030022108433f81590cf61a140a5845515d51a2e57d8af68d0b011c0218e1e8ceb1a2c342867495d72bdc5758afb882a2bea785cd1b090631b26bcc03d1af134d6214842f0396373a578c4c515e1285e78581f308e2285a4ecc4c713b103a612880e8997732ec7388abe9993332469a4f35847206da74cc98f075e266a181c3031d31146626885189e6708e40de4a3784a628dc12e438187020c14716432b86560d42506cd7b14190cce19a83329e630e947734333866600820c2c03702b104ae09581849e5f10040c4842a951f2a3c51d460380ba180a796c3f7029610326b6cb7b1ada31b2613c495184d3cae6be88749e53053c3194f2796a63c963a08f238292052c3db4f218212044c1cf8e3497cf2f9c0c04f1f9e3e257421a88149e3f10cc21887f29a7b052c69e8d089e3b05145e94f1b85a2311278cc0f112cd3c5e1d78b909e2b127c1d784de97272e4c1314231830608c2789c2c5120d158e11e85631c413c460568aae98a312b41418c51056d186670a802108021862784c4311e11125e2d685710246125c5cb4a87950e30aa787c3af1a29125e24b83dc92cf259c1314f0d847a2d1c4f28ec98bc615dc0488260860f0c1c16c4eb788623be272ac1870859189e0c18e568a5712dc110407180e2385425a852b0c4d2abe5578ae29c8708fc72a8e429c4308f4117409b847a07a404d86109bfb0eb42fb4db1828a2fb263ccc791c4132be21e8ec898a30f3c6574c0d88623032615c39318552a1624a8a8487fb140c6d843e789ea3142177c3e705dd062e1fe818a9827077c6094115895a3ada07ec11501f911ce24784729bdf0cb46f74bab975637f2785c48f16dd01d624d80749b7312446dc41a38866068a291c24b0a452e461c98b909acf0e4c6b34e31846a38c26d0c3d51b4134c60f58d30826705540ac81331d292e7e01d8b9e85d300e414282e90555145623f851499ff33fc59641cd839a05ba641c395053e320a784c48b0a6233042d9846714dd340e6818cc09e0f122c782c3950862162a781c3db06f60c3416280cc93ff27fc25f4659894619622d3c23b1b510f2e1e585a69e03077c5ff8e309d2f08dc2818e969dff08e46474ef1846e3bc264ac30d1929322e11c8c8a9537048c54d4cd9863a33641be8d6b815235aa606c3971819) (ReplayFast.packedGroup 6 0x26a441c49d002224e4490888312662d1c1c985d9198215946268431045e1fa448a80f10472225603583ab021d220e425849d00920da437946d78022228c44e8883112a307444d8e0306ca1b5a60ec8a306c222564418895103e12641b4889700921b5a44ac89b1a2a3c3c1eb83ad113210c470382d111290d361218b49176e2e641d6834d045d30561d78d008ac7099c2b183ad069b03c41a64c0b8a0a3b825d4c50504f12e8e40f8ea90e892e7e1cb8d7c8ce70eac3394b5996b23bb44414b59847a08fc4514b51837204d40c2447f83ce2ea2008c01106c611fa25ec4f5087a12f41f340bd839202f2584c1491619295e27a82f088ff11fc27a801105e31254178447f88fe24dc27a80111612295c21984310fce2e7c4894a57926213b4575884916a218ca312c3f70936122c52b44ed89ea3a9223fcb5908fe13d400886ef0d8a13b435c862508621ba45cfc239184d189675086a489db1b1475c86ee88ff2c2423f80110c4a13d475284ed12622d461c68395125219ac48944ed89ea3a9427684c71d4613d47528b9f0cd62dd2276c4ad0f921ea43f08123071a13b43ef462580222c2423f84f511a624b44228123071a249460a889d095e13b61e38b51174613b223fcb0909ea0044752847f0c4a305421987c90fce302c3f04c1591a624dc4968c0b8246299a312c47f002213d47528a690c4a13242c585590bb22d1c3f38acd10911896658893688ff004427a8ea5181613d423f84330f921eec3f387e1087a162411d8ce888ff13d44698937113a24b442287e3095e048c24b855117a611fc0ce8624981700445348c0b09ea3a941d484ad064a307460a8da31a22212260ec7c91b4620b260acbaf0fc1302e27a88d3113a24b42578bae897b12f405e42a582961dba053c0a7054a0082278c4ab089213c21e7c3cf010130261d48112980b051c0a48844980309247678a38975b2eb43994bf195d62f025e1c0a919352ebe2c584968c630a543184bad829e1c7a514c2d114512e8e078823b12cd2e7e421838d10812dd6421839510792d661b2801095d72bac4244b3f84723002585c11b06bd2c261b0801095f72c344234aeb829e1f9a1e1c4f9078609d427c8aea954704545514aeb8d12280c6e3432b8b7e14f459f400380060caa301c0030c0528360018a0c8c33000c30c4ae980062e7a038c00300e12b0e0018c5289b7000c26d42a980060aa255fc003175d2a9e0018c1e9547000c65d45e58006179254dc0031dbd2a560018d2a9503000c6044a65800638721e9c00307a5296e0018c2283b3000c0ec4a39800639c2501c00318a927760018dee93b7000c71949c380063852497c0031a81227e0018ca89057000c62c46ed8006302a344c00316b1020600180808043000c010468384762afa33fc29f0dd119f6714840a8cef1dac0f38e8d0fc519ae21e82d11406346c0a0847d0ccf07241f343cb800608dc1cf84f519ae135423a83cb1ce20f9a2f5c433183911fe21e84f50a8613a411d84af13ca22721f7c003095e0fbc1288dc4876f000c34483b7065a12b41dc8dc48023105c00843e3887a0edc10983e30a8611fc257865d193e3a22235c237073e27c221cc2610306074c328428d858a3102062c397053e19ac23384690cce031203acc0d18cd004600880750a8201d4008828d1236108448e849309ea2d7c41f87dd060a1d92146c0750926004427a828d16be0d9c2f584390fbe248c420843308d510e61c786770872079c673836b0d7119ee1fb823d15d215bc33cc2610122098a33bc7a9084210cc42385310b6633822f5c4a511a61f8c422876b0b87388c291c23b07cd0c166848cf10b0101d600880750b860c1448d87dd0a4624646ce84331e5220fa182c01100ea170c27a8523060a248c49289290fbe2104219814f15a6296c44c86790dd90c1600880750b860a3418289370fce212421cc14f08660e3c3194305863a0c142f584330f523bbc3dd8439080a2a222f5c38f063a148c2f58531183216842d885db052a2eb43418a950cee3c0c1d684431662227a33bc92f1d3e226a291c6650ced0c1600184f5075608dc26a84750af619f421e865d07ce13a42148523049a0c14040467984923bc233bc00309ea08dc1d584d508ea0c5c739898b07862d645d784e704fd170e03a800317f6045465d435d80062fec0ef843d0cee09fc5ba831305ca39c42e1842880eb01d448d891f0cf21f7475c883e80eb19e473b8075124a24a442087df124610cc0a78d9d00e501d600886791cee0a3403a433f88663ca203ac67f071e0c7427a83ab067e10cc3f387a9087a079c4d980a9095a2b1c33d84e909a220ac03a8c6b0fca1eec72b83f91cda093c1ae8dce9057101c512433f871e0cfc4248f290fcd0cfe1c7831d183217a429885eb052a166c2ed85b1175a1a0c415833e8d07210c4238d651e0519fe46987e3108a2b1c11d8e230ed519ee21e84f509aa11d423b83e709d2197408e81c914ba043233cc675002119de0018cd7087a13d423a8477011e0f9c274865d087e04746534675800608e427a8b5f011e33cc328847708ea10f41f3843f030e2f0c2744673847201ac4dc8111058a351a338c9070845197e1d68b448b9f0fe473645b9875a0fca2a0c237075627c2235c14f1b3a18ca201c36b0ddd0fb62e784030621004631c8011094a))) (q (ReplayFast.packedGroup 6 0x251421884330fd517ae2f58911086a1f8a4a2c7fb086a2512657ced5047e37d2654c2bb15b52a2e2468a8a96770adc1848c8d00fe050259cce17085112062408487023a2c2a555c2cf085d07ee16a81fa951f2a3c5554b3792e20a644aa4b0185360a744a14a49823a09721dfc2bb16010aa625882a9083d0eee1df83bb0d1109c6524827105760afc59d4a499672292415e8b36994f0fe45424bbf803a0ab2526ce491e4209d2525c3a907560a9a1d0c43b0b9d09c652582b9149904c65df813104e10d061d083409943395c2114c9f885610b402f821c807b00f41564a1f85ca398250ecaf7057a2be250dca1d143e0ae450d4aa599fe2a946938a42954b2a9415c8a3c8a7f01fc29f45378a6e06021f7c48f0b9a16ec14e840908da2b521dec3bd07dd326636383910d953246008884a990b12bc6d94c8391ba0a7c4734685852a051434241cf839e13aa1a6c591069919ce5718311015219ca511c0531445065e14d81968a8708ec2a14c7f80b202025cacb951b3e0e3c4c24c7d872e1fba637c7ad07261ec2527c23900d6293a635c1831d25319e0a58ac498c712fc2ec85511c3131660048b768aff15fc74384648d07074c22a868304c131560bb8b1298a70144702471d8e3a3b4c0a487a6879f0f441e74c4b886a311e1cb82991a05310600889209273004449c43298652355261dc38d1e05293e1c98a4e95870cb4561415783a6055a618c4331b4d307669b8d0c8deb0a7414d86f497e331e421987b8933b25f41c9899c97bf20341c987fa974732141c98dbe972b367c4b84673852a19ca51bc0b907523b9a3bbc3930f290c063bb8781072a1dca0d8c8730726218208fc4cd036d01b60d8806c81c315646a240bf817e038207ac2ff060228da064c0f50192047a2f6c3d10bd923262bb8aa8917f127424d88be911f23244474b89989625141c8896889cf23e41c988e88787139c1e14899872a35f2152c2a5113225525c3cd7110ba0e5c4284b79847a238a459cb7911520e5c4594b79872a0e4c45248ef91fe0e4c4774b5987222492598c23918ad2bae2f18ad38aee2ad653180911ba1299e24e81e5015a33e24dbccef18ee036453149339c361f0a484c835072a20ba10ac909042924b66d08c63071e200a46bc24f088e36ba468c3a50a0a141a3c2c79707261e12467c3130101228e1c6839312d50e661cc84d49143399476c489b864a0d7a44cc39712e1225e11b839f01ee00d2441c32d136d05060a0842c8eef0e4c1cb8776903f33dc39c47bb846a3c0233dc495064e12220dccab101ba290a0c2c1b7030a06e22e9c2f30ba60bd22f3c08f1c6d158e24c838d075e2de20adc32702b5148608e808086172cc418585a8808b085c02243ed97a632745fa43b5876a0b541c1415b892a056a152c39507262512111c83f071e2102075c0eb0a0603044508237044624c4152849517110a9649b8849123e0e4c15287e715d60ec62198632854b077c008893f04860a943288c8b030605145c542a5926e099e4898431054a18ca111c0eb0182004449b800f04ce088c1b7822484cf24fc42488a10486099c6488bf084cf36a41358479077209740e48e5e8447030448f884912522abc0608011127e24dc0758849074a08dc4508243015204340788bf11b5238d45e8852d182503ae06080eb1262004449f88d5114224dc4248223123e099c494856302460d943784267875e04941334223891a090c1c98223086210cc48987e7075608e403583b112520b44483893b0cf60c6c60e8c6c876329645ef42238486128460a85e90a6a24a45db83ad073e1a0462d40eb8182004449f89371142090c12a80eb06c2088a075c4310866244c3f380eb139e09aa111c0c1123e2124008893f11aa09544508243126e0ec41cb8913062e03ac4e78b2104d62bac04a852081d70c5c424850111aa22841118b45075a03ac5c68c9b15d50ec642481e9091a17a455a8b87176e2bac0548e2101e23cc21a6c31d07d90a365ca85e6801f08dc1d2800f19a2184c64c811d022e17c401ace8f006a01b2060c34d0cc2030414688cf1742175c5a48243076230ec73787bb073e2e842eb8b49048630ec73787bb0bb215941968c6e8f771d9c75488408763190c1d682431742175c5a485d90aca24b47378925073e316c0788bd910890a36060834d0022228c44e889711362e841c985d9051a08ec6268da90f750a3600888a3174217642b2889b0bee0eb41d78899073e316c0788bd9103d03061b0834d1106233c1b488d1048607a41ea848b0c862e840ff83ad0bb2176c4c585f10aca0c3414686eb121620fc060843117b239e41d8428d974217642c885790aca090c24e828d009237b45698c07028a1ae40c18c12851b3bd441e831108620e5c420828d05c1234648d8369093a1bbc0248844919f127400889390ee23bac42548838022228c5d1889c8daf0b5c214434d80222d6436b888311ae24cc61188d11742190c2eb83af069a233a499c3611105144e289854e91af004449c88d706c224cc1d48b4714ce176409185650de608bc05c80f11dce1fa4569884a91071b5c24e801116b2220c6188c2311a2190c25c83ad075e17644678565073e337c62d4c3b90863aa43b44c3180222d6436b8883093a308c466882d00920da436f4c23968e32d42f18577183f02445fa4c1d875a) (q (ReplayFast.packedGroup 6 0xa6c6ee456390ee219406288588a671be437f82990ddd111637a867e883310cc21887aa87ff13dc73a43b987ee10621dac3ff1a39029e19480a6870f111455f4333870e0cca070c0e1096e18e21a2c49514fd0d06344827e82c338241a081611df21df20b0c1610f1203143cd434188621df40a58de882c310c475040e182c2038428181df1826060c25f8ee10bb208ec7174315999e0e941da83b885bb0e5c2188c6082c30584070887b10b20b7443b80c500f2219216ec16110f6216428a836110c90b06432829f072e27fa0bcc49506810586070817917f6077c2818ba10bae2d240b088511ae2213c102cd1f159e158a0b0c0e102c2140c7528179174217842d885df0b0617642bc85b70932081406282c1107d081603a885c82f3304c0ef8533181608ec0e482470bee31fc1d6831513150586070816100f2214c5d085d90b22217c0bc8871040a21a432b8d70840b283c2b182dd0621080e14c8c5282f32e842ec859110a6217c1cb873d046a077c7188da90c262ea401682a7108a081410186cf053201440bc89f906890586429864510e21cf441381611131191642983610e7a209c0b08b9f10bd14ce1d28235096e304c6d4861317a20b0e5e5822481c30384161853319a23ae4750872c8a6703841618cd10e822164791853310ee0e546654533858603841b085330c8a3ae43fa464599a214cc5a98eb9160e2002299c74110ca1edc42c829f0d0e16f42cb8397053e383403a42c38cc20b0a164cc4d0bb10b062188e2b05810b0e5d085d901c20b0c6a18ea903d21c62161c2c3181a2e842ec84330292362a161c4990f5601d43d640e181c2334443d879f102e051c1618cbf00e50b0e0708cd112be205c43d879f028e370443d897d072e01ca070c0e1174217642a88d550c8a0b0c1648e191b750b261b082c885872e842ec85510c8a0b241618dc10a650b0e16181e88c8b191433087fa8c8b1ecc3f883970c8a12cc5da85030d7a085444b8d468a67214c44c887085932e842ec85511aca0b246be8e1910a60e5c42f42c9974217642a882c3886a386442940e18cc20382160c3950a660c3c14d83af05c20b2416040e18e9e03840f48dbf174235942ec87191cc61cd439d80c50e6d03863a782c31b9222ac6e280e1115e256c42c40e1853e03143438877117a03842df48ab90261fd4062880085871d3c1528ba10bb215446d98ba10bb2154415282c31b0622aa161cba10bbe160c40687fb0fe21f8c14c830f009e0b0a3a7cb3706c230343c4872d0f3e1df43a78741053e36746788d06981b07a45d085d91aca1c646a18737181a1cd238cc7210e321c8c1cb8c609acb1de43c183971ac92cde59b8dc18a0a0bc259bcb371b92376c6e086871b8a0a7c75c88589bb71f1c3fa8801093a01d26e4c87b1186256c40b4dc59d7221926e0c5bb0bbe12e475c86929b1716dc7318d8b08212cde1b08b3696ff286415d8af6966f2e842ec85b7166e2dfc6a186871b1737046c5884c9b8337247794b7f974217642a888ab086a35f4455839716fe351442f4b37974217642a88dc1166e37126e3c29f082137167508d7d0f5a0e5c3d54dc18f861fec3f8839702c235f26dfc72d0f3e3ae43a04dbb8f2a1de41ca8d649157214c6a288aa9b672cdc6be4d9d8e5a1e7c5668740854b0a947658b86966f10cc2888431166d225e28188971b4e1a2455384771b392cde63387aa96032c0459b4d55896e108a0f4c1e91aa90e1e02d805f070d369e11b8aca95df01945774d49886e35221c0c3810851368625783e6976301fc5d84215846e085c13c40fd81fa08526cfc3a91c9d00d61d2823700690fce1a983f29753085c5d44d9d85aa10a20a9c24902a51d0e3a1872f14661d3a6c1c4351af91cc65c087309ae3220c1cf823903f62b0c0ec8187036d134e26981bc92b7051c54443998a020e622a2ccbd0c55144621884330f7907a621884330e4105861218ba10bae156c2ec8565177a126428881e91d2607f40c181611cae151421a895a9acb12645d08cc10bb2355462684310e41355639484350ef12c165828af29a8f0e846a0cb67120d334e39383930e4513c60cf8cd31ab5128e7538cfb09e101b61ca83930fd500de01b806c817b10f427a84ad158e17bc05e84e88833128c0b284190b01335624e81e919a934de0a48a8a8c9b0a7c3264d2b887a30bc214847d0ccd349e04083cf04a237aa333c6670bdd177624685dc9a1b231c4d345ef89ea10f468683e6839f0d642f7417182e23bf40e746dd885610b41ff82d88b9308f436e43cd879a172268ec2d3089e10a2686cc2909d127e606c89f88a2f138c28b84289a032a9c2154cd19c4e3342504c21d1412008267fc02105ae136a36bcc9f00ba087436b802083a307440e4842a99db388466c8b4299c7060c2fe44bd89ea10f425684170979338627a843d097b12f42744b7f916a0e5c455498783d208f45bf48a39146261c1c78972938b10c426448ff91fe08fc4e24cdf886210cc3f74cd9830603c42fe4cd192be10d440b4cbb957a253265cc43108661f2a658c3ad195310dc7854c35872e30d21dcc3b901012cee6468b3b16d7007c65846eb9dae2daa33fc6eb0cfe1bba56ac243047e2212546ca0b19522b6234ac5cd151a2b542dd869495570ffc504ca09155523fe47f823d117932c61ff8b38928b) (ReplayFast.packedGroup 6 0x241c1d48495096e0c9469884890d1207b405d8351152a03840f782cf84720d020f7c4b3092a10ec72b86070b9e33ec1b2835b1bad071e1fc8eb5120e0b3c192849514f61a2209cce57092a0c940e3868f017602d421d8e5702720fe475a890700420a2c51a41c7814a12541fc832507520d440e3851f096207bc2444a01948229141bc8a00966f2d2478a464599be1912343c46f0d0e18da581c46105f1073e08d81ce915717642eb859d169222aa172c2e509a91d86581876089e307542784a5b800e2efa0e6c1cd1d0e183a22dc45b14b52c1e5bf8af495ff1f4c6c4880c95fb3acc35f481389963312038c0d1102601c40b54813896a204a574c91f072e244a567c49309e62d7a4fec1ed13f92afe14a8c3a94ff0b540a04a6589221cf252ec8cf05f11bae247849110bd032611c836f00d60c5c06486eb16d129260a587a0946f12347824a0f852a18ba30ac6150c820a54162859e9413052c0a487a8940b28143c0838f0f1528161c68dbc8eb308e46bb4153846a054a34ac75507261d620b1c48d0d2904be0b1812e93f733241c98a05029227ea502ccd3029631ba40fc81f19ee05243d748a1891a22824fdc14f0e6d228614e8694841712a424988a1041527b6353829f0d5117f62fe869f02961ada4d1cd611091204e0f68e668f8f0ea405d8d7904f91d0e1fc8d3516ce173a398c9a30726260a123c237048e09ca393c99f072a2582392c29d10991a4e24683970c9919fe43a839310c519c6476839311f9195e21986568ccf08dc0644657829e2a2a036c06d18fa1fe2321cafd15fe0af450d45fd829e3662166c2cd0281158e722879a89c7204c1c98800862b356418a44a390ee0e4c43243ff88c60bd21a6c18903a10d060328d9e854b0a9418042c39d5610bc2258e2c85530a7414d88d884eb11ec6f241a189ea10f466183e709d204744674161872e239a052c0a502c201ac11c83ab08a6118422e8f2f19163a942968159022602dc1a04161814a04fc035823919160ffc5ff413f811e117c5af40a5814a04fc02b84b7001e089c18b8161097e175c5a485d908c232840c1813902aa18ac6df87430342398c398413f86ca0294229800f096e108c1fc8d1b027e05865028667194104fe00780a501820c5c25f85d90b221a4c13a834d058631340b08d971cb63c343e040a5896e0294332850108460fe472b843b037e04e40c68b450012006c1ab82a8814b128c1d58d550c9e0fe472b84db092a345c1928ca7096204fc6e78a09037e02d405284cd0219136e25b8374894712dc25184bb85a219c2251c00f09461a4c0aa84b70442030412a84bf0bae2d242ec859106ca0d3413a82c30cfe2fc43e381a102962bca1a6cbd70699128e27a8cc31c6e329456344498aa2159416c43ff8756019c4f643c385a212ea1e0c2cf00410d0611c8cad02250cce22484a306ae173a18ac8e5071a239a173c495064e0b4453d8e8b18da03e410e8d1b09c634d2161ce7d04eb24b475c825997d2366c42e41d1873e378c19941a18e4e1c6c12181b31cde1c920b0c7f90f7e190c12183af03661fda0a1c00d046e13e4139857b0341003e007819b02c1003e0b0800f06ba003c0a181151801068612685fd1801050e00784f902c20eac11b827513e61154275411988f22ba2007c161001e01ac1d58e8f03be36a45e88650822f140c2bd40c9816e36b2007c161096e140c2bd800f03a20eac11b8273062a089408c8bca801f0584281857b001e05541d5823718ca0964064827913aa27044e482e719920f644e940c981920584281857b1d6a195c12e8117046e0eac25b82c281930584281857b04b212dc7708e1303a6019c0308eb502aa0eac11b8c6508f62d6c1398225062a03245048143030612dc11283ab1796068407884bf0bb2159462741a1897e176463685910a8e03043e3843303410b9e22d82e708510c56281857b1d6a2a9c7628abe84b30584281857b1d6a0eac12c865704ba045c74742598a06058411b84b7004a09cc5f0822483a304740e8825c801f333c0b083ab046e0c5c2f88259001e0ffc1e083c3068109660358da904b22782007c1610a0a2d6c2bd85f1062e0eac25b81bf199e08dc0078315044a2f2c08c8a5d1a0111e600f89fa85b32f6c6b58bd882c312dc31c8503096e0584070895b0a5a077c1fe8ee11c6a184c51b822482c3256c0ef850301c23b8411d82d908f210dc5de81610ac511e6296823703be3cbc0ac80650076293216cc52d046e33d40ef8503074a09ac5c7847908ee056421f801f1e5e062422084db062a0b624adc15501c117f65018ec48a3710cc69b43d38a0608d44fc41b3977a32c42fb41af85a20e74037832d0a36303c636811907a62a9c72a41a9862e140421d8e5708ca023c0d48b4c81f7199418b850107460b444fc8b7b05ea00e40d981af08ca17f426d80fb154d1f1e3d68d970f5d1a4e24c849d12b61a4a33fc4331d7219fa1a6c4b90bb212346608c4d10021f1c1a6880a93f30e741688b8508f211dc1c18c491a360464553495f86ba0c5c4f084411b5229242f8495b9d721f1a455cd1f1a921a3244cc327112f346c63684371bfd1fc611d8c848e9f13d46614719886235f47848c908deb004448a468987f22992343c1831bf102f620b80bc8cff35f47928cca8caf01ec0e48d008c8b255421a880c8b07))))) (q (q (q (ReplayFast.packedGroup 6 0x14a46698c6f1d962f7a036c2cb00da0e2c77f8b1109ba17642a88b8713762f4a165c3e505960fea26ec4bf16210446088818314c10fee1528b1085970f94165867109c50b2e2a483e509c613740358239071633d41fd81451916023c1658637898e1a721fdc4c707f618dc6cd42cb87fe0b2c441882a8c6f12fc5a786368a930f9427185490ce326243388ef70e6119c633882390716069433f454987ca138c26e806b098e152418a82d10c5e241c14a808911f51a7612c8ea11409152627186750a9118de2638a0f0821152611885a710ed08c611c8ba1047e17642f185650aee2254118826089bb152426e85a710e108c60e980f1046219422d3cbc30d3113761c9867509b915264bd8393133508ce5ed854f176e079c11c8b3f030608cc078889489c7138c496866b00d9138e1f28529125a01b472084e3047e15241d68ca9177915261f285291a2a3902294c7ff0726204219ac0f9066a3a2a26ec2390716139c4ce81a510bd10e64438393111510d63a383930e95102e45b83931179058671e816111b90d3611c81bd036e01941a643e5892613ec1f2840b07163bfa205cacb12590f96263823918de108466983e51a7a2f7a1f2c80f07261ff2166c4a1048613742fd85651d2633645e7424f90620e4c41a4247925a2e5418a8259174631745eb4199849a3a720a1c3ab0c821bb41c140bf80d638c201ec4911dd213240e985591936277c6454035806a241401e89a910fa050c05f88c5047a091405e4195892213242b58633028a3ba460381d303063cd205fc03d135212bc0a1887d006a241434e81990476093c1288195017e19d43938ee903a62a02122cc9b01522f6c2a78551176e15c421c8c06832b050c01e89a90cea06520ccc03d1b4226a20a1c7a1007a26a443e89a51baa2f4c2aa854b0b7620642198035120a30c40c1865d07ea102a01ec87d006a241411f814317a604f42aa854f0aa2060c2dd8b490ae200f431b840b1349050e1238035120a08fc0cc8c070ad615942b88143017e267a0ccc1450332074c0c181911e6a20620ccc035120a08fc1308577092200d4482823f04c20fb42b881450aca301c0c182450992066440c8b3f032909160c18145048a2cfc123cdd5134909164b08727072e169a0a1c035120a124411f8bf5172e1c541b2897f0726132401e813d033a206411c8143032b09144b0403d806a24145fa81d30306065440c8239028606dc78e8961006a241411f887d0922153c2ac855116fa2edc2b88c0717b22fd4078803d0e4e1324122c431134900f643e8491048a39e401e4245832a02fc40c41a5847e01ac0a185710aa215945ed8a5117b1050e5fa81d3112a322c0788db0817f02fc11d8035120a08fc61989a88193123c50b40bf966225fc2478239074a09ac43e89a5017e03244b08397086217a42648bb70ab20b6205fc08f12fe3ac45ed854f176e301c0c18f350ca205144b083e50862091201ecc3d132500d643e8143133e02fc4c9803d0a063a944bf831d134a00d446287a118ce155c2cb8c2b1275050e01e85031d4a269401a895f10fa1e844b083e5029610c46ee40bf807a02fc1fe897e817f21f401e89a50d3a0f4c4b08431072e152201ec87d017e0e94282823710321a740a189a5048e15542a5803d188615ec03081a3034a060c5e48d00848f269401a8acd1189050e40c8035118a26946438961103210d40a1897f072e12442984245872e15542ab85bb0b2e3204207414386c202fe40c887d092202fc4b084350e4e00d44628b6f1a8a1e8205fc99f017e08dc40c8035118a1a742818c270dd626942198143135212841218c150a6a264c1d68ee2828708dc1d5850313e6045c0a183e70cba072413481a0817f267c1c683931396264a01ac503017e21f40f380451352085c11b869d1de2091c13c823b048a077c49788190f42051c6a58bc10a9e03c42cd8aa705e20b3453f814112fe00d45888993058a267c1d78c38817f21f44ec8bdb0aae16c42cb866112fe1c5405f899f072635a461b8a7913260c6c14a89a51ada0f9205fc9d917b6155c2948a4913260e944ec8715096a0ecc3d0893b1652014405f4a4993b21984557897e93b33abc330897e93973a5c4bf45a786c225fa2a4ca490c6500f61d2887d134a00f40358e8f01e21e840a585a7178100f611b8505134a37545558c2712fe0e9426a893b007a0a740aa89ca834b21f460581d3074a08dc0898c9b00c220644d284331baa06946758548856302b44ec82b096f722440528c7896eb259442b813d11c1148617f85208dd712343754347868e0ab21f0c30d07c11e967488b530f4a34a43da4b699b6a1c5a5a9c79d0f4a20525a2ce510a192a560f282411b2929061c98a09815a125c238c5510b2211c24ddc14501c11966121865888e307cc2388c368ff7123424888448e8712e45d087428f4724fc11f88d48e87126c49e471d847e20b238ccad510b11a3e2818da68b9f090c3e2456d8ebe08fc3d143419992048c148c71d1da620dc0a387d283b7076c5bb41ef89fe3b820e7c4a509e60d640e789ba838f1fec5d2885e827328245d64003827212cc1fc8eb50876241c1d48495038e07bc00f800b05220b5c14582850ada1d0c20f83650006078c752826b04022ddc054845d097e2a942ec855103e620f45ba871883df071c25983f91d6a) (q (ReplayFast.packedGroup 6 0x20d205fceef096e21cc2da86551aba17642c880bf08661ec4281823507a6309c43381b51b2e210a05fcb0d028a12dc2da80bf199116d642885030a1e21cc2da829f05e206d22feccc91619143e43a8e9f10ee21c42878d7d0b83000c023450f8caa10cc21887b110a2140c777823507a621dc4218c2710ce2e840da850f1b2d16d643a8655093616d4219843109721ec442885d90a0608d41e98591184e28422dac08910e916ce0788c728ac7051c5f38d4a8a6f052c0ea8e630a6d158614d84310296187463345498aa2319a294c3951b450ff60a5879087f71c4419ac14b0d6506b651b85d882b706b436783fb02b60d9c36941ad87fa1b1c19a81ad0da1139e5178e2a87fb0d8c1fe43fb8d8a0eac0ad86d309f6124c26a82390d6e10cc27183ef07f5138e1b1804687fb1b4c0ad86ce866b1b3c0ad84210da506b636786c50d920e5c5b8415b896e0ff40ad86d5035a3bbc00741ad896e0ff40ad86d50d6e10cc0d6833502c2332a1fec4e307fa105c36a44e387fa1b540d686c7193210c43068ec719810ff6271800f049e1b5427383fd0d95139e007824f0daa2e842ec85911b5208ec2fb83af0d8a1b346cb81790d910ff611a85030c120ff44fc86c90d8e0f961cb8d3e87c718bc193839b01fe3a2a19ac6c7072a32641f186cc82b71b4c27386c3174217642db86b702b60f94368415b8d6e003c5d085d9189a0fe425983350d8e32641cb86c902b6038219ac335092a2264365838d11a21b3219ac6c9008e0e3c28283350d95139e12f86d309c7096436144bb9da2170454c443f838a10fa251cc551475113640e823f0fad05d60ba868a88831134397871b029e1d3208bcf270f3e205c0a3887a81cb039408b41618bfa058221cc1250cd238fa19acb5b112d0c4e18e88aa843b0c9c19a889914f608720d6c609035a0c4c25788d70341102e46b80e9119d0c4e20586c10c12108436881ad0d4207340b28085043e10f413f860f062628e20d6c455035a1b0421c84210c1e1b4435081cd02ca0214134821e887306b4205c6d3014a1b3a109c165010906b622a81d309ea084c2d485890da61b0c11d81ac8427102c36681d3095e182422a85a90c1e084c36786c3047609441308571189a1adc21ac1151055102e1d183171cf50fee1b186c884270f5402384ed071a1b2c1ea80470426182417342138d8e32641ca82130d990f962c086a0862b0c7433943019bda2e840a285d9059b1594088c3ab047201ac0888b3e82ef291c0bb8b18854b3a0c52341b592e20a9448c842112e613ec0da87f90926011c5b88b5f12850a963c0897112ea091c052894308623a8442e424792ea091c47382a5086e37ec21e8976854b25d412388e704b225dc42e8971054a060c753897309363bac3c042a592ea091c473825912ee21744b884af0d220a94218894311ae36bc0d0823b03a627ba152c97510ba25c4750878084b332d411f8ec91741091e4ba81b50ff2093c4bb8ba1048e1762127c2491b51091e42e85510a0606d43fc8bd3028a3b045af80e0836b063c0da878110ba079c6a585550b7610846498972836b25d442e8eb912e106ce21081cc82c31af436781470d5d02160428ac8813302c40da8098810b02140458a2314d9046666d8118822f027430b406f81ae015a036c4f3094a2b4461484ea808f05840238ef7022d011e037804700da0c5411e824704b1045e0b0806f022e0a940d9899c848f388c5024117808e01bc0fc806d031e045c18a81d7048d045e0378161008e01b41688907036623bc08b8ced0ace16cc2c0856283670b4412182cd086e3c2c21683ad03062e642e28e9280df01bc0b0806d031e2e8c335806f00da102c0d9823f086a388c29441b380de011c21c411793420e4c4c0406f822e01bc18041b1829e19f2037c06f097605820d1c23f036501be24984fb084201bc0d184410f0a158c24f8161008e1a5411f84c7192e0cb42da8dc318d9068e0b0804700da131c0d8824f09ce068c70c41b1898e06c44ce84a31a7a37744c0829d127906c603681d507da391c0d882cb09c50c0608b82a5854a2f5a165cc250b010a96023831500da281412c81471c95045e15281170596131c037847f02c201b40c7866b1729045e08b81b102c228a412c411782c201b42638117029e0c044518035092613cc5e981a39bba155414a854b00c32e1431780610206338c0d1430180da053c5e985550a9605840238a291d4e0c5450281831861045e0b08b951452045a152c2a5140a0c043c283c708850c0624d84b90bb215942a8806d054a281416580470d2a2f4c5a2823b078e3212165c1611dee0962152c16100da063c152866b04b10a96631806c82c30fec036830102c2051c5c34161970e01b402381610602075415288b309520fb471185231c110a96036804702c20c040ea8de0808f011c15283e480df01b40c789fb19920e4c0e340478596011c037411793320e4c4bc404789f20b44023857b16b610a42178df30c0501be165838b00de140c08b8b5b05a2346c6f98aa68a5320941c9882289bb15842c044418eee1e0a1f2c38b046e0b2c4f88b110a06045c5ad8e691a36110456142cb92960b2c2a0898880db0f940368989059718dc5ca406d859601b426e838b06ba01bc1e9414385a2346c2168483030e050c74544e390e20e4c42f44dd87ca) (ReplayFast.packedGroup 6 0x52c31984311ae61ba229ec53d00221bcc0ad81e7047e15761f680910aa514f629e815a8a9b124477486330992074c0a2856b0a8f39340db4545871a0ebc6b7453d829607c601e80730a7a1ad41a3854503e21a9a2a2c07306ce14f435a834700e600f430286ad071a1aac56782e68a7b01cc1b1806083e30e541b686ac80c301cc01e804709fa1aa41cb86a709260e3c3558b5f02c21a7c0ad86af03ce131c0f885550a9e16ec2a58b49176e150403086a3052a0ec611f8687081d01ce1d880730d510ec60ad86af007a131c35983b10c4a1ac21a3c03d0d52011c1c78346876301cc35486b300061aba039c03d066e0e5c1c780470d4e31d4355403d80e60d8c01e86a70d5e10b421883ef0d5101ce359803d02b61abc35384311afa1ad4039816109ea3a9435489ed1a0500f60ad86af007a1acc75c85a70d3d0b3611f8244807b0ec424986af075600f4219869f0472322201ec6b5059a1a8c0ad823f0c6600f40b043b182b61abc567869f02c20ec2166c15b0d5e150435982cd1d721a7a166c5410d66056c1ae86b5174237b451585d9028a02a41664517839205f21a3c3b70d550a1e66b8aa281cf039c02b40f5850e0d1a065c1ed019501f603e80f48a270e3c61c444b88963b72287c48d0c99143623e8516897708dc52640f580fe03d2216c4bb085a1a9225dc36b079d10b61e7836709761d4421687690a1a08fc3b8450d89761d441e784a70e6613cc520850c89771ccc1e7849309fe08dc1b586a506c61d940f38ce709750e1e74e8386885b0f3c216836b0d4910b61e7850d0e6610b43b480ad072614f43b3839f0a1e0f1c1d6877117b6300c289453d9e221cca287c7330b66316a286c3630ec912ee5658766885b0d9c1e74425815a364a1e7c42d06562eb41e787630ede10b40a2832b086200443b884250ea2122c5d085d70bc6176c5a485771a262fd473c83ad03a60d343b34443847e1a1a216c7330ede0f3c3b189cd065510961e7876f01c205143998bd30ab2178c6f68a8909721dc43a2849b1d3e1db2201c1a908450f3e399876f06563ae42d3871e877310ec211432b908a124419583b9079e227420188d3046e08642168bd316fa184c6b985eb0a61100e1dc876b09f6079c49c823f1c461f8c11c8d77124a3a9448d8ce708050f3e49c8243079e234c25d854f17a60514221855d0aca301c0c18c130849110e2218938897707e42ad84ba8887110c1dc43cf92720f3c2a8857109e32fd40488e24879f0ee41b586ef14aa0f3a25dc3b912722274221c76b0cb2108449a442d828a08643b58421028e1f8c0ef8e311826014c2a243b9927224dc6f681450772234c2168425884a1f8a216c1df191603821dcc939126e126425c85e30aee17642b28ded028a08fc5198bf5168a060c0e9842c865724e419588d3047e0ee449b84991bda28cc28681450306074c0c8842d9e6a1f8a1dcc9390656234c11f867712720cac469823f048a08e44888d7716b10cae1c5832b046a323c19583b9126d0cae49c87e307a60caa212cc050ed50f4e281838b0926141a1e7c36312350ee649c8845093212e46f68a2b0bb20514054856502220382195c9371b1e37b2191c1451bcd02fe0d0821b10ea0c8c10d887503420cac05f88708657086c28781a08647003c438421b83423b340ab41538432054a0e5c5910b3a0c520d0c1a110e6055c32a81cb1cae061c1e784428397068443981cb084221d40ab8835046221da0e5c87102ae068443981cb0c1a21dc4288e5703061234218821b104a3a4c2b584c91a4608e46bb800310e9086e4288431034221cc30688770436348c2108f2a8437068443984b302ae072c30688771cae060c1fc88350cf6078c6fc85670bb62e843ac8874839721440d08873008e06d44388431053e108468188748343104c211887107ee210c27d8157092606840da829d047235dc5af8a1110a216542dd8a6e834313ec7528156833f0944415417d87ce2b9c0d0417b943a28620abc4bb10e60f4c43a87b110e2210c39d8155086605ec0ab842f0852072c65e843708a611541dc836b0b6a08643158c591671055e1e9887510e212ec43987b10e7616042df853d02aa332442184850802067c2e0836b03a6056c028817d02be05944128219163618ac191805302ad067e0bd83d310ea21c425d88730f621cec2c085bf0a9a10cc0aa8cc9106a07540cf81830a8e10b20bdc3d310ea21c425d88730f621cec2c085bf0a7a05546648843191a13c441a85b506560754212882502f60604345805104361b32278c4bb07a621d439d884310e221cc3d885fd09e215f22fec5c103a612ec1e98875191a1ec40aa8cc90e7621cc0af8165104a08641b5868b0c5600b4213815782ae29aa2e0c3d310ea21c425d88730f621cec2c085bf0a7a3324421818109e3014427845b587a621d443884bb10e61ec439d85810b7e15342198155199220d40ea819f030610ac2a3c45515e113c61b586cc89770f4c210887486571ec439d81d50f621cec664832b0b010ee641284130f621cec664815502de0ee425d816505722bb21e9c7b109e20f4c43985fd10e113c6219887087a721c41e98825093a1ec421985c119810f4e43887b10e7633241e984331d3e0abc41a823b0c4e13c21e9ccc90e761ec44388433096e21dc5d085d90a8e395c28781831b4a))) (q (ReplayFast.packedGroup 6 0x84a087c92b0f26043c4cb84bf0bb215444c88d0910dd043e210810e82cb05942a4814b1df5043e4c8879310de052c43783bf101626443c9899517a615542dd8f2d053a043c4b743bf93221e4c4ca85810b7e156470c886e81c7048c05683490a4a038a1a4c0ad08e10a4e1458293083d0cd64d383b7133509fe388833504fe1c3c1a486fb072a056c21886328693056c1fd83490d7e01cc0ad8bd30aaa15642dd83bf05a2241c01a85810e210efe35f870904fe1c3c1c6815b092213242198710869309fc38783490dce140c0ad861b046a077c4fc835d184e1c245b4870117a6153c2cd8b4b01e2194464583ab178e26d213fc3490dce056c38883bf062e0cd40398bd30aaa16ec2a5827f08061afa13fc4330b0200d472b843b030636dc13f43358e220cd40ad43bf8e221bec218815b00e6052c2c183d28697015c552434986920d2c6ec86fb02b60efc388434b82b60d2c38b843d07c619d435f8e230d650f8e11d8daf0b910d2e11f815b03ce091457e855c86931c441a48717076e1c3c0ad834b0df60e541dfc431066a18ca1a5c3491dee1c5a088c0a902210d26359815b047e079c74686bf0692091437d4349869210c4388434982b608fc0f38e8d0d7e0d2c1cb8349092a1c021a5c23f032a056a1a4c3950e1e08e41cc4307891e306a173cf1500690b3e0e586150b5a317a164ce4711a90aae2ed84be851b2e745fa4285891a271210ec0ad036906de25283e6825708e46b940c186d6056a044c197004204ac218819b032e03043f0829b0112000c40740c1825603041ca8f088257066c00780a5036e1ef43f7849d097217642eb85650ab612743e58b811d02388411e8987025633a414641b78042065e052800f032e08740db88a9168e178c2bb80bd156a256210ec21d018a030410e829d150e11b425f85d90b6e10340a281970bc615dc2b2831d014a003c0cd828504722aa445380bd055622ba142c7ed082e0a1210ec0a5036e22945a385d9114a21342a48772836f03040238f08832f011c052800f03360b240db88d9110e23342188197093a0c3c04484b911d617642bc8f1305c106de052800f018a1f2c3368885119608e424e8a87055212e4236831d0bb2236c10e85b70aca0e7c44181fb11c61034415814518d606da164c00f008e029446e8c83036a10c44ff42ab9742178c2bb8ad5177a17dc5fa8289886e0eb40e98f2f03a308e41cf834d171e0742142c7f50f7a2e8412085d90bee15941d683af0fda0e7c1a48c5a843b003c05280bc833708741428eb903360aac21980bf000621fc69d82951a220e341f1886e843b066c142821d05920b3c4b1839505110b3e00182aa85930874155819b050a000c4d0421d961e066c14288591a760a6c648419b843a066c070818f02a9066e10e819b0555087615582c91a860b3c4d581a10c960e3410e8832859f350c16484990866242466042c98866350c1eb80be8557011c14442859d7209f421984bf0bb2178c2db85650aee0a240238395050a000c1558855192e188c1b2882102b612bc2918ce88557029425788d719ae05f2142c27d071a011c142818f0c962424173883280cf0eac06682f900ce0f02144c2c9097d0a1625f85d9189a295c023427d9d7202fa086c49506e903fe70585af1c55016e5ed80be804300841d48239021a13b402f805b00f2095202dc079069e08e41d4836500420c943e38b7701520d8c276805f092a089c26a80eb00b6224463c8b7b0006223c6a983f70bb216dc53786990e31016e58e8a3b057e117459040218042117c752402184fa03fc11c81bd017602d402d82a3004109f61d4832504fa08e424a84d519360aac005828508a20a22155c32504fa0b3c15542d796a206da151cbfd0379062600f8401031104de0ac813703130624183428399660562137c065037906ee3218a1b057e0efa087c2390752323a085c003084502ce0ac81ba80bf1814059810b069607ac0f6805f004311e401040b3864a0d2c30281ed050607ac08589db00be0084145836506c60ea416b861d05a60d8424282a3092a2ddc213842b030e34b40c180a903c6043c04083191a4e034c1378481154a0f4c19586030166339420387a31a22254c6a68d22821f08e40d5810e884f08e42138459036d042e302848508520ea411c84950215180e19586271426180c218883c8c4f34cc5ba884911aa1e8c304c43103290a8e1e0842f00ba008415189b88783017c1e0434b81760a0e1678282860f10ac183842e850718140f681eb090a08e41928609037600841a589db050610bc0c383a913ba043430ec1ed1dca31ec12b46098c0a07ac0ac460586c6329c21146039426348c688417582ea0a922fec0e910561d3a28dc3f70a3517b6501860e80730ab401c81bc8bd7056c0a586f88267077c0aa4031837a00c409945c1891a29922daca03010213ac0e1846480db115430781c300d916ce262862a85630a74158457d8992177429cc5591d85032605680c8830307540288123030214e45fb453d87ee195a1a1cbc3068513760ea814909b90bbe08a84a509e610f456384e90bda20ac23282ef1d2a07242f742cb8596356a1e9c32b0b6615f435c84330a7a1b7c0ad814f07a6343a2d9c57d0d72056c00886f31a861bc22bec15b00221bcc2be8ebd0de115f629e86df046a056c4f8838b03e2) (q (ReplayFast.packedGroup 6 0x242c1e983490ae216b421c412b813e0cac27d810d025620f47528693107d04ae095809e839b124c5af41af835e08e408641af813e051419583f70ff613ec24f810d01f6124c54584311d4a2d7c0b48d77121620f4487890d063a0ebc11f81e70b4905e618e85a4821b10b4195810d0f5203ec28d410d813e10b41b1809f01f60cac0aa814b0a7a1f740fa84c514fa02b41b583d281f705e4008810d0fd203ec425417987163bfc04f410d813e13ec0bc810d0716124c5ae87a882f30cac0f3842d098e2a740a58a74821b03ec216832b021a097c38e82ca821b027c27d838b0926141c41640fb86560c1421640c9872e0322075c363013f03ac0bc81af002203ec0e681d9013e083c086822304920b440a184570c81088e0238179097e17642ce8591062a088c6204249808e12fc2ec85910aa2210448b8923074e293c19c83428447011c0bc84bf0bb216742c88315080e091c1d7866e841f05e425f85e10b6217642ce859100221fa43ee87e10f92083c3ef831d075e2afc188420f834605e2086c3ab047201ac5ae808f19160a8c0868113016e056204fc3ab02f212fc281857b16b608dc107806b03be38c410a809e841f1fa43ee87e1112e0c4c3ef41d98cc2017c00881790fd209643e441cd82f203ec0d784bf0bb20cac0e6805f0fb628dc3f041cd82f203ec25f85db0656122c023853108621bd40bc883d1d520f3a0e4c23f05b103ee19580fb06d20f4a0d7c4bf0bb20cac008818f033610cc73180fb1096056c6be836f107e088c1cb883d062e11420cbc361023905e60758849032e24a4195817912620e3413381af0fce004449f8179047221241d581a511aa140c0ef821502d505e60088849035e1f9c0bc88d50f4607241228912839300443d188d5065621240d787e7032e24a41c8860882f321240d787e7032e24a411a81df175205e448f89a3155d06be424819712520cac219814f0c660e3c1c6891f06c224c20cbc849032e1f9c195814f0866004449f8bd30aa215c431981af008e3a5c0e441af832e1f9c195814f086618cc5e985510ae2004449f81af03930b241e741af8a020e7c11b8bb318ea2ba20cbc849035e244c11c81c9065610c40cb86328393244c574839518ae24c20d7c011033331d40d7419782960f3a0a8c151023a13144bd4151823a25ec0a88421116a1e0c08e897b039a25e20a8c11d12f60dac08e897b02a2083c20341518dfe06d40918783023a25ec008814180ae014450a411d9cee05040cb8047001a12b427a843d07ce13a408e83ad0bde329403f81c90e9e395c617830d117e0b1425c85d90bc216742d8841707d20f6c0da851304f905060a084ad09ea10f427483ad07ce094446b84bf0bc216c42ec85511cee011c0a8830d05fe0f6c63f814508b9054621e8cd7022a067a0a0ce77008e34440068e77095a13d421e84e919ae235c25f85e30aee17842d885d90b3a16dc0238141080e05f44a24141887a050416283ad0a26105c00683ad09ae09f41df83db061a1d3c34187570f9e372c47940b38c4605445c0407d874a2d72022c1d3028a0d32006c4f9033201f4022800c80fb09240ec824b00fa11f427285e5085101f60ec824b0492011411b83cb00fa0d740c480b3010107661e584f917f63b841ae81d9089e0ed4275850d09dd09265fd8a0313c102ce00280b2808b093c52b80450b52092411b84f912b60eac331838688db332422e4039984200e222ecbd3017d0b961728464833f13d42c4819f08c9116e12085770cf110d61b88047067d10ae6a28c9d17ed101e3aa88e90856101c4758755086a1f342c085bf0ab238644184435880e23ac1fb8831086a2364218867c886b10d409588ec886b12fc2ec855117a620c2215c14b1061109e47487cd0866101c4758b090ea9101e41888e9084223b425f85d90aa22f4c0a58754880712445d7433b87a22c2c74e4277808e06d40d080ad04ed0c2e46b84af01022a0418581c4827321941c7810e81f703ec25b842d0272052c0a48427107e1454201883c81f70cec07d800308550cee07d84270006101a07dc011086a212c41f8515107a0c5c19d8bdd108203ec228c2d116d60f0a19dc01110962e842ec85b7107e02a464d87a90866104419d8d10886b37b40088921015a284a215c01118d21d0a213c05f0f51101e75c843315f505ae02f837480ef01dc0b541ab8356204a1fdcb8b017d0fa644f842b0dba11dc5af424d85361c920f7cd3910d503a612681ef01d238ec22d8e37038a13cc25285b4849b07bc07483e910661ebc0aa881f049a1ce21f4c0e9103e0fa41fd843308fd0fee07483fb06d61aea1fdc4c509ae03a40f787cf103e05541df82b10fee0db4560812310050fa6210886b03de03a447a8807029e05543c7824d83aa2bc20f7c3e9049a183c22a81ee87d303a410781151802018c2f640e9959e03a21a3c4c5153d03a676680e88063014c01840e981d20bbe22983e915a103a626b82ef01d20d8c1b5836703650bbe66b84350e9d06ce08784a5008e13cc0d9885b036a1bf445888e5092e1544109cc670efd06ce1df8047021e06cc32983ef08661ebc11c82ef191d06ce1df81b3053a011c53c82b10b32052c2ac8a550e9106ce08786d9084213140d9870704260d1a1f1c81f05610efe008810e801b0034551427d930a09f440141cd839a) (ReplayFast.packedGroup 6 0x182062c23f0a9902660238241018a038c37e8099092215442c5812519de02ac5628027048212840f28b9304c604b42b9855f18ee000418f8db9080a1c12071c241152a2e5c05685710aa2084c4b440c5848206d43818a550aa202662b88678811f097c00981b3130a043c047801304be06cc3828013021e13cc2528a41024610ac3bf408f802613cc252804711621b6450488b88033006403cc3670025006600c89850022004c3c6880500420dac023896901c61c1200cc78d028e075400c83ed021d0066009878d0952170a009c019091601e4087811d09da023c25f85db0026020429883611839004e00c809900f2043c04788bb097e178c2bb84af11ae004c479869702f9023e03c8019021e04742768013011e1f3c75c8832811f01e400c810f023a13b40628361011d03160628079077e006424d84b90bb216dc71585e30aee0264087811d09da3ae431f87c10fda036646b84af02f9031603c810f0032047427680c50006201c75c886a818b01e40878019023a13b4009886911e620144c684bf055e17642f1823b0aa215942bb8e5304c1026604c80c500f2043c00c811d09da000c0f78a8910d5031600b8079021e006408e801303f210f4276841316760264052808919c20dbc23e82270cba060c5a08155010a1a2c0628567168601e40878019023a13b40098d86818b346400c409980f2043c00c811d00261274276833710d223cc40281e7151208f466a8cf9029a0c845f780d9012e026203cc0c500f2004c00c813f0f9e350c419413f84b20062090c1211969031600c84bf002604ac47940798042006425f85e30aee01e460f8cb480f3005c11c8019097e17642db801311e6101c13588f1018a236c1d5806b027e293c2f982f90d0a322a009c0170a0600640d781bb038212fc2ec85b716be01e4009885b13d2213a0e0c017038106ee00b8237038e06ec009c019001a004c08741c7802e00640d7823710d6000c281885b0a2a2d5c42741c1846e256c0ddc3ab18c906be434801700320034087823718ca0eac009c01301c10066436898f07fa006209bc4310bba14e4142401990da00644a8898f086204dc31941a58536004209bc019026e00846e64137802221b44c78809029e00644a8802f8862160a00cc0170756341400c88f7047e00bc404824510d900be436801911ee08fc7118790803304dc087886d09da00644c7880914ae131c0a788f717a615542a885bb0ae2325c017803482f32f0c1194137802e043c43683bf12da05e413f813709ee2d7c4048d8d131d05e61b48137808e0066087886d0cea20240f3898f08660062099c8a1002104be14e80108257178c2bb84f081d7014429b4093875a1fc2047c7af033621a2046c14b0561020665d8abd08661fb2017cea70956193c28b82ae802f005c0298b63005e146200bc081011e005c04689be811f022c040c60b002f03ac23b8081002e0d6c22a8a34802f020400b812f01d611d423d821104d23ab2040c0eb083a020404780d7050204bc26784d10926125433183bb06e9023e00b812f040e023c09989c8811f005c09780eb083616a40a281df0255020600b815f025e074c249808f019e020409b408f802e04bc0498179034a023c4d841a5899e124c5dd81df00a61e94581895a82f3005c0af812f03a6124c09b82171392305c4d84093825e005c0af81d30926012c0498137042e03bc5f989c8826f09fc0f8853b097d024e0458017025e2704047c2170103077c0b04017825e03ac0e984770926023c0ee8155002e2a8c22a8461026e08941b48179146a0ad404080930f4a003c08b84930f4a2e842ec88830aa216442ce81a4812726f404989c6834b133c2688495088233240e3852b0f1a21a46a2880482f304bc134801102aa03ac24a8beb167a1074004801f055a06ec13884410486045a09bc0eb0022118422a812f002e2a8c047815508ee11d424989c913a61e9408b8ba10bb2154409b841f13a22cf415e89b0826f04bc0478155092627243d280e106ae27544e085f107b211b2097c12f011e179c2498221092a05544e487a50522110408e8dd3022e09044e7412f8bce11d423d8493025e070c0e0820c825f023c71d81c5010104ae103820906b227244eb89cf13aa136408b40eb8926108a04fc23f0ba9004604f836701d60042086c3af059d00c611f83af16aa1514162843718890046018801107a60dac04f401180220434493891d1e22211a086c32b008e004404f810d0842211a086c09f0022124c27d842115960cfc11c87e481f7123c1d781788063108404f402387560692008c42d00460044425832b021a027c2498d3d086213ec5af8914804703ec19583f700620514545809f021a06bc19584fb092610c4011812b16be2432095c46b013d008e1bb809f065610c408684fb0926008c5af883c80470cac2188031035e11e408681df046a10b40a283f7091a127c0958189026e079c5e98185004615542a781830b76142c796812f054106be1958031035e051407d812b119610c4319882c8257027c27d81cd021900c6216809f09f604342498b5f0256043420981d9006220b20ecc32b0256043407d841300623adc4654031813e29dc11a81df182600c465e85b28257027c27d810d092610b403e812b013e13ec086849316be027c19580fb1df210c4487836306d6)))) (q (q (ReplayFast.packedGroup 6 0x5c1cc4173802e18f20b4c0170ba5059e00b8ce082cb005c25e414d802e2b2a0a3c01711a104fe00b826a8277005c69a4137802e283209ac017169904b600b84c0824b005c638410f802e1162079c01719f503a600b8dce8147005c05140e3802e2d7a059c0171c0102be00b8d7a8157005c5b940a7802e04ea052c017196d023e00b84628113005c2f94053802e04d2024c01709a9009e00b848880470e74009400f80a62a92000c023004e0044000800f009201d600b826b0111012603a808f014a144462380491441023e08e8823116e350c3df4075823a127425c80a50bb2175c2f185b70aca156c2bb808f014e0a6c4d78a6f082211bc03a8caf04c207f40b38b42814f127425c85e30aee17642b285b7023a029c14e84110156188c3d540ab9cc6116c3fa40a7909a398c3f5408f893a12e42f1811d15a6389a024c8211cc61ef2013c00101120d840088001001e101c14e8089004e0edc02484b7014a0a9c03a88e306d20edc113825515aa2c72024c499093a224a013c0110002003c0098023023a101c6cb85970bc22e845a38892804700041b080888003003c0008023111a20dc01082911511008e0008023004e209c27681e708822892013c00f0002023c013823d00420d9457f89e4804f00041b2849d097217642f185650aee009c0ad86231511009e24e800f096e023c25c85e10b6217642b28551031e00040118049004e12b41ac808d887a0aca013c227004d012600b818f0979009e66b8017064a29ec2568027068a099420080b50d02029a013c017064a009c25684850092226c6468d3480930c9477b84ad075a0f441ab8017090a29ec1d48d351946012414782e90211012600880a9069e016c5bb83e11549009e00b84ad064a0cca011c049011a02ac43d881700462a244f385d90bc6009c0a385650aee02ca055c08d15d6008a047c3610001023602488c30f86386c41340498042000600780110092035c08e808d080e223441b890303ca008c4f385d90bae02ac05785510aca16442ad8c791abe17dc5de81ff025a0eb421b808f06220a5c000408f802603cc7858c4b11bd023608e808d104e308c43d408d811a047463c80230bb2175c2f185510aca156c2bb8bd317b6009c04789331185023e1308d5f02e602ca046c11d047231e401185d90bc615442b2857717a609840a281d30a8d012608e800f009221ec007804902b6003c0248827001e0044024811d0046175c5a4808d011e298c3088123075a068442f87b3189617c4429408f801e012441b408d801e012441b8017001e0044024811d0046178c2bb85d7169217642c88dd114a6298c30881d3086e048c1d68f2f03a2004c42f838f0622072c1358b008093047401185d70ab617642a8808d0932023c02488b5136e101a047c6db18461b92046c11d11861c4c533897c80f30eac030c01718c900be00b868e80472e845f1400f802e003c1d58d04801f256c011800f001a00bc46184bf0bb215440308c9b01522f6a030c49d06460382017c03d005e008426d402f86ca005c008803d1742175c5a485d90b2201840078503005e369c4aa81b51ac6004a030c06b00c2199c3dd4061896e0894309403d802e377a011c011001e003443d8ba10bb21644011402f802e08dc28181df040a2b2c0094023802e08dc2818c6505e22b2c1d5885f0026358c429401983e21d84672401380260dac011801911e6006401187570032008c370801100a200bc44480131066059421088f480470184008807900260d8c0238023005e00f44b488bb10d20a640f28d80807b004c1b1806105b60a9c008829b007a055440f84c515e900f676680128047004c1b5802300260d8c37e402380c20e5c047808d004600f2047c013005e0dac36c408d80460184008815b0ac21c12040caa50021018603080810a82004a040c94100262534427801106d61bdc0468774805f00bc009808f002215040408869109e1ce471585bd0b0a018442d83670182080c10d40818026023c2a0801103ce02044a6806112d22e2414c8d8106d61c12040c013011e150410c801101021dd4218829b1bba051467b8c131c6206ac53b40818026023c017854109fe00440a58bd30aaa16ec7158c971e5a020414e8ea5128100be009808f046e35cc009801108422634435878f129e052c017408f803220cc008875700461b840308407011a23ca00cc019011e21a204cc0470679023e00b8019002613ec210886b011e1ebc5ae8b5f1d4a0e2c427850f10b5023e00980190e7203a4087823f059501f61b2804680330064011c36b0025006603e808f07aa008c00c8061013222ea047c08f0046004c1b68984811f01e4011801900fa026445c402380261084011808f029e018471480e305620042071c96b0b021dfa047c07d004601e404780210132049407181b5002202343c54125803222ea071c08f0042038c011812300fa052c6a840e38046048c03e84250efd023e402802300260d8c00883e30fed01f600b8013021e13cc25280e90046023c402807d1d4a05445208984811f004c08780e9003201841b3808e80c30d8c00940238026038c01186bb047e388c0f84023831e08e4092806100461bda030c6bb00420b6c00981690e06353c09286fd01321b640308018824b004c071c10f01d21c12062c2390189018614f81370296) (q (ReplayFast.packedGroup 6 0x12fc2ec8591002201640098d97080e04740018079047215942a885db09160e94021884d0392252202cc003047212dc0be816b002201e425f85d90aa201641268d0907d501660018079047205341cf82a702ce016422f8089162a02545924059800608e408e839f054e01645e580ed11060cb405280f915de33fc0018187158505ce5e9884c82cf00440018235097e17642c885510b6e01e4070814500c20e2c0b9840d1902059a0b9cbd30499059e2db8d0b082210c442640798006169c03c41578aca15440884079800604fc0018079097e17640d0816709ae042c0b981570332004a0b9c231080d042e25b810a82cf01e40d08003097e176425b81650026055c0b3810b10c9059e33a800282cb0b4403585c701c6115c0a14079800608d403c4157871a072a001c1c1000504e611b83ab0091049616281218706004a05cc3a902e60c9c1cd83cd020a2972001c1250172066c0908179097e2884001819b0f6e10641eb8156824b0594090c0b9033604840928cd70c91049609080b9033612dc09287d902160472092c0010172048425f85e30aee288406c819b0271048605c819b024206843d38f0f0346004a090c4bf144215440c840b9800212fc51085510172199418b83bd0242059c092819197a604ac1484125832204943d341678172000433283bd0242288409cc5510f6e3424396412186c2288405c80010cca0ef47318c4d08660c5c55580110b220f0c00981391b2e049421340b9800212fc51081670242398c0cb8003891604ac66880b90c4a000c40d4167876e12bc0b340b999a202e42c5419794421f2c0cb812119723ae416e8427000618943ea417983361f4425f81ad0f9504860bc83650006056c0e381210f4e20bc0ce8838838f21643db887f033b069469d4179832206744178859047e05e439a419d858206741f28406833b06741558572833b06746be83970f59049611f8124833b075c5fa4191886210cc3d58433097e175c5a483a50a020c5c3d387b70b72344a0bccba10bc615dc6ad87aa824b35f42fb838b13e9033e0fc8ad516f1032e2188dc681731fd41cb8800814b08e425a81eb014e02942e58bf9038d027e00984bf0bb6122c73c8d11171218841c78ecb0ee501f614c8010808b0fec76d80be804b009402281d0804b01f443c81e7004a02e413f407d804a09fc4cd8045120219840f7402f8b8a08ba012c02f00fa004c0228901042e033c008809f133621e44d3823706ca25ec78b8aaf12ba02a46ab8024805f027c4d388c1048612844cd887903ce0114480802f06ca004c4bd80fb1cde0c741fa85fb0aca1674603868d03060b14217404590f2027c092825f1a1a269c02280ca824b0e940bc8239024905e604f825f1a1a032e0fb8814813f027c26b80ca813f21e40f3807d0026027c13f899b1a5e339c4bd81e5013e266c43c807d002634bc0ee40b980fa004c673819c813f0d9403e8013095a25ec1b4899b013e257404683ad1722004204fc36900fa34bc0098879013e02e40bc897a817301ac11c80b91811027e40a887903ce0a1c48084ad07ce08ec0ec407d873e00bc4808a6910f201f40fe895d03fe269c686809f032200841cb897a83ff01f4441802f120221e4534839f0d36135c1db83c707e20cd407881ff0476280c29741fd80fa00bc480887914d20e7c0fe84d7076e0f1c1f8833501e2150c0ffc19112ce011c0918cc683fb21e40178901134e34341228815005e240443c823f03ef079c0ecce8d0f3901f61968879005e076478f8ef700fa3a2c68680f103f9076601789010472053427a89a7027e011203ec33500fa19ac4d3419183ce2d8431981f709922edc2ac822d05b2064411c881483a3051c480419d804225ea065ce77134d027e480807d133620544ae8f1f118e027c1b0897b13c60c1c5b0856b10f23944319409f933625741cb836112f501f678f895d072a21e45a98632808b011411f899b0d3600844bd807d12ba027c091871110f208e425a819d04c2074c0e8839f065a220c0a681fb023e05140298b8f17da04f40788183019633fa08fc11f030e31fa0e8c0131e2e00420cec5710ade15942248b49180e0e7c0c180131cae0b9a04fc07d12ba008402389e312f608fc4cd8e25013e15c42ba859d0b6206740098e99063a0dec16f83de833b159411c869b073e220c0fd882b10f2079c2a98e7f180d01f611f81d8808b2304250823f133629a443c8045075e30547378cfd171a17ec3008145033a159440a82391191011643c823f04be004c04d839f065a0eb41c280f103fe01f40e88bc1008a3c7a0ffc87901e201f40fec90103a209145e0819d102901f64cd890110f229a40788e5d12ce15ac09184c900fa1c420fbc4910bd107be4bd81ef120207dc4d3890102460e4c7128571069221e20fbc97b095a13d4520887883df08dc03c897b07263c7c513887883cb0f541d4832500423c7c0f281ef024624040fac23700c107be1ee85ad0aa21e945e941e5875a31b474c89a7095a02320eec71103ce339c4bd84ad03ba0eb404641dd89221c4431a8a5712010766122887883a30a3472e417982f205145e9854f0aae166c2cb8314839b0d8475d411197a62f6c0a28110802f005c17241c7802e0b5a0ddc01703ed06ce00b8b5c835f005c76c41ab802e0ffa08cc0170231063e00b868882fb) (ReplayFast.packedGroup 6 0x8ec22a860e81330264143860d006a13d40a680e309da00940708693080d053604c82870196183401a809f004a0fdc21981b0813305fc04c8153008902660bf84ed09ea038c0088187055208e40a68013080e0c7477f838b0c1a39dc0c48839105e139c04c4189831230ac53c836b0dc506262ca85990b7615645e9814b0eba27a43a9418782fe13b420384f504720534009883706d63c44372417f808a06dc1288cd7061505c6241838080db131456d4063817e3324319404580c618e4252860d09ea04540c481cf017a01141a984e900da0044262845300ae05fc552406d8c72129403184f50312183408a80bd008a0d4c274832f0022061c11c821f00ae01b42298039154902f60dd82b6808b18e40318045159e02f2022c639094a018c0c4804509ea18340b880111cee1314036815500ae2a343158b07068207c2022c639030e018c252860d09ea0a9c628833b07ce34ac03682e3008906261b58638830f0d8c31c406d80c601b431c417f82aa00440c980330b5605840bd406380c62a8a0b8c0a702e105e6187801082e72e9c0384049829601220b5c4310049011612a825309ea111c232403d807a140c071816b185a35fc0ef8045042a3b84211860d04b905ae0ef850307721192022c02106e900060008044804b00040124167800209fa0acc001089904e600085ce806b000401a413780021e9209ac0010ad904ae0008d28823b000466e411980023c7a089c001112104460008daa821700046f841038002196a080c00111f903f6000894681f3000445640f380021fca076c00110ad038600088e081b300044ab40cb800220ea05bc001105102ce0008862815f00043cc40ab80021ffa052c0011021027e00087d6812b000440e40898002191a03dc00112c901ce000898280e30004440406980021f12033c0010ef5019600087b480b70004395405980021cfa024c0010ebd010e00087868083048c78c403b9bc6004a00ec145047205341cf81fb1106005e415811e800300046aa400f847204d2001c3af00e900060008003003a07b40f584b3001e005c0aa83a11cae10ec2808d4104ea38e436b846506d230f402b81cd0202040c0204017827e000a007c003003a07ac006c1a91cae10ec2808e3917a9000e007844b07f23ad421d800d0006102c0cf4003897e17642a88565003a003c21d8f1b0026003401d81e30bae2d24001801703be2f0c0f9887b106e0ebc689403b822202fa00bc00f003a07b40f5890707820034034843b090e12cc01d8239002d00ee26584cd037a0464089400d801e10ec78d8013003a07b40f589070782395c0f18487097e175c5a485d90aa212cc006846d01e6181c71c818d1b5e01ec07e8043040a132c266803a8087000c40b8d4b10f500ee0f681eb011235e4033400f803a07ac24384bf0bc615dc2ec85650aa212cc1fc800d091600ec007895b1cae10ec1d080f3031a35046d78c2d073e06fc2c584cd00e63342007c01d0472241c21d864f03d6121c25980430996012400782010526117c137818e801f010c22f800e80932e3c0ac400f8472241c327801d03da07ac0de80651536270c14582d30632003c0084043803a08e448384bf0bbe2f94259800d0092010c0af820100b2074c0bf804b073e2d9c0088a1f14962a9202cc907087611945508318808708e4024843b07f2107c1cf8d40807700740f581e3090e12fc2ec85650716011c021803b0006011c72b84ed030632fc02c8df911f100ee00e81eb0716121c0238043097e17642a8846d0c1a016200ec01d007608e41fc80ab00262a1408e84b3004e0c6c25f85d90b2215440018071075601ac08980a900b62b8c455897c80e300740d4803b803a0fe454280ab0966009c18d803b00e201e61d18501062e0fca038c4bf0bb21544236403b87f2004c08e84bf0bb2154400188ab022e2f4c43d401d87f202ac54284b3004e0c6c00e803b023a004c25f83f9013e19144558cd080770fe40558a85015e12cc013864f031204dc1fc82c30166019403880e1034e00ec25d407180ca000c5c48013063612fc2ec859d120e0b1418182fb054e0dfc0788071016e0422038c011096e08a41a5401d827e0fe405584b3004e0fe44ad89070a0210fc71640078036001c00e807080e7000c03981c91c8e1eca039c0030fa6386441b40598006131c1ca8cbf07ae237a006c05907aa000c03c800d023a011c3c1879f136602a403983ab06021ca470d809480e7000c006811d0f3e01e46f6814517420384095875a801b01e4001805900e61e7c0068779072a02946308a20814b13b40f4400d800601cc3cf800d0eb618b400084bf0bc615dc06c40738752000c02c84b706ca01cc701809583ea1d6a03cc0030e7901d6771801280b30004001805900ea1d6c001862d097e04ac1de879e80eb0164282803d0272256a02cc0030f29010e14180e08007042c0018075008604fc0014043897e17642db8043028a059c2a8807900b2032c04a8bd3105d025603c8043028a12fc2ec85b700b2032c08e8551012a2f4c42c4095808612fc2ec81450aa2000c22e84bf0bc615dc7878d1517ea37ec144801280b312dc25f85d90086051403c8247146e12fc2ec855102e5010e0b384bf0bb2164408e8079096e004402c80131b2e101c0218247012a3c3c4a44095897e3c1c2ec404382ce))) (q (q (ReplayFast.packedGroup 6 0x5400680aa802b0114039823f0002065409f8046801f079c006ce8d0085001609b86328003000408c803d001a0004002800f02d60382002c23900ba001400a8cf3193e024c087400f801a003c04980170365003e0078239001a00040b58031028a011403d80f9096a014c046813d07da060c0e98184802f00c401180b9016e005a011c0930242004c06180c1002d003e11e823900020114006808d004a33d4218807b012606cc018809b075a048400980c301e203045e0882b028a047a006c03d00020114006816b00f50036006800102d603f2006c001001a05ac09f80d8801b02340f380250862038411f80fb006a241c162812f0b3d00060078045004a131c04681e7000201cc0978bc31705000604681e7001a00942638027004600d472b890703060b140758001045a0ebc2b4856b0b421804541837a804f003c01e800d022208fc01381008047127c046800f007a003401184df02ae17ea011c2cd00c5003e0068045004a10cc26380ab012a0294097800f120e00d41fb849f0072008c0338473063601d407b83ad01e200bc25a813b090a07d40b48159192900be09c8069005e2eaa01cc49f098e0c741d7831108e636442c7822b166d003e162859f01d5003600784230962395c006818b00f203a2013c3ab021a038c035823901d6009c0d582f708ae09b401c406783ce023202fc151140204745978ab906f22caa008c011147a047459140118022045451f405b82a62a42013c02305e900860108155004d013658e8141163d009e1b1802700420d940228661044e044c12a813715e501065928a4302822cb2013c3a906c6009401380a9016a02ec020805f1556186473580890c62040a020c1f506ca009c02f832504520d840b38025026e055402a804d00b2016c0338529015d009e0208363064a0d4414a8361004e0094219812b017d009e1b18045004a0104219832506a20a541b28167096a049453d83290cc2048c666814f1386009c1fa8e29081d048e14a8025096a040c03889c30196048c7128571004e16dc1fa8408824b0114012843314d2053403880ed072a05e42e685d10b1a0eb41d7812505c1053601284330257053c6ee404186c60c941a8829506c2009402f80a500ca010408c80f3072a04aa020c36300be0194194832514f60d8c02f804506c20294044836502ce18640fa89fd013e0564020412b825605320a4c071072e0b6c0a483a5004a02342e685bb0bd22edc5a481f50196110c2044171804a02342e685bb0a6a119c20440fb893e0fdc07d410d871a04320a8c15116650596097802482b71114299415393d605045494151966a0de455d414d891a15f20a5c0250296000c09b414981da0694012414380620482008c2b90021050615d8010823b0af40084115857e0042027c04f00210146028801082170a5c00840ff86ee095a009c385002503de1c4801281d70b4400940c385aa004a060c0f7002502e61e28012816f0f2400940998766004a049c39f002500c61968012803b14045ea4003812610dc01e80cb14d201c409f80bf0062004c0018395028603b2001c07114d200f4065813f017e00c40098099047e009404681030b1617a429a85fb176e000c2218021023a00742ee4031847e02341c68c1508d200c2049c093027e02fa049c093002600f40658a6900e2023411f8544812704fc05f809302ca03b2049c395013200f40658a6900e20234049409980e2023423484a1093e02dc01a89070472066402f8011058a05f407680b31ace02fa049c23f177100c6018849f0069023604c80cb008a01c4012843308620194076813f0472059405f8013000602341d5806b098e0c7452c8092813300f403284330049024e1be85a30b4215ac2ff8e4280070eb4001408d804202ca031c3ad1dc6042a022c639008a235c031808d08a62d8c3078ad1000a2db2046c09904be024c02288d703c21d3a031c0930c72055400880990c1a39dc59d8063018233241a3812302a5018e0498063087a011446b86390c1a12940468cd702aa118420581e902e206bc2d940938472024c08a8cf50bfa0112049c63909ea038c1774063808a18e400880990c1a39dc27a8063012602fc0da8ea506e2332423681e70aaa16ec05c880d0e161e540ea80510ac502e664b880f0f2e03ac386409380c618e404c860d1cee13d404980e31dfe13b41c5815106d6004425280b91df2056c42680ff10c102e60f884030e6d024e31c80631cee024c1b18150812718e473b80930172138c77c40b9812602640318639002202e43d6837102b6048c0a040b9891a026431c8011094a39dc0ea81490302056c1f383710476011c5b04093891a02640318639002202e439b837102b6048c06187350cd6004c1c686350126175205cc48d0c72026403188d70022129430684f5029a1c8c30f837103e2048c06184030e420e34205801300ae02e46288346829b026431c84a51cee10d473181f10ae2148c5cb40c1898a05ea031c639002213d473b806301c608e46bb8013063a0cdc023848f0a620fbc60c8d7516fa164c1f5885317a635a41b585ea80c7026473b8337008e18e425284f500c605340608a4102a70dac0b040c18c72004473b8099066e011c03183ef091e1cf43d98ae50181053631c80111cee026419b804707de055424786330e7a1ecc0ea8cab15e2) (ReplayFast.packedGroup 6 0x76a006c47900020ada004c007000a00540048bc5010211845188091141500260038005002a0024006816100ae2862006c015004208e402b8a3d010201240ad8461025a134a004c007000a0084004807b147a020450c83eb08c218ac5058cbd1e6a01ca004c007000a005402b8081143211845058073047204b479940078006001c0028015004200cc30b82a70bf22864004800d00e6282a006c02119360a9a004cc9b02c10016027804b002a0084002835b00120bf452f85ab03e100260028017022a00241ab8b2706b6005401081f1006a00340384009800a0d6c00a801103e1001602580150042000c6908141023a005c004800501ba037c0078aad00b603446568d8515ea11847998072801f008415382ed05c60bac0078011809600540c985aa801f000c02a835901a603940a180250211001602580150042000c02a8039054e0b8c175819315ba16ac1ac80d315c2050c1bc8025156d0006001807f00de0002001c015000600c41ad801101ce014c051845308c2001406a811b001e00c40228074801f000c0738045001d0016008805308c2000c0738031014600bc010835906b6011404e852d14b618ac02d803903e200d406f8005156600ea008c00306b6000c073801701420d641aa801101ca005c0088a4b0212004c174805e801f01b451d808b15ad000e0188002801300540f8400380f600bc00480450006170401a8019003607a400e8021008e0fac2c58af50bf63324220805d0c220036007800c803b0114153802d069e07c4028806d151d006e01e8ea500ce0a9c1f58a3d003a041c00d401d955a28f454880db01de07c200cc00300f6002401e815508f23a9431d83eb147a006401b801b810629ca00cc5271479000e017807b0012006401e800308f218ec00d801d01020c24232401d808a00bc6168d7f05fa114c0208074803700dc01140038012000c01082a6800700bc03d8009003218ac230801700a6011404080bd0a7e000c582401982de05b403f8c2d003e147c00e4003800601aa004c3ab00f6011401e804900ce05540288009002e15fc00c805900d2006c03680788037011422a807680130114028815500f601f40af816d0012006c00f805300520bf407a804d004e01b4031806100ca137402e407d808a055403d846100330144315806d1626021c538810501de006203dc01500ad01de028807680f32c7c08e8a3a809b013451d4077810a2c140ba806280eb02142518063010a05dc1528415162d01a66468b6505e5000e0bc800300d222ba001c003019d0066001801880e7000c1a04071800609da037c003176101b600187608003082c000406b800623fa034c00315a9019e77f800080cb000c63c40638006223a030c0030f710176001829080b3000c0e2405589520002029c4a70001014600182548083000c12d403f898a000201ec4c3000100b61b880008053029c03b401780020dac0148021007a00b47248051002e00fc0b08af8805b00a40008021007a130c0168af90082014607182a68083005c0b0402d854e326c6088b9a8053008456f803d152e005c5928029005a01041ad8ab1012e17d428e858702ba02c403e810b006232341638b32805b005c01689ad02b500f601e801703262c940108031191a03340ad4043856e008452f403d83260154040401795be01bc52180df03722a5c072801680730004262806d142a050456c40358072000401e80350f360e4c3cf812f0086058c77f81168093323c000403d8756024c3be831d186a1e7a01ac79f00921d0401a878906ca00f40f84035800200d41b981f0806b1e7c024877d006a1d02024c7410f3e01241b481f080930eac02180490f3600845e687888093000427e80e31e4e00843c4812f1bb9010e00084331dfe1cb201ec77d006a00e60108788806b069421880c880070004262800280631084000402f86ce0002013caf715ea050450c402581fe0cc45034023809e18a200ec2b70101005e1ad8080800700042a080170006035c01082a70c26055402b8af5003a2862001c001002e035c01082a7008a08dc27f8613022e09cc13c8c3f00ae070c001802500460ebc66483a5011e262a012c3570a420202011c2a7164e291400ec05107d5005e01082a7046e00540ad81f1002e2bd43098160802f000421084ff178a05540988a3d03be349200ac36b0001003e1d78030801b000425383ad075e0d7c0498c8d0241001610e80be800300840004003846e024c0304001801a011c0008003000a0092000c0010007000c01e81368003003402380010c6500360a38002800b02cc00081328007005c0068005008a000c032807113c60004023858b0ae200ba002c00d001e011c0008004801f000400b800d008e01140f38239018a05cc2a6814b0269003600b800d0166003c00a80aa801f011400680730166005c088800e801b005c00689e3003a008c0768317004e0e3c04c85f0805f391c02c4027808a01c411f85010cbe05c2011c0450291007600b800d0002008c2aa854f0ab215442dd8b49176e15c40128307027e009c11f8bf503a600bc07985f109c20072017c14f0761009e01280451a0e0252011cbdb015a0da40b34017819600340008017004a04fc095809e802f032c4f18001008e13242ac802500922f4a006c00d02ca101a006c04502ca01cc05981e7047e)) (q (ReplayFast.packedGroup 1 0xc40028015000e00241ad800d001e000400181f900860adc005827b16ee28f44fb89eb0056025c063851d0a12049c0948085197a28b2007ca190002) (ReplayFast.packedGroup 0 0x1f8045005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23493 : (runProg 6 (evenMask 217) (s23493,get4 s23493 0) p23493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h8 h28 h29 h30 h64 h78 h80 h84 h90 h93 h100 h107 h108 h114 h116 h117 h118 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23493 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5276,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1369,(R Z6769 u28 28),Z1369,Z1369⟩,(R u121 (R u117 Z2551 117) 121),Z3886⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z5417 u90 90),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u1 Z1672 1),(R Z7097 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2957 121),(R Z4506 u100 100)⟩,⟨⟨(R u78 Z684 78),(R Z5641 u114 114),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u71 Z2013 71),Z7547,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u120 Z3304 120) 126),Z4866⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5782,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z2332,Z3651,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5316 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6807,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u120 (R u116 Z2697 116) 120),(R Z4138 u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z5452 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1734,Z7153,Z1734,Z1734⟩,(R u57 Z3031 57),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R u8 Z775 8),(R Z5671 u100 100),(R u8 Z775 8),(R u8 Z775 8)⟩,⟨(R u57 Z2100 57),(R Z7736 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3427,(R Z5062 u84 84)⟩,⟨⟨(R Z1100 u30 30),Z5846,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u126 Z2386 126),Z3739,(R Z5185 u84 84)⟩⟩,⟨⟨⟨Z87,(R (R Z5355 u90 90) u100 100),Z87,Z87⟩,⟨Z1560,(R Z6842 u28 28),Z1560,Z1560⟩,(R u120 (R u117 Z2855 117) 120),Z4228⟩,⟨⟨Z496,(R Z5497 u114 114),Z496,Z496⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z7401 u28 28) u80 80),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u116 (R u108 Z3105 108) 116),(R Z4784 u90 90)⟩,⟨⟨(R u65 Z856 65),Z5709,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2160 u44 44),Z3521,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R u71 Z1161 71),(R (R Z6310 u28 28) u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2435,Z3784,Z5214⟩⟩,⟨⟨⟨Z247,(R Z5377 u90 90),Z247,Z247⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6896,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2923 116) 120),Z4332⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5606,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1945,(R (R Z7450 u28 28) u80 80),Z1945,Z1945⟩,(R (R Z3235 u61 61) u64 64),Z4830⟩,⟨⟨Z919,Z5745,Z919,Z919⟩,(R u108 (R u107 Z2269 107) 108),Z3579,(R Z5126 u84 84)⟩,⟨⟨(R (R Z1229 u72 72) u84 84),Z6720,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,(R (R Z2479 u44 44) u64 64),Z3863,(R Z5251 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5290,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1384,(R Z6782 u80 80),Z1384,Z1384⟩,(R Z2581 u52 52),(R Z3988 u90 90)⟩,⟨⟨(R u8 (R u7 Z338 7) 8),Z5435,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u65 Z1695 65),Z7120,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R u121 Z2964 121) u125 125),Z4524⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z5652,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u71 Z2022 71),(R Z7592 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3319,Z4881⟩,⟨⟨(R u117 Z1056 117),Z5821,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2346 u125 125),Z3668,(R Z5156 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5325 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6813,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4162 u84 84)⟩,⟨⟨Z440,Z5457,Z440,Z440⟩,⟨(R Z1760 u100 100),(R Z7197 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z3048 121),(R Z4758 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5685 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2117 121),(R Z7747 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3437,(R (R Z5067 u84 84) u114 114)⟩,⟨⟨Z1104,Z5868,Z1104,Z1104⟩,(R u126 (R u78 Z2393 78) 126),Z3757,(R (R Z5196 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5361 u90 90) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1586,Z6848,Z1586,Z1586⟩,(R u117 Z2862 117),Z4252⟩,⟨⟨Z520,Z5508,Z520,Z520⟩,⟨(R (R (R Z1897 u5 5) u39 39) u53 53),(R (R Z7413 u28 28) u80 80),(R (R (R Z1897 u5 5) u39 39) u53 53),(R (R (R Z1897 u5 5) u39 39) u53 53)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z4789 u90 90)⟩,⟨⟨Z877,Z5716,Z877,Z877⟩,(R u108 Z2166 108),Z3530,(R Z5094 u84 84)⟩,⟨⟨(R u71 Z1169 71),(R Z6362 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2440 107),Z3825,(R Z5235 u100 100)⟩⟩,⟨⟨⟨Z292,(R (R Z5391 u90 90) u114 114),Z292,Z292⟩,⟨Z1637,(R Z6941 u80 80),Z1637,Z1637⟩,(R u57 Z2940 57),Z4366⟩,⟨⟨(R u108 Z587 108),(R Z5611 u114 114),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1957,(R Z7469 u80 80),Z1957,Z1957⟩,(R Z3258 u125 125),(R Z4838 u100 100)⟩,⟨⟨(R Z964 u84 84),(R Z5762 u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u108 (R u107 Z2275 107) 108),Z3595,(R (R Z5131 u84 84) u100 100)⟩,⟨⟨(R u57 (R u29 Z1248 29) 57),Z6737,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,(R u108 Z2485 108),Z3873,(R Z5257 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1391,(R Z6786 u80 80),Z1391,Z1391⟩,(R Z2586 u52 52),Z4018⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z5441,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u65 Z1703 65),(R Z7129 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 (R u57 Z2972 57) 62),Z4564⟩,⟨⟨(R u78 Z703 78),(R (R Z5657 u100 100) u114 114),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u8 Z2048 8),(R Z7633 u28 28),(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z3339,(R Z4892 u114 114)⟩,⟨⟨Z1077,(R Z5827 u114 114),Z1077,Z1077⟩,(R u62 Z2356 62),Z3708,(R Z5170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5342 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z6829 u28 28),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R u62 Z2789 62),(R Z4182 u84 84)⟩,⟨⟨(R Z462 u14 14),Z5465,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7252 u28 28),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4763 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5691 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7753 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3477,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z1114,(R Z5990 u28 28),Z1114,Z1114⟩,(R (R (R Z2423 u15 15) u39 39) u43 43),Z3762,(R Z5201 u90 90)⟩⟩,⟨⟨⟨Z161,(R Z5366 u90 90),Z161,Z161⟩,⟨Z1598,Z6858,Z1598,Z1598⟩,(R u120 (R u116 Z2909 116) 120),(R Z4276 u90 90)⟩,⟨⟨(R u107 Z535 107),(R Z5591 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u117 Z1905 117),(R Z7436 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 Z3206 126),(R Z4794 u90 90)⟩,⟨⟨Z887,Z5730,Z887,Z887⟩,Z2187,Z3564,(R (R Z5115 u84 84) u100 100)⟩,⟨⟨(R u71 Z1175 71),(R Z6542 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u107 Z2446 107),Z3837,Z5240⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5397 u90 90) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1654,(R Z6992 u28 28),Z1654,Z1654⟩,(R u57 Z2947 57),(R Z4470 u100 100)⟩,⟨⟨Z599,Z5625,Z599,Z599⟩,⟨Z1968,(R Z7512 u28 28),Z1968,Z1968⟩,(R Z3263 u125 125),(R Z4847 u100 100)⟩,⟨⟨Z969,(R Z5768 u114 114),Z969,Z969⟩,(R u108 Z2284 108),Z3615,(R (R Z5137 u84 84) u100 100)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z6743,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u108 Z2497 108),Z3877,(R Z5262 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5305,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1427,(R Z6796 u28 28),Z1427,Z1427⟩,(R Z2637 u52 52),Z4042⟩,⟨⟨(R u1 Z392 1),(R Z5446 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1723,(R Z7136 u28 28),Z1723,Z1723⟩,(R u57 Z3019 57),Z4644⟩,⟨⟨(R u71 Z746 71),(R Z5665 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z2078 u72 72) u100 100),(R Z7696 u28 28),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,Z3415,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨Z1083,(R Z5838 u114 114),Z1083,Z1083⟩,(R u126 Z2377 126),Z3715,(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5347 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6834,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R (R (R (R Z2848 u23 23) u39 39) u53 53) u56 56),(R Z4206 u100 100)⟩,⟨⟨(R u78 Z479 78),Z5481,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1819,(R Z7355 u28 28),Z1819,Z1819⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4772 u100 100)⟩,⟨⟨(R u65 Z849 65),(R (R Z5697 u100 100) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2145,Z7771,Z2145,Z2145⟩,Z3510,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R Z1126 u118 118),Z6018,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2431,Z3778,Z5209⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5372 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1603 u93 93),Z6864,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u120 Z2913 120),(R Z4306 u90 90)⟩,⟨⟨Z547,Z5598,Z547,Z547⟩,⟨Z1919,(R (R Z7445 u28 28) u80 80),Z1919,Z1919⟩,Z3231,Z4805⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5737,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R u108 (R u107 Z2222 107) 108),Z3570,(R Z5120 u84 84)⟩,⟨⟨Z1210,Z6610,Z1210,Z1210⟩,Z2463,Z3859,Z5246⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5406 u90 90) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1658 u80 80),(R (R Z7072 u28 28) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u121 Z2952 121),(R Z4486 u100 100)⟩,⟨⟨(R u78 Z632 78),(R Z5632 u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1976 u118 118),(R Z7526 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3294 126),(R Z4853 u114 114)⟩,⟨⟨Z982,(R Z5774 u114 114),Z982,Z982⟩,Z2310,Z3620,(R (R Z5142 u84 84) u114 114)⟩,⟨⟨Z1341,Z6756,Z1341,Z1341⟩,(R u121 (R u117 Z2544 117) 121),Z3881,Z5270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5285,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1372,(R Z6779 u80 80),Z1372,Z1372⟩,Z2566,(R Z3978 u84 84)⟩,⟨⟨(R u8 (R u7 Z335 7) 8),(R Z5431 u100 100),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u65 Z1689 65),Z7100,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2961 121),(R Z4510 u100 100)⟩,⟨⟨(R u78 Z686 78),(R Z5642 u114 114),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u71 Z2016 71),(R Z7578 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u120 Z3305 120) 126),Z4876⟩,⟨⟨Z1023,Z5788,Z1023,Z1023⟩,(R Z2342 u125 125),Z3656,(R (R Z5151 u84 84) u114 114)⟩⟩,⟨⟨⟨Z35,(R Z5317 u90 90),Z35,Z35⟩,⟨(R Z1443 u90 90),(R Z6808 u28 28),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u65 Z428 65),(R Z5453 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1743,Z7155,Z1743,Z1743⟩,(R u57 Z3033 57),(R Z4755 u84 84)⟩,⟨⟨Z777,(R Z5680 u100 100),Z777,Z777⟩,⟨(R u57 Z2102 57),(R Z7741 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3430,(R Z5063 u84 84)⟩,⟨⟨(R Z1101 u30 30),Z5852,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u126 Z2388 126),Z3741,(R Z5192 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5356 u90 90) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u29 Z1566 29),(R Z6843 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u120 Z2856 120),(R Z4230 u114 114)⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5498 u114 114),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7403 u80 80),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u116 (R u108 Z3114 108) 116),(R Z4786 u90 90)⟩,⟨⟨Z859,Z5710,Z859,Z859⟩,Z2161,Z3522,(R Z5089 u84 84)⟩,⟨⟨(R u71 Z1163 71),(R Z6322 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2437,Z3789,(R Z5216 u114 114)⟩⟩,⟨⟨⟨(R u8 Z263 8),(R Z5380 u90 90),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6902 u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u120 Z2924 120),Z4340⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5607,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1951,(R Z7461 u80 80),Z1951,Z1951⟩,Z3254,Z4831⟩,⟨⟨Z921,Z5746,Z921,Z921⟩,(R u108 (R u107 Z2271 107) 108),Z3589,(R (R Z5127 u84 84) u100 100)⟩,⟨⟨Z1235,(R Z6721 u28 28),Z1235,Z1235⟩,(R (R Z2480 u44 44) u64 64),Z3864,(R (R Z5252 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5291,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1388,(R (R Z6783 u28 28) u80 80),Z1388,Z1388⟩,(R Z2582 u52 52),Z3990⟩,⟨⟨(R u8 (R u7 Z339 7) 8),Z5436,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u65 Z1698 65),Z7121,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4530 u114 114)⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5653 u100 100),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u71 Z2023 71),(R Z7594 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3323,(R Z4883 u114 114)⟩,⟨⟨(R u117 Z1062 117),Z5822,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2348,Z3672,(R Z5165 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5326 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1459 29),Z6818,(R u29 Z1459 29),(R u29 Z1459 29)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4166 u84 84) u114 114)⟩,⟨⟨Z450,(R Z5458 u114 114),Z450,Z450⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z7248 u28 28),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u121 Z3055 121),(R Z4760 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5686 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2119 121),(R Z7748 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3443,(R Z5071 u84 84)⟩,⟨⟨Z1105,Z5958,Z1105,Z1105⟩,(R u126 (R u78 Z2394 78) 126),Z3758,(R Z5197 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5362 u90 90) u100 100),Z141,Z141⟩,⟨Z1588,Z6849,Z1588,Z1588⟩,(R u117 Z2863 117),(R Z4264 u90 90)⟩,⟨⟨Z522,(R Z5587 u100 100),Z522,Z522⟩,⟨Z1899,(R Z7415 u80 80),Z1899,Z1899⟩,(R u126 Z3202 126),(R Z4791 u90 90)⟩,⟨⟨Z879,Z5725,Z879,Z879⟩,(R u108 Z2173 108),Z3531,(R Z5095 u84 84)⟩,⟨⟨(R u71 Z1171 71),Z6370,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2441,Z3830,Z5236⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z5392 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1643,(R Z6949 u28 28),Z1643,Z1643⟩,(R u57 Z2941 57),(R Z4422 u100 100)⟩,⟨⟨(R u108 Z588 108),Z5612,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1961,(R Z7491 u28 28),Z1961,Z1961⟩,(R Z3259 u125 125),(R Z4839 u100 100)⟩,⟨⟨(R Z966 u84 84),Z5763,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u108 (R u107 Z2278 107) 108),Z3596,(R (R (R Z5132 u84 84) u100 100) u114 114)⟩,⟨⟨(R u121 Z1276 121),(R Z6738 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 Z2486 108),Z3874,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5297,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1392,(R Z6787 u80 80),Z1392,Z1392⟩,Z2613,Z4022⟩,⟨⟨(R u8 (R u7 Z343 7) 8),Z5442,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u65 Z1704 65),(R Z7130 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4566 u114 114)⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z5661 u100 100),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u120 Z2059 120),(R Z7688 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3341,(R Z4893 u114 114)⟩,⟨⟨Z1079,Z5830,Z1079,Z1079⟩,(R u62 Z2360 62),Z3710,(R Z5171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5344 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z6830,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,(R u62 Z2790 62),(R Z4184 u84 84)⟩,⟨⟨(R u78 Z467 78),Z5466,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z7267,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,(R u121 Z3059 121),(R Z4766 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5692 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2126 121),(R Z7754 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3491,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩,⟨⟨Z1116,Z5998,Z1116,Z1116⟩,(R u107 Z2428 107),Z3763,(R (R Z5202 u90 90) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z5367 u90 90) u114 114),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R Z1600 u93 93),Z6860,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4284 u90 90)⟩,⟨⟨(R u107 Z538 107),(R (R Z5592 u100 100) u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u117 Z1909 117),(R Z7437 u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 Z3209 126),(R Z4797 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5731,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u108 (R u107 Z2216 107) 108),Z3566,(R Z5116 u84 84)⟩,⟨⟨Z1182,(R Z6550 u28 28),Z1182,Z1182⟩,Z2451,Z3840,(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5398 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1655 u80 80),(R Z6993 u28 28),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R u57 Z2948 57) u61 61),(R Z4472 u100 100)⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),(R Z5626 u114 114),(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨(R Z1971 u118 118),(R Z7522 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 Z3291 126),(R Z4848 u100 100)⟩,⟨⟨Z971,Z5769,Z971,Z971⟩,(R u108 Z2287 108),Z3616,(R Z5138 u84 84)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z6749 u80 80),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R Z2504 u80 80),Z3878,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5306,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1430,Z6798,Z1430,Z1430⟩,(R u116 Z2646 116),Z4044⟩,⟨⟨(R u1 Z398 1),(R Z5447 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1724,Z7145,Z1724,Z1724⟩,(R u57 Z3020 57),(R Z4688 u114 114)⟩,⟨⟨(R u71 Z748 71),(R (R Z5666 u100 100) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2083,Z7707,Z2083,Z2083⟩,Z3422,(R Z5058 u84 84)⟩,⟨⟨Z1088,(R Z5841 u114 114),Z1088,Z1088⟩,(R u126 Z2380 126),Z3733,(R Z5177 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5350 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1553,(R Z6839 u28 28),Z1553,Z1553⟩,(R u120 (R u117 Z2852 117) 120),Z4214⟩,⟨⟨(R u78 Z484 78),(R Z5482 u114 114),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1822,(R Z7357 u28 28),Z1822,Z1822⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4776⟩,⟨⟨(R u65 Z851 65),(R Z5700 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2154,Z7777,Z2154,Z2154⟩,Z3512,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R Z1127 u118 118),Z6138,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u107 Z2432 107),Z3780,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5374 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1604,Z6875,Z1604,Z1604⟩,(R u120 Z2914 120),(R Z4308 u90 90)⟩,⟨⟨Z548,Z5600,Z548,Z548⟩,⟨Z1924,(R (R Z7446 u28 28) u80 80),Z1924,Z1924⟩,(R (R Z3232 u61 61) u64 64),(R Z4807 u114 114)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5738 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,(R u108 (R u107 Z2224 107) 108),Z3572,(R (R Z5121 u84 84) u114 114)⟩,⟨⟨(R u120 Z1212 120),Z6713,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2475 u44 44) u64 64),Z3860,(R Z5247 u100 100)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5407 u90 90) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1659,(R Z7075 u80 80),Z1659,Z1659⟩,(R u121 Z2953 121),(R (R Z4490 u100 100) u114 114)⟩,⟨⟨Z638,Z5633,Z638,Z638⟩,⟨(R u71 Z2007 71),(R Z7530 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u120 Z3301 120) 126),Z4857⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5777 u114 114),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R Z2316 u61 61),Z3632,(R Z5146 u84 84)⟩,⟨⟨Z1358,Z6757,Z1358,Z1358⟩,(R u121 Z2547 121),Z3882,(R Z5271 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5286 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1373,(R Z6780 u80 80),Z1373,Z1373⟩,Z2567,(R Z3980 u84 84)⟩,⟨⟨(R u8 (R u7 Z336 7) 8),Z5432,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u65 Z1692 65),Z7102,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2962 121),Z4514⟩,⟨⟨(R u78 Z695 78),Z5645,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u71 Z2018 71),(R Z7588 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3306 126),(R Z4877 u114 114)⟩,⟨⟨(R (R (R Z1046 u5 5) u23 23) u53 53),(R Z5817 u114 114),(R (R (R Z1046 u5 5) u23 23) u53 53),(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,(R Z2344 u125 125),Z3658,(R Z5152 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5320 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6810,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u117 Z2757 117),(R Z4146 u84 84)⟩,⟨⟨(R u65 Z430 65),Z5454,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1756,(R (R Z7192 u28 28) u80 80),Z1756,Z1756⟩,(R u121 Z3045 121),(R (R Z4756 u84 84) u100 100)⟩,⟨⟨(R u8 Z778 8),(R (R Z5681 u100 100) u114 114),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7743 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3433,(R Z5065 u84 84)⟩,⟨⟨(R Z1102 u30 30),(R Z5855 u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u126 (R u78 Z2390 78) 126),Z3752,(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5357 u90 90) u100 100) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1584,(R Z6845 u28 28),Z1584,Z1584⟩,(R u120 Z2859 120),(R Z4232 u114 114)⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),Z5501,(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨Z1871,(R Z7404 u80 80),Z1871,Z1871⟩,(R u116 (R u108 Z3117 108) 116),(R (R Z4787 u90 90) u100 100)⟩,⟨⟨Z864,(R Z5711 u114 114),Z864,Z864⟩,(R Z2162 u44 44),Z3525,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R u71 Z1165 71),(R Z6330 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2438 107),Z3823,Z5220⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5381 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6935 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u120 (R Z2928 u118 118) 120),Z4344⟩,⟨⟨(R u108 Z576 108),Z5609,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1952,(R Z7463 u80 80),Z1952,Z1952⟩,Z3255,(R Z4832 u114 114)⟩,⟨⟨Z926,Z5752,Z926,Z926⟩,(R u108 (R u107 Z2272 107) 108),Z3591,(R (R Z5128 u84 84) u100 100)⟩,⟨⟨(R u57 Z1239 57),Z6724,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u108 Z2481 108),Z3866,(R Z5253 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5292 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1389,(R Z6784 u80 80),Z1389,Z1389⟩,(R Z2584 u52 52),(R Z4002 u100 100)⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R Z5437 u114 114),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R u65 Z1700 65),Z7123,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4532 u114 114)⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5655 u100 100),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z2030,Z7607,Z2030,Z2030⟩,Z3333,Z4884⟩,⟨⟨(R Z1070 u93 93),(R Z5823 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u62 Z2351 62),Z3675,(R (R Z5166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5340 u90 90) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z6819 u28 28),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4168 u84 84) u114 114)⟩,⟨⟨Z456,Z5462,Z456,Z456⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7249 u28 28),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u121 (R u107 Z3056 107) 121),(R Z4761 u84 84)⟩,⟨⟨(R u1 Z825 1),(R (R Z5687 u100 100) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7749 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3445,(R Z5072 u84 84)⟩,⟨⟨Z1108,(R Z5970 u80 80),Z1108,Z1108⟩,Z2401,Z3759,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5363 u90 90),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1589,Z6851,Z1589,Z1589⟩,(R u117 Z2864 117),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u107 Z523 107),(R Z5588 u100 100),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u117 Z1900 117),(R Z7416 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 Z3203 126),(R Z4792 u90 90)⟩,⟨⟨Z881,(R Z5726 u114 114),Z881,Z881⟩,(R u108 Z2175 108),Z3534,(R (R Z5096 u84 84) u114 114)⟩,⟨⟨(R u71 Z1172 71),Z6382,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2443,Z3833,Z5237⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z5395 u90 90),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1650,(R Z6961 u28 28),Z1650,Z1650⟩,(R u57 Z2945 57),Z4428⟩,⟨⟨(R u108 Z592 108),Z5615,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1963,Z7496,Z1963,Z1963⟩,(R Z3260 u125 125),(R Z4841 u100 100)⟩,⟨⟨(R Z967 u84 84),Z5766,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u108 Z2280 108),Z3613,(R (R Z5133 u84 84) u100 100)⟩,⟨⟨(R u121 Z1277 121),Z6740,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2488,Z3875,Z5260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5301 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1393,(R Z6788 u80 80),Z1393,Z1393⟩,Z2632,(R Z4026 u114 114)⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z5443 u100 100),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1712,(R Z7131 u28 28),Z1712,Z1712⟩,(R u126 (R u121 Z2997 121) 126),Z4584⟩,⟨⟨(R u71 Z742 71),(R Z5662 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u120 Z2064 120),(R Z7689 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3412,Z4896⟩,⟨⟨Z1080,Z5831,Z1080,Z1080⟩,(R u62 Z2362 62),Z3712,(R (R Z5172 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5345 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u126 Z1541 126),Z6831,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u62 Z2792 62),(R Z4192 u90 90)⟩,⟨⟨(R u78 Z473 78),(R Z5467 u114 114),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u107 Z1808 107),Z7273,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4767 u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z5693 u100 100) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2128 121),(R Z7760 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3500,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨Z1119,Z6002,Z1119,Z1119⟩,Z2429,Z3775,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z5368 u90 90),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1601 u93 93),Z6862,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u120 (R u116 Z2911 116) 120),(R Z4288 u90 90)⟩,⟨⟨Z540,(R Z5596 u100 100),Z540,Z540⟩,⟨(R u117 Z1911 117),(R Z7439 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z4798 u90 90)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5732 u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R u108 (R u107 Z2219 107) 108),Z3568,(R Z5117 u84 84)⟩,⟨⟨Z1193,(R Z6558 u28 28),Z1193,Z1193⟩,Z2454,Z3854,Z5242⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5401 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1656 u80 80),(R Z7043 u28 28),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u121 Z2949 121),(R Z4474 u100 100)⟩,⟨⟨(R u78 Z626 78),Z5627,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1974 u118 118),(R Z7523 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 (R u120 Z3292 120) 126),Z4849⟩,⟨⟨Z973,Z5772,Z973,Z973⟩,(R u108 (R Z2294 u100 100) 108),Z3618,(R Z5140 u84 84)⟩,⟨⟨(R Z1312 u28 28),Z6753,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2507,Z3879,Z5267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5312,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1439,Z6799,Z1439,Z1439⟩,(R u116 Z2649 116),Z4046⟩,⟨⟨(R u65 Z415 65),(R (R Z5448 u100 100) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1726,Z7147,Z1726,Z1726⟩,(R u57 Z3022 57),Z4704⟩,⟨⟨(R u71 Z751 71),(R Z5667 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u57 Z2089 57),(R Z7733 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3424,(R Z5060 u84 84)⟩,⟨⟨Z1089,(R Z5842 u114 114),Z1089,Z1089⟩,(R u126 Z2382 126),Z3735,(R (R Z5181 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5352 u90 90) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1554 29),(R Z6840 u28 28),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u120 (R u117 Z2853 117) 120),Z4216⟩,⟨⟨(R Z490 u90 90),Z5493,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1825,(R Z7398 u80 80),Z1825,Z1825⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4778 u114 114)⟩,⟨⟨(R u65 Z853 65),(R Z5701 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2157 u44 44),Z7809,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3515,(R (R (R Z5082 u84 84) u90 90) u114 114)⟩,⟨⟨(R Z1128 u118 118),(R Z6294 u80 80),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u107 Z2433 107),Z3782,Z5211⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5375 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1605 u93 93),Z6877,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u120 (R u116 Z2921 116) 120),Z4318⟩,⟨⟨Z551,Z5601,Z551,Z551⟩,⟨Z1925,(R (R Z7447 u28 28) u80 80),Z1925,Z1925⟩,(R (R Z3233 u61 61) u64 64),Z4811⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5741 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R u107 Z2226 107),Z3574,(R Z5122 u84 84)⟩,⟨⟨(R u120 Z1217 120),Z6714,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R (R Z2477 u44 44) u64 64),Z3861,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5410 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1663 1),(R Z7085 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2955 121),(R (R Z4492 u100 100) u114 114)⟩,⟨⟨(R Z651 u93 93),Z5636,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u71 Z2010 71),Z7539,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3302 126),Z4860⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5778 u114 114),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R Z2318 u61 61),Z3644,(R Z5147 u84 84)⟩,⟨⟨(R Z1363 u28 28),Z6759,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2548 121),Z3883,Z5272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5287,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1375,(R Z6781 u80 80),Z1375,Z1375⟩,Z2579,(R Z3986 u90 90)⟩,⟨⟨(R u8 (R u7 Z337 7) 8),Z5433,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u65 Z1694 65),(R Z7118 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2963 121),Z4516⟩,⟨⟨(R u78 Z696 78),Z5646,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u71 Z2019 71),(R Z7589 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3317,Z4878⟩,⟨⟨(R u117 Z1053 117),Z5818,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2345 u125 125),Z3663,(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5321 u90 90) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1445 u84 84),Z6811,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u117 Z2761 117),(R Z4150 u84 84)⟩,⟨⟨Z436,Z5456,Z436,Z436⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z7194 u80 80),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4757 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5682 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2115 121),(R Z7745 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3434,(R Z5066 u84 84)⟩,⟨⟨Z1103,(R Z5862 u114 114),Z1103,Z1103⟩,(R u126 Z2391 126),Z3756,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5358 u90 90) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1585,(R Z6847 u28 28),Z1585,Z1585⟩,(R u120 Z2860 120),Z4248⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),Z5502,(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨(R (R (R Z1894 u5 5) u39 39) u53 53),(R Z7412 u80 80),(R (R (R Z1894 u5 5) u39 39) u53 53),(R (R (R Z1894 u5 5) u39 39) u53 53)⟩,(R u62 Z3191 62),(R Z4788 u90 90)⟩,⟨⟨Z875,Z5715,Z875,Z875⟩,(R u108 Z2164 108),Z3528,(R Z5092 u84 84)⟩,⟨⟨(R u71 Z1167 71),Z6358,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2439 107),Z3824,Z5221⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z5390 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1633,(R Z6939 u80 80),Z1633,Z1633⟩,(R u57 Z2939 57),(R Z4348 u114 114)⟩,⟨⟨(R u108 Z581 108),Z5610,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1954,(R Z7467 u80 80),Z1954,Z1954⟩,Z3257,Z4836⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5761,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,(R u108 (R u107 Z2274 107) 108),Z3593,(R (R Z5130 u84 84) u100 100)⟩,⟨⟨(R u57 (R u29 Z1242 29) 57),(R Z6733 u80 80),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,Z2482,Z3868,(R Z5256 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5293,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1390,(R Z6785 u80 80),Z1390,Z1390⟩,Z2585,Z4010⟩,⟨⟨(R u8 (R u7 Z341 7) 8),Z5438,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u65 Z1701 65),(R Z7128 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 (R u57 Z2971 57) 62),Z4548⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z5656 u100 100),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z2041,Z7613,Z2041,Z2041⟩,Z3337,Z4887⟩,⟨⟨Z1076,(R Z5826 u114 114),Z1076,Z1076⟩,(R u62 Z2354 62),Z3707,(R Z5167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5341 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z6822,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4170 u84 84)⟩,⟨⟨Z460,Z5463,Z460,Z460⟩,⟨(R Z1763 u114 114),(R Z7250 u28 28),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u121 Z3057 121),(R (R Z4762 u84 84) u114 114)⟩,⟨⟨Z833,(R Z5688 u100 100),Z833,Z833⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7751 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3446,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z1110,Z5986,Z1110,Z1110⟩,Z2404,Z3760,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5365 u90 90),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1597,Z6856,Z1597,Z1597⟩,(R u117 Z2865 117),(R Z4272 u90 90)⟩,⟨⟨(R u107 Z529 107),(R Z5590 u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u117 Z1903 117),(R (R Z7434 u28 28) u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 Z3205 126),(R (R Z4793 u90 90) u114 114)⟩,⟨⟨Z882,Z5727,Z882,Z882⟩,(R u108 Z2177 108),Z3563,(R Z5101 u84 84)⟩,⟨⟨(R u71 Z1174 71),(R Z6534 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u107 Z2444 107),Z3835,Z5239⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5396 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1653 u80 80),(R Z6972 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u57 Z2946 57),Z4466⟩,⟨⟨(R Z593 u80 80),Z5616,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1965,(R Z7502 u28 28),Z1965,Z1965⟩,(R Z3261 u125 125),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨(R Z968 u84 84),Z5767,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u108 Z2281 108),Z3614,(R (R Z5136 u84 84) u100 100)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),Z6741,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u108 Z2491 108),Z3876,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5302 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1426,Z6795,Z1426,Z1426⟩,(R Z2635 u52 52),Z4030⟩,⟨⟨(R u1 Z389 1),(R Z5444 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1714,(R Z7132 u28 28),Z1714,Z1714⟩,Z3018,(R Z4628 u114 114)⟩,⟨⟨(R u71 Z745 71),(R Z5664 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u120 Z2070 120),(R Z7690 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3413,Z4903⟩,⟨⟨Z1082,Z5837,Z1082,Z1082⟩,(R u62 Z2365 62),Z3713,(R Z5173 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5346 u90 90) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6833,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2825,Z4196⟩,⟨⟨(R u78 Z477 78),Z5472,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1814 u100 100),(R (R Z7297 u28 28) u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3071,(R Z4768 u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z5696 u100 100) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2136,Z7769,Z2136,Z2136⟩,Z3509,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R Z1124 u118 118),Z6010,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2430,Z3776,(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R Z5371 u90 90),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R Z1602 u93 93),Z6863,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u120 Z2912 120),(R (R Z4292 u90 90) u114 114)⟩,⟨⟨Z546,(R Z5597 u100 100),Z546,Z546⟩,⟨(R u117 Z1914 117),(R (R Z7444 u28 28) u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3211,(R Z4801 u100 100)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z5736,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R u108 (R u107 Z2220 107) 108),Z3569,(R Z5119 u84 84)⟩,⟨⟨(R u8 Z1196 8),(R Z6566 u28 28),(R u8 Z1196 8),(R u8 Z1196 8)⟩,Z2458,Z3858,Z5245⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5402 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1657 u80 80),Z7046,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u121 Z2951 121),(R Z4482 u100 100)⟩,⟨⟨(R u78 Z629 78),Z5630,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1975 u118 118),(R Z7524 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3293 126),Z4851⟩,⟨⟨Z976,Z5773,Z976,Z976⟩,Z2295,Z3619,(R Z5141 u84 84)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R Z6754 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u57 Z2509 57),Z3880,Z5269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5315 u90 90) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6801,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,Z2665,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z418 65),(R Z5449 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1729,Z7149,Z1729,Z1729⟩,(R u57 Z3029 57),(R Z4751 u84 84)⟩,⟨⟨(R Z754 u80 80),(R Z5670 u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u57 Z2091 57),(R Z7734 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3425,(R (R Z5061 u84 84) u100 100)⟩,⟨⟨(R Z1098 u30 30),Z5845,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u126 (R u78 Z2384 78) 126),Z3737,(R (R Z5182 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5353 u90 90) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1557 29),(R Z6841 u28 28),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u120 (R u117 Z2854 117) 120),Z4224⟩,⟨⟨Z493,(R Z5494 u114 114),Z493,Z493⟩,⟨Z1831,(R Z7400 u80 80),Z1831,Z1831⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z4782⟩,⟨⟨(R u65 Z854 65),(R Z5707 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2159 u44 44),Z3519,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R u71 Z1158 71),(R Z6306 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2434 107),Z3783,Z5212⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5376 u90 90) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1606,Z6890,Z1606,Z1606⟩,(R u120 (R u116 Z2922 116) 120),(R Z4322 u100 100)⟩,⟨⟨Z557,(R Z5602 u114 114),Z557,Z557⟩,⟨Z1927,(R (R Z7448 u28 28) u80 80),Z1927,Z1927⟩,(R (R Z3234 u61 61) u64 64),(R Z4826 u100 100)⟩,⟨⟨Z917,(R Z5742 u114 114),Z917,Z917⟩,(R u107 Z2241 107),Z3575,(R Z5125 u84 84)⟩,⟨⟨(R u120 Z1223 120),(R Z6716 u80 80),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2478 u64 64),Z3862,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5411 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1666 1),Z7090,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2956 121),(R Z4494 u100 100)⟩,⟨⟨(R u78 Z683 78),Z5637,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u71 Z2012 71),Z7541,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3303 126),(R Z4862 u114 114)⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z5781,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R Z2320 u61 61),Z3647,(R Z5149 u84 84)⟩,⟨⟨(R Z1364 u28 28),(R Z6764 u80 80),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 (R u117 Z2550 117) 121),Z3885,Z5275⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23493 ok23493)
