import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s21187 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116987273641361452) (lf 155653) (lf 155653)) (node (lf 8707709976289488437388) (lf 134701986283568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 999920078253801626) (lf 108863999901766) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309867)) (node (node (lf 5167751181) (lf 1117018059967332404) (lf 5167751181) (lf 5167751181)) (node (lf 140200686117039) (lf 891813890416492552) (lf 140200686117039) (lf 140200686117039)) (lf 13134604257418583777378) (lf 3449251)) (node (node (lf 1252017190627065862) (lf 9371927886321861476428) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12027736546106338197510) (lf 8560081965106489327636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 139654017630382) (lf 13690830859)) (node (node (lf 1017906985415508131) (lf 9150621013826612281444) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 53331750363153) (lf 127554087092312) (lf 53331750363153) (lf 53331750363153)) (lf 14093884496544902398014) (lf 954846691000483864))) (node (node (node (lf 1597587) (lf 9371900847131911159852) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 7010429355525432049672) (lf 16040452263) (lf 16040452263)) (node (lf 14832853197) (lf 936857580050448454) (lf 14832853197) (lf 14832853197)) (lf 3375425)) (node (node (lf 1302663) (lf 125357211287616) (lf 1302663) (lf 1302663)) (node (lf 141300197744825) (lf 1044909887320686600) (lf 141300197744825) (lf 141300197744825)) (lf 108203214782563847118798918) (lf 3539327)) (node (node (lf 101165338624136) (lf 981901274113589332) (lf 101165338624136) (lf 101165338624136)) (node (lf 57729796874249) (lf 114359947362326) (lf 57729796874249) (lf 57729796874249)) (lf 679987) (lf 1026940568519524363)) (node (node (lf 1368103) (lf 1103463281693196296) (lf 1368103) (lf 1368103)) (node (lf 1745107) (lf 891813892295540772) (lf 1745107) (lf 1745107)) (lf 3227907) (lf 864785690750451752))) (node (node (node (lf 1351813) (lf 981890277923356724) (lf 1351813) (lf 1351813)) (node (lf 1387172460461703204) (lf 7674539163777948139528) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 17114587355) (lf 3490133)) (node (node (lf 11879456909) (lf 8412670170690432434248) (lf 11879456909) (lf 11879456909)) (node (lf 1630403) (lf 828759097855049740) (lf 1630403) (lf 1630403)) (lf 57731273269289) (lf 112159246352424)) (node (node (lf 4228112411) (lf 14227947604) (lf 4228112411) (lf 4228112411)) (node (lf 981897982156300426) (lf 891800697484918810) (lf 981897982156300426) (lf 981897982156300426)) (lf 8523800679) (lf 868363)) (node (node (lf 57727112224777) (lf 1103473178103300116) (lf 57727112224777) (lf 57727112224777)) (node (lf 12544308438262711230484) (lf 1044936279760633894) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3162383) (lf 13422362664))) (node (node (node (lf 110511187435657) (lf 981901273039798324) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819194011) (lf 8781388844198808289288) (lf 12819194011) (lf 12819194011)) (lf 1013431976714698912) (lf 3457381)) (node (node (lf 1220629) (lf 136352864600136) (lf 1220629) (lf 1220629)) (node (lf 14295834757) (lf 8559982885914686996500) (lf 14295834757) (lf 14295834757)) (lf 109412288176132714901618730) (lf 125353654517812)) (node (node (lf 864779649745617040) (lf 136354072559706) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7449747535) (lf 1044926383753330726) (lf 7449747535) (lf 7449747535)) (lf 1711434936395595868) (lf 94568200896536)) (node (node (lf 59926672416781) (lf 1103490771363348516) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332287234073) (lf 8560199070791429079082) (lf 53332287234073) (lf 53332287234073)) (lf 3391773) (lf 15301640232)))) (node (node (node (node (lf 1106053) (lf 7822320301741961707564) (lf 1106053) (lf 1106053)) (node (lf 3154468903) (lf 1103509465343000646) (lf 3154468903) (lf 3154468903)) (node (lf 6510321755) (lf 114361558040656) (lf 6510321755) (lf 6510321755)) (lf 3506477)) (node (node (lf 918813498284261508) (lf 868404) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 2089151) (lf 7305766411889671651336) (lf 2089151) (lf 2089151)) (lf 13134604257418583777316) (lf 3187075)) (node (node (lf 48929945346057) (lf 9371954907919625748556) (lf 48929945346057) (lf 48929945346057)) (node (lf 15503777987) (lf 891794095985967124) (lf 15503777987) (lf 15503777987)) (lf 1144045712428351662) (lf 1008922873824018516)) (node (node (lf 55528894308389) (lf 136354743648356) (lf 55528894308389) (lf 55528894308389)) (node (lf 123709085556937) (lf 7305658340891777351716) (lf 123709085556937) (lf 123709085556937)) (lf 140754603065534) (lf 8412697165899917639704))) (node (node (node (lf 1409359877) (lf 123156845821996) (lf 1409359877) (lf 1409359877)) (node (lf 35737416605737) (lf 8191020976244990836744) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008927827197329612) (lf 1044943972181147718) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3506497)) (node (node (lf 1695903) (lf 9371981922920320254016) (lf 1695903) (lf 1695903)) (node (lf 106115557105825) (lf 6272559594774731063308) (lf 106115557105825) (lf 106115557105825)) (lf 128108608413863) (lf 900803497418096664)) (node (node (lf 10404368998033136959498) (lf 8412724220483030745172) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13490512009) (lf 891802890870751254) (lf 13490512009) (lf 13490512009)) (lf 1859795) (lf 1144034160575987723)) (node (node (lf 11745419427) (lf 1103478674856214536) (lf 11745419427) (lf 11745419427)) (node (lf 1794259) (lf 7305766427282834440228) (lf 1794259) (lf 1794259)) (lf 3449251) (lf 11543085096))) (node (node (node (lf 319495) (lf 1026930672914726964) (lf 319495) (lf 319495)) (node (lf 12819308711) (lf 792721504474628104) (lf 12819308711) (lf 12819308711)) (lf 1843297) (lf 3391835)) (node (node (lf 14026940553) (lf 119860189937736) (lf 14026940553) (lf 14026940553)) (node (lf 13624729795) (lf 7453376395475658784780) (lf 13624729795) (lf 13624729795)) (lf 66527500509225) (lf 125351036780555)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921869) (lf 7305703371390492999706) (lf 44535388921869) (lf 44535388921869)) (lf 1693419988264583272) (lf 16644137080)) (node (node (lf 1400875) (lf 1103509461987557396) (lf 1400875) (lf 1400875)) (node (lf 14899888326) (lf 8560181054193896308774) (lf 14899888326) (lf 14899888326)) (lf 3162391) (lf 13690830888))) (node (node (node (lf 900803497552822404) (lf 14227767348) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12617859226) (lf 7674593206973476683784) (lf 12617859226) (lf 12617859226)) (lf 1859683) (lf 3359083)) (node (node (lf 46732801155093) (lf 8265096220299510841420) (lf 46732801155093) (lf 46732801155093)) (node (lf 15369609349) (lf 101165808386068) (lf 15369609349) (lf 15369609349)) (lf 7315742765) (lf 136348502523956)) (node (node (lf 8265006124671624741008) (lf 125359358771296) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14027448523) (lf 1044931881311469616) (lf 14027448523) (lf 14027448523)) (lf 2105533) (lf 83569997676568)) (node (node (lf 11068532859376786243596) (lf 1103490771497566246) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1794139) (lf 1044936280431722544) (lf 1794139) (lf 1794139)) (lf 3522845) (lf 1144040757645852712)))) (node (node (node (node (lf 1597573) (lf 8265060173910305767468) (lf 1597573) (lf 1597573)) (node (lf 11879702699) (lf 1103512766159634536) (lf 11879702699) (lf 11879702699)) (node (lf 6510321749) (lf 127555697705048) (lf 6510321749) (lf 6510321749)) (lf 3375413)) (node (node (lf 1187979) (lf 109964048269376) (lf 1187979) (lf 1187979)) (node (lf 17114325151) (lf 891787498916200456) (lf 17114325151) (lf 17114325151)) (lf 15638241445) (lf 3416479)) (node (node (lf 1261056275853246472) (lf 1035940071595622476) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 48933703852103) (lf 8560226080294565445652) (lf 48933703852103) (lf 48933703852103)) (lf 974947) (lf 14227767303)) (node (node (lf 125905692565667) (lf 136354877866086) (lf 125905692565667) (lf 125905692565667)) (node (lf 1008921229322191048) (lf 7305676355290286866468) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17249067233) (lf 123155503644696))) (node (node (node (lf 10000343173) (lf 9371972904725949218860) (lf 10000343173) (lf 10000343173)) (node (lf 864788446912544912) (lf 747672307484508168) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101321435) (lf 999910174259609674) (lf 15101321435) (lf 15101321435)) (lf 3211591)) (node (node (lf 1140957193) (lf 136352327729216) (lf 1140957193) (lf 1140957193)) (node (lf 141300197630113) (lf 1044912086343401484) (lf 141300197630113) (lf 141300197630113)) (lf 1071984270166999238) (lf 981868287690473483)) (node (node (lf 981871590588432522) (lf 8486529211176512684116) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14027399305) (lf 127555697704982) (lf 14027399305) (lf 14027399305)) (lf 958565) (lf 1117015861950873696)) (node (node (lf 26940786663461) (lf 1103509461182251016) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569875) (lf 8560226089090658467876) (lf 14698569875) (lf 14698569875)) (lf 3211529) (lf 119852807651368))) (node (node (node (lf 1630343) (lf 954875276826345524) (lf 1630343) (lf 1630343)) (node (lf 1556646) (lf 87970057748488) (lf 1556646) (lf 1556646)) (lf 1585320401457348688) (lf 3342687)) (node (node (lf 7674638256168252833928) (lf 9150593976835685220424) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15369576643) (lf 8560181039900245147660) (lf 15369576643) (lf 15369576643)) (lf 136904835899593) (lf 136348502523944)) (node (node (lf 12819095707) (lf 123159932829786) (lf 12819095707) (lf 12819095707)) (node (lf 13758980237) (lf 747687708834709540) (lf 13758980237) (lf 13758980237)) (lf 140754200461544) (lf 83566373699608)) (node (node (lf 11611234467) (lf 90170691903524) (lf 11611234467) (lf 11611234467)) (node (lf 14899888326) (lf 8560226090190170095654) (lf 14899888326) (lf 14899888326)) (lf 3293463) (lf 1026937269984591912))) (node (node (node (lf 221195) (lf 119853881704500) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 6494019600652427411464) (lf 12953559213) (lf 12953559213)) (lf 7181492323) (lf 3506539)) (node (node (lf 83572884127876) (lf 116561923440716) (lf 83572884127876) (lf 83572884127876)) (node (lf 1026932878649868420) (lf 1044923084413141012) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 15906676941) (lf 954873081225707592)) (node (node (lf 3422871587) (lf 9150621011627589025888) (lf 3422871587) (lf 3422871587)) (node (lf 13893198023) (lf 891817190561988670) (lf 13893198023) (lf 13893198023)) (lf 1941725) (lf 8265042148516679974936)) (node (node (lf 130304007577765) (lf 1103509463195516966) (lf 130304007577765) (lf 130304007577765)) (node (lf 104576584825608357357961242) (lf 8560181059691454447664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260711) (lf 864785690750517292)))) (node (node (node (node (lf 1204363) (lf 8412670155297269645356) (lf 1204363) (lf 1204363)) (node (lf 11745452199) (lf 720657313366704136) (lf 11745452199) (lf 11745452199)) (node (lf 761941) (lf 8560199081786545356862) (lf 761941) (lf 761941)) (lf 3506485)) (node (node (lf 1695889) (lf 8486511185782886891584) (lf 1695889) (lf 1695889)) (node (lf 21475369008) (lf 936823495189987336) (lf 21475369008) (lf 21475369008)) (lf 61029942616135) (lf 3539325)) (node (node (lf 101715631349897) (lf 139651667968076) (lf 101715631349897) (lf 101715631349897)) (node (lf 48933166964745) (lf 1044919782924828694) (lf 48933166964745) (lf 48933166964745)) (lf 1007699) (lf 1117009264881107028)) (node (node (lf 1026915284114751620) (lf 1144050653250650218) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1008921229322158224) (lf 7674638258362913259556) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17248821441) (lf 10201415704))) (node (node (node (lf 11074117765) (lf 1144008871808679980) (lf 11074117765) (lf 11074117765)) (node (lf 105564995960976) (lf 936823494652641288) (lf 105564995960976) (lf 105564995960976)) (node (lf 17114603743) (lf 1044957166320730200) (lf 17114603743) (lf 17114603743)) (lf 3195211)) (node (node (lf 5435957257) (lf 918844282260521032) (lf 5435957257) (lf 5435957257)) (node (lf 9445602264933595480224) (lf 8560027917512914272268) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 66527500755045) (lf 10201686040)) (node (node (lf 156136825372684) (lf 9371972926716181774420) (lf 156136825372684) (lf 156136825372684)) (node (lf 58829979623499) (lf 1044943972181000214) (lf 58829979623499) (lf 58829979623499)) (lf 2007269) (lf 15436144742)) (node (node (lf 57727649128487) (lf 1103490769752735756) (lf 57727649128487) (lf 57727649128487)) (node (lf 12544308438262711230546) (lf 7305703377987562766374) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3178765) (lf 139646432870440))) (node (node (node (lf 79790579942186610048679940) (lf 112157300195380) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 136902151184537) (lf 828752500516749320) (lf 136902151184537) (lf 136902151184537)) (lf 141302345490641) (lf 3514795)) (node (node (lf 10403094675) (lf 9371972920119112007752) (lf 10403094675) (lf 10403094675)) (node (lf 14295867593) (lf 87970862514196) (lf 14295867593) (lf 14295867593)) (lf 136355080077512) (lf 116557292929076)) (node (node (lf 123708011454623) (lf 9150621008329054142554) (lf 123708011454623) (lf 123708011454623)) (node (lf 8707854109071898132620) (lf 1044925284241702948) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1007723) (lf 7084324427007554584600)) (node (node (lf 26941055131661) (lf 1103473179177041956) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426865737) (lf 828759099868315690) (lf 66526426865737) (lf 66526426865737)) (lf 3490073) (lf 14630469672))) (node (node (node (lf 1269899) (lf 1035951066443415604) (lf 1269899) (lf 1269899)) (node (lf 1432213954964602910) (lf 7674638242969750470664) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 15504007363) (lf 3252619)) (node (node (lf 116558434312324) (lf 8412697194487219961932) (lf 116558434312324) (lf 116558434312324)) (node (lf 1630279) (lf 6494001592850987663380) (lf 1630279) (lf 1630279)) (lf 69826438324327) (lf 954875280517398604)) (node (node (lf 15235063971) (lf 136354475212896) (lf 15235063971) (lf 15235063971)) (node (lf 16040714439) (lf 108862389289030) (lf 16040714439) (lf 16040714439)) (lf 2089087) (lf 112160387203096)) (node (node (lf 8707709976289488486564) (lf 1103486374122078256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122610245066907) (lf 999895880608448560) (lf 122610245066907) (lf 122610245066907)) (lf 3457321) (lf 1008900880973856812))))) (node (node (node (node (node (lf 286725) (lf 1144008871808237612) (lf 286725) (lf 286725)) (node (lf 3288719399) (lf 1103509463866605616) (lf 3288719399) (lf 3288719399)) (node (lf 990912328639266970) (lf 1044943977549987910) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391789)) (node (node (lf 81000834017446539126980612) (lf 1144039658134208564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 140200686117023) (lf 936849886690279432) (lf 140200686117023) (lf 140200686117023)) (lf 107598678076773038304280612) (lf 3473785)) (node (node (lf 1253401) (lf 8412724216084984234060) (lf 1253401) (lf 1253401)) (node (lf 13490512067) (lf 101165002588180) (lf 13490512067) (lf 13490512067)) (lf 131407076245678) (lf 13691347020)) (node (node (lf 1351717) (lf 9371981942711529554020) (lf 1351717) (lf 1351717)) (node (lf 114912858317001) (lf 1071984265401319528) (lf 114912858317001) (lf 114912858317001)) (lf 14093884496544365527102) (lf 116558433779736))) (node (node (node (lf 1597603) (lf 119858310889516) (lf 1597603) (lf 1597603)) (node (lf 16040583343) (lf 7305577260705321746440) (lf 16040583343) (lf 16040583343)) (node (lf 15101305045) (lf 8560226107782356140102) (lf 15101305045) (lf 15101305045)) (lf 3408193)) (node (node (lf 1433735) (lf 9150611986836148224064) (lf 1433735) (lf 1433735)) (node (lf 106115691323553) (lf 1071931485487562760) (lf 106115691323553) (lf 106115691323553)) (lf 128108608643271) (lf 83571943604235)) (node (node (lf 101165808427144) (lf 119860995244116) (lf 101165808427144) (lf 101165808427144)) (node (lf 57730333745161) (lf 10738139158) (lf 57730333745161) (lf 57730333745161)) (lf 111830139851395718072385586) (lf 119853881704459)) (node (node (lf 10846892702916925472774) (lf 134699301388296) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14698586323) (lf 936849888569327652) (lf 14698586323) (lf 14698586323)) (lf 3252619) (lf 918828887084204072))) (node (node (node (lf 1105927) (lf 1026926274868150324) (lf 1105927) (lf 1105927)) (node (lf 1387172460461703188) (lf 693629115311538184) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 17114587343) (lf 3539285)) (node (node (lf 14026940557) (lf 116561655005256) (lf 14026940557) (lf 14026940557)) (node (lf 1663171) (lf 7305703363693911605260) (lf 1663171) (lf 1663171)) (lf 66527500738633) (lf 116557292929064)) (node (node (lf 6375596059) (lf 1117009263874359380) (lf 6375596059) (lf 6375596059)) (node (lf 981896882577490058) (lf 87971265708058) (lf 981896882577490058) (lf 981896882577490058)) (lf 2039929) (lf 1138794)) (node (node (lf 57727649128457) (lf 1103478675661520916) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295916693) (lf 7453376409769309945894) (lf 14295916693) (lf 14295916693)) (lf 3244303) (lf 954875276826345512))) (node (node (node (lf 684626317392527492) (lf 1026937269984591924) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12752224426) (lf 6494001586253917896712) (lf 12752224426) (lf 12752224426)) (lf 1153045214564941984) (lf 3506533)) (node (node (lf 3556941843) (lf 139651399532616) (lf 3556941843) (lf 3556941843)) (node (lf 15369576581) (lf 738678309751390228) (lf 15369576581) (lf 15369576581)) (lf 1941613) (lf 1105972)) (node (node (lf 1008894837821472912) (lf 139652607492186) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302214727) (lf 891806195445710890) (lf 5302214727) (lf 5302214727)) (lf 2105589) (lf 9150359763266782461976)) (node (node (lf 59926403915789) (lf 1103492970386636836) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526963769369) (lf 891813893100847152) (lf 66526963769369) (lf 66526963769369)) (lf 3440925) (lf 1117018059967332392)))) (node (node (node (node (lf 1138821) (lf 900814490588217388) (lf 1138821) (lf 1138821)) (node (lf 4228243499) (lf 1103509465611436106) (lf 4228243499) (lf 4228243499)) (node (lf 6241869909) (lf 999913478834339920) (lf 6241869909) (lf 6241869909)) (lf 3178801)) (node (node (lf 918828891648401546) (lf 139646433312820) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 17114325167) (lf 855758701897170952) (lf 17114325167) (lf 17114325167)) (lf 15638241507) (lf 3219847)) (node (node (lf 48929945329673) (lf 125358016593996) (lf 48929945329673) (lf 48929945329673)) (node (lf 15503843527) (lf 8191246162823429537812) (lf 15503843527) (lf 15503843527)) (lf 974965) (lf 1026937269984591883)) (node (node (lf 55528894341157) (lf 139653278580836) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724066449) (lf 747687704002871332) (lf 114912724066449) (lf 114912724066449)) (lf 140754602934462) (lf 119856968712216))) (node (node (node (lf 2483101701) (lf 9371954890327439704108) (lf 2483101701) (lf 2483101701)) (node (lf 11215841098488869093392) (lf 8559955857719852957704) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1826911) (lf 8560289158177139441734) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 1695919) (lf 12885770304) (lf 1695919) (lf 1695919)) (node (lf 106115288670369) (lf 6493920523659648335884) (lf 106115288670369) (lf 106115288670369)) (lf 131407143526567) (lf 954846692946640920)) (node (node (lf 10671579283) (lf 123159530176596) (lf 10671579283) (lf 10671579283)) (node (lf 128107132035271) (lf 792724797103849494) (lf 128107132035271) (lf 128107132035271)) (lf 16376414418) (lf 1026943867054456843)) (node (node (lf 15503515811) (lf 1103490769484300296) (lf 15503515811) (lf 15503515811)) (node (lf 1728707) (lf 7674737337554715590692) (lf 1728707) (lf 1728707)) (lf 3514795) (lf 1116987273641295912))) (node (node (node (lf 581639) (lf 13422362676) (lf 581639) (lf 581639)) (node (lf 12752191654) (lf 101165808287752) (lf 12752191654) (lf 12752191654)) (lf 53332690018385) (lf 3473755)) (node (node (lf 11879587985) (lf 9150566955237920948296) (lf 11879587985) (lf 11879587985)) (node (lf 15235375299) (lf 7674737324360576057356) (lf 15235375299) (lf 15235375299)) (lf 136904835916005) (lf 126452897726504)) (node (node (lf 10805829787) (lf 9372062998708729348180) (lf 10805829787) (lf 10805829787)) (node (lf 59928551710733) (lf 936849887898239002) (lf 59928551710733) (lf 59928551710733)) (lf 1693419988264583256) (lf 17046683659)) (node (node (lf 10994466657705893576714) (lf 16442982422) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1818834) (lf 8560199068592405823526) (lf 1818834) (lf 1818834)) (lf 3211543) (lf 1117004865827602472))) (node (node (node (lf 900803498022609030) (lf 1117009263874179124) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12752076954) (lf 747672310840082440) (lf 12752076954) (lf 12752076954)) (lf 6913040483) (lf 3391851)) (node (node (lf 5704687637) (lf 8412670172889455689804) (lf 5704687637) (lf 5704687637)) (node (lf 15369674885) (lf 891800697082265620) (lf 15369674885) (lf 15369674885)) (lf 7315693645) (lf 954868683179196480)) (node (node (lf 1008911880453030032) (lf 9150612004428334268512) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 14027448519) (lf 108864000491590) (lf 14027448519) (lf 14027448519)) (lf 2007277) (lf 10200973336)) (node (node (lf 97318390292645) (lf 1103492970520854566) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232909905947) (lf 7305766433879904206896) (lf 52232909905947) (lf 52232909905947)) (lf 3195173) (lf 868392)))) (node (node (node (node (lf 1204359) (lf 112161729380396) (lf 1204359) (lf 1204359)) (node (lf 11879702695) (lf 720652915320127496) (lf 11879702695) (lf 11879702695)) (node (lf 6510321741) (lf 130854232637528) (lf 6510321741) (lf 6510321741)) (lf 3391797)) (node (node (lf 1187975) (lf 9150503900445091135552) (lf 1187975) (lf 1187975)) (node (lf 1581121) (lf 8560181037701221892104) (lf 1581121) (lf 1581121)) (lf 15906676901) (lf 3441021)) (node (node (lf 88520954912905) (lf 126457528238156) (lf 88520954912905) (lf 88520954912905)) (node (lf 57729796874311) (lf 999880487445659668) (lf 57729796874311) (lf 57729796874311)) (lf 974931) (lf 14228185172)) (node (node (lf 125905692565637) (lf 139653412798566) (lf 125905692565637) (lf 125905692565637)) (node (lf 8265082710607389065360) (lf 8560054952304818077732) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17249067201) (lf 9150593950447406153752))) (node (node (node (lf 11074084997) (lf 126455380754476) (lf 11074084997) (lf 11074084997)) (node (lf 105564995961004) (lf 792708304429301768) (lf 105564995961004) (lf 105564995961004)) (node (lf 123710025195727) (lf 8781695125257353756746) (lf 123710025195727) (lf 123710025195727)) (lf 3227975)) (node (node (lf 3288473613) (lf 139650862661696) (lf 3288473613) (lf 3288473613)) (node (lf 7121298999747529801888) (lf 891800696545394700) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1071984270166999206) (lf 1008889888475185176)) (node (node (lf 1812111373) (lf 1026937270387376212) (lf 1812111373) (lf 1812111373)) (node (lf 15638012041) (lf 104459510726678) (lf 15638012041) (lf 15638012041)) (lf 958549) (lf 15301927012)) (node (node (lf 22542605918217) (lf 1103512759717183496) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 999889283538681892) (lf 1744981) (lf 1744981)) (lf 3227913) (lf 123151745187880))) (node (node (node (lf 1122313) (lf 981896874993221684) (lf 1122313) (lf 1122313)) (node (lf 12953526425) (lf 1044923083607834632) (lf 12953526425) (lf 12953526425)) (lf 1585320401457315920) (lf 3408225)) (node (node (lf 1204243) (lf 9371954905720602493000) (lf 1204243) (lf 1204243)) (node (lf 14295867587) (lf 8781541968785162420236) (lf 14295867587) (lf 14295867587)) (lf 136355080093924) (lf 11543085067)) (node (node (lf 14966579355) (lf 1026940568922259546) (lf 14966579355) (lf 14966579355)) (node (lf 15906513101) (lf 792723705108496420) (lf 15906513101) (lf 15906513101)) (lf 140754200461496) (lf 1026904284635398168)) (node (node (lf 783720904639398026) (lf 96767761621040) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53332287332425) (lf 8781587019075087368230) (lf 53332287332425) (lf 53332287332425)) (lf 3326231) (lf 14227767336))) (node (node (node (lf 352267) (lf 14630469684) (lf 352267) (lf 352267)) (node (lf 1564735) (lf 7305676339897124077576) (lf 1564735) (lf 1564735)) (lf 15504023779) (lf 3285391)) (node (node (lf 116558434312338) (lf 9150539935839179931724) (lf 116558434312338) (lf 116558434312338)) (node (lf 1026937276696379524) (lf 1071944682177413140) (lf 1026937276696379524) (lf 1026937276696379524)) (lf 15906676909) (lf 1008916276754251848)) (node (node (lf 6644097059) (lf 9371981940512506298464) (lf 6644097059) (lf 6644097059)) (node (lf 14966972619) (lf 936853186835775550) (lf 14966972619) (lf 14966972619)) (lf 1941693) (lf 109961363914776)) (node (node (lf 103915728511117) (lf 1103478677137915946) (lf 103915728511117) (lf 103915728511117)) (node (lf 104576584825608357357895706) (lf 8560199074089963962416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3309863) (lf 918828887084269612)))) (node (node (node (node (lf 1335435) (lf 954857686116761644) (lf 1335435) (lf 1335435)) (node (lf 12819226795) (lf 6051198663690790535176) (lf 12819226795) (lf 12819226795)) (node (lf 761933) (lf 909835982286176326) (lf 761933) (lf 761933)) (lf 3522869)) (node (node (lf 1302667) (lf 1008911876761583680) (lf 1302667) (lf 1302667)) (node (lf 106115691421881) (lf 8560226073697495678984) (lf 106115691421881) (lf 106115691421881)) (lf 61029942616103) (lf 3359103)) (node (node (lf 828750302635262088) (lf 8265123246295321624660) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 57729259986953) (lf 91270202834966) (lf 57729259986953) (lf 57729259986953)) (lf 1007667) (lf 1144030862645379156)) (node (node (lf 125355399856260) (lf 139654620758136) (lf 125355399856260) (lf 125355399856260)) (node (lf 1008921229187940496) (lf 792723700276658212) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1157564758855778496) (lf 1143997876692402200))) (node (node (node (lf 1155205) (lf 136350985551916) (lf 1155205) (lf 1155205)) (node (lf 105564995944592) (lf 74772696449032) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101321375) (lf 1071984262045827160) (lf 15101321375) (lf 15101321375)) (lf 3375445)) (node (node (lf 5436219409) (lf 112163608428616) (lf 5436219409) (lf 5436219409)) (node (lf 9445602264933327044768) (lf 7305658327697637818380) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 57731273498665) (lf 1116976279532273688)) (node (node (lf 1279072873453092876) (lf 1035944469642133588) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 99739700883462732043010058) (lf 114355115524118) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007253) (lf 15435874315)) (node (node (lf 57727112241161) (lf 1103492968776024076) (lf 57727112241161) (lf 57727112241161)) (node (lf 102762974726248130400632852) (lf 792724799788285990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3195149) (lf 1008911876090232872))) (node (node (node (lf 79791760533807327459983364) (lf 13690830900) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 136352328261784) (lf 7674584199774221926408) (lf 136352328261784) (lf 136352328261784)) (lf 123710025113761) (lf 3539297)) (node (node (lf 14161191059) (lf 126457259802696) (lf 14161191059) (lf 14161191059)) (node (lf 15369609417) (lf 747678904554274836) (lf 15369609417) (lf 15369609417)) (lf 109412288176133265261609034) (lf 116553870114827)) (node (node (lf 123705863905425) (lf 14630600794) (lf 123705863905425) (lf 123705863905425)) (node (lf 5436465227) (lf 792724804620124198) (lf 5436465227) (lf 5436465227)) (lf 1007707) (lf 7379472332187444281368)) (node (node (lf 24741897609229) (lf 1103475378200330276) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972287513) (lf 7305703380186586021930) (lf 48933972287513) (lf 48933972287513)) (lf 3162395) (lf 1144034160575987752))) (node (node (node (lf 1400971) (lf 15033172020) (lf 1400971) (lf 1400971)) (node (lf 1581247) (lf 792708307113869320) (lf 1581247) (lf 1581247)) (lf 15504007331) (lf 3375481)) (node (node (lf 10256524826167014998022) (lf 8486484170782192386124) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12027628456416746422278) (lf 7674593213570546450452) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 140203773452495) (lf 981896874993221643)) (node (node (lf 11476983971) (lf 139653010145376) (lf 11476983971) (lf 11476983971)) (node (lf 16040845519) (lf 1044943975939375174) (lf 16040845519) (lf 16040845519)) (lf 69826438225983) (lf 8043735262827291246616)) (node (node (lf 8707655931444491223180) (lf 1103490772168654896) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610245001371) (lf 1071953475720118320) (lf 122610245001371) (lf 122610245001371)) (lf 3162411) (lf 1026915279751774252))))) (node (node (node (node (node (lf 286739) (lf 8412580083304722071596) (lf 286739) (lf 286739)) (node (lf 4228259887) (lf 1103512762401538096) (lf 4228259887) (lf 4228259887)) (node (lf 999919527894007962) (lf 936859785516154954) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440941)) (node (node (lf 112711552868493) (lf 15435874356) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564847) (lf 101164197281800) (lf 1564847) (lf 1564847)) (lf 13134604255219359170596) (lf 3506553)) (node (node (lf 13745439023113) (lf 1008918473831350348) (lf 13745439023113) (lf 13745439023113)) (node (lf 13893181639) (lf 855765298966937620) (lf 13893181639) (lf 13893181639)) (lf 139654017433774) (lf 1117004866834595916)) (node (node (lf 29140078370853) (lf 15301689444) (lf 29140078370853) (lf 29140078370853)) (node (lf 123709085573325) (lf 6494001601647080685604) (lf 123709085573325) (lf 123709085573325)) (lf 140203773386943) (lf 9150539907251877609496))) (node (node (node (lf 7158066364012550996100) (lf 8412724198492798189612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715651750) (lf 7674512142180183867400) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101305037) (lf 8781587036667273412678) (lf 15101305037) (lf 15101305037)) (lf 3440961)) (node (node (lf 1695879) (lf 9371972915721065496640) (lf 1695879) (lf 1695879)) (node (lf 106115557171377) (lf 8781695088973470040072) (lf 106115557171377) (lf 106115557171377)) (lf 131407277777095) (lf 83571943735320)) (node (node (lf 828750302635262088) (lf 9150566961834990714964) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 14027399367) (lf 127554087092246) (lf 14027399367) (lf 14027399367)) (lf 2007267) (lf 14630469643)) (node (node (lf 88859811084653856798556166) (lf 1103472077786349576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295916739) (lf 101166076330020) (lf 14295916739) (lf 14295916739)) (lf 3318163) (lf 954857684640038952))) (node (node (node (lf 73735) (lf 12885426228) (lf 73735) (lf 73735)) (node (lf 11363716796102272647188) (lf 738678308946083848) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 17114587295) (lf 3178841)) (node (node (lf 10805715081) (lf 9150539933640156676168) (lf 10805715081) (lf 10805715081)) (node (lf 1728707) (lf 8560081960708442816524) (lf 1728707) (lf 1728707)) (lf 66527500738601) (lf 116557561364520)) (node (node (lf 4228112407) (lf 1144030862041235540) (lf 4228112407) (lf 4228112407)) (node (lf 981897982089117834) (lf 1044923084815794202) (lf 981897982089117834) (lf 981897982089117834)) (lf 66528440295513) (lf 16644104312)) (node (node (lf 10920940892388331929636) (lf 792714906532446228) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1098999269653364884) (lf 7674737338654227218470) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293455) (lf 981896874993221672))) (node (node (node (lf 7379382255801213173892) (lf 1035944469373550644) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12752224410) (lf 828753600028393480) (lf 12752224410) (lf 12752224410)) (lf 1153045214564843680) (lf 3539301)) (node (node (lf 3556974613) (lf 9372062992111659581512) (lf 3556974613) (lf 3556974613)) (node (lf 15369674957) (lf 747685509006147604) (lf 15369674957) (lf 15369674957)) (lf 7315742821) (lf 425995)) (node (node (lf 1008911880453079192) (lf 8486529217773582450784) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 6375989323) (lf 891809493980594224) (lf 6375989323) (lf 6375989323)) (lf 2105581) (lf 981868287690702872)) (node (node (lf 11068262641749675245580) (lf 1103509463061299236) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526426767385) (lf 936849889374634032) (lf 66526426767385) (lf 66526426767385)) (lf 3473693) (lf 1144039658134208552)))) (node (node (node (node (lf 1204357) (lf 109962706092076) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 1103509466014089296) (lf 4228243495) (lf 4228243495)) (node (lf 6241869901) (lf 1044949475108126800) (lf 6241869901) (lf 6241869901)) (lf 3211569)) (node (node (lf 918828891447050372) (lf 16643981364) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 17114325151) (lf 7453376393276635529224) (lf 17114325151) (lf 17114325151)) (lf 15906676963) (lf 3375485)) (node (node (lf 1261056275853262868) (lf 9150611993433217990732) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8486430125394151096454) (lf 8560181044298291658772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 958563) (lf 1026937272601968724)) (node (node (lf 55528894275589) (lf 15435907174) (lf 55528894275589) (lf 55528894275589)) (node (lf 123709085556881) (lf 8560036937906308562980) (lf 123709085556881) (lf 123709085556881)) (lf 140203706269886) (lf 9150566928849641881624))) (node (node (node (lf 2483134469) (lf 125355869110316) (lf 2483134469) (lf 2483134469)) (node (lf 106114751783085) (lf 87970057207816) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825498701915) (lf 8781695123058330501190) (lf 69825498701915) (lf 69825498701915)) (lf 3547567)) (node (node (lf 7600842271574581133446) (lf 1116998268758081600) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 141300197695665) (lf 7453151215494289850380) (lf 141300197695665) (lf 141300197695665)) (lf 127008828350631) (lf 954846689523597323)) (node (node (lf 14698143899) (lf 9150593983432754987092) (lf 14698143899) (lf 14698143899)) (node (lf 128106595147913) (lf 891803990382395414) (lf 128106595147913) (lf 128106595147913)) (lf 2007157) (lf 15033171979)) (node (node (lf 15503581351) (lf 1103492968507588616) (lf 15503581351) (lf 15503581351)) (node (lf 1728659) (lf 891802892078989348) (lf 1728659) (lf 1728659)) (lf 3383707) (lf 1144008871808172072))) (node (node (node (lf 1122439) (lf 1117002666804314164) (lf 1122439) (lf 1122439)) (node (lf 1556664) (lf 891800696276959240) (lf 1556664) (lf 1556664)) (lf 12986944728738600517712) (lf 3490139)) (node (node (lf 14027071633) (lf 8412724213885960978504) (lf 14027071633) (lf 14027071633)) (node (lf 13758963907) (lf 891789697939456012) (lf 13758963907) (lf 13758963907)) (lf 128108608659657) (lf 1105960)) (node (node (lf 12819112095) (lf 8412724223781565628506) (lf 12819112095) (lf 12819112095)) (node (lf 59928820162573) (lf 1044936278955327514) (lf 59928820162573) (lf 59928820162573)) (lf 1693419988130267224) (lf 17046790270)) (node (node (lf 10994736874783047434250) (lf 134701985955862) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1720518) (lf 8781559997477323096102) (lf 1720518) (lf 1720518)) (lf 3227927) (lf 1144026463994478632))) (node (node (node (lf 1138699) (lf 1144030862041055284) (lf 1138699) (lf 1138699)) (node (lf 1581245) (lf 8560036922513145774088) (lf 1581245) (lf 1581245)) (lf 7181475939) (lf 3441003)) (node (node (lf 117108257235091) (lf 8486457149184428113996) (lf 117108257235091) (lf 117108257235091)) (node (lf 1026937276964864194) (lf 909815095591780372) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 7315693613) (lf 981890277923356683)) (node (node (lf 2617548835) (lf 9371972933313251541088) (lf 2617548835) (lf 2617548835)) (node (lf 14966989007) (lf 12349341784) (lf 14966989007) (lf 14966989007)) (lf 2007261) (lf 105563317338136)) (node (node (lf 97318390292621) (lf 1103496269055787046) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232909840411) (lf 7674737344151785357360) (lf 52232909840411) (lf 52232909840411)) (lf 3227941) (lf 16643981352)))) (node (node (node (node (lf 1335431) (lf 9150503889449974857772) (lf 1335431) (lf 1335431)) (node (lf 12819243183) (lf 7305541231908302716936) (lf 12819243183) (lf 12819243183)) (node (lf 794717) (lf 891817185730150462) (lf 794717) (lf 794717)) (lf 3424565)) (node (node (lf 1302673) (lf 116561118134336) (lf 1302673) (lf 1302673)) (node (lf 175926223028272) (lf 8781541966586139164680) (lf 175926223028272) (lf 175926223028272)) (lf 9003074085041039229092) (lf 3473789)) (node (node (lf 101715631349909) (lf 13691076684) (lf 101715631349909) (lf 101715631349909)) (node (lf 44535120453641) (lf 1044916484390453268) (lf 44535120453641) (lf 44535120453641)) (lf 974899) (lf 14227767307)) (node (node (lf 94569074278532) (lf 16643981418) (lf 94569074278532) (lf 94569074278532)) (node (lf 941365585509941392) (lf 828759099465662500) (lf 941365585509941392) (lf 941365585509941392)) (lf 17249018081) (lf 125354526933016))) (node (node (node (lf 1122437) (lf 9371981911925203976236) (lf 1122437) (lf 1122437)) (node (lf 97318457409680) (lf 855758700152012808) (lf 97318457409680) (lf 97318457409680)) (node (lf 140202833862875) (lf 999913472794493008) (lf 140202833862875) (lf 140202833862875)) (lf 3260743)) (node (node (lf 5435957261) (lf 7822338331533634011208) (lf 5435957261) (lf 5435957261)) (node (lf 9445602264933595545776) (lf 87970326183948) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1044962122311188646) (lf 10201653272)) (node (node (lf 156132396138508) (lf 125358553464916) (lf 156132396138508) (lf 156132396138508)) (node (lf 1044949476249747592) (lf 936857579513495574) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 958517) (lf 15301640203)) (node (node (lf 57727112241189) (lf 1103472078054785036) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972369429) (lf 1044925280483475492) (lf 48933972369429) (lf 48933972369429)) (lf 3293449) (lf 426024))) (node (node (node (lf 40133852274697) (lf 1008918473160097844) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711688377) (lf 6125057697579801018376) (lf 16711688377) (lf 16711688377)) (lf 1585320401323098192) (lf 3440993)) (node (node (lf 1543675923) (lf 125357748158536) (lf 1543675923) (lf 1543675923)) (node (lf 15369609411) (lf 8560226075896518934540) (lf 15369609411) (lf 15369609411)) (lf 128108541542600) (lf 11543863340)) (node (node (lf 14966841503) (lf 125358956118106) (lf 14966841503) (lf 14966841503)) (node (lf 14027432077) (lf 891802896910827556) (lf 14027432077) (lf 14027432077)) (lf 136905574121656) (lf 10200875032)) (node (node (lf 1417261) (lf 134703463268422) (lf 1417261) (lf 1417261)) (node (lf 66526963769429) (lf 999890383050309670) (lf 66526963769429) (lf 66526963769429)) (lf 3408153) (lf 1117009263874179112))) (node (node (node (lf 614411) (lf 1117012562409111604) (lf 614411) (lf 614411)) (node (lf 69823350956079) (lf 828759097586614280) (lf 69823350956079) (lf 69823350956079)) (lf 15369789635) (lf 3482023)) (node (node (lf 954846693886673028) (lf 9371900864724097204300) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1026937276964814980) (lf 6493992585651732906004) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 15906480301) (lf 13422878792)) (node (node (lf 11208532131) (lf 15033253984) (lf 11208532131) (lf 11208532131)) (node (lf 16040714443) (lf 104464342777918) (lf 16040714443) (lf 16040714443)) (lf 1810621) (lf 9150485864056349065240)) (node (node (lf 130304007577741) (lf 1103509463463952426) (lf 130304007577741) (lf 130304007577741)) (node (lf 104576584816600607743361050) (lf 936845485422542896) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3408169) (lf 954857684640104492)))) (node (node (node (node (lf 1597579) (lf 116559775957036) (lf 1597579) (lf 1597579)) (node (lf 16040452267) (lf 6124985639985762959368) (lf 16040452267) (lf 16040452267)) (node (lf 15101305051) (lf 8560199086184591867974) (lf 15101305051) (lf 15101305051)) (lf 3309887)) (node (node (lf 1433739) (lf 123158187999296) (lf 1433739) (lf 1433739)) (node (lf 106115691389105) (lf 8781587002582412951560) (lf 106115691389105) (lf 106115691389105)) (lf 57731273252903) (lf 3383707)) (node (node (lf 87971199090824) (lf 8412697198885266473044) (lf 87971199090824) (lf 87971199090824)) (node (lf 57730333810761) (lf 12349341718) (lf 57730333810761) (lf 57730333810761)) (lf 811091) (lf 1144030862041055243)) (node (node (lf 1026915284114751620) (lf 134705744666728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728595) (lf 8560081973902582349860) (lf 1728595) (lf 1728595)) (lf 3162371) (lf 136349643374616))) (node (node (node (lf 11074183301) (lf 139649520484396) (lf 11074183301) (lf 11074183301)) (node (lf 3557187619) (lf 720660611901636616) (lf 3557187619) (lf 3557187619)) (lf 140202833862863) (lf 3391829)) (node (node (lf 9731940489) (lf 8043735289215570313288) (lf 9731940489) (lf 9731940489)) (node (lf 9445602263833815416992) (lf 8781397853597086302220) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 66527500755017) (lf 1143997877296545816)) (node (node (lf 156136825323532) (lf 126458065109076) (lf 156136825323532) (lf 156136825323532)) (node (lf 8043708269824413548682) (lf 122052099637270) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523817079) (lf 15436177510)) (node (node (lf 26940786647049) (lf 1103512759985618956) (lf 26940786647049) (lf 26940786647049)) (node (lf 12544308436063486623764) (lf 8560081975002093977638) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3244301) (lf 1026926274868150312))) (node (node (node (lf 79791760605864921497911300) (lf 1117004865827602484) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819341467) (lf 738665111585325064) (lf 12819341467) (lf 12819341467)) (lf 141302345490593) (lf 3391845)) (node (node (lf 14161240211) (lf 9371981927318366765128) (lf 14161240211) (lf 14161240211)) (node (lf 13758963845) (lf 855765297221779476) (lf 13758963845) (lf 13758963845)) (lf 109412288176133265261609002) (lf 119852807651339)) (node (node (lf 123708011454617) (lf 1117012562409242714) (lf 123708011454617) (lf 123708011454617)) (node (lf 5436465223) (lf 891803996422455334) (lf 5436465223) (lf 5436465223)) (lf 1007725) (lf 7822194189957278826520)) (node (node (lf 26941055082509) (lf 1103478676735262756) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426865689) (lf 8560081977201117233194) (lf 66526426865689) (lf 66526426865689)) (lf 3244315) (lf 1026943867054456872))) (node (node (node (lf 1663115) (lf 1035953265466703924) (lf 1663115) (lf 1663115)) (node (lf 17114341567) (lf 8560081958509419560968) (lf 17114341567) (lf 17114341567)) (lf 1035953273856082082) (lf 3408249)) (node (node (lf 10256524826167014998022) (lf 119860458373196) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 98531217785703672605851654) (lf 8560036929110215540756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203773452463) (lf 981896878281670732)) (node (node (lf 15235080355) (lf 9372063005305799114848) (lf 15235080355) (lf 15235080355)) (node (lf 1712209) (lf 114359947427920) (lf 1712209) (lf 1712209)) (lf 14093884496544902529118) (lf 8265096191712208519192)) (node (node (lf 8707709976289488486540) (lf 1103492971191943216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 999920078253867210) (lf 8781695110963702595632) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195179) (lf 94565113954348))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7527172396562072010796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449485359) (lf 134705745166440) (lf 7449485359) (lf 7449485359)) (node (lf 1810525) (lf 1044946176573243466) (lf 1810525) (lf 1810525)) (lf 3457325)) (node (node (lf 774698310208405636) (lf 1144040757645852724) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1564831) (lf 1044936277747367944) (lf 1564831) (lf 1564831)) (lf 13134604257418382426148) (lf 3539321)) (node (node (lf 48929945346069) (lf 9150593979034708475980) (lf 48929945346069) (lf 48929945346069)) (node (lf 15503794375) (lf 7674737328758622568468) (lf 15503794375) (lf 15503794375)) (lf 1144045712428351662) (lf 981901276328181844)) (node (node (lf 55528357437477) (lf 1144039658134257764) (lf 55528357437477) (lf 55528357437477)) (node (lf 123709085573321) (lf 828753601907441700) (lf 123709085573321) (lf 123709085573321)) (lf 140754603065566) (lf 9371900836136794882072))) (node (node (node (lf 872488965) (lf 1008900881645305900) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 666607517547266056) (lf 1450033) (lf 1450033)) (node (lf 14832804045) (lf 999907975236354118) (lf 14832804045) (lf 14832804045)) (lf 3473729)) (node (node (lf 1433759) (lf 126456722931776) (lf 1433759) (lf 1433759)) (node (lf 106115557171361) (lf 6051198665889813790732) (lf 106115557171361) (lf 106115557171361)) (lf 131407277777063) (lf 83571943833624)) (node (node (lf 1269787) (lf 9371927890719907987540) (lf 1269787) (lf 1269787)) (node (lf 15638012103) (lf 792723697592205334) (lf 15638012103) (lf 15638012103)) (lf 2007251) (lf 14630871130)) (node (node (lf 10847144907794593103878) (lf 1103473177297993736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916691) (lf 1044936279626416164) (lf 14295916691) (lf 14295916691)) (lf 3350935) (lf 1008900880973791272))) (node (node (node (lf 188423) (lf 981894675969933364) (lf 188423) (lf 188423)) (node (lf 1387172460461588500) (lf 747685508200841224) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 9371954918371161129118) (lf 3359067)) (node (node (lf 11879456905) (lf 9371900862525073948744) (lf 11879456905) (lf 11879456905)) (node (lf 1859779) (lf 936849886958714892) (lf 1859779) (lf 1859779)) (lf 57731139051561) (lf 123154362794024)) (node (node (lf 6375596055) (lf 136353669906516) (lf 6375596055) (lf 6375596055)) (node (lf 1679437) (lf 7305649328194964455450) (lf 1679437) (lf 1679437)) (lf 13872496543863466164312) (lf 16643981323)) (node (node (lf 10920940892388331913224) (lf 134700107235348) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14967005383) (lf 891803991590617126) (lf 14967005383) (lf 14967005383)) (lf 3326223) (lf 1008918473160097832))) (node (node (node (lf 900799099506311300) (lf 116555346772020) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 104466222497946) (lf 7305658325498614562824) (lf 104466222497946) (lf 104466222497946)) (lf 1153045214430625952) (lf 3457383)) (node (node (lf 5704458261) (lf 8043735291414593568844) (lf 5704458261) (lf 5704458261)) (node (lf 14295867525) (lf 792721505279934484) (lf 14295867525) (lf 14295867525)) (lf 7315742797) (lf 1138740)) (node (node (lf 1008911880453079184) (lf 1026943867457142880) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7449731143) (lf 96767761383472) (lf 7449731143) (lf 7449731143)) (lf 2105565) (lf 1026904284635496472)) (node (node (lf 11068532857727317475340) (lf 1103478676869480486) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12691900407449987481624) (lf 101166881636400) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3490077) (lf 15435874344)))) (node (node (node (node (lf 1335429) (lf 7822338316140471222316) (lf 1335429) (lf 1335429)) (node (lf 7449600047) (lf 134705744511064) (lf 7449600047) (lf 7449600047)) (node (lf 761947) (lf 1071971072872398928) (lf 761947) (lf 761947)) (lf 3309873)) (node (node (lf 81605370723245044590002182) (lf 17046683700) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 17114325167) (lf 7674737322161552801800) (lf 17114325167) (lf 17114325167)) (lf 15369789605) (lf 3391869)) (node (node (lf 1261056275853262856) (lf 9371972922318135263308) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1646665) (lf 936830092259754004) (lf 1646665) (lf 1646665)) (lf 1007735) (lf 116555346771979)) (node (node (lf 88255274378863047984037892) (lf 1144040757645885542) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 123709085524113) (lf 8781397866791225835556) (lf 123709085524113) (lf 123709085524113)) (lf 17249067257) (lf 8412724187497681911832))) (node (node (node (lf 9463472261) (lf 9150611975841031946284) (lf 9463472261) (lf 9463472261)) (node (lf 106114751766673) (lf 738665108095549448) (lf 106114751766673) (lf 106114751766673)) (node (lf 12913153249393756454942) (lf 8560226109981379395658) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162439)) (node (node (lf 1187857) (lf 1144019866924957760) (lf 1187857) (lf 1187857)) (node (lf 141300197695649) (lf 891789696731103244) (lf 141300197695649) (lf 141300197695649)) (lf 131407143297191) (lf 981868290710913048)) (node (node (lf 14698111123) (lf 9371954912317672259668) (lf 14698111123) (lf 14698111123)) (node (lf 15638077641) (lf 96762929217558) (lf 15638077641) (lf 15638077641)) (lf 991349) (lf 15033524320)) (node (node (lf 1035923583015338118) (lf 134699301928968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569923) (lf 936838888352776228) (lf 14698569923) (lf 14698569923)) (lf 3178761) (lf 105557411659816))) (node (node (node (lf 1368199) (lf 1144024264971190324) (lf 1368199) (lf 1368199)) (node (lf 1507494) (lf 936836692550746120) (lf 1507494) (lf 1507494)) (lf 1585320401457348696) (lf 3318163)) (node (node (lf 14027202705) (lf 123158724870216) (lf 14027202705) (lf 14027202705)) (node (lf 14295834819) (lf 8191246158425383026700) (lf 14295834819) (lf 14295834819)) (lf 136904835915977) (lf 1138728)) (node (node (lf 14966595743) (lf 1008926170412744794) (lf 14966595743) (lf 14966595743)) (node (lf 14027432139) (lf 8560181047596826542106) (lf 14027432139) (lf 14027432139)) (lf 141303956185273) (lf 774702701744554008)) (node (node (lf 11745468587) (lf 134705744510998) (lf 11745468587) (lf 11745468587)) (node (lf 1818822) (lf 936839987864404006) (lf 1818822) (lf 1818822)) (lf 3277079) (lf 981901273039798312))) (node (node (node (lf 106507) (lf 1026940568519524404) (lf 106507) (lf 106507)) (node (lf 1548461) (lf 8781397851398063046664) (lf 1548461) (lf 1548461)) (lf 6778806339) (lf 3457387)) (node (node (lf 117108257235077) (lf 954875278302806092) (lf 117108257235077) (lf 117108257235077)) (node (lf 954875284611940484) (lf 87970863054868) (lf 954875284611940484) (lf 954875284611940484)) (lf 7315497005) (lf 12885426187)) (node (node (lf 2886000675) (lf 126458870415456) (lf 2886000675) (lf 2886000675)) (node (lf 16040730831) (lf 127555698163816) (lf 16040730831) (lf 16040730831)) (lf 2007229) (lf 7822320290746845429784)) (node (node (lf 103915460059277) (lf 134701315194918) (lf 103915460059277) (lf 103915460059277)) (node (lf 104576584825608357357961290) (lf 891809489148756016) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162407) (lf 17046683688)))) (node (node (node (node (lf 1597575) (lf 9371864818334892130348) (lf 1597575) (lf 1597575)) (node (lf 16040468655) (lf 630578720528236552) (lf 16040468655) (lf 16040468655)) (node (lf 6241820749) (lf 8560181067388035842110) (lf 6241820749) (lf 6241820749)) (lf 3473717)) (node (node (lf 1433745) (lf 119859653066816) (lf 1433745) (lf 1433745)) (node (lf 21475369022) (lf 909801897425715208) (lf 21475369022) (lf 21475369022)) (lf 1892455) (lf 3506557)) (node (node (lf 101715094446217) (lf 136353133035596) (lf 101715094446217) (lf 101715094446217)) (node (lf 57730333745223) (lf 1071938082557329428) (lf 57730333745223) (lf 57730333745223)) (lf 1007715) (lf 14228217940)) (node (node (lf 125355869642914) (lf 17046683754) (lf 125355869642914) (lf 125355869642914)) (node (lf 1008921229322190992) (lf 7305703376888051138596) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249018049) (lf 126454038577176))) (node (node (node (lf 10000375941) (lf 11543593004) (lf 10000375941) (lf 10000375941)) (node (lf 864788446912544912) (lf 891787497707847688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101321423) (lf 1044949469739286608) (lf 15101321423) (lf 15101321423)) (lf 3342663)) (node (node (lf 3288473609) (lf 8265060189303468556360) (lf 3288473609) (lf 3288473609)) (node (lf 9445602264933595545760) (lf 1044923083876270092) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1908841) (lf 10200743947)) (node (node (lf 156136825372692) (lf 9150611997831264501844) (lf 156136825372692) (lf 156136825372692)) (node (lf 1663051) (lf 108857557303318) (lf 1663051) (lf 1663051)) (lf 2040053) (lf 15301959780)) (node (node (lf 26940786663433) (lf 1103478675124649996) (lf 26940786663433) (lf 26940786663433)) (node (lf 51133264076821) (lf 8781695104366632828964) (lf 51133264076821) (lf 51133264076821)) (lf 3326217) (lf 136347495333928))) (node (node (node (lf 40134926082057) (lf 1026932871938015284) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622809) (lf 6493992579054663139336) (lf 16711622809) (lf 16711622809)) (lf 123710025212065) (lf 3490145)) (node (node (lf 1812127763) (lf 9150611991234194735176) (lf 1812127763) (lf 1812127763)) (node (lf 15369674947) (lf 999876089399148556) (lf 15369674947) (lf 15369674947)) (lf 136355080093896) (lf 1116987274916986924)) (node (node (lf 123705863954585) (lf 126458467762266) (lf 123705863954585) (lf 123705863954585)) (node (lf 14832738445) (lf 90170691616804) (lf 14832738445) (lf 14832738445)) (lf 1040507) (lf 774702702281457688)) (node (node (lf 26941055131685) (lf 134705744969832) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287332377) (lf 8781695105466144456742) (lf 53332287332377) (lf 53332287332377)) (lf 3424537) (lf 1144030862041055272))) (node (node (node (lf 1155211) (lf 1026943867054456884) (lf 1155211) (lf 1155211)) (node (lf 1432179870104141854) (lf 7305703361494888349704) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 15369789603) (lf 3359091)) (node (node (lf 116558232961156) (lf 8265123241897275113548) (lf 116558232961156) (lf 116558232961156)) (node (lf 1026937276964864132) (lf 7674584206371291693076) (lf 1026937276964864132) (lf 1026937276964864132)) (lf 1957999) (lf 13422911560)) (node (node (lf 11476967587) (lf 1144037459111002208) (lf 11476967587) (lf 11476967587)) (node (lf 14966972615) (lf 999903581619077182) (lf 14966972615) (lf 14966972615)) (lf 1153055660864929980) (lf 9371846792941266337816)) (node (node (lf 6936768500368374268044) (lf 134702523875376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510733439131) (lf 8560226095687728234544) (lf 121510733439131) (lf 121510733439131)) (lf 3424553) (lf 981879282806980652)))) (node (node (node (node (lf 1335443) (lf 9150539918246993887276) (lf 1335443) (lf 1335443)) (node (lf 12819226791) (lf 6493920521460625080328) (lf 12819226791) (lf 12819226791)) (node (lf 14832853205) (lf 8781560015069509140550) (lf 14832853205) (lf 14832853205)) (lf 3350935)) (node (node (lf 1695883) (lf 9150593972437638709312) (lf 1695883) (lf 1695883)) (node (lf 106115691389089) (lf 999873890375893000) (lf 106115691389089) (lf 106115691389089)) (lf 61029808136231) (lf 3408255)) (node (node (lf 101165808427156) (lf 8486484175180238897236) (lf 101165808427156) (lf 101165808427156)) (node (lf 48933703852041) (lf 108862389141526) (lf 48933703852041) (lf 48933703852041)) (lf 811059) (lf 1008926169741606923)) (node (node (lf 125355869642884) (lf 1103458883646619656) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107603027) (lf 8781442902787499622436) (lf 6107603027) (lf 6107603027)) (lf 3195139) (lf 139648178307096))) (node (node (node (lf 1220741) (lf 9372062976718496792620) (lf 1220741) (lf 1220741)) (node (lf 3557187603) (lf 7305604282303086018568) (lf 3557187603) (lf 3557187603)) (lf 140202833862815) (lf 3424597)) (node (node (lf 10805715085) (lf 8265096218100487585864) (lf 10805715085) (lf 10805715085)) (node (lf 5033746499) (lf 8560054939110678544396) (lf 5033746499) (lf 5033746499)) (lf 66527500754985) (lf 105562176487464)) (node (node (lf 2080595991) (lf 9371981933915436531796) (lf 2080595991) (lf 2080595991)) (node (lf 927853687049044106) (lf 1044957166320730134) (lf 927853687049044106) (lf 927853687049044106)) (lf 8121147495) (lf 1106026)) (node (node (lf 57727649128485) (lf 87970863341588) (lf 57727649128485) (lf 57727649128485)) (node (lf 12544308438262509879316) (lf 101166210547750) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3293453) (lf 12885426216))) (node (node (node (lf 110511187370117) (lf 1144026463994478644) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684976283) (lf 8560027915313891016712) (lf 12684976283) (lf 12684976283)) (lf 1153045214564942032) (lf 3424613)) (node (node (lf 115459056894099) (lf 13422641224) (lf 115459056894099) (lf 115459056894099)) (node (lf 15369674953) (lf 1044916484389912596) (lf 15369674953) (lf 15369674953)) (lf 109412288167125515646877738) (lf 123154362794036)) (node (node (lf 123708011454609) (lf 1144034160576118874) (lf 123708011454609) (lf 123708011454609)) (node (lf 6376005711) (lf 91270203244582) (lf 6376005711) (lf 6376005711)) (lf 893021) (lf 8412490000317058220056)) (node (node (lf 59926672416805) (lf 792723702625468452) (lf 59926672416805) (lf 59926672416805)) (node (lf 66526963769417) (lf 8560181056392919564330) (lf 66526963769417) (lf 66526963769417)) (lf 3375389) (lf 15033172008))) (node (node (node (lf 1155085) (lf 15301640244) (lf 1155085) (lf 1155085)) (node (lf 17114341567) (lf 8781442887394336833544) (lf 17114341567) (lf 17114341567)) (lf 1876069) (lf 3424633)) (node (node (lf 1252013892092182534) (lf 9150566957436944203852) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12027736546106405347334) (lf 792714904183635988) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 139654017630414) (lf 13691314252)) (node (node (lf 15235113123) (lf 126459138850916) (lf 15235113123) (lf 15235113123)) (node (lf 53331750395977) (lf 1044949473497514064) (lf 53331750395977) (lf 53331750395977)) (lf 14093884496544902529086) (lf 8412670144302153367576)) (node (node (lf 8707709974640019669132) (lf 1103496269726875696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 999920078253867162) (lf 936857586492899398) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244331) (lf 11543150636))))))
set_option maxRecDepth 524288 in
private def p21187 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11402e4059808a016202dc04500b5137e2ac84e089bb156426f44db8ab21372243c55909b50fce2ad83f287df156c1f744858a62121217ec531090d068e02481a2810701bc041412980e204a2025c04b05f90bee02582fa8603012c18042ff80960bfa0d3c049034d069602481a48203011c08040ff808e03fa19dc0750675091629a8244848714d412142478a6a091a1dec53307790f0629983c0877f14cc1df43bb8a660eea120c5350481073603981cc8a9314bc2a4457d8aae15f21fac55b07e90fc62ad83f08a9b14bc2a643b98a660ee22bfc5570afd160e2ab8582891314c424444818a621202241c5310905175e34085d68cb31a0432f462d8d221a3a301c6910c05178634885e0800f19e400345ed8cf217b2047c689011d1676344859c8c5718b4315461b8c5a186a2f4c62d0bd1195e32c86568c9b196432646418cb219022f3c6590bcd19a633a866e8ccf19d433346618cea1982291c69d0a45194634e86688c3f187c328459f8d16167a2f5c68b0bd5158634c85608d271a5c2b0468f8d1e158233bc6950ac1168634985608a4719dc29140078b42001a2cfc59f000d16762ce8006996b035c0238cb499ff02f40178062992701ec6494c9180f63242632c0cd18c90cf603e833c811b01dc04644958a72125219fc07d067d0d0e03e8342835f013c0d741d380f6074a2a8c5370aa10f1629d83c4861b01441864065809a0192035c04d00d5022603b8088810f01dc043408b80ee022a033c04d00cd155629b8554987f01e461f413180f204c267ec03318b933ee2c8857699f313c42bb45a386aa0e520a0c0b70b4503ee0a0804901f5193e24882f08c3b111c1d484028577193c30e42b3857615a41594cf7828a0002645c0331915176e34485da99eb07fc060823899e7008417a4cf182ea066a677c307079933b60198c688c7318bc2d745a7808a01d42d38cdc8c6318c4345863899d701ec10880ac868301f41a0434580fa0d12674c7e70fd613e43f74ce7809e084c0564ce5813202ac11a4ce386f608842824ce1804e020a66fc099047133761ad8045057e0c5417e4cb1844614122f9c21d0a09170604a80a70469023e2e0808e84570754115400584e60942001c045036600ac02c4001808a000432785f3034600140018cb0800301142da85d10001336e04a80a7047133660ea82308c03193c3004cd782ee07f231bc61f0c6d33563c0829899a70a741284cd184920ae2667c5b30b7903ee06b80fa839701cc0e54cc38a5e330a2fbc229053116a62d485f6999b032c11c4ccb82ba119a3c0c67f0c491da63c0876901ce219a3c0c0e501d61e02664c44706ee0f32663c549198b158433e86910d1d17e633a85f88a9714bc1cf83dd0816152a2d5c5ab0c81330e29e85488c931a44324432b86560e5233fc6810cfd17162e2808e8c7b1a4431e469b8d3a1a6c6524cc186de02b22fdc1750329066624881988b771a242fd45b38cf216ca2d1c049036e16ea103c2070b4503f602380fc8b47011c2d14cbf8a6a090465185488b7700a402c45ad8d1616ea2c0c5ad0b0117f634585fc8b8f02cc0ee822a8b4f18dc04785a70b8d170e2e1808e8c6719e43194cbd8f2e1e7c65dc4f90f31000602c800101f518362dd868b0c19173633c85cc8b47023c2e185a30b9a0402307c36d07a116962d2860e8b931a242e44cb983121ffa339c0470ce532de19683cc996b04fc07d4cb3843e093a2f7c6890bdd018e02680628c5f1a24317467381ae17c604785c30b46173407e45cf8b9e19cc2f84cb181f601642e486890b5d31ce03e8c728cd716942f9419f8d2219aa0cbc197001e067a034c04d00d132be29e857f1886151a656c01100460652629c03518a516b634d85ad0d1b1a342b04c458a7a3112655c2530499154e29d855282fb05f42954ca98a6e133c2a8454b877619042a585ab8b561a12653c415089d329629e8c76994719f4309c6910c25328629b859704aa154a64fcc750049327631e86910ca531de2ab85808b5316a431246158486158463b8614993714bc2a5463f8d0218fa323c6470d3a177a2ecc5ab0bb1326634e8646992f1a0430a4c95803e008423e4c9382fe08740e94c918432074a32ac44d073719fc340865487230e4404c839a991f003401082ee991b05dc1344c8b809a031c031431d863a2a641898a90863b0c7454d8317151d3226078801f0335182e11585ef0d12182a643c26f04d132162c98c8384e215da549c0990152058a18ec31d06222a4a640c6730b9d31fe251852a98fb027c052802498f714c42448c798ac2197c63bc6810d2531d60bc852a98e70dcc1a24c7184de20ea637c37b015931b6212835898d714a41e54c69818a013408c806282d7024c050816682cb05ac04a816498cf14dc2a94c6588b6318e1b6839898c308e462fc0a702cd317602680c700cd316e026833300cd316606582ab0471315e10b850698a301f41618c5098ab0dac028832505820c32629c04d01920cc40334c51869e0da419e4c4f881a156c19c84e707de1584323869d0d19313629785490906312e33e865d8d221972303c5610c0e19d434a4c49884a15da623c55b081a0ce41fa438f870e0e3c0564c458a9215fc621c67b18831a7434d4c3f81ba04c21d3c52f09920f7c2a643a5874a0e9c0124c3d89d21faa2a3c52f0a8d) (q (ReplayFast.packedGroup 6 0x8e40268a1b14ae2c9c5ca810904ae1ad250dc0a1012601340db8a5904ae05a452246f180a2013c0268a67171206f45dc46cb80a2013c0268311063e299a229ce1104ae114a35fc05107991aa66df82408cb7196c70c86f088a7114c35a465b8d661aa470c83d30d55114e0508e1b012605a4229865b1c2e1afc02680130012293c5168adb020e384c70446bf809e042458d8b2103762b6c592465b80a2387432d8b7d16f22b6c5c08e03093a06ec365465b809a2942229ce1b0142024c0b4804d001200540cd8a3114362d5c528804f03661b1c35f84530cb618ac00282969437028404981691462002400a819b014601340098e171466386407a82391c3e286c0838a2e9c3f06dc0858af49c2f386470b4a338146024c0268013001206cc0d88e1901ea08e45198107143d28c600480131c3a384c5184e1d809e2d7a709ce1901e92b6e05280931c2528c6027804d1c3a28c40858ada9c3b013c0268109020e287270dc2551c21386602886f387420f32378c6f107b60f5c37946f18e120f843784e178d8e0f5c3614e15893e06c43654e1389a20e625fccd1517f138466c38e0f814a02840288c670b1e111c1d483cc963b2ba40828b1c94fb06c453e4e0d8c26090a705c0a3012608e2704c04f009a2bc457281bb14312c065808a1f03762be2703c28904a138160db86a49c0701440278e0188e612d26ffc009002a066a6fec0a501260e626fdc529030137e60e98df784de0992032c02f017a0192340c13f0d0137d605f808685970eac165852a9be702f40334df18f0215326f7c2891a2137b606684629b930ea46e44deb881e1064491464b8cd2192a6b7c26d1add37a66f480e501d61dfa6f4c76701ce218a6f3c04d02ba04726f2c67d0cba12026f1c6470271378613685769bbf0e842954c838b32320a6eec4d50aa1376e28f82449bb311b42404dd78a2614546db4dad84fe36b26eac3a907fa0bdc1e84dd38a7a151a6e8c2d105c60092679c00d19e5023601d808c9b9f165c2a84dcd88e60c1c25a4489830e12222a9c5970aa536066c0844e9b970e846e4c4390795371e0ae82bc9b8b19041dc4dbd883a36f26e1c2430c361a1c64d4dc180ee01ec0fe81f709e6368a6dfc6610c2d1cde36784c50e6d36f603e8079086a10026ddc39f077536ce03e8079083e36ca6dcc33909b936de1dd8db58486186c3214db38746100a6d8c01b032936be01380589b5b164c2c54dab84e201dc005807b0036321468e81fe9b5319dc33084809b4f07f404e809104713696239852a9b47002c00d819a9a7734ec26d4da18872118a2d5c5ab0775367e04e8091046935266a485a09b3b358c1dc4ab582662ad26cdc21902f606ba6ccc2130b39365e29a86130c5a078c123417f82fe14aa689c52b02fe09a22cec175035d0126024816d0b390d961608d12811f01d41b2808e9b2b15042bf4d93819636460a680ac9b1f032c6c6c14f015907ee06281fa8d371a6c33d4d8b989615226c4c46d05f92cbe082810b165d361e02883ce9b0b0de42c34d83807a03d26c0c6570d2535fe31182969afb011c2f84d7b83b205bc0e54d79808200926bbc4790a5535d61b3849900950bde1b882f69ae7104422686530c7a0f0211dc4db04e6072413142338476025c1194d71992e18926b7c27b04c535b64468d6b8f6a131443f4d6988d6120a07cc5970aed03ce07c800d01e5359e2cb825918cd0bde164830c85db0bb400882f69acb00ec1a882c305dd358e32086929ac310b4204844e9abf107c1d183c49a5b13946964d5d8c7a1974240851d0771356e2cc845e9ab319dc33484dc9aaf14a424a8041058a0bba6aac4231aa70e841e24d5184e609926a7c5e70d25353623b80249a9710b41f94d498c7e0eea6a3c53d193533e6210853919f1350e6a182429a8b11dc23a80249a5f10546974d438a2a326a6a0c3a307f934fe1d483fe9a7b09bc2bb4d2b881634aa3c0c781052d04ee075813a9a7719a433b4d398bc617a433f8d378ac2143c64d4d35998a151a696c07500e634b2699c58b0b12098c10e837b0a0534c66628c9a9a5f01c403781389a5b11b426e4d2b873e0fd2694c077017e02b2693c00d0329349621084029a4700ec0444d21807a066a686c0cd1a19347e0e182bf0636012c31c805c9a3b14e40cd4465805e02221fcc3f9187d1186232856708c1316e063803518b5346e0a280fc9a330ea420e843107f9345e23e852a8b9f029c0b041a38872117a07dc0fb0b9e068a158c2c705dd0aa615882a90aed17be0b685ef0005345606782389a270c9c18642a5854a15da688c5910872162a687c4090b410a8e15182151999343622d81669a17164c2c44d09884e15da637c15518dd34061bd8d0098df088c6374d018b0a3402683c42707893416011819a85430a842bb4d0380460bc2680c2230a0d040609f80d70201067663a819c99c30b0418645ef8b5e17bc0d141fb8066018a0fbc1fb0ae607da657c2c1064e0bca644cc7905f9318624882f2988b0d54044469d81b614aa34cc2c105e51a5e2b086958c560a5a163c2c70d230b14295468f8b1e319a345c5910872161a344c40d0c59044e06281130062018a080c5cd02011a0606b81008b03155c2c045a786c6169a33cc55718890c7625b831c8ceb00f4644466f8196318232fc06f19c113862ab8cae80bb) (ReplayFast.packedGroup 6 0x144187804f001200545968b37036e0c7c0858323166a016459c85b10b5a07bc5578b0b068e020c0ea81dd03322ca20fac05116522ea406a8d1a83d728c40e5c45b1b0d05be05b8051009e2cdc5e38c15036e080c67b40878556382a001c355062500060d3817300a22dac0438b650002000c04980090111000e53e81f500a227541ab8b888003014455980b1163e03540278b5d01c2286c01480a301261a9c0b78b71028a083468d80010ba206cc15d8b5504ee0a4c11881d503d6000c5b1416f8146024c028829d04c22d8c66c8003809e01445ae816f041202c418780170012072c2ff86010b6616fc02c80030cbe06ec5aa83470c9e2dea043c17300a22c7c06a804f16ba03840d38a1b0282080c2d785bb0b92346c5b8808715661a9c1308d7b16c5021e0b981a700a2038450d804f16ba05042da85a5040606dc05b8093001208ac0434509812600241a8808884b30144101820d04122fac1308bda83e72c2402886f103662e5a0f7c093001231120d3c051009a05cc5408a91009a014451b830f0142024c00b8009020e2f141d983d307b20bbc52681a7084a059c0b182590e61069e512804d00a226ac0d38577055e05ac0e6c45d1b0d069e0268051146e03540278a67014a028c5d580fd0b9617442fe82bb0cd607bc51f825d04be2a24539820d04f205bc0e681a70af213e424b8509152907be0268051146e005c00482ef009e299c0498071026628546b28355010e2a3454781ef03e60d6c53b8a71017619ca5e2c04d00a203845d68bc5142a26ac04980090112021c526835709ea01441e7826f0aee0abc22e816a949b01340288a4c978b01340288a13026628fa5d6c0511abe0f3c215843106fa1c2638483df0e312eae0268051146e051409f8a8904ba28fa57bc0170012108c57b4a7184060824538461f83ba020a217c42f0c3e174a1dec63d07792e2670582a5855a0a925bcc61b048d05ce0b98b678856361a5abc5491946090a5a0c5990aee0a9c2314aeb80a22bac589cb1306322c8618a8c0896273004587c31f17fd0c76028804d161e0c74589831115352c3e18c8b0e96270144026831d15412c3e18a831b186d2c2e052809307290d4e052809306a52aee58480b700a2013c5c48abb0056077432f8ccf00b12c2611381b70de12c1e5fc8c3488b3117422c8b7c95f71a6c6614af7884a0bba575c051009a2a045428311150505ce0b98e190026002407b4adb802e002429d853905e50d4e1a9839494fb028c04982349453102c6dd4a25802e002417984f105dd1b1e3638bae94470c3c26c46cb8a2a090a291c051009e2f1c3658bc486432eb418f8baa86270c4c18f832118510c4e6108323184505ce0b98051009a288c1898b07063e2c22189c05102e62c2c518805108b62baa0b9c17306360c6458a817306260c3c2918dfd062a28943828af6944b013c57d86c783661b1a291c17306320c545898b0f08b62bba0b9c04d145205cc291837c82e70c4c0268a2902e629f41878dfd144929f60268a7d023905ce0b985230d660f943984523809a29f450c4173809a289a0b8c17302e2148a53ec45b144b289c1888a2486271124189438188da1394241431387020c3c052809307320c4a536c473092928f629483cc8d8329f4536431386260df40268adb15310e0636084b7062628f418c8381163715343428657082a11321c0ca3d06321b041c08313061e0df40528093009e00541cc8bcf16362ebc0d986d0963712446904a3d86fa2b6c189830f14792b6e1ef83d31c321c6251ec0a50126014456d46c186260c3c052809300a21b0451e832315b70e646104a3d861e029404980510732308a360c31906360c4c18780a501260e6461b438186260c3c052809307021b0418d8399162128ce30982468d830c4c18780a501260144360438186260c3c052809300a20e04360c399160d19562138d5287030c4c18783191bfa0e0432a837d09b119560278afb096e0df4172849115ee06cc36886c10a9a104c32a438186320c3c6fe804f15f61b0c57b81b3070128c61878dfc8d87005c0048c60870335cc361431380a20134189838115020c7c6004705892237fa353cb4102662aca1c0c705063e0e0408186a70142024c0b14a1b80a22c7c0828aea87031c141898381061e005c0048a1b0d6a38641798321063e0144614849100a2013c0268b37178e2c2408e8bad01aa000c2d785c91a36305414f816a945f14f42be4a1b8e0a0c7c18986b500a204545bc470586260dfc1be8051009a286c1ef83d307c21c1438c86bb149a109c08a8d5294370c4c026805115210c4e1be831106261d142a686850cae286c32d871294370dfc37f8a1b06fa0c3c17284d894370c4c1888315009a2a8219dc2bf0675284e050801302611b7e30982408d4b284c0998a3c8cb71044227448989da1222229c4f30aed0df665084530dbe0df432d80a1012605a40518e1d036e08e45b3465b8142024c0b4801300121a9459181050cb51b7e229837d0142024c0268ca102d2294236cc0e9144d1a9e028831516f1196e7098aee88a7361c12b8e0e86fb1b34650845306fa02840498051009e013400480150db205a432d86a7066a28bc0c484d10336286c5a846d9809a095c0b581228d4f1a9c36f83d71c321b62517c37d00a2013419a84d10e65286e0c480930146))) (q (ReplayFast.packedGroup 6 0x1b2e2c985868d8f190433146c3875a009235ec3d507b2233a35dcc9b09ff19f4309863d09fd1ace29083ba873303341cc45bb8aae16ea357c62d0b4219f464b86cb0a910b2e1ba82cb06891aae13981271bed1a9e07582468d4b358c1df46a3850e093233cc4f911b519ce27c896e8cd713e449e465f89f22212327ca330cf918ee1d6852a8c3f0eb41e846018a52037a2ffc3ad01bd17f62168afa8be301040cd45ef81ce152a2f6c011033503e629b80f887370e6c2a645eb88e213e426f45d18c36090a2e5c0eb128d16fe297853310d5052e0a580ac8b7718b433e8cc28b6b155c316867d1ba516ce1e983d511ad169e10882388b4b19f42a344598a6211622d1c53508b1167e0758aee8a4713944b4450989ca24d222cc55909ca1162280c88509f2223a27fc3bb08cb1484121445988da3562204c5570a7a34c21fcccc50a990e4e39f84e50e650df62ab855911150d5e43f84e511110d4e2978d3886430d8c68f40138972004a18ec3a907950c6e05c85a6834f032c0d34313805a187a180c4e51bb10abe29d8dde854f08546c9429f8b22368213bc4091a9509d6297867884bb13946c442598162197a0f5c59303d508c62c7855084571654633402f805e37ca106c15307f108262c7858883eb0b0c19f41f381560cfa0f7c67f0a9107ae13f8588839b12ec0c384ed1ad1072e00f800d0335069e155816683330ea422083c8831f00f407b417b82f62614275891482f7139c272890a82e72ad45a1417188460f120b7c40f0ef505ae23984b082c7031c11c4147817a11920a0c3a307fd03f629582c708f6009207dc17b1921028600880f0811f13fc0558500810f05f402cc213035d005e2758480802714fc2358de50a91000618781730002004c00b8319062a2cec6fe8013000205cc00b8319062a2cec5b38b3d08b62c8a00bc04d01c228ec1888a39002e361c026845b145901262de85ed031d010e205839f0771004e0b9800101c2013c0098319062a04140508043063a2f3c0248de71c162fd405b81b704061c142f78bae80930c3c050800100260c5418c804315ee05cc02c8b67186a0124233808f010e2fd2047c04f179e0414702404980020c5418c8458808702840b98013020a0004014831901aa0384027804d008603ec08e86a316ce01246aa843908621aac35e86af0a660e7c2ab840b077218ec64c83ef07e20d8c15f813f01fa172c2e9859f0c6e0c042a0817116bd01261878adb00b205cc0708147011e0d4c57b8b41009103ee0e580a08093000418d831502e600a418c80a3009e30e45ea8ad718622c1c03782bf028216bc0248705176502865b380010142004c18c8173020a0c5402c80e1009a0df435d811d146205ac0278bcf05562fd40db86d081430c3c05280930732004c000831b062a0c641878051063a0f3c2158e191636013c5e786c30d8d004e0b980e102c6004c00bc30f002e00240cc8e1905dd004e0008163062205bc18e817300b203841878af7002602842ca846708be013c0268a69014a028c00b80091aaa10e436182f314b6132c62c850714f2385454e40a181c2355438c80eb0dd1004e187800102c60c44026816f009e29a418e8173020e0c5c07080a100a2004c1ec8bad079e355421c842b0d561b0c38d8de714b62bec66186eb026205b413a8687148203ec31581b1053105be0b9816301c205bc0e5830f014a024c1c9819980a20f3c32a842b06fa1c241e983d90e6105be08380e1061e0144026811d079e10ac0cc8431011e284c0b741998d660df41ef86ba82df01343524163809a29440b18059000205cc02681eb15320d740e68199034e05140b78a8a834f035402680430be201bc03a8a170a122a5a0ccc04d014602ec0d3416f861e01340cc8af702e6038409f8a4304ba05ba0ccc059000207ac0268a9902e603540b1835d03310736027804d14d6028c10181a798b229ea0ccc0a10126059c027804d14d6010c155829f14f62a2c10180bb028a17c412986a282c7013452881030142024c0b1830f02e6038402c804d14a226bc57b81a7055e0a9c0cc8576834f01340818a5102c30284049816082df05bc0cccd53144905be02689af039a15da02ccaeb061e02940498399009a01640e58a4a811f029404985a280b32bac0f5800106322db2001c0d501f900060d38051000600041878b13039637f2001c001034e05cc028808700062cbc5f7831f06462fb45f8805103de2b0c0588051009e2ee4382813303e62e5c5a482590bdd000e0008173034e014405b8199020a016400181ef0a4606dc10187050bde0c82001c05101260024001808880b3066406a8105016e038418780a100a2013c02180590626051c0b783231792307410181410b5e172468d8c17053e34340478c2a82df041405b80a100a2013c0218bc702de306c1018141053e16bc686808f184d051e00b8009069e31446af82ee80b3066408280b7010e00a4187805100b2148c0db81410b5e16c42e485ad0bd61c14190814715960c7c566414782da005c00481f503ba0d1c0c7847f05e1016607080a50126005c004805907263554177405980b21c140f94059869e0d1c08280b7005201642d785b10b9216b43828abb040607d4632814683eb014404181330c3e07640fa8b4704c22e420a3c05100862b3c564808f828e023a0ccc0b70052) (q (ReplayFast.packedGroup 6 0x125423a82ee95b70e7c1df48b795b6104420b88b6988711dc0c88494977f0654599c175049d2c8e2188d3e963b2c745254b1f874203f2582c07900f609a2528c273052925c603e89708c3b055413244018c3a10024bec01f1a4d25c616180248b6b14bc2da410595de2c8c0828a5092b32a145f381b7177d16fe29a85be9297093c126892f843e06ba186c377061924b658f8b0491a300a402d48bf89de07a23b8c221035d1dbe3b8876f07c622fa3b8c3dd07aa1dc2462c53d1885226e209837f08a91e164688785118a24b244cc89b09f22262472c63b1ba1234e47288d3125d160e2c18d9512b210b44b848e591ca252c1e9897c91a70f641ea88d2963f2ccc0828a8a82d3026405481688f27152466187929203240458f4809901a0f6c3b0475b90120f641ee875a901320241f2875c979f0e7c2058bce9ab312e44424b6383162d8a6a8c4c3098a1f026a6c53d12c525162ab85591289352e26287be992709f468841a38b22068a50ac43914292f3e649868c91ff1654654438d871a102c20688f2871b249420b88fe85170a2c5e78262870b0e341c280ac8d531aa42414b29873e0fc633e867b0c92310459483f09a730f544344d378856360269ac0fb04a10676020819c9a4b0ea46924d3187c61e0a68fc1c909ee136a339c67312f52b0e0c58ac29a3712dc2a84ac39586200a12ec25d1aa51ace1eb80e90b42185431f86b296cb2d9427484e51059344e27c88329a1b344c10d4cf784ae319a584c55916111d460c3875092a7156c2ac895299b30dec2c5464b88860c141e7438b87060e2a243c64b090d3356062806a88db14c42364cc999920f2a662c0410329329626882309887326c621857e918b0f844624ca380021bd2204c52f08112ace5598560992732641f84c9184ae155263cc0fb18c3092413149998aae15644cc4c59875214aa628c373067d2a562158a9497df0c1c19a4acf87ba2b3a42cc42b0b15206e5f783ee901f0f7c46147fd8ffa13bc273881a8ffb23bc274880e8fe71fcc42c87fc9897003c01182ee988b156c2ac894e9873144c5574beb8a72369256dc8b5082622fa4afc55912bd24165f5861b0482146c28a8d30904f10ac56d4811904e139c2748810904f2414277882691a323443c24c3587aa0f641ee877098632504274881c984f156c2ac892098431f7c26488ce9837010c43948d187ae0f6c468492f925e0f7c46347938a7e221a14ac22905291e163c9877507a61e12438c55b0ab221c260ac7b50992212a5fcc4bf11092fd629783f890b313bc42c4bef885636b25bbc07900f6099a5b9cb7708962dca5f6c4770301185629a861492bb156c2ac895c97d71a1c69b4bdb8422074a5eac27d04c92f3e10e85889793098c649852a978f0a241264bc5932e13a441e4915922a139c2748812847711c427c823b1b292ee64ad84e910452ece4ca84e910752ebe2658554975b139c47e4bab830a0902414c4e910512ea663a8194972f11cc157495f8aae156c4af4b91851209925c4c28904c52de63168b718c460a625b5cb5502792bce0b28af2953335bc13d8a9896cf07741234915922a13bc41b434385860d0a5b2c98509da20da5b1ccc316bf313433e851f0dbd1aa628a86a896bb193c2a64b558a6a178c2f48c970ac2146c1214b49882a04da59bc185166d1e9e0c581890f4d2d1e64b8dda968711ec2954b41831606243d54b3d80ae044210dc26904ca086c0e94b3b8a5e34c2226c37f08992ce62978d34966f14f438d489f882a227a55acc9b0306193a12ec0e104b91f760c287dc84bb2ad412e4b35850a098a597c41b082a241a481c4150836240a484c4150836242242ac41508362152596c41b10ad2ca665281271aa1247e48f840d11d92c7e493840d11e92c6e27384e511d51f460c587d09237103c20a891a962713946c58dd8961713b431646639b8a198a3d0c18b03121e82584cc791bb12c1e07483ba95af186c56b49018816105c4804af78cb21892575c04105e52b6e27c85410af92b5e28a8240959f03a435d4acd803e074a53ec41914f91f460c287d0959719f40728a32959336d41e04a399472198a561c1890f5921e61ea8878957712541748d4c956b36fc12343718aae14f41b84ab38c5617da557c5331b392a766b88246953303ec12543c9860e0f2254bc4c306012a562c384f7090d289629f8a24951f05742314a8d96f21582544c6770cd229e253eca7112d929e623884f9090d1fce27484e70fe529de136827b04c929ce30381e694e30f54534c0eb0d7523a620c8415083623a2533c41b11e5290633186650c361904520824494b70f5435d4a4d86d2117a35dcdd70d75290e1d483d0948314841df4a3f89ce13944814a3b802e312c6e94a398c820f0251bc3b1025e0ffa518c07f0401289625c85489437186430d86410ac214641df4a1789d6004a50ac2890b15284e075846588ca0efa1b8c5351a610b261648371067d275601a83348d2b1a5435048d7826209a2445c4e50c591cfe143826288db156423684e50e6331e424145a38dca168c39a4345812a0d1238dc64f1935138632f84e081bf03b406f434582620264010834481f309c407c47198a5e14c444047098b1e162a382c0c900cd03d6010801101e90e2e1c580ac8de314dc2ca85768dd70eac01246e999aa326a368c2890b19) (ReplayFast.packedGroup 6 0x1d2603d807904d51c1e0758e20846f08dc37346f98d26179c09b417382e62bba11bc4010032002c35c8707046e0f8c39780f11aa908de37c84010e0e08dc6d9840f0e4d08de20087071b661c9c2ad82370c361a1c6a387d50e9908de04e80910032002c03d8079048e090c0c185151396321c11b86d5167603c40f187f88e0f1ae438b86bb87ba03a435d46fd89921b3a37cc0e50d71121e37e8707081a1be21f7c33909ce121c1f744018e92026c25b801904621544200807b0ad2235a511c20b1af928360dd81c315f1273e0758aac939709b458249a3882a1a5a4cec0e515cd24de0dd81c303822e12433c07b00f2321a423c07700f613cc13781fc8ff301dc03d8aa9154e075c5554401813e026c03e80791bb615442b384008fab01ec03c828904d5099e03d807904da099a3d2c4f11575193e26281890c9e330a3c9c0ed024119962ac84e7083618b22e8c3011626199428a85d08e1b09bc0f6821504d2054405646df8abe1b162628d808d7f00940978264811307fc06080888c8b11042c340e3847e038c12143f1882a18b21dac5390a7632bc4fd432d999e09620d3cd5910fd00a64d18e2901c2149c1f88029024232dc5034029876a0cb40148e31034d172636f851f09090f9e18283cc805300a41f885390a6e149c71983cc80b702e405b89fe80530cb44d1811907ce040c71489b1139e280c01480d5016e016a1f8c32d134638a41f88119198226c40148e2913460cb41da83e70206273c06a8645141a02e402dc05b0b5e172407f46458a4e0f2c1e6837707310f9e1da832d134638a4293830f079a0f2c1bb83f102320f9c4d8831f07322832296c0d501fd0fc629c853709b2281a1f3c5390a6e288a1dbc35d05fd0ed629383cb08560f341bb8439065a268c35f815b02ae38a429c856f0a6e14ec1db83b50e1a24dc49c80ad15f609cc131821904a10ed671489a3065a055c0ad86bf076a149c1e58439079a0ddc21583b707e20f9c35484e50a7625021f3ce2913460ed429383cd076e14dc22481030a720f9c32280e30b9203fc4e78e3309b10fc629c85370a760fc449b81890fa90fc63d285390ade14ec29681890e1a0fc449c452d8ade14ec36287d707e302b457d8273039e098a1dbc0eb076b38a429383cb087210c429b888d0a7214ec1da886310da14f45898866876b149c1e5842b079a0ed41db83d907e2267418387930cfa14e429683570c590fc62b7884f108e0fc466147b38f6621dc0c387f88fbb010468282f28f4f1e9c3ee88248fa3147c12047a58fa214e429d89cb0f4938de29c853709a51f4629c853b0fa10cb64d180e1065a047271ac32907990cb671485390a6e149c4eb83cd065a1362660c5390a6e13624e5c1891031268e66081071396268c0628e1e9c670c1c26949a39982042c08389a29c3f00d40314cc18ed614ec07587828c7318e417d428389da387a140cd110d16068c14f8281050633020d2c20303490d461a882f4817b0cd405e8b0986aa348a440c5390a6e22024cec327133925ae2728b088b6724dc2d9896a919b0f6471948c1919a16cc4604e3387be24a2718c527029e0f2a717c3d507ba1e4235fc5270d7d38a671485390a6e03ac6b6488181d6220205ec0c3017a0cd2716c527079938ae29c8537097138a629c853b1c5224d429b853b098a251a714c53b0fa5389e0ad84669c4b0c2c1e74e23829e36b25e4c20d1791388620c86149c3f062c35445a59aba1692681c00f1a05386e01f8d529b0306243544bbd89e612525c6c63b00492cfe1bd8d8094bf11142c5461d82a61872360cb3f0d82297a59fcb3f036e06cc5ce4b3f971a06f45de4143827e050c59f4e17847a090a06fc3a3025e037a5b1c53d09da2d8a517c42d145d384e20e81309bdb0e841e54cd9807e3552619c2570241182e1bd8cb081670774059860a983f02c402e4bcd811e33642814bcb9bda117a5e1c533083218b224dc49b1796307424f8c328937126c5e184991799126e24e849b183d12e625c8e130fd91ede3f187b703161eaa70ac185030e220225cce150fc212e43f34e15897e13144bf4e13931212ec4c84049898e2622016c02d03ba01241894e11807e25f40784e0f82fa06ba704c01d05e138161f4813080970afc1b1804a86d30da40fa4dfd8b32315e211846696eb003401082f096e7314c233498196e62dd24b2c96512620f544c04c51842e337c62b43ff88060ffc1618c50949b10cc52683fc96bf0f7420c8b3a8d532d7c28886a896bf2d7c2a44df381d61aee20c86ba88f311e418484b48afb14fc27c857c9bcf0eb41e64de58a5e106c2dd43f98a5e106c1fc4ddb8b2a15426ecc7eb1ba7139c3e44dc589520d926ddc0c508cd0bee1b182bf05f5050620f814090b309cc42c4db5816e017252dc41114b50f0620c83c08b5716ac2a34da1895e1dc248dc41912350c4e0598312964710745914c4389e6310a38cc5350e312dc62ca8cf696cf2d9c2ae81e11b2e2dc25b3c62d0b42188c64b8b6705312c2e2988b0a9b3b08bc11680ac9b2710342d04d8f887211826c5c4fd0b11362601f82ee9983033466047818f0215226c3c0e51b85360610b8d8e9af70a0c14080ac9ae713243f54d71932a139c48b469b8d36374a6b2c03500d1358e03c807d080534fe1e6830d0795040608085dc8dfb102c20b86fc9a4f)))) (q (q (ReplayFast.packedGroup 6 0x266c447842f1291392629a841901d62a32723c13104d519ce33989749b5f013c01281af07622faa1a0c3750ee20d041d88a0c9a9f0dd419f4d098a763422561cdaf18d51ee656187b9030e06244014a678832299a5ebcaa701d61daa59fc589167e162a318cbd713350cee19d863105f528e65a484151a9d243620b8a39002d205640a890d09de20ba40ac4ed09d62052409c4ed09d6204a722c42b189d390e1e98aee92d714c44b54b3d87c22cf26dfc6f31c8637b2306cdbf003e0eb4677894a8b8f0c4c30685c68d5f14bc3574e4385820c32076cd530de60b040764e0d85321ba431185151c1938fe32b8e3f1bd939062c586571c7f10ac6534e3d885637b2704c3d51451002e0058e089c7714fc25f85489c7313345364e3385b638c64a084e711e121663298623052e21642274add88760f2a510ca2102122b72558cc53024504ce0998ab09c53172c4464e2189ce216a70cc86907b6212a6f0c513189d373e26984009b7f047c091803101ed36be1868a3c9b57310c6e84d9988be0c941e74caf808212446574cb3991e1d0a54fccb304991dee0588dae8ecb2a7c3bd80eb0ec9035e06b8101820204a2526c21304a10d962518364853f162c0d18a4d053d350e14b86230c4a184c33f8d42986b10640758b55186936465788a1903862b9a2cfc3d70b3d29f66f48aee915f29f444148a5914a13944574d8d864e12526c2c431063936064cb84e5131535f63ca84e50f3135066a98d059c3203b262acc5514792a3e273888894d321fc49a8a69131129f653e893881df110c6c240ed81da03bc0124a4d819a34121b1c41d149904ee20c813a86770d8c19d477d8b322a3a257c4af0ef9307e0138c1e856f164415b4b09883e3502061c0c316112c7e29d8b1e920b14d44824a1b8a66286a190c0b706412f561368bd4885f10645384003885e000a64fc0bf1a4500f601e8c9e98e70fec6394d798b2a117a2d2c41307aa16921cdc3e30736329a61dc54f187535660d78d9908ee12526a6cd9b04c52bde0e68af70bed338e2398e0119c612c20c0c1ab030135262128cfa9a6f039c2d545bb8a5e16ea692c4f51a79114e29c84529a0b0dbc1114a8f88462a3a663c4cf0aa932de2658dce989b2f2c1ca845e878303ac1e04c3581d6106409b4bdd88ce314c08e4bd7932213e44ca40b3836202ca303c11900d507a6040841b0c0e07a25e7c185030e21fa5e0c3a308620f2a5dfc58f19ed2e9e126824f043e383a5c9c5331a912e3e1d08d53007e0bc45c3c2c107992e160be877096b709ec1264abf8a5e331a359c27d056b0ad46d64677957e2efa305c189021d161e220831c821f14d433b85610cc2186c087448389da062c32e8613021f1f442414045808e01140874585882214d4359444d8826113221ec5850c150ade21e84fb0b0d0ad62c982b7056a2cfc2c445cf812e173a5a8c5991bc1026e048809b02cd145e2d0851709011bae06d86ea94930dac1e7479386060e8429d82e106521e4c127817d0049291e27584e7130d12160c48485048d29165228a47149206cc5ad4a47837a06c45234a4596a629140db8b5094df00cc03447038e062f5c5db81b315491c0e3818a6f03822e3a591cd6f04f62c066cd825095fb145c6264af98742354c07780ed01f92b66289850f08323522242cdbf09092b161d5830907992afe01e803302412aa65548d4c86cf06ac31d8366957713d455cc26f04012ab62878bf495570c1c1e74aa99bde2542050c02101412a9e07380e510d12a7e07380e510c10dce03e83731b19296652c8ac51572075c55f4a8b91fa13ac4aa4a87953e2a8c2bd8a8a943b013c50e4a7389de020420d8a7294cb156c2998bce8447088c6c84a6381b204c252cca5917ba076c5ce4a5983ba07645c94a55804a0b440cd4a23805618e631c805c943b05d41b34a0d895614aa4e7cdf701f609aa4e5c217015a08e41bd8dac926f085c2814929869e0e523c2c4a9035d082e0a2820a8efb08841bc85028b8712b4295420b80e6082c2e14367858e35e217fc36705fd0da61a783688edf1e143b78c3507ca0f7c3be45838afe14f42c1484787ba0f8c494483f838606f45da47f9907e20ac1ea88208feb04240858ad882a309bc0a8475d8eba039407387f48ebb1d7407587568f7b14e467847af80e6288a01bc03701ed0d4601d85390a760d423a1c03f01ed0d4616183508e7b366c6cc81fe8e6f096c12641b5836a2e9c5e081b3150d06d639b81bb036a296239bcb87038229920a8cc8702a2098a397c15708c11c5e0ab84628e0706d40dd8a608d831b045a881bb14891b060e081b5148d10165808405145606dc57e4405941a06e450e44018d82101449b84010d82101449b8a568dfb06bc12846cf8f5e1e843de44058d8206fc0e081b514c510060dc8a5487d300d40334237818e01aa04fc4010e6e1014397809f046e1d0c19c86d50e2e01f403b801900161b9c07b8081139d08de38182db0df9027e04f809d012208e4423409f8dfa1cbc2028237096e1b3c16d84f304e2094c1f4809f013a0c1c0b585050b2636b413f8dab056e115c21446cf88021b3c25f873c8e5f0b7c37ec6f70dfa1002202c7270ff2100403c8b231b661c5c297872f07aa1c0c3a184e70ab236cc38b841700fa01e41d48d3708091fe603c807d1a491d3604080eb0279) (q (ReplayFast.packedGroup 6 0x70c14c49298aae15644c348bd8a86012445e85430972239618386f2917b24d420c89690a860f5453448b5875603f23fac419083622d23d9c3dd1a6d1ebe2cc8dc68f4f106420788bc8f4b054c3c9c9cf04a11c5e13e826d1b5a2f240f5443f887e1c5a1facde307e90d6e12a835a8b4f094c1ad42b584a60ad21b7cbcd0b110d8e1b783630f2608c425b836f0b1e0e4c46a884b0f82169c3054363882a103c467836311911e4e42588e111aa16ac36287c08ba7389c05645a789c6169c2e9826f1a111dc604b8c5e8e8b15a42c44739888602b207fc28f01fd1cce67a81f88be331d42f8403d82be119a000c0010079052e000814a828700040a140d58002035205ac00101690d6e000835a8227000408940d38002034a076c00101d91c4e0008b3e8e1b00046d542b580020ad2384c0010f251bfe0008af886e700041b9436780020d9a375c0010dd51bd600089ca8447000411146e380021c3235fc0010d7d1b360008d448d8700046ce46c1800235ea35ac001163d0e160008384871700041c546b380021e9207ec00101f91a960008dd08d3b000467542a780020a9a2d2c0011a5102b600080ac871f00041c74025800200921d2c0010749161627685a486df230c1b7858f0d3a2354467884b086a0e4c2d58584853f000421c829e8d3b0dbc331c58f14290dbe4708def0cc5068e34584390b22068c1b78c4c8cc7233c217884a8ba713ac45d45ab89ca237a2d3c4ed101916960c58e48850336f414044ad89ea321222fc4411b5903e627a80f8850310741404375882e0dd428885130cc6005a140c001050110d667b8772853f0a7c34543938aae238c2c3839286c7107c1d184350b222f2c1b18b091252117a1d7c0e7026d0e4e2ad88c886c3110438441618196169a084c1ab096502960678ce68147143c28c85aa812706c44d3404f84a6093a000c001009e013613d8250802b156c55f40098a76108c67d400180020024366804d002a29742568e0b14f5005600a86cd036e382c049401580121b34051804f1c3a2e2c66684ad177500261c981610211000600a8ca30012066c0008393014a0d82084cca30002174c1c98361002a0ebc08485a4875f382c366804f009a2912084cd21014b134412d40938ba61b34027809302122e6c0d98bba8127013c59381b3165501463608b5914a606cc5b040018d9a028c049804f009a08e42008dff06c2000437a804d01260e4c052805104b60cd46ed83ae8ba70e4c35a45cd89a2376a2d2c04d0a5b1fd4516810714310e4e1c986cc895b013c02681bd036229aa1c9c01500120d84256819b0726095c0518093009e013411c8dce895b0d8412b874507261ce465186cd0dc638ec33e863d0c260b7c16d87130dfe105c509439399460e4c2668e0287270d8412b86cd0dc60e4c39986c50e8912ae2ad8d92887b11ac24243b789ea08021d7c2db072d0dd627585a486c3013c127435d89d62afa1adc26d04fa2ddc35943419b36092a19fca1b0486146c29086a4807b14ec34e83c300790cf623b817509290bee3d387b2829701e40a5420b8b32118a024c0491aa2235426487e08093238402487ec840f25e435e892a83f7019c6a986550ae229b4178406785e60bbc2788a6c8007013401981750f7a000c0338091012e16740fd84ad022507ee0ba80330006019c04887bd009a050a0f9c83d045222ca0b5c26f04c5050e51e8112826708a441d41138d222e3207fc5911b15035629580b5876202d2069ccef07561b0a05ac3af004902be1ea87d280b30f3c1d484468007000c0198063012e02bc2ce40038666000c04f80330f7a05d402680b51922016425c40b5806602be0ba804d0666000c04f8329015e33c46e884ab0f7a18ea057c17502d6066a04ec8a11a9622c2001c03302ea066c0578003013a01e403b8adf02662c6204ec09d02ea00cc3de804d1ba21dc4255863a813b00cc3de8175009a393c0d7809d0336016624788e4808f094c08f4003815e0ca4629830f00661ef40ba804d00062c4461b8c23020e14b40cd85d305a20b6c31b82fb185e25c41a0816b03e606ba001c329061e05d4019804d000601646cd81af125e1dc404e80970156018c081819b05a20b6c6e8833f01a6011c6168bf117be305c1b080bb028a1eba023c0ff06ba011c2e985cd0c6e0bec5f08bf3183202ec1054003861e125c00180b50ba618dc1db40b59c9e12ac05780330f7a05d40268681016a07ec081819b0a5a081c57040b595e22e0406a810701fd000e72784ab035a125c0578329061e00cc3de8175009a2dec6148b0d018a33b4083819b05a20b6c0a18207169e02d409f8cb50ba618dc60e835b000502d603e83751b5e0cf2001c0d51852041c0268c1d000630ac1bd843d029e34a408980b515a1000e0838002840f01e46e880dd0a55050e16d82d1020e01ec6a78dd10a56307412680dd06b631bc5a781431856000e1f6844b0005044e1db8bdf182e30741ad87ae81b7036c5f5819a815f044c057811716dd02be194811316f6314c5bf835d00661ef40ba804d1916018c67f8b690122025c0578ab70b3a01bc52a80d301b2036c5928b45141a04fc1038b829c9f393c6784e518066066a678c03319e1393e194816a9c9b2e0c5bd849f16c10a7e2c8829e9a3f15cc2b284e305122e2468f8588807300e40cd4e4b92f6) (ReplayFast.packedGroup 6 0x2be22d80af06ce12fc538445b86160e963a682b686e326342738912867b0eb469f430b86160adc29c809f067a0e841a9cb430a090cf61b88c21067a0d4a1b8cdef01a10d4e15b835308e612dc1b884f3177a064c6ab8b8705dd0dc61b888b7122a2cec2898aaf120a1f4c0c2881c86e315646b9839286a7027c06882b70a7211cc31d8ac3143a381a19ec6bd101d0c262798c828593346416489ca85431e642748760832b155c2ac898e82e3155c2ac899681b738bc698892a81a3036c0684109874a05c206dc2b70a720b7c1d08da50615034615080d1097e036c49e89930aae0c2c25f8885056e14bc6c28957073e0b6c4898109032a10ac627898c832b027c25b83cb075a1c32084c833030a13bc72440db81a2132415b80db021213cc0ca84c9056e0c24461877311c620341ee80e9166d042606882b7099204240cac3091095042615b84b708e6034406d84c90612230c3b988e307ba03a429e833c81b7034426482a1056e14bc2e988c31b0a23241cf80db0aca15c427888df1176313c2158e251899036e2398539013e12dc53680410212310c06d40d1832a1ed43e980d10eaa0f74074808f19d203cc58b433d956a1252068c0d1067a123c15b433d81a20adc24982b70a723164068819506161ed4297809f096e2b4402082db04a61efc3f5895f1ba6044c621833d06a609442a28273052e1a5c310890118820dc21f3c2510c7628721b8cce90afd034615b84b7032a0c2c16d82a1013e03446218bbd04de28f463586a5065210ac1b8811d08ae117422943718fd6374c29780d904ca09cc46285450fde1f4c20c858081a3065418582a1056e12dc1b880d107ce12342b985710aca361429c852b0c762f740ab860118d21e4c1e3845b06691e4e2b885651b3118061278d9b11ad0f9e0ca80d10ae60dc415b8539013e0f9c29486cd01b234321f3c2b70a7218ec3a140d186e20a841858d85056e12dc16d87eb1ba6027c24a8ad115b214a451e8c5518d61b3411983e715ba0ca421580d10c02049c3e98a650fb1034615b830b05b6027c08a808d01a202b4142879286e30c2c17182b6832b0adc1b88493032a0dc415b809f096e1eb438683071bcd1eb60208ade8c3f06ac08941958c3e30546f987d2821312dc2398041032a0cf40848b1114590dc615b83710e9b0b8c2398539013e12dc1838113035638021a9c3531be6119e20d87c286a710241a987cd0fae1d343d6446394da15c42b2846708c60c94671437186e2187e3e083d90fa50dc615b84b714da13c42718c150f921fbc3e9841706e10a86150830b056e0b7c30f40af95f202bc3ef4af9897e2a264b783d5127929c66f9893c8c3f0a841b384bf12de2214217893c86cf187c1b348c58fde33a446241af835e084c0fc436786ce1f4a30fc61f097e24f4208896e8c3f1f7c20887d287a330f43d443678fbe29c43da430b86161f0425f88da8617132425e87e685430adc1508309813e12dc1838e0103561a94671861e85430a8457c82b681b7050c184830b004a2a2406d8249196212ca150c3d1056e12dc1b38e010356331214dc25105360a821b3c30b07a20adc2398539013e12dc1b384b3145b32c412843d1856e11cc15782b708e612dc24a84f1116e0f442a1876f056e11cc29c84b7092a138c2048beb18b20e744af8aaf129122de51688b687a30adc586849307a128b62648a2d0fa5141623982eb11790f4615b84b707a20c2c67183ce87a312dc15b8505058a0b0467183d08a0b0adc25b84730a72027c31d85050d6a019a282cb19196214140d6c1ad04a12c6615b84b7007e00d42398b0d0ae612cc07d8c6102412c3615b84b714da01045868195162311cc19e810906f23802586c2b7096e29b42398539161a027c656804105de316454481551bd92c3615b84b714da25f404f82b70a7212dc2398a6d00820b54544802519620422103c3df040d2be625b8473177a064c6218539013e044a0b8cd0502e11e4e06c879295c30e8456e415582aa111a56fc195067a373206dc24f0006036c0904ad984a62b42561c09f096e1ace16a86b288eb11d45614ad192960cf41274ab7813202a40b34a8986ce094252ac4e706722a223c7cc950c751dfe3c783d50efd23ae20e8576904b35341284819883623aa3fdc7fb103210bc4124a459c3603c2382c11f024600c43824a4382ba315a516c411082e1f1a50dc0950132111a50cc27b1a6a35ba4d3c53b074614aa45ec53b074a14aa2f7c285050e02b2262c26f03fd10fe213843f078a0b4c682443f85ce0e921dec0e515d100e60fc803903f90e3e1d1819c856f150c15b84b881cf039c56c42b78bde13142a18049060e0adc37987d2856f17bc26282b70a8601244e787ef0a7a269c3aa83dd077a35b215bc543009217bc26287df11ca22f43e9403d871e00f405640ff856e03fc21f46958d2a15fa1dec0e91936370c33e8521077928566d6837b03d522f62178d6c8bdf150c2f784b88447056c11145ef8a86012445e83070ba6273c4e587951316255429e85ef0de624d24e7c30708720f3a4e5c4311485269e02485d3813e12dc67783070a520f3c25a843b086e06b4056838f00c22fba0f4c4ef03d110fe2c8843f071e174a125c215049513f60d584b489f713f427d80ac856b09fc15a419d8a7606724b8cb490bc6179c2eb86290222))) (q (ReplayFast.packedGroup 6 0x2bc2a187fd023605bc3b7411b809a081c08d80c3828e1bd427982710402307464f84731a46030c45e46f58852051a264c3a105ae34fa214c26d15322e5c60c43f790220f7c2644147943201342a181470f650dfe2cc84f304e2080413d82c5993e0ae20a3c4f304e208040a38c1b16f905be16487770b7605bc3fa42a98302141208dc25300610136162804d143213cc138822f1a4607fc03d82a5023607ac6d6861d0de90a96279827103fe01ec23982eb05dd046e50c84f3009a11cc162822f07d202bc29c8cb3191e308408d83f705520a941bf43f787ee10a208dca7704a61a8c08d813107ee0aa2610c80b04e22eec60bc95f17ea1df671884ff056d0e563be83950e5d00c60ae8c170062048a026cdbf00991cf61298b5a809b0b142a18c2109e609c4611873d009930ae4058bf498430b146b78c4b17b50b1661084730a7228642798271040200ec6ef82c4917b269c6fe8a1b1bd90bbe0e888bc858b0bbc1628d7698530e8466440a18742354c0508d3e9847135c01d8d269843286460ecd6f03a213cc136827b035e094260dc2530f5d30663c3804c8567057412982b2982f057408f4b7d8ede32cc1298120963b094c06d437f87222c741bf8b7c970f0b145c343f787ee29da60ac53918b12fe6277883c97e718ec3524463899a118a3f9c67d0c7a2fc2255c7f310e612ac42d4bf1983621a2568cad1111113fe0758dd709fe151a427c3d90b76213a5f0c0eb0d5d2f7e0638200978713cc1004a938b2609f415c8a931c461692243c48717851dee43d83df10950cb6196877a97bb00bc62d81f697af15d41004bcb87d2031408f4bc9880e33ec4744927924e0f641c94bc3880e0a7a0f7c50f03dd0e961d2862c8e67366c0d487329587074404448c78f3e0f744a447b395861ecc1ee88c28f0f366c63047778f0e231c1ee877681cf0f7407347fd89920f643fe4bbb8b3223aa021c3d9008504ce09987ec971b2cfc3f544a38d9a035200ec4a31479006e00d801d08f90a46053829106dd0a3e147822496e700d46348b728f9730fc1e547ab8f9602043d54133826622c25c5c15102612e0e63a8d1697031ea427787c896ff0e146364b7b932a13944c44b77896e1cc2518c22714612da62988c8896cf207c04088f296c3340c48fc2c708f91bae37583ca86ff0dfc3b948b990f2106445c867c91f7247c205841711f51cfe28887308bb7176c09441d3814e074c39f4b45968a20ea466c9490cd719ac4a048c196c22622283c0970132141a2d9c8c1119a16ca493c5570ab6249a5b0c4eb122d022604481f896bf1064207892491ef103c20a88f68e6314c439847ad8aae1eb25a7c3d51271204e409882d09de242a5a2c4ed131100c60188c5c917f076c41d4395819e0db41ca416f87b205bc5a248b5810222fa3b1c63b116a00923adc75b103e0f6c3b14b458b761e1a59fc4e50fc12c8601082f295032a04590437f86fe1e4233cc67911bd0dfe1bf87789677108c6414b2198022c845424b0f807e0bca1fbc3f70a552a065878a8306222a02587c319161d19e633c88e2966f0dfc48b4b2b925e093a3d3c5f5038d081e35e8207118505be0b783e50f4d22e633288b8931f106c4c74b278832103c4304b258cba0c0258fc53f0a7a1e4a28bc5490cfa19fc32e8516963301ec588c0771b4d147628e83be961b01ec03b81fe95fb38c43164af989d21ffa56fc02f18b6080256ec40f10e52b661378ad891171564297888a95b30744134815114c52b462ac8abe95871ecc3b94ab5852a20da557c0e5048e06f40884a719a5e1cb2532c41517e91fc62ac8bf48f431e8436781870fe129165eb8aa70f051ce622287389487049c5a44a3f83a237ea095c019025511d62398474849714d433242138426092a3d2c2870f490dd61ea83748d7f143c35f4a2d899a3732397c599148510ee21d872e91b30d8c46c426184c22f22101c53516cd02ce10180b2943b156469d49cf8a761bfa28bc5310a2d1b8e03b86e28e93084c6ac46bf8aba2bf21f7c40d07dd12063a486be88df11bc240498f881e214a051c0af17ea028c61343c38a560b1c1e18d888f0f0f641f28786840f150c1034987978624d23d9c3d907ca1e0a3cdc5190ab225143d9879a851b0a3430e858a8d83342c22186c092ef09f41b748f98392321a073c52f01ce2d7a473cc2707aa311246bc7411a5a1cd2280c5011111142628489408807106c20148c58b32332a1e4c3a908620f2245cc40f11cd0e1e1c389cf06cd22de20c841b10a121e620c841b11dd202e20c880a824b057409248478832105449548199a7221ea407c933085e259a405c41b11e1201e43b83d510c51f5e51f8966825709bc1318265039e04ac05647c7883220623d6c559128a0f544bb4793927e0f544b9477f90f221923a6c8470efd1a4640b84131055180620c841b11e9174e20d84150f8d1606274898688cf10642334545883622ea264c4c9100e139c40544c989d213bc45c41f583ea29146af44bf89ea342222dc41b081e23f2219c26d0b3209f45ea8dad179216220fac12f03e9100e20788f883eb108c1d18141080610cc0fa43a58a320ee20d7cd9b035d0c2e22b82b8856f388444440d1804a1b3434840af815e03445fc87b481a30e9460a80af856e0c2c16f845b0616034432580af06cf3444345828f0a05) (q (ReplayFast.packedGroup 6 0x1cc2152c0230bd908d620c8868844725d4217894083eb103c20a895083df246c439886910f60f54216844e824b155c2ad87da8237030c11640138026039c01e890a81cf004c01e80e7015e046c15981251206113407081ef1abe254a0f7c0e702360acc092803d015e004c48185bb058a07bc55f8bf50a7e0f7c46c88e512fd07be057852f12ce15646f68587157e10ac6f0894c824b02bc009803d1aaa2f040708402823702bc0738013007a2cb4233811b10ee22242ac80af05de0fe41ef88e51091046e6e585bb1105039e07380af002600f43e385430a5e046c092880f0b7615641528bf5157e2f842d985130a7e24c42c38307123a39141e74125815e222440387f08237004c01e82a908cd039e0578013007a1f1c29782b301ce0b244a981250d1a14443288be103ea0ce449940e7815e1b844318889023615640fa884901ce344434583870c9607ba0fac5bb1272118c44140e790c6039c3b341ef8446363a009c013056607bc36285d30a8d07be28b885a81bf14bc311862503de18b2009c013046a145c01e817b1b960c2c2444013846a145c057803d02f616ec207848705061b7c2da886703ea1f14211853b015e0e8c6af80df1c36038407e80130ba224420fac5bb03ea116a2dac0af0b761b7c3d14487815e14f45898888846b08d447485b4846b08d42da86011b92121a2dac5170b6a02bc01e817b0d8a113407587c28b6b02bc4b58888846b145c05785b50abe08d445b45b5998619f431e86130b7613944448a1311dd0ce6289852f089216446e48aa906722a546274517815e106c28b4547815e129228bc4eb094b14bc28b85110a1e36a2244cdcb10bd119e547885686e3365c09e40c386e221fa018c15d01861c1401888c50aea1eba201c4030899118e075844d8d5e143c28d8b56867b008419e418188f60602219c40b165110a62ac8a5487eb1c2437943b9881e0fd21d2c53b0b850bae38b8a7684c3030437141f5883e07d2117c0af045e09841758395942a36b40f5827f04e2164c4338d6f14ee1e9415a81cf041a1b0c5498bcd040215ac1bfca0d04a10dc6275885a86a70f6427f4261807a0984175881306a61b141b3c2830f510d4e42a87b510261ffc0c3822c84c308bc01e82eb04c10d060c2882c85df2b4429f887c84c336b40f5826d160a35bc53b82b504c214ec3a680f31bd2271a175cc93045f02bc11742c59212243c494896d148e299455f83df0a7e0bac46c42a592522f8449c422f858a0a9411782ef0d8a1fba185c6c50f990bbe275891885d723944c142c5854a00f44c542b3807a05ea154c7d7055210bc58d42a9885e24ca152c22f007a05ec1528de50d8a1f22152c90b083614f42ab817b157d08d636284670b7508be447803d0a8635b44448cc30cfa14bc332885a845b1afc39f8abe82c319f432e8488809b0f7c226403d809a2e5c01e408d88e60bac17782a8807b0134239808d09e638e45de803d015e14e41378beb05620f0c56f803b03fe08040e78161047202541168b9118b230fc5f5422d873a04743d9854d0cfa18f440583b91c6225145fa42138a7236cc1d18352811b01345cb808c8237105c1ec811a83472fe440b408d811a013401e80af03460b8c2668a2d035603ec11980d314b21b520d1c91508e614e4109822d040e10e434581a3079e0f2c2b884a51aad08b611682c9040d08b648a8927024a145429e860112921c1c427421398b2084a10ec733035d05be13782510f0e2f1a0a3c2df0991013602682df0992013208dc52f023619f42a3850f1871046e31e83a4809b046c02680ef84de028a026c04d01de1eb44748b1f015e05bc55f40ef81de0b24057814702df38c41b880af0a7e152433e863d0c260adc2af8a12809b046c13784f3015e14e40268bc9043a05ba051c2891049013610e80a311d2013210ec55f0ef9028e40582c90145084e297854d1172028a08dc11b015e161c07788e9122a05bc47388e9157e14fc3bf8be1127905be2c380a281df16441b3843901de0f3a051c0a317ea21c40758c26823702bc0b78915023505be05789150592051e4af81250a7a14fc300888717c224fa092c52f0a9222e455f411b91d2046c58f87ad157d046e48a804d955a2ce41be84ff128900f613d804d05be01340a38125023600f458e4125809a04940a3c473099a2ef450c4125824a07ac50a8503043a35ba092ccab015e04947188df3056d0496092850f1855046e1a08d6e807b09ec02682df009a051c01e8c9308e613345de84630556032c1098234807b324c2cc816f007a0acc48a80af101616ec463403d809a0b7c13d804d007a13cc71c811b045a16641b7803d04e2166427985391776114c20380af182d051e5808d6e807b046c026826d160a35bc53b8bdb0422007c2cc8ce50b82384c01e411b8b3214e408d827f1b5a051c2798271061632120a3c5390865046e1bf811a824b202c61585b50f35046e05782c912be245461540c384a60574306404d818628540f5827f009a150c08d8125028e24dc50c822f1a460a920a3c0c304fe164c0a3816f89e609c41628200828f150c02680c304fe046c214812599561dba08dcc930187030c0268543023608bc69183e9024a2df415284c8824b046c279853916760134061811b045e0fa43d98253072a32cc092411b823611d4157411b809a) (ReplayFast.packedGroup 6 0x13e1278cff00660b6c01e80a71c3e031c062804701f6013c2338133172a2f6445f8ac0809f12545368528808f09bc5e14033800600cc0318493008e01ec6d8826f009e2c42023c48f05a20b7c16d832900c6018419a8003145a029c29c86a502da05dc1b68047011608cc1e7828f0e71022e36086ca808f05dc03083310652022c01980030232011c29f80af122a316412883cf12be09cc21585f312022afa023c0af122a05dc0c1819506d610ec2308437086202b447d8047046616ec11280df0fd222a45288834808f03dc023408b81161b3c08c80030c622644082849b18b20d0a082ce4d122e04141a48ad3093a2af208cc1190ced0f1e4ca891707de25821b6c003065228b41288d01079d0dae42385bf122a2644057862d0cfa330c42388870f262412031c3350066018c04886a502ee35bc053825b0006093a19ac0330a720ca40a1c019003e050a082cbd3093a3092053c0a71bb6155411881050e5e095c70f4107892a0b8c70f80910d99041605382311bb60f3c16d833506da1cbc1cb40a7814e15442b485650b2e041413983cb18d60eb424a83c705c617ec1284105820a15442cb8ddb05be32440b280f3014e376c19289810652041c3c841058aa2165c0828565014e0b7c2aa85691922092407983cb075a0f1c194823306d50f1e58c870c820b0b7c6ed85510b2e32440b280f306520412181cc911489029e05383c706050dae5228404860714e4247852a814f0f1c1838303060a15442b385650462376c1b582db05c60ffc053844687ff358c1ff812f0049029e0aa80a70df90416082875486d711dc6c6432b86d60caa359c057011918862ea811085ff18cc17f4577939215da2f9c0af15f50b7616e80248967310c2688c4a894706440c984a286f312cc25a83790be50d6e381835b080110d63f787d30eaa1f7c21a87d88a6718ac2f48299146204f219fc533067d09161228a410c320bf428ec6410a39181e283806a8b57031430345178a2e20022c0c19713ca137e26f87b68a8b10043f644df89be38545a0880089bf1f8c70a882e8727160441840d18a72034212ec1c909bd023642585ab011a238412e80130306151429783930c4219e62b08ad7157d188612e88bb09ce237a12ec08d11c21bdc12e88c3083203ac21788cf084a16ac14f88e3198619f4309863d08c916ae04680af11c1097612e82e511a90976046847f06c6238447180af0a7a2c4c46f408d811a23541c9884b0f82062412e88c30b56392212ec08d11aa212c3e08189055e11a404688d50726237c2d5825d0ace101c5bb8550811b02341398774811b023447186210ee61d5c67b8d67175e22443e088db0cf2150463b86a10c560a5440686b3129519e6215808d11c6159c2ca88cf085a3754464462190960234471876f119e3284448877504e60a5c3108c410dbe11cc46d86791b291dd63ab824c8edf08ac3abc75708e6095c3b9884b0ede1b7c467476f8e9a1d5a3acc18515391d5e12a889104ae1dcc3e0884b0eae203411481850a091d5e27988db011a212c29a88e30a6e09bc3ab88cf0b2a23ac46484f1117610a446f475784ae1dcc42584750dbf02344718537055e316446188c901d210d61eb865e811b0234425435b815624da046c35b112237bc2c78435119e03942c787c10e9e230c04682470c32184c2f386230dbe1d4652185b2811b0a241b186f703060614406826f011a34ca3a7c41101d20f5c42c87338c2618f4399474d8996376a3a2c63d0c261cfe20c8a128e67090c2908b068e6302bc5b1450581ca2a7414c42b18a72141415846cf97120a243a246bf8d7e22820d8c82304521f620d2c4e714f105b60c98191004902ce0b680b30362069219cc3390d9e210c0c288048e5f0f341e783a914351c5e0ff82010422058a384c4cb17791c1e5a181ab147d1c1603b807d06b10ebe48e83af0f111bfe057853d157d10a6206842889e314e427846f58a6a2a32105c431083a082a370c0f315d114b637086f50eb1041629681048deb08a43b046e3903a08a444a46e184521db236fc5f7101902ae0558cde820f24b4510810b020e28d21ccc00d1641086e67f8bdf00d5032603580c91b7505a60b4839883a7074c098821a89e313c462443bd8eea0ef442646d5815e09d235fc7e1045220b20f4c22903d106060e8818085931d0c16446b384de310c0c884f30996087412745a58b4a0802357cd9b125e098a294c5390a522e9a346c2d5067a310c01281930d6503e621080f88cbf197c6b0468b8de60c0c682465f993a28a2084c2d70211194651681ab099a0c1c29c89d5028500c60ae80308c9726444cd8961122e10a44ca43ef88e20fba264c213099117b6172803c87470e8c2f6460d8dfe36fa2f6c53b00822ea22e9c4d119211746299853510d1170625c84d3173916d609385b384de2e422a3c233009213645ce403180622ac4397451781d6207a154c4ed0551144e67b8569160911b60c4846c891308a43ff4187830e32e43d44187830e062c3da4387870e1d3c0c4875688cf15942b982bc88c709bc145828906dd100e20d891682ff25e459b88e0811305fc04443f9883623da154c55705510e1e0c587508553062c29882a8867311fc3d0430b8cbe22220f8c4f503e2004a177c3ab00490b265e58120858b0b646df42b3999e307a154c5a1168e))))) (q (q (q (ReplayFast.packedGroup 6 0x7be239853909e6310c07d876283db10dc5248d7883d7159c30641c59aa6159c2a841b58a5e19e20d7c0af198506a60e58130834f2b845318d54834b211c1a9892a8343139c6dc41958b1e118a0b0c1f30fdd04ce2968754819f02ac66d80cf1a2a1a7459a411b831208a424187a68233096c59540e7868e039a053c4d1014d041e2128d24820b03ac19f40ff8f1a24941ed88ca81f7010424a40df8836031e27785a081871ee43f28831030a220a031c38700c5030645688a3113e25aa045c41909fd01360578548802b0054444401785b600f200ac01704da000400a881910f602bc434804d10e61b9c2a6867d0d0a18f432b8e0903de291415a888e802f000400a8819015e21a402688730816156c297854d0cfa18b40008819015e15343428657108a21ec0268e2103de022c4474015815e00040268def111e330c33e863d002a388400b8bf0802b0134439800110d2102c6f7888f015e14f400a409f8a720c22026c09f1112156402682b7015e0004434885b082e20645fa409f809a0adc057800110d2216c20b85bb1bde223a00bc017000221a41ec809d85b60232026c001009a361440c404d8002005c11a88890ab202bc21085390dce2fd457c8d250182223c137804d02d6074416a82e9090101360578889084214e4139869b09c210ac5f582d5146e0ba405a816d0e0d005e43f8d6b0186023404e8885144a21fc026887b1ad6030c046809d110a11ac29f800110d21b9c33e86830cba199c00b885b084a0a7c44785571b0a21cc2058b0b0ffe09bc04f82f906161282061c00110d20f642a6867d0cba2a5c444409d860e013443d809d139621ca04ec543009a21ec6b58307013a0014137809f800221a41e7842b0872223c2198cc2813b272c439809d0063094c018409d9926223c29e800110d21dac522854a8117030404e404d815e000443483d5082222241ab87f08003027c42d800110f6104c0098183015e013408d887e809b013416f808c809b000443d809f10b602bc1ef854d0d0a195c71e804c8003000443f8dcb090e223a000c08b013e1b9c01e84731aaa0b5c000408b910a027c42d808b142e21fc16f84c88117221429f80c70846027c29786e710e6022c01e82df05ae212c1f284bd0ed615246a0867f032212aa045c09f10b610342ad8543110a14fc061808b157d031e063887301be084c07d888f1a8e19ec620867d033e027c063887310b6221407f8b09104e222207fc337034a222207dc0c71b9221ca06fc87f018e21cc06f8dc9111d037e05780c710e6027c42d8a3b08d2269a063cdcb111e027c42d840d056e102204fc2e5084e14ec1ab809f111e031c42284ad05d503461398df6813f027c43d8bc115ba02bc2dd409f882a027c20440c7818e372c43d40c78182027c16c884b013a130c172887e8183164443d80c1013e02bc2a68e3f0d0903062c888190b0e02bc3f9854c813f112416c877a813b37c42a682731c821a12045c1a71119021e21286f080fb29bc10d407b832201e60c980d080c71d7c3b381850ea500160cb8233000a1afc41687e110fe06142e0854713be20b40c28b6511ca392449a400580c600140c380790ffe2d943544079800a018c03c8187032e08cc276807b108a1b9c244822d172a17042a3840704b60584661888f01fe2394423407b800a018c141407986ce1ed2031c0af000b20ec1198133032e137c2a3800513be2d1438c809d00c6100c20c82d9128d018e55987ec800b137c4c4883b0266223445887ed090617d431181c5052a06840024061905225d2027c24f061e013c24b830700c201e403e809f180e300c5a6804b0c6a32043408b3080c314e40278473008e05d45f9404f808e05d44a5404785b600f405387ed008e28b4171853908e6029c16d803d00c2187a023c04705b600f401980a7009e01ec16f838c809f14e41d48063009e023c38180870115013e1d48441018e08cc02780c10d95031e2008b850115018e27b86310c8a11042b2858d092a018c23b892f080101ee02382db007a029c06384f70c6201ec05382db007a031c31884f7008e00cc20080df0b12092413f813314ea2fa40e08b9481bf029c16d803d0c6225740238d710b260b7c09985bf0ac218ac14c88b0818f00cc0638401011612bc110850306f60f3a063c2db007a029c023823319ca24dc0f582df0ba2192a045c08b018e2a940de8bb6818f070c0df8a608183164c110827f1799022e5fe8a7f03822e7a03dc1eb0465018e11987491a160a740da4047814e0b6c01e80610066310c1378bbd09e611cc0d7804700c607e406087ed009e13dc318808b04720854128404f836a1c0c1ad808f042e013a031c1ed0a89011e2798c4304de2ef423981af007a011c0ff82110fda018c077863080ef0a242c44063836a1c0c1ad808f009f0ab44bb4033814e00cc16d803d009e018603d807700c213cc2624061813e01dc03d8d9f14b21b5a027c03305b600f4053804f06520b7c0318061079e28f424a85650ae215cc5b980c705161ce2063c5bf108e28f429c8ce318b2192a031c04f05c60ca41988033014e14e470f80970132096c32881430a06041c0f585650ae22dcc397404f8066013c24a83291479013e12783310ca200cc027848d06520b6c030803d014e14e44c8894b18b20f341e781a9073a10ac39c8631078d) (q (ReplayFast.packedGroup 6 0x15b46798c7306b202b46fa811d00a102b62b6856b0bfe0084639835902a6006404280ad050a04aa06cc3ad19de02843c740d38652379a050c0d3001a007c00c831e80cf0eb46778b2280a3007c08c8736808f01441d68cef008e03cc29d82df0f1d0146028804701e6019c0068021067a2e5c1784067801a007c172819a80a3011c0108067161e2dd429d8de7075a109c05085c304a231fc006806905520a8c02880c480cf14e402380f305ca11d41e140478042006400f8d050666011c03380d38a72123c31d4067803e00340cd80479bce0c9c6488019003e003406980d900ce045402384b916b1036600f80190042341406c800d0662045c12981151bce0ccc069832704d600dc0c1805084d709246cd826a86670eb41cc8beb06790cc60c18067849e0084006801f003234146f386eb06ee37144a5830700cd0b8e57c888885031f5429c82890502123c1f342818a720b8c23b8c5905010b8e171831f8a720c7c0894291843a0942140c01f05020b6c1718289066234d45c48e470ad20a42198c26f09e62b0a140c2e30a720c1c266847305021d8a18fc48b008d02461108502806714e418384cd05b6050c16882e3050200cc63e86a517de02441cb42ef860a379c17783cc857b334415e430982ee2e2c64642f98b9a3592179c2ed05e600ec1db42d7863e023215bc3190119091620b818909d6091215ac1cb1b05095612a8b74855b0a9c38942a98802031214fc56116d2186c3e842958452015c0e385a90bed095600f8019087e0e62121c515009908b63b08537084a16546924203883203ac0c48247090a147430c41ed83da1daa0f9c4cb03dd07b60c480c48283139437f412589d6104c305411f8cba06242e440f987c20f6c49540c581a200dc062825501f2154c07940f9806e359c068c0cf0f521ed40d387df082a031407087ed14b61f4c057844d050607cc5c040cf806e1ed40d387df082a031407080cf048e090c0c1851b19420e543f687eb0fde1bfc52d8b3f0bda1f4a067c0370f6a031407081a70fbe033c3e9811f01e5033e06280e1034e1f7c20a86190bce04dc093813d0cae184464c8037019e1f24068834b069a114421581410fb210b41f5881b0fdd034630d87b5034e1f7c20a85350ac215643f540cf8a7600dc3da81a70fbe105421384ad0fde155c0f682e5171900de0d387df018a03843df812507a200dc5a48127019e184c31180d1052d033e3da87bf01f204943f584e909ce031407081a70fbe105401b813d065a01fc5a4812707a209bc6e98b8d09c6091c12181830a4214545c88df705ca080429987ef04e60a143e9866f019e058c32186a118ee0eec2258a4e806f04941e8826f0fd6374c5c684e30f6a1efc06280e10bc6179c64b8629048e0a6414b8183044e09cc17282011bee036401b41f385ca1f82092c7bf034e1f7c06280e10f6a10545aa8b49024e04f429a87eb0ab2268c10182730459047e52d8d670fd903160628d5f023e1fb405780c50caa1f642ad81a70f6a1f7c20a80131bb2060c0da411f818a069c65087bf01f21d5412b86a31abe1a3c61440f983e61ed2062c7b5018a1fb40d387df085e1f4a062c0c51ace0a540628597053e1fbc0d388470fa61ed43ef875501d20f5c053855119521f8425b87e708d6243415487c90f5203e421a40c5834e1f4c3da87bf01d604943aa82570d4630cc08f80c502cd0a7e3e987b5034e1f7c2c78ca10f7e1d3c5df8754852b1ed414a87d3034e1f7c04683d301d6095c5814295834e023414a8ca102c90a563aa87d30f6a03a40d38e430fbd050e0068142823f095c08f4293882e0efa147c53b16750a0623d84fc847311cc384422588162b6a108c0151119082e1998bdc83bf0c3c3ad41a79b0a08940ef87ed035e19f4309863d0f6a069c2158ded0e7e1f4a0d3c7d9081e077c3f681af015e16ec2f98273041610cc13281a70fa5082e13783d083bf2dc43aa87b503be1efc0f9c0e50249077e3da821103e61d540ae81df04721f4c6e5820b0fde1f6420781ec83e732840f94239883208440ef8c9303da1fba108cb8d0422027c1e84211884a37620f6c5350c5a19f40d78ca10fd9077e2ab855b0fde0a043ec412583e6084409287d31bb6108c1d082af079a07b41b2412584221d14311829704e610640ef82470c32361468885e7024a08e409b41df883208440f98299052e09cc6c28d11024a077c5aa8c35047304f40938203045b37dc3d441df89c6077c3d4826f010e3762108c29302061f7c0b282110fa6086e079859e84231f7c20a81030526059410882470c32184c2f38623169204f414b812704e637dc3d48203137e38444e84211882a14d410882990c46184c121851b0c5a086c3f5421184221ea420a85350fd6156410d86970d5628e210dcb8d05ca374a108c41503ba077c5b541f38fda1ed407282110fa602bc0f987bf04361f7c20a83e30a9a11345ae8e0d0d0e138c0ef81830f5209bc299421b8fda086c33e8cc3044b37bc3f7421b8f7e1ed43f685e10c26091c12181830a2a004c2a48781068e1a1c139862b053208142e38135024e37dc10bc2e5000907ce3f687b504221f4c10b87ef035e19f42f08a77024e086c3ef81f31aa9086e0728b48842f1fb410887d3015e36b4215839b1b961f7a108c7b50d761fb20f9c10301e6336407880d914ed) (ReplayFast.packedGroup 6 0x330c2a180db0066036c0578cc3024236144b1840b1291048606d80af19862f1400a804d0a1e14bc2d08c9701b602bc02685151986150c41e8bab01a1036e6f7805f015e15342a1820705020012019c8d30f261fe4019803b169e05fa02fc0db04a6066c057854d009a14fc66185430b4e234c3c9830719de0f3c6f383a9075609341278155035631f402f87430241036e0cd80af01b615320cdc031015e330c64988c70a99066614281ac82ff25b401d882a808f325c33f804682fb06d4287851b197d04c62c9826d1b5a2f5413e845f051611140988acd04c5054e1ef892a801300242e240078012001a09dc4911745013e266804e814333640504125831213ac122851f0a420bf43638292821f13b408741179942225c4b188730b1e1f6408b8823030a04943c580fd1a360a5208bc873024a1e2c07e87d900ae045c005892307b604ae07480b30c4104965df8962822f07d420c8117124504760d88896822f372c4b140fd92c603f44b0808d1bde045c6528954822f32844a8811d1246225c2c7811710e5047611884b710e61f640c4889708fe0b6400588fd0466065c0d889df0249045e633874f04ae1e2a07ec11701f904662178922822f36b4057842b192625441cd85a70f1503f607e809d12aa02bc6f7895b09ca07d425240fd81fa02341408050822b21cc411828312a903f604682811bde02bc4aa895111fa0dd4005892281f3253c217892081df06a453b40ed9576004a060c0e1038902ce07487328113131c23640818102076c0ee89f28103276c0ec89dc80ef0c440464075803a3942039c3db011901c62ab81e880df21740408800808f090c12040098012011c05787411a5a19b432c830080131d04004804700de19b433f81af0e9501be023800900de1cec03880750e6a1d2c0d7867d0c922fac1d487251a562e5c38a406f80ea01cc2f5874a8013022439d80770cfa067c30185e10e821b9403780ed08e21b4c68f826f001229c2044c0770cfa0a241288089016611040cc84af0da102ce324807100ea03f439240898a761bcc1d085c280ef011c057804d0a9a14fc39d8def00ee02245cb82068113011c046872b074e1b2203bc0470502239439583d50e1501be023854300de01cc27481e7030a0342023c0890dde01dc02386d280ef01dc3728185018901de3728077015b08a406240778e8e01bc03981e50c0a182464b85e7048e34bc07280b319ee1ada023c00b008e01c403a806f00ee1b7436d839f077101de07787470182163c0238537011201d407c816501e602b435680e515da0b2c03b40ad815a1c7c376874f0d6103e63a38bbf018102b6038807500de02b2077cdef018103b638a807100de03e2060c04700e201d403780ed018203bc39640f982761b92077c7470b2a011c03a807301de19c432680f9022a045c20785a2822f011c3a3853700ea01cc3908459080e106c69286fa822b011c39284f30e8e165407786710c9a14dc03880751a561c542118d3c81fb34ac38a40f980e201d43918d2b00161c3a077c8d70e821d1c03a80730bd61d3439d40c1808e01c403a806f018203b639483b9073e002c38e40c180e201d469785df193209dc3928047808e1d2c3a3828906c101b620e86f0808f011c3a0826f00da1c043a380b300ea01cc396841b083a1164229873481671654396406d8aae105438084e700ea01cc69785e50bd219a4060404780da04bc02385fe80db1d1c210826f09ea1bc4059884705a601b2059c07500e61d04036845905aa1cd2036c74700da01d4039872d0e8229c420a85e508b219a439a85eb02da02ca06cc0f90119030626e850d0ac102ce11c873a815b34ac323813a811332843a340518a86001201dc543015e0a0c108401d99ae080200dc2470421004658283090049002e00580d3074214ec2f8400b81a600741d0800b19de12e400e8011015a004c37982c10742002c677803b00a214ec069801b0d160c94460826f0e320fd4157817d04a6045404482510aca09cc62b8b2f0d2e030201dc0ef1331002e05680111bda1bcc1bb80d304de0e846818b7500160b040768d05004a0c342b883a5007600d41288201054e0472056c3a105b213d468382e701f9006e00d852a8023004402880ad00220144069853b083e0abc56c88e5123d014616c80d304de0e8429d8d53059e0abc2b882e100322c3435a8088802304641d0853b022e046406c812b092e034c00e80111aaa14ec23c8051084e093c27a829a80a308bc178803b072201240bf805117a22ec45fb80b315a904ae06c81190022355400e83a10a7604ac2138d7702ca004c0fd803504b62db41de8b6f0646292a095c3a100220f1208cc0110742341c069853b16c20aba008c0d3002213d42b88b8e8023034c00e83a10a7603f40078011055e11f437985c3049e094413d825a822f170c1e640fd84de2c341d083cd07960b0418683a10a76011c07e40f1807e028206cc0d309b2007600e80d387422fac0a3401d874214ec00e80d30a26095c127817d01d9034e00e8d53015b386c050c04701e1007613783a10a7615c42b384270aa20abc163801d011311f45c1800f0111019e540808c80a308bc11b817f07222ec454d8bd103660312010c1871059006606980a100ce0eb41e580470bfe00840068019003e379c67782ef064a03642b5853b0a6e))) (q (ReplayFast.packedGroup 6 0xcbc5074181811a03bc29c856f0a6e14ec2b5831913f60bb41aa81bd068e08044dc81dd065a040c0ef41598ada15bc2b1856b02b200fc014857682ff06f41598312816303bc05b80b1136d05f607781bb037226a20b7c039032d05b64d78539039614ec014818f1341012629c85370091057e29c853b05860d3c17a41598a7214ec1928698803b010407785390ade14ec2b58197054a347417a83550039052625a84b8825f062c44040ef81de04bc669824e81df03bc293814909520f320a4c12f02b20aac4eb853701de14e4293814882b303bc29c85370a4e281c0a4ccef009104be0978215149904be66680ef0a7214dc02f8cc10092275a077c5390a6e134c29c85370972057c503829d0292158c0778a5f02b103be0af814902da281c14e812f0ac61b0c077815882db14e429b858082bf04bc29c85630a6e12e4055815f055a275a0afc5370a7212e40a481598a6e023c3188a1082ab261427c898a829314ec00480af011e284429d8009119a14dc000867d0e8a0842097c56f160904b60c48504820b372c004403788320412004c0010cfa184c31e8009006e1cfc44440379bde00dc000867d108e222a045c80f111100de0578def025a002400a808b05021af2004c0010d0e18ac05f8895052e0a641398009006e05bc371412d802a24d46f780af108e10bc07589670a461132004c543042204b4140808d1bde054c05f80010d0e18ac3428657015e211c2bc81a5085e22546538297053211540a482050e22002415d8278825b04b41b18155000219f4057812f164a2502097c0010cfa02bc6f7812d06c6054c4238d5d0aba04ba0aacdef0a86054c4238a68825b04b400981831bde05ec000867d108e14bc05ac62d0aba156405a8888825b02fc0968050825f211c2a1852f0c5a13941118210825b37bc000867d0c92211c144816b03a204b40aa8def108e000433e8649025a0a240b581cf0faa13d436885890f4a159c1c58359010a1ce2096c28902d607442d981270faa0c3c2bc8337025a1b4421583fb07e603f2096c26f025a13ec1a282cd025e0b72096c28d025a158c165415582aa09446d083ce82ab0a240b581cf0b661f5427a87a5041a0e2c27d808506b215b41bf415387b2054a0a3c543042235f45678508817f051c13880bf0b2609fc14580bb06dd018603083d51861052e1ec808a828f02fc29c82ea8263057c0ac8425070a2dfc1b98d5a81df162c1bd858881db37046d181f1161902fe0988dad088609f413384450d8609b42c982b908be0a2c39c80bf01de03b2090caeb05e5036e42386f481ab09bc3b88ab70296059c1438264816b02bc0be407b8ab6343a027c0790cfa000434f826f09e616cc6fb8c8704e60724027807b080e211c3788a66809f37dc2d98c8700f219f400084f317d6013c2658946809f11cc1bc8d570492013a03dce31119a25242bf8d950a16144450e893a80f309bc27980db016a01ec0e480790b6637dc139894501aa04840368e31119a16fc0a3862d0daa1802090c895108e0484273862d0a1a05b2090c8ed11ea150427c869481ab25144448879024101e603d81c9016a036c13784f300f200f406a846902aa25140a3806d108e24ac0bf88890a6a38c41f8417f928a38c40b6c19f0c5a136c29a886509f221b20aac079007a036c0ca814681ab305405a4079816a04bc03d81d110ce01e203dc0b510ce321c097807b02d609bc27981f903fe02ac13040b5816a064c01e80d4816b02d406a41218a6a2bf206acc2704de13cc0a38e3102421bc420380d4828f23cc4a185bf0cc9048642380d58ba218b205ac0b5091e00f205ac8670a7202d401e8191022502d606d819f0c9209bc43384f30a7214ac06a8535028e23cc4a18559024224941d880b509462b0a0a3c8670a7212cc089412189ce1a2206ac5390a560e74435885110ca2224259847101aa218462381a1024e23e206dc8670176036c0f9886a81b702ec29a80db032608e447986651285036e026847310ce14e43b140bb809a11cc433853901b6044a004c0bb06be0022087c18b021d031e30a85211725027e48a817c809b06440c04047884a027a00bc0010cfa02bc297862d0b76156c4b14001815e013429f8cc3002e002c0908dcb000220d44438283028e260a000c0170242372c00580af198620f402380170242372c0578cc300020a0c4c54047802e04846e580af19860b942f682130306258c00b81211b96002c0578cc3081e011c40181a302f9011e00b81211b960004026850f015e330c2978047018e2462090c0af198604844bd8155002e02bc2a683df11ca02320aac121002e002c057854d009a14fc661883512e600ec1ef898305be2372090c121002e002c29d82ea8243005c00080af0a9a005c09085ed03060a04172800b0b0e0fe41fb817c8243005c019c00b00a1005e0908033015e15340aa8017040d0556057854d0242211c00a815507aa25a4057854d07aa150c068846d12e9055600a8847126a02bc2a180d1028711b44a04033806637bc026853f015e2a242a641219bde00ce026853f015e330c4c980af0a9a330c019894907b2023206dc19305d200f202fc3071c5900ce00a8033002e02bc661854301a236043624033802e02bc661898a802f0c1c019826f00be14e4279801702860b4458c816c806702bc2a6804d0a7e) (q (ReplayFast.packedGroup 6 0xf94003803f0e36350c3748c9b1b0e060c33e8685047a08fc07385e10c261764557810d005a05140808134807f00c444b400787ca00d407284c3000219f4342865d0bc2184c2418a330bb2038c70b8183031a039c0228111021a015401f800708de157c09e8137010604fc2ed85b8807f16f42ee8259026a04fc0944035807e00d40708d55004d00d60138449001a21d455483e519361a142ec80350221012e0188841004e11245548c9b0d0e18ac14b82730dd210240f08df70fed00fe0068103004e11243b2803f10ea2c9c55483e5193619f434285e10bb204dc086813f01ad00fe01f83e50012258c6a3867d0c7a0f04491403f82061d94006830f01fe2d7c4928ac901660f0411f85d50c8604342f48137027e0402015c74512450036013800d020602840138d55001b031408180f310e603940138595061e015c00683db12450036513806500d201ac66a80c902e6003404a8e12804f00fc4b18557004e258443981f50056208c0258955021e062c2768585096e1bd40608922809700ac4118031112e21cc29a803f12c603140c285f700e2188c47e861305ca091c07589228057012c046887312a2009c4b080310056133c64881650f16002c10d89228057012c04681f510e6009c4b080cf014e2554015846d12b5012e0fa8951004e258401f89630096033c02d89570982256c04784f90016248c1e98c3b1825016e067887300b62554044895a80b71c9c0f9404b861e09bc018889712a2009c4b081f510e6033c02582731bee05ac128812712b6366c126825702ca1e2c07283e100ae25c4067846d12aa13cc265807d14a5012e0188897052e18942eb8cf700161e2c5228b3c807f009c2bc811712c1009e01380090016009c2bc80fd001200043428657015e254408a83df11360b9447e4027815e009c08a801d0062150c2cd8027007e005c2718d3d1516254400a8427023100fe00e84071a4a0fe2013c9510a8600fc018859b04de114c203821112c610bc4ad8923097e009a01fc96312a2155c000867d0a5e2ee41f84031807e254402d859910e600c46508961017e258c13684f10095016e0188ca112c2004c1368d6f02ee25f40e9404b90461cc44aa4049803a041a018c00b007e32844b0895110e637ac4918031159e1e2a01fcca112c200542248ca112c202fc01f81f5002d00fe224855f19422584000867d0bc202fc4b1855704f629dc136873d16b6049c128878718f2002c05d80f902820eba01cc0b30ca500d602b87b0805712ec4ab4027815e2eb42dd401d804e00742938e34804f007429c853b0a4e00d434c83cc803b14dc06880490056009c00e803f009605b42b580ef0ade14e40cb8039001e07f40e585370a76016c0e181b713da27c426c805d02060ad44e0810b13dd017618789f1092e14ec657835113d227ac66e80f70c6e01744e0404b809215ac077856f0a72009c01f81970072003c0fe81cb0056125c00e85370a7627fc4d489e700b605f450184d9061e0ed41a88a0113fa012c66e80f70c6e270c02ec5b711a1012e07785390a76040c08582b513850126024817700823472024c537004e034401fc03f009226940db89d8809306f4049403f81de26a44ee81b313cd00ae01380ef0a7214dc26984b91362280c4f881b701a1009e07785390ade14dc2b5802709a612e46cd89b1140600ac01f89e503f206f43d4403f81de14e42b7856b02ea05ba015c53903aa065c0778a0313ca075c4fa4029842203140c38340804f38b40158027095226c406281bd00522792015c027092e00740778a0313fe26a425484a713f6281401589b713ee09244fc89cd041e051418d803e805703bc4ff80b90052277401583150ada14e42b785630a6e14ec2b5807f0402001426f8009045e030c1a387050092078c04085bb0432211c09882bc8093020c17f85bc804f00a40778027135214dc4ee81c101a100fe1a889fc804f00fc0e18026807f03140df89a5005301043de40278a6e034200ec01d005212dc02483250179007602e8091009600740148049064a00fc02f830f01de0d1c1c183550162009c4fd89dd0382288a013c0b1038602dc4f089b5004e18e205bc02b016e16c42d6831313720c8424b84990a0626f2048c04b00920c3c00e80ef01220d1c1a7835513c627f40bf89ba812300a40248325096e02f402ec5390a7633cc025801d01de15bc29b856b04021d0c009805d13ba26dc4e18b6700de04bc28b405d803a004c2b580ef0ade080429c853700ba137c4da405d8052070c00e80130a6e1eaa025c01d009626b41a8834f00b9017e25b8525044212c4715404b8052012419284b7017a012c00e805d934a03bc4d4899f03ba15ac2b782010a7214ec67985370e86004c28b89a08097012419289ab057e060400e89a501de26a401f830f00520d1c1aa899f062616f43198d75009626cc24b809080930124014403f805212dc29c85250a6e0522014c159031e017c0ac801d005200fc197805c816f06f46da405d861e03bc50189e5141206f405b802b00ba16bc317804b06d2282a01fc32502b100a60ac832500be0564187801d01de15b42b785630ad6066c50189e5141206f405b802b005218e42bb8a0b007e057a0cdc4971c6d0606293860e80bf14dc29c89b109a6017c0acc01d0a7214dc26c89b113ca283c0ac8180831f) (ReplayFast.packedGroup 6 0x44bc402d8002200200fc001128d006e0008d70802f000441d401582aa25fa009c02f19fa01d2008c8330452229a000c0010022004c05d8a1880272c8c0004009803e252a000c009002200540008543042200ec13780bb00da0ecc72580af085e19cc04440018a8600540008211002601846f98c308027000400b8914800302bc00080150b76004c423401785ca0042000c015000219f43098009002203142978bc502c2005c00d862d05ca211a00bcbc5000219f4297803d030602d401e81830d22005c48c401b8a36156441c8bab06f9005600d801101a600242a18015015e0b6c04682110296252200dc009000219f400a8919132e092c4474017800219f430188b4802b02bc2ab853d002a361400b891508b62afa00bc01105b6005404680111b0a001c0578cc30cfa18f41728043015e30c46f585ba802b02bc661867d0c2600442798015008e00f40c1803f051e101c00d80af1c6216ea00ac0110076013c00a8017002202bc0a5809c802f02bc661867d0c2600f40c18017011a0b7c03c801b8a86006c0758210802f02bc01d80150296013a009c0d3002300b400980110012005a016c011015e004c5b285ba802710542078007002600ec5e08968802f000433f803b125214bc1c985a0802702bc01d8013005a10642dd8016805b00ec49a401396ca0046008800b0076005a008c009007624a40578543002600440468211029601b2008c03b015e330c33e800b00da261c20c817b028e0e241378065086610ac00884608027004c2a1802d085e0842016c03b00b5004e01d8968801300240098543017e00b2009c0090016011400485ed0306004c1d18007020a02bc43d840f013d011617280088027002400580010cfe00242978013000e01ec5b282e51229004e00480bf0a860e8c10b801280770054000867d015e047c06240338792001a011c3fd000d005e004898a8023150c04180111b0a05740038023000a005c22e84570089005e0bd840f002d008e0088d8502ae1f2c6f683cf02b6057400086870c5619f431e8543000a001c13780ed1bee17bc1398305052e02340218894802300440408083015e008c127873d03321a8c0d58ab702ce016439787851821008e129805104a600445628081010609bc06a80cb0e5e0c1c09040118102211c04180010d0e18ac33d8c41015e150c01d826f0e7a00444128273052e2e1c23e8033000e005c45285fd1132160a008c03b001e007c011808b02f200cc008408b8e7a1dc455b808b007609bc00984f50522053415385a4811700ec13780ec807702044238083000219f42f0808b08560c74003855b00761fec457842d10f624ac07583708077000433e863d007602442168803104203ac7044091800219f431e86130125022e040808300021a1432b867d0c7a184c0458091012721ec39f892a812300ec42380911039022e42380010d0a195c33d8c410cfa184c2a18093089e02444b289390afa022a049c87b12560bec353409187aa113a040c083001637b41d0814f199236cc040838f058a004a041c0bf0012002c1d08dcb033a026c0098427139e0b1202cc00902a60234677830700b1020620f89ce80db013c02dc00b1269013e040826f01a6016c187806d1256013c49e84710106251c0578001001214fc33e86830cf62524466819f0cce310413a823b094228bc13984e7067609740b5408381a6013c0368ca1032a174c04788cd0121013e4338beb009a02ec16d89470d4a32dc06e804e80db034c2e689470176034c49e826f128e0004004867d0cf625240cf8c411c6608ea02dc08101a613cc13785d10106016c49e806d128e02bc0048949119a022613a8273104901b6331808700da25244788429000d016e279886704de02ec4a3808700b5020e04080d301061564433808903e601fc0ca808f119a024412b894a812303cc5228af2811324ac423826f128e02bc00080bb0012081c5fa867b129223342cd8e31188228bc67c80068107034c433826f1942251c00080bb017e19f433d893d09ae25240cf8c4104761a34718407f89e609bc03f4081930a034c4a0407f832207445f68d6f043901966c2800680bf0e046b4898c80bb15c45eb405b89e611cc2658c4301f60ac200ec01d03d5015e00e8c7e80ab00746a4404b803a044a022c01d1a4900fe00e8b50806b00747074033803a3162018c01d0a5500ae1d980e901b5009e1f0808c800f00ac4b0800716e2009a003c0070f1500ae4398001006200ac33e403190e600c41728033004e001c009819303221c9c084878a80670b940098183000219f433f86130482146c297882301be23f2018c031006500b60058004802309bc0084007800e02340168035007e0b64009818305be21bc5658000807f21cc01686bb124500d6016800701fa023408180010cfa178401a803f05b21d945938861026e04f41ee8127009500fe01a802d015e001c07e802708922aa42ab898f06ba214a01ac02d000e03f4000867d0c26023435d80e5048e193c0c1801305b21f3a016c031112e2584003808d004e21cc0168ddb09a22552016c02d004e00c40d3811d025900b64b08873004e001c04685cd12aa009c2ca802d003a11fc0138107151500b60138595000e03f42ab80491bb6033c22d84b70c15003634b86ab0df1001e0068961006a039401384491552)))) (q (q (ReplayFast.packedGroup 6 0x2b9200dc089001100362e880270832006c0068def02e100766f789290162106443f801b0d2e1aac61a401b80ea01240bd4013804e0a64311863d044a0192008c0f303aa2914008801b003a014405680c50042065c0098af4804302dc3598d65143d00760088a4501e602b40ea805100662b9a00dc76b03aa29140628011045203cc02889c5004e06140ea82a11c9100460308a4503aa03cc01b80110036061412386190bb2007435980d902210076019803d032e2b8a00dc011006603cc5228071009e0f5c5774011818a03cc522803703aa061412386170cc2006c04d80b700a2065c57a8011039a02c200dc2470c321904038807314520192009cbcf00410026351824f009615a40048de7002600bc01a4013803a006c05181970025006e0048de70d4601fc1274013803a00240168bc7002602ec00d401381460144009807717c602f45d0401d953e093c02585690aca008c0128057003a027c001807a804b1674012401d809615942b480a100121a8c127801d01560294033401d800a012c2b2824f0ad2008c01f802501460bb4351802d15720214037801c8013008c12784a900121a8c03fc04b0ad200d61268d9b006a01fc7028268805f015c0114013809615a42b2802300ae028c0628013011a25642548c0080272f9c0178013174a080405ec187016102ee3978c63079d023603b808d15090076091801c817302240194055816a018c5cc4001845a000200fc01f00a9004600f8010816f173400040b5803e04ca043c087000102c600f86be815f007c0b440ab803e02aa054c01f0dc5029e00f852c81472ebc00040a1803e2c6204fc01f02c5027600f8c50813723fc00040998462000204acddd0001024610480008113095c00040818a9e000203cc58f000101d62ca800080e3007c44a406f803e059a036c01f1141018600f876c80b7007c45540598996000202bc4cf0001014600f8232809f007c3dd404d89a20002025cc670001011e00f8804808b007c44e4043803e22ca020c551000100fe24887dc807b029c0004031803e00c201dcddb000100de00f884480471554000401b80021554062800100462e8c00d84d10d1e331c0478c0f002a06242804025803e0872011c001003613446d181cb054a010459980248037000400f801b175e319c2b28569004600bc00987170002007c00d8baf0046319c2b2856900262e8c017822b181208cc17d809d0106001440e40138026065a011c001003615546048a83056e2ffc254824e80370004604803705ee00ec5418089181a3384054837718ce159c011809b1c0a0eb400d403b806e0fa404c8ce0806f30245ff82b7150600bc0008c0901220adc541868f158e0fa400f8c0d18b62f9428384d5181e04ec24881dd049e366c10581611a2620da019c01f02c900c62e78ccc804f009c423840f00c9009e0188935003e000406280a7006603cc3c18a45006e24ac0b2802715dd00de000801f014e00cc3c186b3148a174443480f30b2a198c4a4803705f201243718233143d00de00f8895009e23c440e818500e100ce00080a704ae2ebc19e82c8806300c44958869018a00046ed84b7028500c60188001003e112423f894910d203142c7818919ee05940798a45137e142437a403188fe1424018401d803e0072018c8690aae00c4062401d948a0072018c0010312182c37a84b7060500b61158000803f3284000401d82ca1b8200dcb8700ae34fa005c0f315dd0006002821100160754040801b00c22d540228001003a00fc3a8803a8037006c0238211003e00c40288061005a000401d85b5169201e42f1403180a209bc03f800117d6028a016c0010b220122014c07f07950076002809e8033001442340018032011c02c80010a6202042d08c970c7e0844002806108ca007a00cc211000a007c01b801b009a09bc58282e905b611d4025401782d6074400b826f1bee094435783070066379c702401784de18740a8828715562c02005ca190422002c00b80c50086061412386130c4617da005c00500d9001e16b8a56800b0e84003800508ea00c2003c2df000b002c0028567080e001c21380190aa212dc00e8813030e156c63d401d800a108c00c8ca10ace33dc0b2800b07420674003855b084e101c11988130d7e2d4c4e98b790671006600284270016016c38c80070ab6101c2ba801d024e1a4c2f380291bda006430e8e048033006412a402980ea04e409b80e500dd00760058029000a109c005805b0002001c2ad8423080e15d400e80950059007602d87190ab6099453b826904e60724539803c800b354c00280f10a2633dc3798c91064e0072002c00b1aa603c439e8004809f11fc027409f803e084400d80368137026c602409d958e2f940ee8ba28137302c1f68b4a812b14c414f409381160312011c07f0045023618a808c81230c5c046408b89820232044c3230119020e1e9808c800f107c003407f8752001a026c04d00fd00d610f80348103020420780068103020c5e080808107106400f4081882a00ea03dc02f15710156079816514f900fe27a8054807b00fc4d1803c80f3102c64b863f08c90006000898880df0004037407580021e72036c0011c51018600085ca80b7000440a405980022662028c0011765011e0008b7a808b00046384043800222c201fc001112500f600089068077) (q (ReplayFast.packedGroup 5 0x3cc06281ed007600cc14c8ae3044e000a000c005154e0002005c00500221d72000c005020600944348001007621ec1eb800a800300b401280370132223c00088850a82003434a402d800a00b40818025006e21a406282731bee049c01d887b07ae03cc019897115e100b6002803b108e00940028099111e155c01b85d10ffe03141718ab2805710640954025800a009401d88470056009c014c3d7006a197c2158028805700ec012855700620014062892b108e00b401580d9031200f44b44031800a00ec062892b108e00c406c86b3025500c601d803d0a4625d2012c005006200ec4238103013203144a4897b07ae02cc09586230d660a6401e883f03860092018c099008500b606385190a3636da00ac005004d003e2448036801b00b400784f9096e2224062805b0af2006c3cc8497009a005457b8837031200fc51982470c46185c330805f0abe05ec16c894100620034339403f89f222242bc801b0f32125c07480051199003e01f84f91112003c01684b700b6031441b86b3045206140e385f90c4e0a6201fc01b1975003e00d84970af232f424b802d007e003c06286b30082366c0b5400f80360024034806b19fe29bc11b800f012e07dc02e8df904be114c04a4041808a127c0208a6a808b00fc27c801b092e13dc0208a8715220c3400280f50ed2289a020c00500e6125c335403f89f200b406282731112006c24b857900b61e6401f804d002a0624002894101d228cc6bf403f800a006c3cc86b31112016c139894101d200fc41b8759156900fe07480730012125c04a801b04de13cc03e80f3144d00e60028010805b00b400284f9092e006c18589410f32031435980e9011635940798a2a805b00f40164031806200d61eb80390cb500b600280c5005a13e424b8579002a250400d830b00761e640c480e90ce628cc1eb86230ca6196c018c57b052d00b6062800500e200b4045802f00361acc0398d65154100be00d8060805b00dc002803b008a006c030807107ae03a401e806d097606245da8025856a2c52011c03d00e50026040800880030014000802d00ae01641764001801202240004007911225ac43f4001801200b402b8005000216ac02c8081006603cc01880110092065c3ae80250012022402880b500c601540038b9a800300140168057019a00041958c65079d00060048089001200b402b80af0b5600440798023000100b6004804100ea02e2011c0090112015c0118051000a00443ae8025818a1acc5138a1f00e602a2011c00500ae01641768009011213d4019826f010d008670380090132092404884a700f208841b7400395e2364457380030372) (ReplayFast.packedGroup 4 0x1e54008896907ae007a008c005000e006c001800f018a03cc0108009004e03ac29a801d00250026002802701d600f4004879f001701cc0054009807a004424b800d001200560478b168013002429a807304de0194278877908521e62008c03315de020c0398790801f0314002800f00360042007c005001e00f40138051000603ac00d80f3002a202457f4015807a029c011800a801f006c00280270006001c075804701620144079875f002600cc4ce400b8d6600aa003c007002900260048000800f000c0758003018a12ec21e4003818a000c000800700b22212001c031000600f443f4003801621ec6f78003001a223a001c005005a002c43d8def092e00c443f8869001e006c001876a805b002c43d8def092e00d4447800d00361dac359802d013a08dc551402d97f6181c53d400b805a00dc22484970af20034002801b0ed600d401380f30066000c0058aee806f00dc24b84d5000100de01e8006806b00040038005009a006c70c876a800f001400084b7046a001a018c005000212dc444823512d500b6010888e804b015c000400384de000402684f30d6601cc03e808f1545000600d803b000a000400180110ec1000e00280010d72000c0798033148a2bc401e81ef01261e5a001c0010ed6005407587950e8a188c002800100c2))) (q (ReplayFast.packedGroup 3 0x9bc00489128037006c3cb40158016001c012801b0f2e002c01283d70021004e005800d018a00940018007002606240088a5d00361e5c33a86d88027002c006802512fd003601e800b803600340008059000e1e5c006800100b2000c062800700160042002c00500250046002893c801b0014006802700060314005801b0f2900360028003018a009c0068000801f000c03680c500020014038800d896e080a004c4f5010d001e0068007001201b2006c02100120034081802e801b0014001800900e203ac01e849701e6003c00a800d0085003e002807100e60182004c005003600840798027018a003c00380030012) (q (ReplayFast.packedGroup 2 0x40c0098009000603a4006800f0006031401c80150c46184c12381bd00090056005829704e6005c4194013800e0044003896f002a0064009800301d200a200ac0070035004e00380211325002600980018016003400a800f0006001c012801b001a002c00080c5096e00944b7801112fe03a408d81251066) (ReplayFast.packedGroup 1 0xb004a001c0028001000a000c00d802b00210016029800b004a001c008801b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21187 : (runProg 6 (evenMask 217) (s21187,get4 s21187 0) p21187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h56 h64 h75 h78 h84 h90 h91 h93 h98 h107 h108 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s21187 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5206 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1128,(R Z6518 u108 108),Z1128,Z1128⟩,⟨(R Z2345 u125 125),(R (R Z7750 u28 28) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3524⟩,⟨⟨(R u14 Z267 14),(R Z5406 u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1588,(R Z6841 u28 28),Z1588,Z1588⟩,(R Z2581 u34 34),Z3861⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5731,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1791 u43 43),Z7126,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R Z2873 u117 117) u120 120),(R (R Z4543 u56 56) u120 120)⟩,⟨⟨(R Z859 u89 89),Z5855,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z2048,(R (R Z7484 u16 16) u108 108),Z2048,Z2048⟩,(R Z3234 u64 64),(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5276,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1174 71),Z6739,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2382 126),(R Z7823 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3614⟩,⟨⟨(R u71 Z327 71),(R (R Z5640 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1639,(R Z6879 u108 108),Z1639,Z1639⟩,Z2634,Z3886⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z5764 u117 117),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1837,(R (R Z7197 u16 16) u75 75),Z1837,Z1837⟩,(R u57 Z2947 57),Z4627⟩,⟨⟨Z917,Z5958,Z917,Z917⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7524 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3321,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z5344 u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6774,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u107 Z2439 107),Z3713⟩,⟨⟨(R u71 Z363 71),Z5666,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6982 u28 28),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2676,(R Z4146 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1921 u117 117),(R Z7300 u16 16),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u57 Z3029 57),(R (R (R Z4711 u56 56) u117 117) u120 120)⟩,⟨⟨Z986,Z6118,Z986,Z986⟩,⟨(R Z2162 u34 34),(R Z7595 u28 28),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3382,(R (R (R Z5135 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z185,(R Z5374 u90 90),Z185,Z185⟩,⟨(R u93 Z1487 93),Z6805,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2502 u108 108),Z3780⟩,⟨⟨Z440,(R (R Z5705 u56 56) u120 120),Z440,Z440⟩,⟨(R u98 Z1753 98),Z7066,(R u98 Z1753 98),(R u98 Z1753 98)⟩,Z2745,(R Z4292 u90 90)⟩,⟨⟨(R Z805 u78 78),(R (R Z5835 u56 56) u120 120),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u7 Z1987 7),(R Z7421 u16 16),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4781 u56 56) u120 120)⟩,⟨⟨Z1092,Z6374,Z1092,Z1092⟩,⟨Z2260,Z7676,Z2260,Z2260⟩,Z3452,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5248,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1141 7),Z6646,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2351 62),(R (R Z7759 u28 28) u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3533⟩,⟨⟨(R Z295 u78 78),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z6849,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,(R Z2586 u34 34),Z3866⟩,⟨⟨Z555,Z5737,Z555,Z555⟩,⟨(R u107 Z1805 107),(R Z7154 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R Z2877 u117 117),Z4562⟩,⟨⟨Z879,(R (R Z5860 u56 56) u120 120),Z879,Z879⟩,⟨Z2067,Z7494,Z2067,Z2067⟩,(R (R Z3259 u123 123) u125 125),Z4877⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5295 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,Z6745,Z1193,Z1193⟩,⟨(R Z2396 u78 78),(R Z7828 u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3618⟩,⟨⟨(R u71 Z331 71),Z5646,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1646,Z6889,Z1646,Z1646⟩,Z2649,Z4002⟩,⟨⟨(R Z625 u29 29),Z5768,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u98 Z1848 98),(R Z7208 u75 75),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u121 Z2961 121),Z4647⟩,⟨⟨(R u91 Z954 91),Z5986,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7532,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3333,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5357 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z1372 91),(R Z6782 u16 16),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2454,Z3735⟩,⟨⟨(R u71 Z367 71),(R (R Z5684 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1698 65),Z7016,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2686,(R Z4167 u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R Z5787 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1928,Z7346,Z1928,Z1928⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4724 u56 56) u120 120)⟩,⟨⟨Z1023,Z6162,Z1023,Z1023⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z7616,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3422,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z6813,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,Z2507,Z3801⟩,⟨⟨Z456,Z5710,Z456,Z456⟩,⟨(R u98 Z1757 98),(R (R Z7072 u16 16) u28 28),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u62 Z2781 62),(R Z4306 u90 90)⟩,⟨⟨Z809,(R (R Z5840 u56 56) u120 120),Z809,Z809⟩,⟨(R u71 Z2007 71),(R Z7442 u16 16),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3203 126),(R (R Z4795 u90 90) u117 117)⟩,⟨⟨(R Z1102 u30 30),Z6422,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2295,(R Z7695 u28 28),Z2295,Z2295⟩,Z3458,(R Z5186 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5261,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1158 71),Z6710,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2360 62),(R (R Z7764 u28 28) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3563⟩,⟨⟨(R u71 Z318 71),(R (R Z5595 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1598 91),(R Z6865 u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u98 Z2602 98),Z3875⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5743 u117 117),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1823,Z7165,Z1823,Z1823⟩,(R u57 Z2939 57),(R (R Z4577 u56 56) u120 120)⟩,⟨⟨Z897,(R (R Z5866 u56 56) u120 120),Z897,Z897⟩,⟨(R Z2077 u120 120),Z7505,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3293 126),(R (R Z4886 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5302,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1229 u84 84),(R Z6751 u75 75),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2428 107),(R Z7837 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3644⟩,⟨⟨(R u7 Z335 7),(R (R Z5650 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1652,(R Z6915 u75 75),Z1652,Z1652⟩,(R Z2660 u123 123),Z4019⟩,⟨⟨(R Z647 u78 78),Z5774,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u98 Z1857 98),(R (R Z7255 u28 28) u75 75),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u62 (R u57 Z2970 57) 62),Z4666⟩,⟨⟨Z971,Z6022,Z971,Z971⟩,⟨(R u121 Z2128 121),Z7559,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5363 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u91 (R (R Z1393 u75 75) u89 89) 91) u123 123),(R (R Z6789 u16 16) u108 108),(R (R u91 (R (R Z1393 u75 75) u89 89) 91) u123 123),(R (R u91 (R (R Z1393 u75 75) u89 89) 91) u123 123)⟩,(R (R Z2478 u16 16) u64 64),Z3757⟩,⟨⟨Z386,Z5691,Z386,Z386⟩,⟨(R u98 Z1741 98),Z7020,(R u98 Z1741 98),(R u98 Z1741 98)⟩,Z2706,(R Z4182 u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R Z5820 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1957 98),(R Z7398 u16 16),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R (R Z3118 u108 108) u123 123),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R u93 Z1054 93),(R Z6295 u16 16),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z7625,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,Z3428,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5393 u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 Z1541 126),Z6818,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2518 57),Z3808⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5714 u56 56) u120 120),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u98 Z1761 98),(R Z7080 u16 16),(R u98 Z1761 98),(R u98 Z1761 98)⟩,(R u126 Z2815 126),Z4474⟩,⟨⟨(R u1 Z825 1),Z5845,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2016 71),(R Z7454 u16 16),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3207 126),Z4842⟩,⟨⟨Z1115,Z6442,Z1115,Z1115⟩,⟨Z2318,Z7716,Z2318,Z2318⟩,Z3503,(R Z5195 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5271,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1167 71),(R Z6733 u16 16),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7785,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3569⟩,⟨⟨(R u71 Z322 71),Z5633,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6874 u108 108),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2619,Z3879⟩,⟨⟨Z589,(R (R Z5751 u56 56) u120 120),Z589,Z589⟩,⟨Z1827,(R Z7186 u75 75),Z1827,Z1827⟩,(R u57 Z2943 57),Z4582⟩,⟨⟨(R Z913 u84 84),(R Z5871 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2081 u120 120),Z7517,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3306 126),(R (R (R Z4898 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5309 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6759 u75 75),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2433 107),(R Z7849 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3663⟩,⟨⟨(R u7 Z341 7),(R Z5659 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1656,Z6957,Z1656,Z1656⟩,Z2668,(R (R Z4040 u56 56) u120 120)⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z5778,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1879,(R Z7276 u75 75),Z1879,Z1879⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4698 u56 56) u120 120)⟩,⟨⟨Z977,Z6074,Z977,Z977⟩,⟨(R Z2157 u34 34),Z7581,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3372,(R (R Z5087 u84 84) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R Z5369 u90 90) u117 117),Z162,Z162⟩,⟨Z1439,(R Z6796 u28 28),Z1439,Z1439⟩,Z2488,Z3763⟩,⟨⟨(R u65 Z418 65),Z5697,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u98 Z1749 98),(R (R Z7038 u16 16) u75 75),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R (R Z2718 u84 84) u120 120),(R Z4274 u90 90)⟩,⟨⟨Z794,Z5830,Z794,Z794⟩,⟨Z1974,(R Z7409 u16 16),Z1974,Z1974⟩,(R u62 (R u57 Z3129 57) 62),Z4771⟩,⟨⟨Z1079,Z6350,Z1079,Z1079⟩,⟨Z2256,(R Z7633 u28 28),Z2256,Z2256⟩,Z3437,(R (R (R Z5169 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5398 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1579 u27 27) u29 29),Z6834,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,(R u121 Z2547 121),Z3854⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5726,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1765,Z7096,Z1765,Z1765⟩,Z2836,Z4516⟩,⟨⟨(R u65 Z847 65),(R (R Z5850 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2022 71),(R (R Z7470 u16 16) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3211,(R (R Z4856 u56 56) u120 120)⟩,⟨⟨Z1124,Z6498,Z1124,Z1124⟩,⟨Z2334,(R Z7727 u108 108),Z2334,Z2334⟩,Z3512,(R Z5201 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5207 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1135 7),Z6526,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2346 u125 125),(R Z7752 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3528⟩,⟨⟨Z270,(R Z5407 u90 90),Z270,Z270⟩,⟨Z1589,(R Z6843 u28 28),Z1589,Z1589⟩,Z2582,Z3862⟩,⟨⟨Z546,Z5732,Z546,Z546⟩,⟨(R u107 Z1793 107),(R (R Z7133 u28 28) u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4544 u56 56) u120 120)⟩,⟨⟨Z864,Z5856,Z864,Z864⟩,⟨Z2057,(R Z7488 u16 16),Z2057,Z2057⟩,(R Z3235 u64 64),(R (R Z4865 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5289 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1175 71),Z6741,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2386 126),Z7825,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3615⟩,⟨⟨(R u71 Z328 71),Z5641,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1640,(R Z6880 u108 108),Z1640,Z1640⟩,Z2642,Z3895⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z5765 u56 56) u120 120),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1838,(R (R (R Z7198 u16 16) u75 75) u108 108),Z1838,Z1838⟩,(R u57 Z2948 57),(R Z4635 u117 117)⟩,⟨⟨(R Z938 u27 27),(R Z5962 u75 75),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u121 Z2115 121),(R Z7526 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3322,(R Z5062 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5346 u90 90),Z88,Z88⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6775 u108 108),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u107 Z2444 107),Z3715⟩,⟨⟨(R u71 Z364 71),(R (R Z5669 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6985,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2680,(R Z4150 u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z5784 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1922 u117 117),(R (R Z7303 u16 16) u108 108),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3071,(R (R (R Z4712 u56 56) u117 117) u120 120)⟩,⟨⟨Z989,Z6126,Z989,Z989⟩,⟨(R u98 Z2171 98),Z7612,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3385,(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5376 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z6807,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,(R Z2503 u108 108),Z3782⟩,⟨⟨(R u14 Z446 14),(R (R Z5706 u56 56) u120 120),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u98 Z1754 98),(R Z7068 u16 16),(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2772,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z806 u78 78),(R (R Z5836 u56 56) u120 120),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u7 Z1990 7),(R Z7427 u16 16),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3200 126),Z4782⟩,⟨⟨Z1095,Z6378,Z1095,Z1095⟩,⟨Z2261,(R Z7690 u28 28),Z2261,Z2261⟩,Z3454,(R Z5181 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5254 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1143 7),Z6666,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2354 62),(R Z7760 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3545⟩,⟨⟨(R Z297 u78 78),(R (R Z5414 u90 90) u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1594 93),(R Z6852 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u98 Z2589 98),Z3868⟩,⟨⟨Z561,(R (R Z5740 u56 56) u120 120),Z561,Z561⟩,⟨(R u107 Z1808 107),Z7155,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2933 57),Z4567⟩,⟨⟨Z882,(R (R Z5861 u56 56) u120 120),Z882,Z882⟩,⟨Z2069,(R Z7497 u108 108),Z2069,Z2069⟩,(R (R Z3260 u123 123) u125 125),(R (R Z4880 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5297,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1205 u56 56),Z6746,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2401,Z7830,Z2401,Z2401⟩,Z3619⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1649,Z6890,Z1649,Z1649⟩,Z2652,Z4010⟩,⟨⟨(R u93 Z637 93),(R (R Z5771 u56 56) u120 120),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1850,(R Z7216 u75 75),Z1850,Z1850⟩,(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),Z4651⟩,⟨⟨(R u91 Z958 91),Z6002,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7547,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3337,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R Z6783 u16 16) u28 28),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,Z2459,Z3738⟩,⟨⟨(R u71 Z368 71),Z5685,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1704 65),Z7017,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2694,(R Z4170 u84 84)⟩,⟨⟨(R u71 Z733 71),Z5788,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1934,(R Z7357 u28 28),Z1934,Z1934⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4727 u56 56) u120 120)⟩,⟨⟨(R Z1044 u29 29),(R (R Z6174 u16 16) u75 75),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z7621,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,Z3424,(R Z5146 u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5380 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z6814 u108 108),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,(R u57 Z2509 57),Z3803⟩,⟨⟨(R u14 Z459 14),Z5711,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u98 Z1758 98),(R Z7075 u16 16),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u62 Z2789 62),Z4430⟩,⟨⟨(R Z810 u78 78),Z5841,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u71 Z2010 71),(R (R Z7446 u16 16) u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3204 126),(R (R (R Z4796 u56 56) u90 90) u120 120)⟩,⟨⟨Z1103,Z6426,Z1103,Z1103⟩,⟨Z2308,Z7698,Z2308,Z2308⟩,Z3489,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5265 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1161 71),(R Z6716 u16 16),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2362 62),(R (R Z7765 u28 28) u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3564⟩,⟨⟨(R u71 Z319 71),Z5606,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1606,Z6867,Z1606,Z1606⟩,(R u98 Z2605 98),Z3876⟩,⟨⟨Z583,(R (R Z5744 u56 56) u120 120),Z583,Z583⟩,⟨Z1824,(R Z7167 u108 108),Z1824,Z1824⟩,(R u57 Z2940 57),(R (R Z4578 u56 56) u120 120)⟩,⟨⟨Z909,(R (R Z5867 u56 56) u120 120),Z909,Z909⟩,⟨Z2078,Z7510,Z2078,Z2078⟩,(R u126 Z3294 126),Z4887⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5304 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6753 u75 75),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2429,Z7842,Z2429,Z2429⟩,Z3645⟩,⟨⟨(R u7 Z337 7),(R (R Z5651 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1653,(R Z6939 u16 16),Z1653,Z1653⟩,(R Z2661 u123 123),Z4022⟩,⟨⟨(R u14 Z657 14),(R Z5775 u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u98 Z1860 98),(R (R Z7261 u75 75) u108 108),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4682 u56 56) u120 120)⟩,⟨⟨Z973,Z6026,Z973,Z973⟩,⟨Z2136,(R Z7561 u108 108),Z2136,Z2136⟩,Z3353,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5365 u90 90),Z141,Z141⟩,⟨(R u91 Z1426 91),(R Z6791 u16 16),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R Z2479 u16 16) u64 64),Z3759⟩,⟨⟨Z387,Z5692,Z387,Z387⟩,⟨(R u98 Z1743 98),Z7021,(R u98 Z1743 98),(R u98 Z1743 98)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R u71 Z746 71),(R Z5824 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1962 98),(R Z7400 u16 16),(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R (R Z3120 u108 108) u123 123),(R Z4762 u84 84)⟩,⟨⟨(R Z1072 u117 117),(R Z6305 u16 16),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2253,Z7626,Z2253,Z2253⟩,Z3430,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1553,Z6822,Z1553,Z1553⟩,(R u121 Z2535 121),Z3823⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5715,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u98 Z1762 98),(R Z7081 u16 16),(R u98 Z1762 98),(R u98 Z1762 98)⟩,(R u126 Z2816 126),Z4486⟩,⟨⟨(R u1 Z827 1),Z5846,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2018 71),(R Z7456 u16 16),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3208 126),(R (R Z4846 u56 56) u120 120)⟩,⟨⟨Z1116,Z6450,Z1116,Z1116⟩,⟨Z2319,Z7721,Z2319,Z2319⟩,Z3505,(R Z5197 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5273 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1169 71),Z6734,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z7819 u108 108),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3570⟩,⟨⟨(R u71 Z324 71),(R Z5634 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1633,Z6876,Z1633,Z1633⟩,Z2620,Z3880⟩,⟨⟨(R Z593 u75 75),Z5761,(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z1828,(R (R Z7189 u16 16) u75 75),Z1828,Z1828⟩,(R u57 Z2944 57),Z4586⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5872 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2082 u120 120),(R Z7518 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R Z3315 u120 120),(R Z4900 u117 117)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5310 u56 56) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z6760 u75 75) u108 108),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2434 107),(R Z7851 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3707⟩,⟨⟨(R u7 Z344 7),(R (R Z5660 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1657,Z6964,Z1657,Z1657⟩,Z2670,Z4042⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5779 u117 117),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1893,(R (R Z7283 u75 75) u108 108),Z1893,Z1893⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨Z980,Z6078,Z980,Z980⟩,⟨Z2159,(R Z7584 u108 108),Z2159,Z2159⟩,Z3373,(R Z5120 u84 84)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5370 u56 56) u90 90) u120 120),Z163,Z163⟩,⟨(R (R Z1446 u84 84) u90 90),Z6801,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2489,Z3764⟩,⟨⟨(R u65 Z422 65),(R (R Z5699 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u98 Z1750 98),(R Z7040 u75 75),(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2740,(R Z4275 u90 90)⟩,⟨⟨Z802,(R (R (R Z5832 u56 56) u117 117) u120 120),Z802,Z802⟩,⟨(R u7 Z1981 7),(R Z7412 u16 16),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z3130 57) 62),Z4772⟩,⟨⟨Z1082,Z6354,Z1082,Z1082⟩,⟨Z2257,Z7636,Z2257,Z2257⟩,Z3441,(R Z5171 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6835 u108 108),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R u121 Z2548 121),Z3858⟩,⟨⟨(R Z514 u27 27),Z5727,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1787 u43 43),Z7102,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2868,Z4523⟩,⟨⟨(R u65 Z849 65),(R (R Z5851 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2023 71),(R Z7472 u16 16),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3231,Z4860⟩,⟨⟨Z1125,Z6506,Z1125,Z1125⟩,⟨Z2336,(R Z7729 u108 108),Z2336,Z2336⟩,Z3517,(R Z5202 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5241,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1137 7),Z6530,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2347 u125 125),(R Z7754 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3530⟩,⟨⟨Z289,(R (R (R Z5409 u56 56) u90 90) u120 120),Z289,Z289⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z6844 u28 28) u108 108),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R Z2584 u34 34),Z3863⟩,⟨⟨Z548,(R Z5734 u117 117),Z548,Z548⟩,⟨(R u107 Z1796 107),(R Z7141 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R (R Z2875 u117 117) u120 120),Z4546⟩,⟨⟨Z875,(R (R (R Z5857 u56 56) u117 117) u120 120),Z875,Z875⟩,⟨Z2058,Z7490,Z2058,Z2058⟩,Z3257,Z4866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5292,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1177,Z6743,Z1177,Z1177⟩,⟨(R u126 Z2388 126),Z7826,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3616⟩,⟨⟨(R u71 Z329 71),Z5642,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1643,Z6883,Z1643,Z1643⟩,Z2645,(R Z3978 u84 84)⟩,⟨⟨(R Z598 u108 108),Z5766,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u98 Z1845 98),(R (R Z7200 u16 16) u75 75),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u121 Z2951 121),(R (R Z4639 u56 56) u120 120)⟩,⟨⟨Z940,Z5974,Z940,Z940⟩,⟨(R u121 Z2117 121),(R (R Z7527 u28 28) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3326,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1312 u28 28),(R Z6779 u16 16),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u107 Z2446 107),Z3725⟩,⟨⟨(R u71 Z365 71),Z5670,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6990,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2681,(R Z4152 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5785 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1923 u117 117),(R Z7305 u16 16),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3079,(R (R Z4722 u56 56) u120 120)⟩,⟨⟨(R Z992 u28 28),Z6127,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2185 u108 108),Z7613,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3388,(R Z5140 u84 84)⟩⟩,⟨⟨⟨Z189,(R Z5377 u90 90),Z189,Z189⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R Z6808 u28 28),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,(R Z2505 u108 108),Z3783⟩,⟨⟨(R u14 Z452 14),Z5707,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u98 Z1755 98),(R Z7069 u16 16),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u62 Z2777 62),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z807 u78 78),Z5838,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u7 Z1992 7),(R Z7437 u16 16),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3201 126),(R Z4791 u90 90)⟩,⟨⟨(R Z1097 u30 30),Z6394,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2262,(R Z7692 u28 28),Z2262,Z2262⟩,Z3455,(R Z5182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5255 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),Z6682,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2356 62),(R Z7761 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3546⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1595 93),Z6863,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u98 Z2592 98),Z3873⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z5741,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1814,Z7156,Z1814,Z1814⟩,(R u57 Z2935 57),Z4568⟩,⟨⟨Z884,(R (R (R Z5863 u56 56) u117 117) u120 120),Z884,Z884⟩,⟨Z2071,Z7499,Z2071,Z2071⟩,(R (R Z3263 u123 123) u125 125),Z4881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5300 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1210,(R (R Z6749 u16 16) u75 75),Z1210,Z1210⟩,⟨Z2404,Z7832,Z2404,Z2404⟩,Z3620⟩,⟨⟨(R u71 Z333 71),(R Z5648 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1650,Z6895,Z1650,Z1650⟩,Z2655,Z4011⟩,⟨⟨(R u93 Z641 93),Z5772,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1854,(R Z7220 u75 75),Z1854,Z1854⟩,Z2965,(R (R Z4663 u56 56) u120 120)⟩,⟨⟨(R u91 Z961 91),Z6006,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7548 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3341,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5361 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u123 123),(R Z6786 u16 16),(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u123 123),(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u123 123)⟩,(R Z2475 u64 64),Z3739⟩,⟨⟨(R u71 Z369 71),Z5687,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u98 Z1739 98),(R Z7018 u108 108),(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2695,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z739 71),Z5817,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1940,(R Z7360 u28 28),Z1940,Z1940⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4728 u56 56) u120 120)⟩,⟨⟨(R Z1049 u29 29),(R Z6190 u75 75),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),Z7622,(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,Z3425,(R Z5147 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z5381 u90 90),Z194,Z194⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6816,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u57 Z2512 57),Z3805⟩,⟨⟨Z470,Z5712,Z470,Z470⟩,⟨(R u98 Z1759 98),(R Z7076 u16 16),(R u98 Z1759 98),(R u98 Z1759 98)⟩,(R u62 Z2790 62),Z4439⟩,⟨⟨(R u1 Z814 1),Z5842,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2012 71),(R (R (R Z7449 u16 16) u28 28) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3205 126),(R (R Z4835 u56 56) u120 120)⟩,⟨⟨Z1105,Z6430,Z1105,Z1105⟩,⟨Z2310,Z7713,Z2310,Z2310⟩,Z3491,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5266,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1163 71),Z6724,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7778 u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3566⟩,⟨⟨(R u71 Z320 71),(R (R Z5614 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6868,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2608,Z3877⟩,⟨⟨Z584,(R (R (R Z5747 u56 56) u117 117) u120 120),Z584,Z584⟩,⟨Z1825,(R Z7168 u108 108),Z1825,Z1825⟩,(R u57 Z2941 57),(R (R Z4579 u56 56) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2079 u120 120),(R Z7512 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3302 126),(R (R Z4891 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5306,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6755 u75 75),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2430,(R Z7843 u108 108),Z2430,Z2430⟩,Z3647⟩,⟨⟨(R u7 Z338 7),Z5653,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1654,(R (R Z6942 u16 16) u108 108),Z1654,Z1654⟩,(R Z2663 u123 123),(R (R Z4038 u56 56) u120 120)⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R (R Z5776 u56 56) u120 120),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R Z1869 u108 108),(R Z7273 u75 75),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4683 u56 56) u120 120)⟩,⟨⟨Z974,Z6046,Z974,Z974⟩,⟨Z2140,(R Z7562 u108 108),Z2140,Z2140⟩,Z3357,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩⟩,⟨⟨⟨Z159,(R Z5366 u90 90),Z159,Z159⟩,⟨(R u91 Z1427 91),Z6793,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2480 u16 16) u64 64),Z3760⟩,⟨⟨(R u1 Z389 1),(R (R Z5695 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u98 Z1744 98),Z7029,(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u71 Z751 71),(R (R Z5825 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1963 98),(R Z7404 u16 16),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R (R Z3121 u108 108) u123 123),(R (R (R Z4765 u56 56) u84 84) u120 120)⟩,⟨⟨Z1076,(R Z6322 u16 16),Z1076,Z1076⟩,⟨Z2254,(R Z7627 u108 108),Z2254,Z2254⟩,Z3433,(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5395 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1562,(R Z6829 u28 28),Z1562,Z1562⟩,(R u121 Z2541 121),Z3830⟩,⟨⟨(R Z490 u90 90),Z5716,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u98 Z1763 98),Z7084,(R u98 Z1763 98),(R u98 Z1763 98)⟩,(R u126 Z2818 126),(R (R Z4502 u56 56) u120 120)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2019 71),(R (R Z7457 u16 16) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3209 126),Z4847⟩,⟨⟨Z1118,Z6486,Z1118,Z1118⟩,⟨Z2320,(R Z7723 u108 108),Z2320,Z2320⟩,Z3509,(R Z5198 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5274 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1171 71),Z6735,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2377 126),Z7821,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3611⟩,⟨⟨(R u71 Z325 71),(R (R Z5635 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1637,Z6877,Z1637,Z1637⟩,Z2623,Z3881⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z5762,(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1835,(R (R (R Z7192 u16 16) u28 28) u75 75),Z1835,Z1835⟩,(R u57 Z2945 57),Z4587⟩,⟨⟨(R Z915 u90 90),Z5947,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2083,Z7520,Z2083,Z2083⟩,Z3317,(R (R Z4901 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5311 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1244 57),(R Z6764 u16 16),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2435,Z3708⟩,⟨⟨(R u71 Z361 71),Z5664,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1658,Z6970,Z1658,Z1658⟩,Z2674,Z4046⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R Z5780 u56 56) u120 120),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1919,(R (R Z7287 u75 75) u108 108),Z1919,Z1919⟩,(R u57 Z3019 57),(R (R Z4700 u56 56) u120 120)⟩,⟨⟨Z982,Z6098,Z982,Z982⟩,⟨(R Z2160 u34 34),Z7586,(R Z2160 u34 34),(R Z2160 u34 34)⟩,Z3375,(R Z5121 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5371 u90 90),Z164,Z164⟩,⟨(R u93 Z1476 93),(R Z6802 u108 108),(R u93 Z1476 93),(R u93 Z1476 93)⟩,Z2490,Z3776⟩,⟨⟨(R u65 Z431 65),Z5701,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u98 Z1751 98),(R Z7044 u75 75),(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2741,(R Z4283 u90 90)⟩,⟨⟨Z803,(R Z5833 u117 117),Z803,Z803⟩,⟨(R u7 Z1984 7),(R Z7416 u16 16),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z3181 62),Z4774⟩,⟨⟨Z1088,Z6358,Z1088,Z1088⟩,⟨Z2258,Z7641,Z2258,Z2258⟩,Z3445,(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5403 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1583 93),Z6837,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R Z2556 u117 117),Z3859⟩,⟨⟨(R Z515 u43 43),(R (R Z5729 u56 56) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1788,Z7105,Z1788,Z1788⟩,Z2869,Z4524⟩,⟨⟨(R u65 Z853 65),Z5852,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2030,(R (R Z7479 u16 16) u108 108),Z2030,Z2030⟩,(R Z3232 u64 64),Z4861⟩,⟨⟨Z1126,Z6510,Z1126,Z1126⟩,⟨(R Z2342 u125 125),Z7732,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3519,(R (R Z5204 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5247,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1139 7),(R Z6562 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2348,(R Z7757 u28 28),Z2348,Z2348⟩,Z3531⟩,⟨⟨(R Z294 u78 78),(R Z5411 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z6846 u28 28),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R Z2585 u34 34),Z3864⟩,⟨⟨Z550,Z5736,Z550,Z550⟩,⟨(R u107 Z1799 107),Z7153,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R Z2876 u120 120),Z4560⟩,⟨⟨Z877,(R Z5859 u117 117),Z877,Z877⟩,⟨Z2061,(R Z7491 u28 28),Z2061,Z2061⟩,(R (R Z3258 u123 123) u125 125),Z4867⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5294 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,(R Z6744 u108 108),Z1182,Z1182⟩,⟨(R u126 Z2391 126),(R Z7827 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3617⟩,⟨⟨(R u71 Z330 71),(R (R Z5644 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1644,Z6887,Z1644,Z1644⟩,Z2646,(R Z3986 u90 90)⟩,⟨⟨Z599,Z5767,Z599,Z599⟩,⟨(R u98 Z1847 98),(R Z7204 u75 75),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u121 Z2952 121),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨(R Z943 u27 27),Z5978,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u121 Z2119 121),(R Z7529 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3328,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5355 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6780 u16 16),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2451,Z3733⟩,⟨⟨(R u71 Z366 71),Z5671,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6996 u28 28),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2682,(R Z4162 u84 84)⟩,⟨⟨(R u7 Z723 7),(R (R Z5786 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1924,Z7313,Z1924,Z1924⟩,(R Z3092 u64 64),(R (R Z4723 u56 56) u120 120)⟩,⟨⟨(R Z996 u28 28),(R Z6154 u108 108),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u107 Z2226 107),(R Z7614 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3390,(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5378 u90 90) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6811,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R Z2506 u108 108),Z3789⟩,⟨⟨(R u14 Z453 14),Z5709,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u98 Z1756 98),(R Z7071 u16 16),(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u62 Z2780 62),(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z808 u78 78),(R Z5839 u117 117),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u7 Z1996 7),(R (R Z7440 u16 16) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3202 126),(R Z4793 u90 90)⟩,⟨⟨(R Z1101 u30 30),Z6406,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2265 u43 43),(R (R Z7693 u28 28) u108 108),(R Z2265 u43 43),(R Z2265 u43 43)⟩,Z3456,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5258,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1149 7),(R Z6694 u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7762 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3550⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1597 91),Z6864,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u98 Z2596 98),Z3874⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z5742,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1818,(R Z7163 u108 108),Z1818,Z1818⟩,(R u57 Z2938 57),(R Z4575 u117 117)⟩,⟨⟨Z887,(R Z5865 u117 117),Z887,Z887⟩,⟨Z2074,Z7500,Z2074,Z2074⟩,(R u126 Z3291 126),Z4883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5301,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1222,(R Z6750 u75 75),Z1222,Z1222⟩,⟨(R Z2423 u43 43),Z7835,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3642⟩,⟨⟨Z334,(R Z5649 u117 117),Z334,Z334⟩,⟨Z1651,(R Z6910 u75 75),Z1651,Z1651⟩,Z2658,Z4018⟩,⟨⟨(R u93 Z644 93),Z5773,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u98 Z1856 98),(R (R Z7244 u75 75) u108 108),(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4664 u56 56) u120 120)⟩,⟨⟨(R Z966 u84 84),(R Z6014 u108 108),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2126 121),(R Z7557 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5362 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u123 123),(R Z6788 u16 16),(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u123 123),(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u123 123)⟩,(R (R Z2477 u16 16) u64 64),Z3756⟩,⟨⟨(R u71 Z370 71),(R (R Z5690 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u98 Z1740 98),Z7019,(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2700,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z740 71),(R Z5819 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1951 98),Z7381,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3115,(R Z4751 u84 84)⟩,⟨⟨(R u93 Z1051 93),(R Z6226 u75 75),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R Z7623 u108 108),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,Z3427,(R Z5149 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5391 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6817,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u57 Z2515 57),Z3806⟩,⟨⟨Z481,(R Z5713 u117 117),Z481,Z481⟩,⟨(R u98 Z1760 98),(R (R Z7078 u16 16) u108 108),(R u98 Z1760 98),(R u98 Z1760 98)⟩,(R u62 Z2792 62),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),(R (R Z5844 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2013 71),(R (R Z7451 u16 16) u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3206 126),Z4839⟩,⟨⟨Z1110,(R Z6434 u108 108),Z1110,Z1110⟩,⟨Z2316,(R Z7714 u108 108),Z2316,Z2316⟩,Z3498,(R (R (R Z5191 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5267,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1165 71),(R Z6727 u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2365 62),Z7780,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3568⟩,⟨⟨(R u71 Z321 71),(R (R Z5629 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6870 u108 108),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2613,Z3878⟩,⟨⟨Z586,(R (R Z5750 u56 56) u120 120),Z586,Z586⟩,⟨Z1826,(R Z7169 u108 108),Z1826,Z1826⟩,(R u57 Z2942 57),(R (R Z4580 u56 56) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5870 u56 56) u117 117) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2080 u120 120),Z7515,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3303 126),(R (R Z4895 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1232 u120 120),(R Z6757 u75 75),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u107 Z2432 107),(R Z7844 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3651⟩,⟨⟨(R u7 Z340 7),Z5656,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1655,(R Z6944 u16 16),Z1655,Z1655⟩,Z2666,(R (R Z4039 u56 56) u120 120)⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z5777,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1871,(R (R Z7274 u75 75) u108 108),Z1871,Z1871⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨Z976,Z6058,Z976,Z976⟩,⟨Z2149,Z7566,Z2149,Z2149⟩,Z3359,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨Z161,(R Z5367 u90 90),Z161,Z161⟩,⟨(R u91 Z1430 91),Z6795,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2484,Z3762⟩,⟨⟨(R u1 Z398 1),Z5696,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u98 Z1746 98),(R Z7031 u108 108),(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R (R Z2717 u84 84) u120 120),Z4248⟩,⟨⟨Z791,(R (R Z5829 u56 56) u120 120),Z791,Z791⟩,⟨(R u98 Z1968 98),(R (R Z7407 u16 16) u108 108),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4768 u90 90)⟩,⟨⟨Z1077,(R Z6342 u16 16),Z1077,Z1077⟩,⟨Z2255,Z7632,Z2255,Z2255⟩,Z3434,(R Z5156 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5397 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1574 u27 27) u29 29),Z6832,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,(R u121 Z2542 121),Z3833⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5725,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u98 Z1764 98),Z7090,(R u98 Z1764 98),(R u98 Z1764 98)⟩,Z2825,(R (R Z4504 u56 56) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z5849 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2021 71),(R Z7458 u16 16),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R Z3210 u125 125) 126),Z4848⟩,⟨⟨Z1123,(R Z6494 u28 28),Z1123,Z1123⟩,⟨Z2328,Z7725,Z2328,Z2328⟩,Z3510,(R Z5200 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5275,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1172 71),Z6737,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2380 126),Z7822,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3613⟩,⟨⟨(R u71 Z326 71),Z5636,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1638,(R Z6878 u108 108),Z1638,Z1638⟩,Z2632,Z3882⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z5763,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1836,(R (R Z7195 u16 16) u75 75),Z1836,Z1836⟩,(R u57 Z2946 57),Z4623⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5954,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),Z7521,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319,(R (R Z4902 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5312,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u57 Z1245 57),Z6772,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2437,Z3710⟩,⟨⟨(R u71 Z362 71),Z5665,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u1 Z1672 1),Z6980,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2675,(R Z4138 u84 84)⟩,⟨⟨(R u7 Z716 7),Z5782,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1920 u117 117),(R Z7290 u75 75),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3020 57),(R (R (R Z4710 u56 56) u117 117) u120 120)⟩,⟨⟨Z983,(R Z6111 u16 16),Z983,Z983⟩,⟨(R Z2161 u34 34),(R (R Z7593 u28 28) u108 108),(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3378,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z182,(R Z5372 u90 90),Z182,Z182⟩,⟨(R u93 Z1481 93),Z6804,(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R Z2501 u108 108),Z3778⟩,⟨⟨(R (R Z436 u75 75) u89 89),(R (R (R Z5702 u56 56) u117 117) u120 120),(R (R Z436 u75 75) u89 89),(R (R Z436 u75 75) u89 89)⟩,⟨(R u98 Z1752 98),(R Z7051 u75 75),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2744,(R Z4286 u90 90)⟩,⟨⟨Z804,(R Z5834 u117 117),Z804,Z804⟩,⟨(R u7 Z1986 7),(R (R Z7419 u16 16) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z3191 62),Z4778⟩,⟨⟨Z1089,Z6359,Z1089,Z1089⟩,⟨Z2259,Z7671,Z2259,Z2259⟩,Z3451,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5405 u56 56) u90 90) u120 120),Z247,Z247⟩,⟨(R u91 Z1586 91),Z6838,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2560,Z3860⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z5730,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R Z1790 u43 43),(R Z7124 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R Z2872 u117 117) u120 120),(R (R Z4542 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),(R (R Z5854 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2041,(R Z7481 u16 16),Z2041,Z2041⟩,(R Z3233 u64 64),Z4862⟩,⟨⟨Z1127,Z6514,Z1127,Z1127⟩,⟨(R Z2344 u125 125),(R Z7749 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3521,(R (R (R Z5205 u56 56) u90 90) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21187 ok21187)
