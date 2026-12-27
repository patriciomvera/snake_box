import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s12081 : Store4 := (node (node (node (node (node (lf 155653) (lf 135254830104774) (lf 12214951990) (lf 1035940071595622476)) (node (lf 1812111379) (lf 15503777959) (lf 14630469656) (lf 138000118300714)) (node (lf 1351139264859242508) (lf 2023655) (lf 918834384642424876) (lf 14496366680)) (node (lf 44535120453641) (lf 3178833) (lf 15301640288) (lf 44535120453641))) (node (node (lf 1335435) (lf 52232909840411) (lf 100064886734902) (lf 1144039658134208608)) (node (lf 85232590957989897410068490) (lf 7315742797) (lf 100059182366760) (lf 1130525565414785092)) (node (lf 34638576050203) (lf 2089211) (lf 125351037239340) (lf 34638576050203)) (node (lf 981897982156300426) (lf 3424613) (lf 7527172402059630149686) (lf 981897982156300426))) (node (node (lf 1105927) (lf 14832804045) (lf 139647037456442) (lf 1130525561656688652)) (node (lf 2886000675) (lf 2023669) (lf 954863182198259752) (lf 882780299124572168)) (node (lf 46734412161093) (lf 3227913) (lf 14630469690) (lf 46734412161093)) (node (lf 5302214727) (lf 3506553) (lf 9371981917422762115126) (lf 5302214727))) (node (node (lf 221195) (lf 15504023779) (lf 9329000544) (lf 1130512368456482842)) (node (lf 100066766635142) (lf 958549) (lf 126450683084840) (lf 91270471270436)) (node (lf 125907840311429) (lf 3457321) (lf 13690994764) (lf 125907840311429)) (node (lf 1794259) (lf 9060171800) (lf 1144024264971386952) (lf 1794259)))) (node (node (node (lf 548899) (lf 53332287332377) (lf 14228185172) (lf 1026937269984690260)) (node (lf 14295408773) (lf 57731273498665) (lf 868376) (lf 1130525563669954602)) (node (lf 3959873587) (lf 13872496543863466164312) (lf 918844280247222316) (lf 108858631127110)) (node (lf 57729259970569) (lf 3473749) (lf 17046683744) (lf 57729259970569))) (node (node (lf 872488965) (lf 9224362949183415074970) (lf 981884783385329718) (lf 1117018059967381604)) (node (lf 1810587) (lf 7315497005) (lf 13422362664) (lf 138002265931850)) (node (lf 69823216705591) (lf 1711434936395595868) (lf 1144039658134208556) (lf 69823216705591)) (node (lf 44535388921869) (lf 3359083) (lf 7822338321638029361206) (lf 44535388921869))) (node (node (lf 581639) (lf 69825498701915) (lf 112159515033676) (lf 1130514567077117972)) (node (lf 15235063971) (lf 2023651) (lf 125351036928040) (lf 74773770665992)) (node (lf 117111478853827) (lf 3244303) (lf 16643981370) (lf 117111478853827)) (node (lf 14966972619) (lf 3375485) (lf 112157300195386) (lf 14966972619))) (node (node (lf 1269899) (lf 15504007331) (lf 327704) (lf 137999044902938)) (node (lf 57727112241189) (lf 8523817079) (lf 1144040757645852712) (lf 93469628776486)) (node (lf 1630279) (lf 3522871) (lf 119860995244116) (lf 1630279)) (node (lf 46734814781461) (lf 126452897726488) (lf 954875278302806092) (lf 46734814781461)))) (node (node (node (lf 1204357) (lf 66526963769417) (lf 15301959780) (lf 9371972926716181774420)) (node (lf 10256524826167014998022) (lf 66527500738633) (lf 109958276907032) (lf 2056296)) (node (lf 34638307581975) (lf 136905708437720) (lf 1026932871938015276) (lf 34638307581975)) (node (lf 119310502109321) (lf 3318163) (lf 139653278580836) (lf 119310502109321))) (node (node (lf 10000343173) (lf 6241869909) (lf 112159514787898) (lf 1130493675550572552)) (node (lf 120956615032972) (lf 17114652879) (lf 786472) (lf 138003608305758)) (node (lf 1597507) (lf 1720444884832141374) (lf 139646433312812) (lf 1597507)) (node (lf 120960038027460) (lf 3285391) (lf 954863183003811894) (lf 120960038027460))) (node (node (lf 22541666230281) (lf 139652943790286) (lf 981901276328181844) (lf 16844832790)) (node (lf 11074289796) (lf 2056403) (lf 954875276826345512) (lf 84666556301334)) (node (lf 125908377182403) (lf 3227927) (lf 13422559304) (lf 125908377182403)) (node (lf 1827023) (lf 3473789) (lf 125351037239354) (lf 1827023))) (node (node (lf 112159649513604) (lf 107598678076771388835266596) (lf 360472) (lf 134701181108260)) (node (lf 1400875) (lf 8523800631) (lf 14630469676) (lf 111062083518506)) (node (lf 12027736546106338197510) (lf 3309887) (lf 14227947604) (lf 12027736546106338197510)) (node (lf 9003002018649834406084) (lf 9328607272) (lf 1026932871938179148) (lf 9003002018649834406084)))) (node (node (node (lf 1204359) (lf 14564368585) (lf 16644104312) (lf 119853881753690)) (node (lf 50031738740763) (lf 13355992207901063921738) (lf 116555346771992) (lf 138003205521470)) (node (lf 16510279858) (lf 1040507) (lf 1144026463994478636) (lf 16510279858)) (node (lf 58829979607107) (lf 3490145) (lf 16643981418) (lf 58829979607107))) (node (node (lf 13221601413) (lf 6241820749) (lf 9328918586) (lf 1130488178260787212)) (node (lf 4228112407) (lf 974931) (lf 16643981352) (lf 9127460872)) (node (lf 14161584323) (lf 3252619) (lf 136351656640566) (lf 14161584323)) (node (lf 1695823) (lf 3408249) (lf 1026920777310273590) (lf 1695823))) (node (node (lf 9195012228) (lf 1859683) (lf 119856096346202) (lf 138003608223766)) (node (lf 56628540153895) (lf 1728691) (lf 116554675683368) (lf 122052099424278)) (node (lf 117111478853765) (lf 3244315) (lf 136352864600136) (lf 117111478853765)) (node (lf 1745107) (lf 3408255) (lf 8412670170690432434248) (lf 1745107))) (node (node (lf 13825556614) (lf 134155788124324) (lf 475160) (lf 1130514568285077542)) (node (lf 11476942986) (lf 2040055) (lf 16643981356) (lf 13288210502)) (node (lf 44535120453701) (lf 3260743) (lf 125358956118106) (lf 44535120453701)) (node (lf 14967054535) (lf 112159514787884) (lf 1144026463994642508) (lf 14967054535))))) (node (node (node (node (lf 286725) (lf 1777753) (lf 1105978) (lf 9371981929517390020684)) (node (lf 1812127763) (lf 1108012517094375590) (lf 786456) (lf 1130512369530224682)) (node (lf 3154468903) (lf 16577781943) (lf 1026920777309929516) (lf 891820483728162884)) (node (lf 57729259986953) (lf 3375445) (lf 15435874400) (lf 57729259986953))) (node (node (lf 1335443) (lf 104576584825608357357961290) (lf 918834388870463542) (lf 1144040757645852768)) (node (lf 119857170497674) (lf 7315742765) (lf 112155286667304) (lf 1130514570432561222)) (node (lf 11585104751532957909034) (lf 2056411) (lf 7114326060) (lf 11585104751532957909034)) (node (lf 981897982089117834) (lf 3457381) (lf 8043681236124437119030) (lf 981897982089117834))) (node (node (lf 73735) (lf 1810645) (lf 918844284475113544) (lf 1130496974890811412)) (node (lf 11208532131) (lf 2007267) (lf 100062001020968) (lf 882780300735184904)) (node (lf 55530505183301) (lf 3293449) (lf 786490) (lf 55530505183301)) (node (lf 6375989323) (lf 3539321) (lf 954873077803057210) (lf 6375989323))) (node (node (lf 352267) (lf 15369789635) (lf 136348770959456) (lf 1130514567479771162)) (node (lf 126455045701766) (lf 2040053) (lf 139646433230888) (lf 7453250307880231714852)) (node (lf 125908377182341) (lf 3195179) (lf 125358016593996) (lf 125908377182341)) (node (lf 1728707) (lf 116557292929048) (lf 9372062992111659581512) (lf 1728707)))) (node (node (node (lf 77978150488493595035746308) (lf 66526426865737) (lf 14630871130) (lf 1035944469373648980)) (node (lf 116558232961156) (lf 66527500755017) (lf 16643981336) (lf 138000118644778)) (node (lf 12282388643) (lf 1693419988264583272) (lf 954873077803057196) (lf 972888577166475338)) (node (lf 57730333810761) (lf 3490133) (lf 126459138850916) (lf 57730333810761))) (node (node (lf 1409359877) (lf 9224371956382669815962) (lf 981884783653765174) (lf 1144039658134257764)) (node (lf 10403094669) (lf 2089191) (lf 13690830888) (lf 1130525565817438282)) (node (lf 69823216705583) (lf 2056413) (lf 126450951569452) (lf 69823216705583)) (node (lf 51132458688581) (lf 3391851) (lf 918834385984782390) (lf 51132458688581))) (node (node (lf 1122439) (lf 12913288357382577569822) (lf 1117004867103031372) (lf 137998642053140)) (node (lf 11476983971) (lf 2023635) (lf 126450682773544) (lf 118756651761676)) (node (lf 125907571876035) (lf 3260687) (lf 17046683706) (lf 125907571876035)) (node (lf 1695947) (lf 3391869) (lf 116554675683386) (lf 1695947))) (node (node (lf 1400971) (lf 1876069) (lf 116553870016536) (lf 16443015204)) (node (lf 57727112241161) (lf 8121147495) (lf 13422362668) (lf 11140579366)) (node (lf 12027628456416746422278) (lf 3359035) (lf 14227865684) (lf 12027628456416746422278)) (node (lf 102762974726248130400632900) (lf 139647037456408) (lf 9371900864724097204300) (lf 102762974726248130400632900)))) (node (node (node (lf 1335429) (lf 53332287234073) (lf 15436144742) (lf 9371981933915436531796)) (node (lf 10256632915856606773254) (lf 66527500738601) (lf 1026932871938015256) (lf 138001997414462)) (node (lf 11437512784544503578662) (lf 16712122612) (lf 1035940071326973996) (lf 11437512784544503578662)) (node (lf 110514207752328) (lf 3375457) (lf 15435907174) (lf 110514207752328))) (node (node (lf 11074084997) (lf 6241869901) (lf 116557561364538) (lf 1130496974085505032)) (node (lf 2080595991) (lf 17047535822) (lf 15301640232) (lf 90169080578056)) (node (lf 5033746499) (lf 14093884496544902398014) (lf 109963377180726) (lf 5033746499)) (node (lf 112713499443340) (lf 3482023) (lf 8412670160794827784246) (lf 112713499443340))) (node (node (lf 79790579942186610048679940) (lf 12986944728738600517712) (lf 116557561462868) (lf 138001997414422)) (node (lf 15302172834) (lf 2056371) (lf 112156629106728) (lf 999883785980035094)) (node (lf 117111747322053) (lf 3277079) (lf 125357748158536) (lf 117111747322053)) (node (lf 53331750395977) (lf 3506557) (lf 1035953265466703930) (lf 53331750395977))) (node (node (lf 81605370723245044590002182) (lf 107598678076773038304034852) (lf 109955994976280) (lf 1130496976098770982)) (node (lf 58827831877675) (lf 7986798647) (lf 786476) (lf 118758665027626)) (node (lf 15503794375) (lf 3162439) (lf 136353669906516) (lf 15503794375)) (node (lf 9003002018649834406036) (lf 136348770959400) (lf 1035940071327137868) (lf 9003002018649834406036)))) (node (node (node (lf 1335431) (lf 16711885013) (lf 16644137080) (lf 1144034160576118874)) (node (lf 50031738707987) (lf 13355992207901063921706) (lf 1035953265466703896) (lf 138003608223806)) (node (lf 135252212596902) (lf 1007723) (lf 1035944469373550636) (lf 135252212596902)) (node (lf 99739700883462732043010058) (lf 3514795) (lf 17046683754) (lf 99739700883462732043010058))) (node (node (lf 11074183301) (lf 14832853205) (lf 126453166161978) (lf 137998105034764)) (node (lf 6375596055) (lf 1007715) (lf 17046683688) (lf 118756383326216)) (node (lf 15235326147) (lf 3318163) (lf 139650191573046) (lf 15235326147)) (node (lf 5436465227) (lf 3424633) (lf 1035927976699232310) (lf 5436465227))) (node (node (lf 109960357789828) (lf 6913040483) (lf 1117012563684425818) (lf 1130494776270176282)) (node (lf 88858040197222780681601030) (lf 9224480056518695862450) (lf 1035944469373550632) (lf 118757591285786)) (node (lf 125907571875973) (lf 3293467) (lf 139651399532616) (lf 125907571875973)) (node (lf 14698586323) (lf 139647037456395) (lf 8486457146985404858440) (lf 14698586323))) (node (node (lf 1140957193) (lf 1892455) (lf 13422362648) (lf 137999850012710)) (node (lf 11476942986) (lf 16712130743) (lf 17046683692) (lf 13288407110)) (node (lf 57729259987013) (lf 3195211) (lf 14630600794) (lf 57729259987013)) (node (lf 1108007568621060294) (lf 9329000492) (lf 8486529206778466173004) (lf 1108007568621060294))))) (node (node (node (node (lf 286739) (lf 53332287332425) (lf 13422878792) (lf 1144026463994724428)) (node (lf 10403094675) (lf 66527500755045) (lf 15301640216) (lf 1130514568553513002)) (node (lf 4228243499) (lf 2023607) (lf 100062672109612) (lf 891820485338775620)) (node (lf 57729796874309) (lf 3391829) (lf 868448) (lf 57729796874309))) (node (node (lf 1597603) (lf 9224371956933029675210) (lf 954863185621057590) (lf 1144050653250650208)) (node (lf 1269909) (lf 7315693645) (lf 125351036813352) (lf 138001997496390)) (node (lf 11585104751532957909018) (lf 1007725) (lf 125351439925292) (lf 11585104751532957909018)) (node (lf 1679437) (lf 3506533) (lf 900819987475267638) (lf 1679437))) (node (node (lf 188423) (lf 1810637) (lf 981896878281670732) (lf 137998641905684)) (node (lf 11476967587) (lf 2007251) (lf 100062672109608) (lf 891787498379329544)) (node (lf 55531042054213) (lf 3162383) (lf 15301640250) (lf 55531042054213)) (node (lf 6375989319) (lf 3187075) (lf 981894675969933370) (lf 6375989319))) (node (node (lf 614411) (lf 15369789603) (lf 1144040758250029158) (lf 137999044706330)) (node (lf 1035927981061849222) (lf 2007269) (lf 1144039658134208552) (lf 118758262374436)) (node (lf 7822338331541218279556) (lf 3457325) (lf 13691076684) (lf 7822338331541218279556)) (node (lf 1728659) (lf 116557561364504) (lf 8412670172889455689804) (lf 1728659)))) (node (node (node (lf 1106053) (lf 48933972287513) (lf 1106016) (lf 1144030862041153620)) (node (lf 30238650343447) (lf 66527500754985) (lf 17046683672) (lf 16845979722)) (node (lf 12282388627) (lf 1693419988264583256) (lf 954875276826345516) (lf 12282388627)) (node (lf 57729796874249) (lf 3440987) (lf 15301689444) (lf 57729796874249))) (node (node (lf 2483101701) (lf 1810525) (lf 100064887128118) (lf 1130480481410842632)) (node (lf 1220749) (lf 1892559) (lf 14227767336) (lf 138003608223824)) (node (lf 69823216705567) (lf 16779215068) (lf 1144040757645852716) (lf 69823216705567)) (node (lf 44535388872717) (lf 3441003) (lf 8412634131997808754742) (lf 44535388872717))) (node (node (lf 1368199) (lf 14967070927) (lf 1144026464867303500) (lf 137999044263958)) (node (lf 1351717) (lf 2023603) (lf 7114014760) (lf 9396092940)) (node (lf 117111747289283) (lf 3293455) (lf 116561655005256) (lf 117111747289283)) (node (lf 14966972615) (lf 3416479) (lf 1026937269984591930) (lf 14966972615))) (node (node (lf 1663115) (lf 107598678076773038304280644) (lf 6442778648) (lf 1130514568150859812)) (node (lf 57727112224777) (lf 8121147447) (lf 13690830892) (lf 118758396592166)) (node (lf 98531217785703672605851654) (lf 3391803) (lf 125358553464916) (lf 98531217785703672605851654)) (node (lf 102762974726248130400518164) (lf 1105960) (lf 8412697194487219961932) (lf 102762974726248130400518164)))) (node (node (node (lf 1597573) (lf 66526963769369) (lf 1106026) (lf 9372062998708729348180)) (node (lf 13745439023113) (lf 57731139051561) (lf 1035940071326973976) (lf 138002265882686)) (node (lf 11437512784544503578646) (lf 136905708437720) (lf 112157300195372) (lf 11437512784544503578646)) (node (lf 1663051) (lf 3408225) (lf 136354877866086) (lf 1663051))) (node (node (lf 13221568645) (lf 6510321749) (lf 119855827861562) (lf 16845438984)) (node (lf 4228112411) (lf 1007735) (lf 15435874344) (lf 91268592222216)) (node (lf 13356277955) (lf 140204511772894) (lf 125356540198966) (lf 13356277955)) (node (lf 120960038027404) (lf 3252619) (lf 8486457137089800208438) (lf 120960038027404))) (node (node (lf 79791760533807327459983364) (lf 1585320401457348696) (lf 116557561544788) (lf 138002265882646)) (node (lf 15302172804) (lf 1859795) (lf 1026932871938015272) (lf 14496235542)) (node (lf 125907840344261) (lf 3293463) (lf 126457259802696) (lf 125907840344261)) (node (lf 12396576851988690042896) (lf 3359103) (lf 1144040757645852730) (lf 12396576851988690042896))) (node (node (lf 1695883) (lf 134155788370116) (lf 116553870049304) (lf 137999849865254)) (node (lf 90068884532267569981440010) (lf 17114800375) (lf 15301640236) (lf 11409358890)) (node (lf 8486430125394151096454) (lf 3211591) (lf 139652204838996) (lf 8486430125394151096454)) (node (lf 9003002017000365523092) (lf 1138732) (lf 112157300359244) (lf 9003002017000365523092)))) (node (node (node (lf 1597575) (lf 16711885001) (lf 17046757502) (lf 1035953265466703968)) (node (lf 10404224882845061103626) (lf 109412288167125515646877738) (lf 1144040757645852696) (lf 16845176894)) (node (lf 16510279846) (lf 1007707) (lf 116555346772012) (lf 16510279846)) (node (lf 120410416455883) (lf 3375461) (lf 139654620758136) (lf 120410416455883))) (node (node (lf 13221666949) (lf 14832853197) (lf 9329000506) (lf 1130512367516958732)) (node (lf 6375858207) (lf 1007699) (lf 100059450884136) (lf 9127657480)) (node (lf 13624729795) (lf 3547567) (lf 13422362682) (lf 13624729795)) (node (lf 5436465223) (lf 3449251) (lf 1026920777712959542) (lf 5436465223))) (node (node (lf 109960357789828) (lf 7181475939) (lf 1144034161180262490) (lf 1130496975293464602)) (node (lf 88859811084653856798556166) (lf 991349) (lf 1144030862041055272) (lf 10335617050)) (node (lf 125908377247941) (lf 3227943) (lf 116561923440716) (lf 125908377247941)) (node (lf 14295916739) (lf 1138712) (lf 954873079279550536) (lf 14295916739))) (node (node (lf 5435957257) (lf 57731273252903) (lf 13690830872) (lf 1130525563401519142)) (node (lf 24741897609229) (lf 2089207) (lf 100059450884140) (lf 13556842570)) (node (lf 40136939708425) (lf 3440973) (lf 136354072559706) (lf 40136939708425)) (node (lf 135254830153938) (lf 136348770959404) (lf 1026932872340865100) (lf 135254830153938))))) (node (node (node (node (lf 548883) (lf 66526963769429) (lf 13691347020) (lf 8412697198885266473044)) (node (lf 14295408787) (lf 57731273498697) (lf 15435874328) (lf 138000118448170)) (node (lf 4228243495) (lf 2039929) (lf 7114014764) (lf 107759119499332)) (node (lf 44535120437257) (lf 3424597) (lf 16643981408) (lf 44535120437257))) (node (node (lf 7158066364012550996100) (lf 9224371956933029675162) (lf 954863185889493046) (lf 9371981942711529554020)) (node (lf 1269901) (lf 7315693613) (lf 126450682658856) (lf 1130525565549002822)) (node (lf 34638576148527) (lf 893021) (lf 1117018059967332396) (lf 34638576148527)) (node (lf 44535388921925) (lf 3457383) (lf 8412616117599299239990) (lf 44535388921925))) (node (node (lf 319495) (lf 1826911) (lf 112159514951756) (lf 1130512368053829652)) (node (lf 12013838499) (lf 2056439) (lf 1144014369366392872) (lf 891787499989942280)) (node (lf 55531042086981) (lf 3211535) (lf 868410) (lf 55531042086981)) (node (lf 13893198023) (lf 3219847) (lf 109958276907066) (lf 13893198023))) (node (node (lf 1155211) (lf 15504007363) (lf 136348770959466) (lf 1130525562596212762)) (node (lf 22542605918217) (lf 2007253) (lf 126450951569448) (lf 11006705700)) (node (lf 8412634141899923931268) (lf 3359031) (lf 139651667968076) (lf 8412634141899923931268)) (node (lf 1744981) (lf 119855827861528) (lf 8486457149184428113996) (lf 1744981)))) (node (node (node (lf 1138821) (lf 66526426865689) (lf 1138784) (lf 1026937270387376212)) (node (lf 84022336846697872777953286) (lf 57731273269289) (lf 109957605818392) (lf 2007144)) (node (lf 1499191) (lf 1693419988130267224) (lf 112156629106732) (lf 1499191)) (node (lf 110514274869385) (lf 3277151) (lf 136354743648356) (lf 110514274869385))) (node (node (lf 9463472261) (lf 6510321755) (lf 109960491499578) (lf 1130488177992351752)) (node (lf 1810581) (lf 2089167) (lf 14630469672) (lf 16845176912)) (node (lf 11732412989545260630046) (lf 1720444884832141406) (lf 136347495776300) (lf 11732412989545260630046)) (node (lf 100344827939109294114947140) (lf 3457387) (lf 918834386655871030) (lf 100344827939109294114947140))) (node (node (lf 1630343) (lf 17114587355) (lf 981901276059746388) (lf 138000118136854)) (node (lf 55528357437477) (lf 2056419) (lf 954873077803057192) (lf 118757188632596)) (node (lf 125907840311491) (lf 3162391) (lf 119860189937736) (lf 125907840311491)) (node (lf 1695943) (lf 3441021) (lf 1026940568519524410) (lf 1695943))) (node (node (lf 13758472325) (lf 107598678076773038304280612) (lf 125351036780568) (lf 1130525563267301412)) (node (lf 1333122667058085896) (lf 8523800679) (lf 14227767340) (lf 11140923430)) (node (lf 12027736546106405347334) (lf 3473723) (lf 126458065109076) (lf 12027736546106405347334)) (node (lf 119311307415701) (lf 1138728) (lf 981896876067078220) (lf 119311307415701)))) (node (node (node (lf 1138823) (lf 66526426767385) (lf 1138794) (lf 1026940568519573594)) (node (lf 1269787) (lf 66527500509225) (lf 1035944469373550616) (lf 16844980286)) (node (lf 12282380454) (lf 2056315) (lf 1117004865827602476) (lf 12282380454)) (node (lf 58829979623499) (lf 3440993) (lf 139653412798566) (lf 58829979623499))) (node (node (lf 11074117765) (lf 6510321741) (lf 119856096297018) (lf 1130522262853320712)) (node (lf 6375596059) (lf 974947) (lf 868392) (lf 108860778528776)) (node (lf 13624713411) (lf 3195139) (lf 12214681654) (lf 13624713411)) (node (lf 120960037978252) (lf 3375481) (lf 981884781439172662) (lf 120960037978252))) (node (node (lf 79791760605864921497911300) (lf 1585320401323098192) (lf 1117009265149542484) (lf 16844980246)) (node (lf 30239724216359) (lf 1859763) (lf 1035940071326973992) (lf 851990)) (node (lf 125908377215173) (lf 3195163) (lf 13422641224) (lf 125908377215173)) (node (lf 6107603027) (lf 3383707) (lf 136347495776314) (lf 6107603027))) (node (node (lf 1695879) (lf 134155788370084) (lf 12214255640) (lf 1130512369261789222)) (node (lf 1400970) (lf 16712130791) (lf 868396) (lf 14496235582)) (node (lf 1646665) (lf 3227975) (lf 14630518874) (lf 1646665)) (node (lf 9003002018649834291348) (lf 9328607276) (lf 1117004865827766348) (lf 9003002018649834291348)))) (node (node (node (lf 1204363) (lf 136354006204616) (lf 17046790270) (lf 125351439925344)) (node (lf 10404369013426501148682) (lf 7315742821) (lf 360488) (lf 1130512371275055172)) (node (lf 135252212596902) (lf 1007675) (lf 119853881704492) (lf 135252212596902)) (node (lf 927853687049044106) (lf 3391845) (lf 1026920777309962294) (lf 927853687049044106))) (node (node (lf 13221798021) (lf 1810651) (lf 136348770959418) (lf 137998105182220)) (node (lf 1335331) (lf 811091) (lf 918834384642424872) (lf 7305793433487435923464)) (node (lf 1613893) (lf 3178761) (lf 13690830906) (lf 1613893)) (node (lf 6376005711) (lf 3473785) (lf 9371972910223507357750) (lf 6376005711))) (node (node (lf 13422895238) (lf 7181492323) (lf 1144034161448697946) (lf 137999044558874)) (node (lf 127005875298467) (lf 958565) (lf 125351037239336) (lf 999883785980330010)) (node (lf 117111747289221) (lf 3309863) (lf 119860458373196) (lf 117111747289221)) (node (lf 14295916691) (lf 100064618266648) (lf 9371900862525073948744) (lf 14295916691))) (node (node (lf 1204243) (lf 13208400238713586335782) (lf 14227767320) (lf 137999850209318)) (node (lf 1351139264859291684) (lf 17114783927) (lf 900819985864507436) (lf 852048)) (node (lf 57729796874311) (lf 3457357) (lf 139652607492186) (lf 57729796874311)) (node (lf 135254427451590) (lf 12214919222) (lf 9371972922318135263308) (lf 135254427451590))))))
set_option maxRecDepth 524288 in
private def p12081 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18402181cb039e1aa433d86a50266041c0398349076a0ddc0b880d584fa1aba004c1310011031603681a081430c8c140804f0e52070c0628121086d002603080a10012014c06a869b0cea02dc19082b3019609ec34e8681031a040c0014053864606fc0dd805281ab002400b832306420a04159804f04f6032c06a867f0ce6063409081730b89035605a801700c20c8c0838003031a1a2c02bc121086e01e2001c00301d61a42001c04300e60d141e2833f00ae000c06a4009814200240e78692801302840218017016a06e403a80610396073c3518677020e01cc1a383c706ae0d8c1bd81a70336002407b8682834f01d40d281a703521a7c3a3863c814305a414080a10d3619d405b81bd002e018402181cb0d2a04cc1ac80f504fa1a721acc37506ee0f1c1da837b0692066c03981a9020618ec1ad86808143072c05a8075030206f40308043014201cc082810701ee19ca050c043068e0d241e383b506ae0ddc0b58007816a005c030800702660284090835886bb0c8c0d1c06d03450d060268078867318fc1ad868685030b3c163832106bd0886191832104a105be0218321056609ec0b786ae839b0b3c163832103a20d7a0e1c1cd00f1005e00b813186460c843a7400182220002062c32103a202d403082cf058e0acc141804f00f201ac34286730d0e193c08381bb010602fe0888338802f0c8c00b80bf00da1ca40e581a103461a9c0d28131026e1a840be86ad037a01f419082b304f6075439080fa817f005c35680c501961a2439e80170d5602fc34d416f81d6035207ac1bb008604cc07a40bf86420acc13d81bb00fa0184021810500e60d1c1a483c7076a0d5c1b1837706ba002407d86a7000a19f405f86b081f7010c07ac18102d9032e03580f6818b005c35586ad0d36005c0e786a7030201d40dd807d00c2010c05a80c50d1204140398345078a0e040ea81a5034e06a435087470c81031602180cb01f619f40628107068219ba016c3c50702075200bc323005a005c04cc06d01e9005e00b8280805b0b1c16881cf0401005e1918017003b01b40e14017803a041411080b7002e0184021834f0d52020c03e81bf0755007611080b700c20c8c016809900da072c00e81a2817f03ac3a2409b837e010c0c0816e8133088405b8061005a1cec1b88748805b1aa434281bf00d6032c07d8359017e031433640178132026c00b802d0d35005e00b806d0646070e0e580f58346007403c40178502088419181210386006c00b801d00ee03ec07a402d80c20484344806b01961cec07d867d0d5602fc06281070cde039c01686ad00860c8403e81bb01aa01cc13d834705660f1c0e783370e9a1a9a0e1c221013201840908391038601ac06580fb017e0314336873b80d603ec01283230396068a336c04306421a8c35486790cda073c03e81bf020e039c159827b01a90e46090809906e30714110806106b201b40e5807886b3010c34286a900d6032c03e835886bf0a0c159435981f6060433c80c5020e19b41a0c07301ce00b41a4834100ad0d5600286a4869f1964110865486870c8c349869b0e520a06110869483871d2411086888123025404840f583461a12002c321000900260828121000e0024050819901e9037639d865d0182035206dc1c30d51014e02986aa81ab035406e400585020aca000c04300020e441af80db000a000c1a7400180860d0c1aa8000813b020c05980630242044404e87590e7e0d6207cc0c501f104be05a8061025d0d6e03380f6825f04bc04e837107220d6a1d5c073075602723adc06b019503e603580f88eb3020c0474739809a1ce23a8c2dd0ea10db61e6836c862f0c5c16982c70231032e06580fa8eaf0c2c3aac32907720f341e5436187660d823a9c2c705a2080218bc5370a8e0c5c19081290b350e5e1cb8254862f151c18b85368ea30ba418543178ea20c5c3aa83330ea60f623aac3230af609242c24753879a0db439947518642166a1ddc3bd07750e161e6838481570a1438d4029805200ac31d80ab0c891cce084812902490f561eb83d50e651d3e0e882508e9b04cc005474b818603423a4c3230d0a1ca43414341876a0d0219cc04506710dae1eb836a806300c402d4747807201c23a2c0c101b91d0e09981708e83008c07d40538e521a9a000c0530002023a39fc3b506a10ce6039834906720d44049473d816602dc32c473b80c2018c32e4727809601621d5c357078e0d1a1a7c08f00a60d3c1e2833e869b01b4393433b879a0eaa06ac35f00e60cec1a640d381a6004c06a47398186038200ac0150e6f009406843c987920ca21b4c2e702a609040f8433d867a0da218ac2e704360c5239ac2eb05160c22399c2e90e551cc618283108e5f031c013433385e20cca1b3c3d706cd1cb61298385079a0e52395c31906650c3616e830c870f0ef41c3431185c60c42161c2cf05861c721cbc3bb077a0e5a13ac2e504e91ca603681c7027a068a02dc04b00b50d4e1d8835281930ca41d083bd079d031e06380c905b51c9e0e481a28e4b0be4188472383a201e2390c373078a0e0238fc2ed042a0c32162c2d1058a1c76122832c8e370b74185826f0e330ee41cfc3cd073d1c5e07f871586520d941d983d08e270edc388c3d707a91c3e16e829704220c3a386c2dd05da0c320efc1dd03be009a184c2dd0611) (ReplayFast.packedGroup 6 0xb7418483b9073e029c15d80f684df0a8c07983c906d6048a136c0c3010909461ea83b6849b1c640b440bf81e202fa0e3c03f004d04f60e3813c84570364375422984b603da113c2fb00ad08960ed805c84470b8c196413d827a0192110c0f50759087607280be83f30c1410041f783b201f20fac24700ed07ce0ab827483e30ba418641ed811201620f5c26504c6009a0eac0e3014507363aa830881771d5418640b9871a0eec18640b78022034205ac0b5016602da05ac0b50da202ec36f40b5817202d405e86d2816f02dc05a86d8838b09340f080728387076402e41bd845e02820ddc219037307641b441a7804a059a0d0c0330e4d067e0aa827482770324049413982aa0b0c13a411d827604e416d4117817e03c41294083822e0b3408e4045810601120cdc2e30e49066618f873283170c64199417586360a720b8c31b053505be18d829882db0c74111409385be09c2024c04902d90116022809282d70b840f6416985ba0c2a098c319065d048e18f8122824b0c7c092412d85ba0c3a095c2e103d5044618c833082070b7c13940fb85be09b207bc2df04dd0066171801881eb0ef41d040a7879a029a078c39b073103961cd838a81c70ecc1d740e187660e9a06ec3b306fd036e1d983a281ab0f5c1d440c187620e3a05fc3d30651029e1e5832881470f4419440a1879e0ca204fc2f9062901c60338070813b0b9413b409b809a0382048c06d033d023e02680e4810b0134071407f86420cd203ec2e703e501de191822680eb0c8c114407386460892032c04f02e9017e025805e80c70b9413c406185ce07da02ec2e703e1016617381f480af0b8c1894055864608aa029c2f70621000e0018636808f000c3194043800618c2016c0030c5900a61d98364803308743924005800a0c8c03480a30022006402c802a800b0014015804d05a60b1c014801302320382015c0030c6900a60268058802f05cc0ff400b809600cc02e4009869601ca003c0470139001606582d3058e047c001832b00160c5c32f86630c5e196c32686650096044400281cf00f2019c003800880170cac190800b000a013c0b481cf0566005c0e1806703f205cc0da80290d2a1a5c34e863b0d3206a40c5844280530c8c0908437087a10c40cb868c802f0b4c163811f06560c8c03c8067036a005c34a83430d2e036c31d4017864604842108437087a10c41a78197022219e2005c2d3058e047c001832b064618cc34086850ce6193c0258111000a073c03c8067085a10ac003c1b5032e108a002c2c705a207341004003800e0c8c05080050142000c003800906820284016400986560c8c034806700da18e40da80db0cc5000e01580070646000c32f869700d2028c00c8079000e194432f832300d2028c0428645012a00a418b80430372072c0e7869500121a4a001c02b000e0c8c0058003000b199403480a3003201e2001c02b0016001c00b8003000a1984034834080070c84015800b056609ec001810501e2001c18b804306560c8c140872900a601a4033865b0cc619a40da81bb032e03ac218844d025a0372029c02b001600b6140804f00f1005e190802b00160acc13d8003020a018c0038043064606f40c08221005a01cc00b834506920f141da838106ee026c0ea86670d56069403481a08057001c03d807d0c7e029c332400b800e074401681cf039606e403b8075000604140318043064601cc1a483b506a2002c029802b0cca028c32b807f010a02443254053800e010c19186610146194c011807f010a191c04a808f021e0382015c00700860c8c00b86630146195403f808501221922005c00300c604140e8802d0372010c0398347078e0cdc0e781cb00ea002c029867b01aa1aa2005c063000e0c5c02183230cc219dc35180a30182066403f8085001600ac3234053800e074401681cb037201d419180170cc619e4051865500fe02fa001c00701ea000c3ad86870cba014c0348341000e1974327832300d2028c0428643012a00ac18b80430396073c0308057001306640c0800900a9000e07a80070642027c14082b3009e05a413d80cb0e921a1c32e86730d1601940dd8069020e06340e1802d0005027e07a8075039607440e7809f00ae0184016810701a903d603d807d0671035603281b9008601cc1a483b506ee005c06a874280af001c191866100ae1a0a04fc0070646196c02b867280c3001c19186630d0a015e3a080a2802f001c18b8197002d00b605c80bd0cb1005e0328181008601cc0168344800f001c03e807b002e0c8c34b863f067204840338435014201e2004c33f078a0dcc0b540078012001c0dc805306aa014c0dc81c506460c8412886ac80a706e41918321037a09440294007800e015c05a869680af001c004875b002e010c0308697013e1a1a003c007016a02cc3284007800e0284004875b009a005c19180050d26015c341400781420024026801706560c8c003807900ce01b431d81b50d2a036e0d48444800f00240508321056609ec026801700c2010c191807900da10dc22f8007025601ca04fc121020a01cc1a383c706ae027a050c1cf03a21d4a003c349076a0ddc1a383c706ae03d407d80070d29002600486970012005c07b81b9014206e419182810e52036c35640f7816a018400480f7019619ec3438107018205ba07bc0b50012)) (q (ReplayFast.packedGroup 6 0x109e085842687cb07841f241b7836e0f5a213c10d004d0ae6174842683130ba40c4412b857204aa16dc265013905960b282630139079611a82370bd5037615080dc83bf0c140f2810d05b501f612181df004e021c03e43f1851612a2105c43f04160fc221fc5e30c2a0814312420b8416081c2f043e5847e01ca10bc1690ea20f920dbc1b70416083c23941b78a16085c23a416f82de082c107849082df177410b8498815b02b40db412f84ba05ba081c143052a040a040c081025d0d3e11985f484cf099c1a7443d82a606c221dc20f08d90eae12e829f075509461748250887308640fb43ab85260eaa21bc2a7053e14ba1a2c0db068910ce14984c0861f0c3c0964431850a0a4c270430f8e320c3a217c21b03ed10b612e8170885708d41178606874b08d4117856884fb028c12e827c84ff036413f438d840a0e921c5c38b071907b616f81ec884f0c343898110841b08342a8436f85ba0dba0f1c1e305b5108e0ca813f036110860a081d3040a1cb40c6441181fe09d2202c03f0e6e0592200c245044504060668100871308dc11a855c8123072404840dd83ae065c102814103a604ac0d780dd07110ff61fe82a9054214121fec5af054614021e7c3cf05520a8428e43cf8bd20a8c286438f871e0f3c27b40b9832e02e21e3c31b078d0fee1fd82a10546143a1fdc5f50552148a1f9c3f305160a3426743f7840e082c107848e87e7176c14b84da86e71ca40fd406f848a01bc1b943f18c1a08442ef43e585d6165a1adc35b07af15642c382050ae50d6e1eb835b042215321ebc551041615aa1eac2e905da0bac2e043d3863a0c6c2bd43d185ba0d921e7c2a90ac90f3611b822f0abd0f2e18e831b0b6d0f261e482a1054614621e4c53105521812063c0c701a10f1e18c831d0c350f1617581cc878708dc11785ee866b0a9c19a43bd846e08bc2f643b58436014a134c30304d20b6a1d9c561046615da1d8c2dd0175073616e81cc872f0e5c1864167852612fa01ec03d02cd0ebe15180a6849b0a7c126830a875b0a9c05343a5828a0c2c00fc01f07490bbe17781308757033c38d43a9846208d42bb43a7840e16e2055c25b05d602aa1d1c29f054613d21d0c2070b050e6e06784ac84e70b8413941fd860a07f210ec2eb04390e6605180e307210e2e14f838a8723097c0b7438f85460a84276438d871a0a9c1528514871b149415485fc87170a8c1508510862f0a1418b421d850a05a20b5c21d02d50e0614984b68397072c15941ed8636097414f80f7819203da0a5c24102be07b205cc2e9040e02e40a5437f82aa05b21b8c31906e1052e0eb814a86f7079416d42c185820cb2128c25106190dde0aa819286eb0b74170857286e705840db4371814e0ee43a8429d8632029c1dc829c820f041c202436f86320ba405d43658eaa04b21b1c2e905da14ea1afc31f0636151a1adc205040e15621acc3190636166a19ac285066905ee0c1817a86af0b7438f432985520ca2058c31f0161070e10c81c284530a2406782a704510d5616c811a86a306040c3407783b601da1a7c269004d0d2e15280fa866b0bac12d833502d10d261218058831b08c40eb812a831304c4389830c830f06340c381890e110636381818d0e0906160c286c482f705fc0bd4347848a01621a2c3bf02590d0e12081c282f705ec360433f84ba0a7c07b4107867e041a1a0c26101390cde16a82c903fd041e02583370d710006083800082fb05f4383433f866e0cfc0c186fe867f013c37c4337809e012c19b86b7031a1bea19ec2e506590ce61748130866f06040bf804b0d79040e153810285eb013c0ec81fe838b0c8c17180b3847e0cb202bc2f500ad020e0268082805f00bc02d4065839e0192022c0b30089067611e819d03890cd61dc839f01f50c5e17583088617097407d42f785fe01fa09ec1e100e604f4100429d85d20c220f4c2bf03d2024a0b6c26104e9052e117824902d903fe0a5815b004d022e1308173050501ae17b8056802f01ac198843f05ba10841fb831707e210e400b808b0772029c058c31b0879022e11a822f08660a7421b406b81620c2c036806b06620ff407f829d08b60cac225808b08cd0cae120832a81ff03fc199c06d00ce06d2169c109025209ba07fc0b106620ff4197845708c60c7c03582d307e6119c07983330dea03fc07486e8866708d417087148207033c081433185f2015a169c0210135039611f8276817f02fc12a40b186160fd416982fb00da01ac0078245047e111c22c8461011703cc0cb86f0803f0394095400f80ce007c0078069011602c2169c3f506160b4c17dc24306550b4e20082d3045a08d4117827708a10b4e18f82fb040e0b4a17dc2fb05461152169c2dd063e01b4033870d0772029c15482d3036b09140da432f85520b4a195c2e706590ca615083fa802f0bb4386870f02d2080c103842f051a10cc21d81d90602005a18bc2a308790c561f780cf08210c4e036806703690c3e12e80f6861701b400242fb85ba0f9421384530eaa1c7a169c2a308910a76036806904760a72166c23701410b0e0cb86e2853b076c03a429b801e0084068429981c60dba140c0a301b603ea13ec0e302e107560ea817080ab01b403481e1049e0152137c31f04dd04561768115061a09e619e83c284ef01b403481e100e909ce10e812a84e3) (ReplayFast.packedGroup 6 0xba40e482470492006c02684288037091c0234009881a08d420c8215001a0bb438681c907720efc1db83c1070a0d841b380f104ae006c220810901ae012c02080088097023405e81148083013c025818d027e064a004c3db037e091c027804108ba092c0f080c104020024180805101b2119200dc40d048e013c124801b025210d4026c1e1036e080200dc40d0832085415c400d88321034041800d07c6109410a870d078203c417e816f089e08bc12a824700fd00362068207046a013402581b7001a03a4096807f04160f02006c00d0036034206bc10901ae049c089417d809e080418083e103820fa2080c2190201011e027804d008e07e2058c0b10d9205f438440b186a202c4363420984ca030c04e41ff844204ba01cc61f01e61742013c30503fe0cdc16882d90072009a102c4bb03ef033c27d41c58e4601fa0d6c4370a4e0a8c31441898492037a0bfc18902fe08342b5418988f6120c102847e82ff084c104854c82b3086c04a412b8256155414b84b482570a341f8410b89920a7c2664101836e0bd2058c17f016103be11a838c81bf08d421040dd8462037202ec10b04d100ee01d872e808f0b2c1aa402980520ccc2c280ef00ba1664023859b049215ec191823f09ee0cf42c6859b05ba0a9c1c0829c80bb00a412382f900fe16142cd8249038900a601485990912089c29b80470b360bc40c44047882a105c057402981de0d7c27b833305ba00a42ab80470b1a0a9c05b829107720a7439a83110b35011e2ab830706be000419c82ab05160f142c9402981de011c2b882dd06be13dc19980290aca04e42c684b7054e0a4c1b240298b0a0b7427b82a90616028c05383bb070e00a41ca8253025604fc0a381ad0b1a040403140478b0a0b741af8415082e0764121821906d201740fb81b3091215941c7814902b2021c2c6830b00fa0eec1ab83170a6e164c06f817304ce011a077c58501de155c00c82870b310ce627b838f054e0914082858c8387090c0e140ef8b0a084c24440d9851a0364077428b85160c4615585928313166c2c283110b3208540c443338b0a08d4117857102b615ea188c2f9044e0c4429b8203043615c42c2823504aa0e4c388872b0252151a143c2150911032616e8370818f0b7c143825b054a032406341c5838a15ea185c2cd0b090c0e16f82e10bb10bce120805c81670c8c05942af85da0a6616e875684a308540f8410d85ae0434085841084530554031412b82560c3207dc0a1057603ea091c1710532048a0e6c207039907d6120822283cb057c1a341c785761c6a0dac3a103c90476026811c812b076404a4199859207ca099c0f3026506060cc8129012e07d412841798b720a4c261411d818604740e340ed854e0a9428c40eb841e085430440e781d21b9c37780e70d7903a607680eb01d21aca076c6e101da1ad2072c2a9014d02fe11484a8816306040bc86c2803b039415782dd003a0ccc0da80b1002e103c1ee840b042a02fc123824905ee107a0dac1b5088e08bc22241b5846608dc22c401d80da019c0da832f065200720d9c1570385061e036806702aa06ca0c1c183030d0abe00b822708350a3e121810485070f0c1a7861884ff163c25c80cf09f109e62588581019e13ca0f2c60b042a125a0d3c2f304fd0576067833e8027004c0d340958482057402e4027812a009a0e0c12905da0a340e082790ea1070606c81e482b70b9c191823b065904de124833880e301c409b8004826704a40848122818f050c1a540338066031a024c13303820122039c19500e504960848124803b128c00e8517051a0a4c14b85130a2214240b9830104c205b40ad8340803b128c04f80190039056e0ad874b05050076284828f052a144c00e851084e30b7c13882b7056a03da13ec2eb026108ae2e881290b7108961a68372843f0b7c13e4077847601da105c0f1048e09520fdc237014d0796084811283c7090c19641c9846a081c1cb41b785fa0c04182804d07fe10742098403025208ac1f6416f85fa013c0f0824f040105ae16b811e82cb055c0b6412f853e04ba0a8c29f08590486120843c820b0c8419e40fd853e0c2a07cc23b044902de16f83ac816b0b840b540af855e01e2054c249031500d601a805a813301a40368074812b109c1bd4081879a0eca03dc26302a209d2023c303050500e618281e2805f0aa415185c8805b079430682390bf100760b6840506810006000800785ca090c1968323003a0012000c2e500020cb410f8323058e0b440028729013207240fd40018002068405480af048a08fc11683c7000e06dc1eb83f7005e00b2003c0f9043e001c08786db0de61b3c04086f6800f1ce435d86db0dda1bcc36786f70daa0254003402f85ba03340b783cf01e61c5a016c0390b95008e01180b6800300bc1728001065a087c02f8003005a010c0db80fd0196011a000c0a9015e08b4017834106ea000410583d7036e05bc151837107ee0fca000c05f043e0d0404e8265010a0acc0e880b50e021b5437286bb0dda1b2c36786f7012a03b403d80008073081c21f403785ba0a72017c037005e090c0824037806e0484122806300720592090c02f020900de0178105048a00da082c2e500560cb2038c35d000900de01b807081030414090808088870c040ff443f8422170a1bdc30506f502ee16e83d50175))) (q (q (ReplayFast.packedGroup 6 0x3cc29f81970a81036600d810102ce057407680150976159c0fb8589046e036407b829882bb04040b38179054e00543a883b906320b740b1801502b905e600a875107760c6416e84ed054a0b34279415d8ea20ee41cf815d0051059e00d85910202005400d81828203004400d82dd0202059c25d83190ea2058c1dc41018036062c08084fb0b1206141dc8567046e02f42a541018036062c174817d09da006c0c5817905d20c6408084f2831716440c1c56305d20c640c182a9020216020c1c521046e060a0c2c36302d1060e1c580c882c7058c258417d875600a20bcc2a7054a13b20b3c17902cd05ae1af83d080370d0400d408785aa021c1a4401b80360c1416d808502d602720b1c1fb0955006e183801b02fa0b9405983cb0682058c00883fd023105f60be8307003505f61768011071e05f20c0c323067905f61af816f053105ee15081188037090c00d810482f30a9415384a282cf129415484d482a30704280414d85fe047a09ec3210659020e041833e82330f4408c829882770b7c09d4137863e0c6c2eb410b85d6126a076c0ed021503de15b80f682330bac1768118825f08d42e8410b8bfe0aa429440db855e042a05ac0a3016a09cc06d81e8824b0cbc19483f881ef0b7c07b412183fe0cfa058c1250161044e1cf833b01fa108c097410b874e16ca075c16907720eec1cf80ea820f097c0d34101846e0a6207fc4ef046a13ca074c2a101d103ee23f82070905021e044808700a1036615a80d881e3098c08940ef86360752075c2df01f503a611a81cc81b30c940e340d7853e03ba06ac011053102ee30882350c4102a62d982350b7101de04d808a8067160c11a856e805b08ec0d9401b82ae018a008c101003600cc00880a900ee0f24016835901aa005408580ba8023007412181f302ae004416a80e900a1034615186008153035409e807701aa03440a64077806604e400d403381aa03ac00d80330152080c0dc838b01aa035c03b8581042a08dc249407780ee160206bc28501ae160c10a82370929035e18c82dd014e0ee42c18251090d02a601980d50036048406b838b01b202a4094810901e203fc11b836e81e30b74142829301e2129c13784e681af00541ea838b0632059c1d840a98152132414284ca81530a4c14685d28067035406c80d70152041c159819d085600ca054c0a9026d04ae00a85bf050a170203bc2dd07160c6405383b900ed04860e58120823316ec10385b48217054410381188067006c06a8033025603ac085836e82cf00540b3823702f105be1c4856b047215820b1c1630b5608e42d84163846e08d42d4413786b20e2c0b7412b86b200540958163026e05ec10f817c82f705ec281829f0a0905ee15182a70b7904de0c0812b01e605ea085c2ed002a0c3415c83b702521c440858293045604dc2e74181802a12f4149859e82fb16fc2dc820706dd059e00a81670b59022e180808a82f700542818293094105be00a836f07620bb426382930b7d058e00a84330b6504ae00a85bd05261312093c2a9054214aa00dc01b025504160828000824b060c0bd81850d7d044617481108037006c18382ab000104560798273057e075200dc015060e006c14b82910965040600e807880e7090c0d9404b809605b201dc391048e01ca008c01102c6049c03d82e5003a09d416a82cf059200ea074c0870691005607480d5002a0452068c0d1020208d411b828d09a1034609280d104720a342f941518c460a34271414d871e0dba08ac0e9007f045404e4015860a005401f413d836a0a3409e8125042a11aa09ec20708750496305828d09b10466309828d09b900ce0cf82c9059e0b54114837f05ca0acc01981cf06ed00fe00e811904ea00fc0268125023d046616b8118822b0b5c08a4127803a018c04e816300a10496104808482330994042811e822b0b2408c4113829e09d2086c2a1032e0e62080c235046e179a074c0e909660354146858a81d3035408340a981e202a407440eb81d60402074c0e909bd041e142829309690406272828d0c4d03fe2fd828d09a903c61428293086208dc26b40eb850a0a4c27440e9851a187206cc4310b01035e0da828d050a03ac23740d5803a0ab402340d1846a08e426940c183b207f202cc3a3005100ee01d8058817f074417b40bd863e02da057c17303b2086422140a9846e08d42f2409786320c6c31540778b220944242401b812e006c2a8821508f5006e02081f1076e1c4400d853d0252154405480770a9d006e0f883b90036169c2d280af06460cac27f85a1046e02da057c5a503e20edc38881370b45025e1ad8533008207c41db87110a7a04a42a880a90a9e08fc0f883b70e2204a42a880a90a9e0ee41b681e103010106020855a80ef04a4388836b0316091c092809700ed010602080a185ce0c840f1408d81e60542041c39d01aa0542013c30f0051002600480268077002401d407f8012071203ec009021901e600480ae80a300240f5404f801201f2026c009084d012e00480fe808f002403c4041808208fc17e824f055604f2020c54d0606154c2a78231003613ac15582a70aaa028407a80be80370c7c18d85c6801b0534179400986620fb40838101081a003420c800907c60fac02082470492006c1ef83e703c205f2020c2e903910026204840d083200340278009083a) (ReplayFast.packedGroup 6 0x5e00b80a101d600e2012c31d0379005600c83b9002a0b7405380c9063a15fa010c1bb0071006600a80490259005e03c8021002d0036008827e800b0134002803500960a9c05680150032003409f8047045e15fc07c8203040a009a006c0ad002a107c17382a7066a03142cb822f0afe0c8c0ed805d004a0032002c035009609ac0208053000a180c11b8063077202f42ea4063893a0d5c10a812b02590016002804c80a701040268035009600143114041806a0134025826b0ace0cd40a1813f0386010201ac0ad002a0ba418c82a70532014c0568019006a0ee419d822f0a82016e046802880a7056c026c0ad002a003c02582a7005a03242ba820706b20f42024c0490059012e056802d002a00a418d8049025a0ee405b80a1001d012610a800a808f0324023857f063a0f441018342808f03e4101816a807b04d401e404585fe01fc010c2ab0042021414d809d05ae0532018c03103ca016a01fc02900220cfa006c243001900d600a8750805b00d42c1802d00d6161a01ac02d0b0e00a4279854301e6027c014825f09e60a8c007856b05c203ba016c4f3006a00b42c182eb09e600a4008825f02d2150c1dc80f3067605c200cc02d003100de0678000806b0a8c014402d855600b425884f30b021624174817c805b0aac0b684f3060e00b405a8000805b00a415180370b1100662c18019053e00a200cc0ab04d609e2005c0450032002c246802d008d0066246803508fa00b400c4035807e05642428035005100fe1ee848b008e00fc0a980870909011e2458001007e121200cc483034a11ec2468053090a027c000400b88fe00a424182e3008a123400c800b08f6012423e80dd01661202005c0190052120c0058485008e01a2005c0290016120400c817f08f6003c23f804b08fa050423882a1063602fc23c400b8906006423d847f0492037c23e8035090a05b4078806300ca002c058404985f200d4242847f05ca0114246804909060f7409f806d090209240c683830e220bbc243826106820ab409882f108ee01c40ef804d023a047a036c035090a012e191823d067900d6022848d005a012401f848b008e086c0ec82f303ea00d40014047807e122c23d848308fe11a414a804b008e03dc2404069890a00b4029847a809300b423d82030092066c24540498422120a016c01909160b7401f848500d2080c06c809502ca00b423e848700921202034c019091600fc242806908fe07640dd821900f60664016847d002212041128029032e1c2a034c019091600fc242848305d20c6409c847d00d203a401440698022122a029c47d046e09ac18c8077090a00fc2458053076a11fa029c47d090a01a4029847a80d300fc03440538906014c0c4848080a7074c0a38239007e122c029820306320a9416f806d08e20df407a810308d101b60d7819507ca091c08b403f860e01b424382ab007e123203bc0c7090d01b62458029043a0ee419d8479011a11c201fc48b05d200fa034c0190915019e151803680c309fc373404b852a035a024c0830051011e120823d08fe120406b8482808b0f7403c403f802205a41dc833b0052097414f8471007e05d40798478807f00a4008824d02d20ee4238831b016e08b409f8195035606c423e403b854603cc08480ca803b00ec00e830500fa046a00ec06d003a1bf403386cd030e1bfc0d484068077006c0bb80c3007e09ec0b98077021e00ec034806d003a1bf437d86dd00920de41a980450dad00ee172803f04c2006c0618077007600ac0ef804a807f09b400dc03f0036027413283410076023c073401b803208a400d84b880770684031809d031e064419b40338412026a007c16f012603ec0078015022a02cc069867100c203f413c400f812602b400780fb064600cc054803b017500ce172871c801f00cc11682b1001e011a01dc0ff021a04a4049811107b2044c1b68132806703ec049822d058a0264008803300f2042a019c2c501f6024c3a883b9076e0cec3888029007600ca08ac0fb064608b419e4093812605bc07d83230801044e30f82350c1d043609785cc81fb08d42b640f78646088a01dc22d064e00ec13e40d783ae035a065c129024500de00880c8800b0044065815b00090096101834501fa00a2002c243062607640a5826b015a001407b820305ce04f409683b9073e00a402c833f006e013c1178278800b0b9c012805d000a0ab40d140838466020a067c157010f021c13a40b582aa055c0b7404d829e0584026406184d609e411a839b01fd013e25780cf09e1007e16f8145003d0036006804f02be022403040938b0e08d42b9401f816a0aec15e801f0125042e2c482350ae904060f6802881f70ea41d2856a815b004405640f7801a013a056c0f701960cac162814b015a054c02d802a815b0914056834681ef03dc06580eb848a003c075807e81ef036400b8047055a032c014824507aa0c2408983b881d70b1c16040d981f6083c10a856a819709ac01cc0d30071031616e80eb056e0ad41404037806e0814138400d83ba003205fc2e10229020e18d810c8073006c06c801101ee02fc15580cb0202031401c804707ea00a418a808280730f4c00d838b00720ef41e88299042a042a080c23f04ee011a07bc0d901db005c03c40db81b60f4201cc2790a4217c430b861f00720b0a041c0830242)) (q (ReplayFast.packedGroup 5 0x32001c09f00060024003800d000a0042004c007013e009a001c09f0006011400581f304b20022005c0af013e00e404f800d04b6011400180098052008400a80170076008a001c331000600240ab80008013000c12181c3009d000e121800304361cc2001c0030386017c015804c800700dc017800d03b204fc0528041000600240a48091005200cc01f825d004900260018037005a07bc0448013007a0022001c03703de002c0ec81bb006a00c40218003009901060f780c0804b00940244037885e10e401b80d30081006e00d8000804b08bc1198024800b0a54002403f80ea00fa018c1bb0061013e19881048097079c007404780520a8c00a400180020116076804500ae00341558039008e00fc01b8035045e04041448010809300dc09d404781da0bfc02a807e801b00342c74027801a009a01cc00d0b2900de006827e806b00342c34033801a04da017c00d035900b6006841a804b00342fb4023801a1522010c00d0a7100660068572802f00342ce4015801a13e2008c4b9001b0044121800d030200640068011005a079c00b8307007e08bc000802300290066006801100e600e2008c00d0022006401c8033011500460088019001a04e401c4011802e0d6400c800f0022013c0108025006a00bc1518118805f003c1ac83d5002200dc0178118806f004414c83c9055207042d7403586b2004401a85310a0a07042834035842e0efc070800f006a05ec0a88518806b041c27e4025804a146c29585130a5a02e4025402586b2003c0088119024e0342010c35907aa0fec06a4019801a00641dc800f002e0c1c16e83590052009403380a707ea0e3c0108000804b00a41ac83af09f5008e09c8125006e0f3a010c0230451005600c83b905ba0d64053400d8042003c00b8049001a016400a400d801a005c04b801100b200d2010c0250042011a012c2dd00320eec016815b007e01640124023833e008c0378050809f0c1c029804f07de00de147803680a7005c25d800f093e019c014404f8966003600680288097012401f400d809200fc0568019053e0eec16e804a80130034004404d801a0cb2025c025005900e602383070071012600680b2808f00140568535002e164425982970ea20ee41b684f50a8a04cc014403f866200fa021c213000900fe2be8043015a00641dc839f009e00fa021c5790afa005c2bf80110ea20ee418c82dd000204e4021851f050603942f740438afa005c00081390afe13c40408066803f007c002400d85ca034c171868f001a19aa020c2fb00be010a002c331000a15642a98039802e0002002c559000a13aa01ac0ad001e036a013c0d300c1) (q (ReplayFast.packedGroup 1 0x8c00a800706ea00a40698045002e00741698020800f003c00d8023008e011400b831906ea028c071800d00b60052002c019008e0d6c00f40018002) (ReplayFast.packedGroup 0 0x3310006006402580070012033400280008013)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12081 : (runProg 5 (evenMask 217) (s12081,get4 s12081 0) p12081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h75 h78 h80 h84 h90 h93 h96 h104 h107 h116 h117 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u78 Z787 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z796 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z798 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z800 78) 80) 96)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u94 := (R u126 (R u96 (R u78 Z1542 78) 96) 126)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u92 := (R u96 (R u88 (R u80 Z1649 80) 88) 96)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s12081 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u107 (R Z2241 u75 75) 107),(R (R Z4256 u26 26) u90 90),(R Z5743 u117 117)⟩,⟨(R u1 Z392 1),(R u119 Z2658 119),(R (R (R Z4791 u26 26) u76 76) u90 90),(R Z6460 u95 95)⟩,⟨(R (R Z1102 u24 24) u30 30),(R u121 (R u107 Z3058 107) 121),(R Z5211 u86 86),(R (R (R Z7764 u28 28) u92 92) u116 116)⟩,⟨Z1825,Z3689,(R (R (R Z5397 u26 26) u90 90) u112 112),Z1825⟩⟩,⟨⟨(R u65 Z29 65),Z2310,(R Z4316 u93 93),(R Z5842 u112 112)⟩,⟨Z625,(R u62 Z2780 62),(R (R Z5058 u84 84) u86 86),Z6620⟩,⟨Z1461,(R u126 (R u121 Z3151 121) 126),(R (R Z5292 u86 86) u112 112),Z1461⟩,⟨(R Z1921 u117 117),Z3778,Z5443,(R Z1921 u117 117)⟩⟩,⟨⟨Z88,(R u126 Z2391 126),(R Z4418 u93 93),Z6092⟩,⟨(R u1 Z823 1),(R u121 Z2949 121),(R Z5092 u84 84),(R Z6858 u104 104)⟩,⟨Z1723,Z3353,(R (R (R Z5332 u26 26) u90 90) u93 93),Z1723⟩,⟨(R u7 Z1990 7),Z3863,Z5502,(R u7 Z1990 7)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u121 Z2535 121),(R (R Z4660 u112 112) u117 117),Z6268⟩,⟨(R (R Z964 u84 84) u87 87),(R u62 (R u57 Z2971 57) 62),(R (R Z5173 u84 84) u112 112),(R (R Z7491 u28 28) u92 92)⟩,⟨Z1757,Z3512,(R (R (R Z5366 u26 26) u90 90) u112 112),Z1757⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z3994 u76 76) u93 93),(R Z5692 u112 112),(R u121 (R u107 Z2121 107) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z2255,(R (R Z4274 u26 26) u90 90),(R Z5768 u112 112)⟩,⟨(R u78 Z484 78),Z2670,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z6484⟩,⟨(R u57 Z1248 57),(R Z3092 u64 64),(R Z5247 u86 86),(R (R Z7825 u104 104) u116 116)⟩,⟨Z1834,Z3712,(R (R (R Z5402 u26 26) u90 90) u112 112),Z1834⟩⟩,⟨⟨(R u1 Z36 1),Z2346,Z4338,(R Z5858 u117 117)⟩,⟨(R u80 (R u78 Z682 78) 80),(R u62 Z2792 62),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z6656 u104 104)⟩,⟨Z1566,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z5302 u86 86),Z1566⟩,⟨Z1928,Z3801,Z5454,Z1928⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z2404,(R Z4540 u117 117),Z6148⟩,⟨(R u65 Z847 65),(R u121 Z2955 121),(R (R Z5109 u84 84) u93 93),(R (R Z6876 u104 104) u116 116)⟩,⟨Z1740,Z3385,(R (R (R Z5338 u26 26) u90 90) u93 93),Z1740⟩,⟨(R u71 Z2018 71),Z3873,(R (R Z5538 u93 93) u117 117),(R u71 Z2018 71)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u121 Z2548 121),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R Z6288 u116 116)⟩,⟨Z974,(R u57 Z3019 57),(R Z5186 u84 84),(R (R Z7568 u28 28) u92 92)⟩,⟨Z1765,Z3579,(R (R Z5374 u26 26) u90 90),Z1765⟩,⟨Z2145,(R Z4030 u76 76),(R Z5713 u117 117),Z2145⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z2259,(R (R Z4292 u26 26) u90 90),Z5778⟩,⟨(R Z515 u43 43),Z2680,(R (R Z4845 u76 76) u117 117),(R (R (R Z6564 u28 28) u92 92) u116 116)⟩,⟨Z1358,(R (R Z3118 u116 116) u128 128),(R Z5262 u86 86),Z1358⟩,⟨Z1859,Z3756,(R (R Z5407 u26 26) u90 90),Z1859⟩⟩,⟨⟨(R u65 Z63 65),(R u62 Z2354 62),(R Z4380 u93 93),Z5976⟩,⟨(R (R u78 Z703 78) u94 94),(R u119 Z2868 119),(R (R (R (R Z5081 u26 26) u84 84) u90 90) u112 112),(R Z6704 u116 116)⟩,⟨Z1659,(R (R Z3233 u55 55) u64 64),(R (R Z5309 u86 86) u117 117),Z1659⟩,⟨(R (R Z1971 u104 104) u118 118),Z3823,(R Z5466 u112 112),(R (R Z1971 u104 104) u118 118)⟩⟩,⟨⟨Z158,(R (R Z2451 u79 79) u112 112),Z4560,(R (R Z6200 u75 75) u95 95)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R u121 Z2959 121),(R Z5138 u84 84),(R (R Z7179 u75 75) u95 95)⟩,⟨Z1746,Z3425,(R (R (R Z5356 u26 26) u90 90) u112 112),Z1746⟩,⟨(R u119 (R u71 Z2023 71) 119),Z3877,(R (R Z5566 u93 93) u112 112),(R u119 (R u71 Z2023 71) 119)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z2585,(R (R (R (R Z4768 u26 26) u76 76) u86 86) u90 90),(R Z6394 u116 116)⟩,⟨Z1023,(R u57 Z3031 57),(R (R (R Z5200 u26 26) u86 86) u90 90),(R (R Z7646 u28 28) u92 92)⟩,⟨(R Z1791 u43 43),Z3611,(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z1791 u43 43)⟩,⟨Z2183,(R (R Z4136 u84 84) u93 93),(R Z5732 u112 112),Z2183⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u107 Z2270 107),(R (R Z4306 u26 26) u90 90),(R (R Z5819 u112 112) u117 117)⟩,⟨Z615,(R Z2740 u55 55),(R (R Z4864 u76 76) u117 117),(R Z6588 u95 95)⟩,⟨(R (R (R Z1390 u75 75) u92 92) u95 95),(R u62 (R u57 Z3125 57) 62),(R Z5267 u86 86),(R (R (R Z1390 u75 75) u92 92) u95 95)⟩,⟨Z1888,Z3762,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1888⟩⟩,⟨⟨(R u65 Z68 65),(R u62 Z2365 62),(R (R Z4396 u93 93) u112 112),Z6040⟩,⟨(R u7 Z722 7),(R u57 Z2940 57),(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R (R Z6843 u28 28) u92 92) u104 104)⟩,⟨(R u65 Z1694 65),Z3322,(R (R Z5325 u26 26) u90 90),(R u65 Z1694 65)⟩,⟨Z1977,Z3859,(R Z5488 u112 112),Z1977⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z2507,(R Z4624 u112 112),(R Z6224 u75 75)⟩,⟨Z926,(R u121 Z2963 121),(R (R Z5150 u84 84) u112 112),(R (R Z7262 u75 75) u95 95)⟩,⟨Z1753,Z3445,(R (R Z5361 u26 26) u90 90),Z1753⟩,⟨(R u121 (R u107 Z2112 107) 121),Z3882,Z5666,(R u121 (R u107 Z2112 107) 121)⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R (R Z2612 u116 116) u118 118),(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),Z6428⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R u121 (R u107 Z3047 107) 121),(R (R (R Z5206 u26 26) u86 86) u90 90),(R (R (R Z7749 u28 28) u92 92) u104 104)⟩,⟨Z1819,Z3647,(R (R Z5391 u26 26) u90 90),Z1819⟩,⟨(R u107 Z2220 107),(R Z4212 u86 86),(R Z5737 u112 112),(R u107 Z2220 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z2242,(R (R (R Z4258 u26 26) u90 90) u93 93),Z5746⟩,⟨(R u1 Z398 1),(R Z2663 u116 116),(R (R (R (R Z4792 u26 26) u76 76) u90 90) u112 112),Z6468⟩,⟨(R u7 Z1141 7),(R u121 Z3059 121),(R Z5216 u86 86),(R Z7798 u104 104)⟩,⟨Z1828,Z3707,(R (R (R Z5398 u26 26) u90 90) u112 112),Z1828⟩⟩,⟨⟨(R u65 Z31 65),Z2316,Z4328,(R Z5846 u112 112)⟩,⟨(R (R Z651 u79 79) u93 93),(R u62 Z2781 62),(R (R Z5062 u84 84) u86 86),Z6632⟩,⟨(R Z1469 u30 30),(R u126 (R u121 Z3156 121) 126),(R (R (R Z5294 u86 86) u112 112) u117 117),(R Z1469 u30 30)⟩,⟨(R Z1923 u117 117),Z3780,Z5446,(R Z1923 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u126 (R u78 Z2393 78) 126),Z4472,Z6124⟩,⟨(R u65 Z840 65),(R u121 Z2951 121),(R (R Z5095 u84 84) u112 112),(R Z6861 u116 116)⟩,⟨Z1724,Z3357,(R (R (R (R Z5333 u26 26) u90 90) u93 93) u112 112),Z1724⟩,⟨(R u7 Z1992 7),Z3864,(R Z5522 u93 93),(R u7 Z1992 7)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u121 Z2541 121),(R Z4668 u112 112),Z6272⟩,⟨(R (R Z966 u84 84) u87 87),(R u126 (R u121 Z2992 121) 126),(R (R Z5177 u84 84) u112 112),Z7506⟩,⟨Z1758,Z3519,(R (R Z5367 u26 26) u90 90),Z1758⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z4010 u76 76),Z5707,(R u121 (R u107 Z2123 107) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z2256,(R (R Z4284 u26 26) u90 90),(R Z5769 u112 112)⟩,⟨(R (R Z490 u76 76) u90 90),Z2674,(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z6488 u116 116)⟩,⟨(R u121 Z1276 121),(R (R Z3093 u28 28) u64 64),(R Z5248 u86 86),(R Z7838 u116 116)⟩,⟨Z1835,Z3713,(R (R Z5403 u26 26) u90 90),Z1835⟩⟩,⟨⟨(R u1 Z37 1),Z2347,Z4340,(R Z5859 u117 117)⟩,⟨(R u78 Z683 78),(R u120 (R u119 Z2856 119) 120),(R (R (R Z5077 u26 26) u84 84) u90 90),Z6664⟩,⟨Z1568,(R u126 Z3198 126),(R (R Z5303 u86 86) u117 117),Z1568⟩,⟨Z1929,Z3803,(R Z5457 u112 112),Z1929⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2427 u43 43),Z4548,(R Z6152 u104 104)⟩,⟨(R u65 Z849 65),(R u121 Z2956 121),(R (R Z5110 u84 84) u93 93),(R (R Z6997 u28 28) u92 92)⟩,⟨Z1741,Z3386,(R (R (R Z5339 u26 26) u90 90) u93 93),Z1741⟩,⟨(R u119 (R u71 Z2019 71) 119),Z3874,(R (R Z5544 u93 93) u112 112),(R u119 (R u71 Z2019 71) 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z2560,(R (R Z4758 u76 76) u84 84),(R (R Z6362 u28 28) u92 92)⟩,⟨Z980,(R u57 Z3020 57),(R (R (R Z5196 u26 26) u86 86) u90 90),(R (R (R Z7588 u28 28) u92 92) u95 95)⟩,⟨(R Z1787 u43 43),Z3589,(R (R (R Z5375 u26 26) u90 90) u112 112),(R Z1787 u43 43)⟩,⟨Z2157,(R Z4046 u76 76),Z5716,Z2157⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z2260,(R (R Z4294 u26 26) u90 90),Z5782⟩,⟨(R Z519 u43 43),Z2681,(R Z4853 u76 76),(R Z6576 u95 95)⟩,⟨(R Z1363 u28 28),(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z5263 u86 86),(R Z1363 u28 28)⟩,⟨(R (R Z1867 u104 104) u116 116),Z3758,(R (R (R Z5408 u26 26) u90 90) u117 117),(R (R Z1867 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z64 65),(R u62 Z2356 62),(R Z4384 u93 93),Z5984⟩,⟨(R u7 Z716 7),(R u119 (R (R Z2877 u87 87) u117 117) 119),(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R Z6796 u28 28) u92 92)⟩,⟨(R u1 Z1672 1),(R Z3234 u64 64),(R (R Z5315 u26 26) u90 90),(R u1 Z1672 1)⟩,⟨(R (R Z1973 u104 104) u118 118),Z3830,Z5467,(R (R Z1973 u104 104) u118 118)⟩⟩,⟨⟨Z162,(R Z2475 u64 64),(R Z4564 u112 112),(R Z6208 u75 75)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R u121 Z2960 121),(R (R Z5141 u84 84) u112 112),(R Z7185 u75 75)⟩,⟨Z1749,Z3427,(R (R Z5357 u26 26) u90 90),Z1749⟩,⟨Z2041,Z3878,(R Z5572 u93 93),Z2041⟩⟩,⟨⟨(R u7 Z317 7),Z2586,(R (R Z4772 u76 76) u86 86),Z6404⟩,⟨Z1032,(R u57 Z3033 57),(R (R (R (R Z5201 u26 26) u86 86) u90 90) u112 112),(R (R Z7648 u28 28) u92 92)⟩,⟨(R u107 Z1799 107),Z3642,(R (R Z5380 u26 26) u90 90),(R u107 Z1799 107)⟩,⟨Z2185,(R Z4184 u84 84),(R Z5733 u112 112),Z2185⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u107 Z2271 107),(R (R Z4308 u26 26) u90 90),(R Z5834 u117 117)⟩,⟨Z618,(R Z2741 u55 55),(R Z4889 u76 76),(R Z6592 u95 95)⟩,⟨(R (R Z1391 u75 75) u92 92),(R u62 (R u57 Z3129 57) 62),(R Z5272 u86 86),(R (R Z1391 u75 75) u92 92)⟩,⟨Z1893,Z3763,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1893⟩⟩,⟨⟨(R u65 Z69 65),(R u126 Z2380 126),(R Z4404 u93 93),(R Z6068 u95 95)⟩,⟨(R u7 Z723 7),(R u57 Z2942 57),(R (R (R Z5087 u26 26) u84 84) u90 90),(R (R Z6844 u28 28) u92 92)⟩,⟨(R u65 Z1695 65),Z3326,(R (R Z5326 u26 26) u90 90),(R u65 Z1695 65)⟩,⟨(R u7 Z1981 7),Z3860,(R Z5489 u112 112),(R u7 Z1981 7)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R u57 Z2509 57),Z4644,Z6244⟩,⟨Z938,(R u121 Z2964 121),(R Z5152 u84 84),(R (R Z7358 u28 28) u92 92)⟩,⟨Z1754,Z3447,(R (R Z5362 u26 26) u90 90),Z1754⟩,⟨(R u121 Z2115 121),Z3971,Z5667,(R u121 Z2115 121)⟩⟩,⟨⟨(R u7 Z335 7),Z2613,(R (R (R Z4787 u26 26) u76 76) u90 90),(R Z6432 u104 104)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R u121 Z3048 121),(R (R (R Z5207 u26 26) u86 86) u90 90),(R (R (R Z7752 u28 28) u92 92) u116 116)⟩,⟨Z1821,Z3663,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1821⟩,⟨(R u107 Z2236 107),(R (R Z4240 u86 86) u117 117),Z5738,(R u107 Z2236 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2253,(R (R Z4266 u26 26) u90 90),(R Z5749 u117 117)⟩,⟨(R u65 Z418 65),Z2668,(R (R (R Z4793 u26 26) u76 76) u90 90),Z6472⟩,⟨(R u7 Z1143 7),(R u121 (R u107 Z3060 107) 121),(R (R Z5218 u86 86) u117 117),(R Z7801 u116 116)⟩,⟨Z1830,Z3708,(R (R (R (R Z5399 u26 26) u90 90) u112 112) u117 117),Z1830⟩⟩,⟨⟨(R u65 Z33 65),Z2342,Z4330,(R Z5852 u112 112)⟩,⟨(R u80 (R u78 Z679 78) 80),(R u62 Z2789 62),(R (R Z5067 u84 84) u86 86),(R Z6636 u104 104)⟩,⟨(R Z1470 u30 30),(R u62 Z3181 62),(R (R Z5299 u86 86) u117 117),(R Z1470 u30 30)⟩,⟨Z1924,Z3782,(R Z5447 u112 112),Z1924⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u126 (R u78 Z2394 78) 126),Z4524,(R Z6136 u95 95)⟩,⟨(R u65 Z843 65),(R u121 Z2952 121),(R (R Z5098 u84 84) u117 117),(R Z6864 u104 104)⟩,⟨Z1726,Z3382,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1726⟩,⟨(R u7 Z1995 7),Z3866,(R Z5524 u93 93),(R u7 Z1995 7)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u121 Z2542 121),Z4706,(R Z6276 u104 104)⟩,⟨(R Z967 u84 84),(R u126 (R u121 Z2996 121) 126),(R Z5182 u84 84),(R (R Z7527 u28 28) u92 92)⟩,⟨Z1760,Z3531,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1760⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z4012 u76 76),Z5711,(R u121 (R u107 Z2125 107) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z2257,(R (R (R Z4286 u26 26) u90 90) u112 112),(R Z5773 u112 112)⟩,⟨Z499,Z2675,(R (R (R Z4798 u26 26) u76 76) u90 90),(R (R Z6548 u28 28) u92 92)⟩,⟨(R u121 Z1277 121),(R (R Z3094 u28 28) u64 64),(R Z5258 u86 86),(R u121 Z1277 121)⟩,⟨Z1837,Z3737,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1837⟩⟩,⟨⟨(R u1 Z38 1),Z2348,(R Z4356 u117 117),Z5956⟩,⟨(R u80 (R u78 Z689 78) 80),(R u120 (R u119 Z2857 119) 120),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z6680 u104 104)⟩,⟨Z1569,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z5306 u86 86),Z1569⟩,⟨Z1937,Z3805,Z5458,Z1937⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u107 Z2438 107),Z4552,(R Z6172 u75 75)⟩,⟨Z864,(R u121 Z2957 121),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R (R Z6999 u28 28) u92 92) u116 116)⟩,⟨Z1743,Z3388,(R (R Z5353 u26 26) u90 90),Z1743⟩,⟨(R u71 Z2021 71),Z3875,(R Z5545 u93 93),(R u71 Z2021 71)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z2581,(R (R (R Z4761 u76 76) u84 84) u112 112),Z6380⟩,⟨Z986,(R u57 Z3022 57),(R (R (R Z5197 u26 26) u86 86) u90 90),(R (R Z7593 u28 28) u92 92)⟩,⟨Z1788,Z3591,(R (R Z5376 u26 26) u90 90),Z1788⟩,⟨Z2162,(R (R (R Z4126 u26 26) u84 84) u90 90),Z5726,Z2162⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2261,(R (R (R Z4298 u26 26) u90 90) u117 117),Z5788⟩,⟨Z548,Z2682,(R Z4854 u76 76),(R Z6580 u95 95)⟩,⟨(R Z1364 u28 28),(R (R Z3120 u92 92) u128 128),(R (R Z5264 u86 86) u117 117),(R Z1364 u28 28)⟩,⟨Z1871,Z3759,(R (R Z5410 u26 26) u90 90),Z1871⟩⟩,⟨⟨(R u65 Z65 65),(R u62 Z2360 62),(R Z4390 u93 93),(R (R Z5992 u28 28) u92 92)⟩,⟨(R u7 Z719 7),(R u57 Z2938 57),(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R Z6808 u28 28) u92 92)⟩,⟨(R u65 Z1689 65),(R (R Z3260 u95 95) u128 128),(R (R Z5321 u26 26) u90 90),(R u65 Z1689 65)⟩,⟨(R (R Z1974 u104 104) u118 118),Z3854,Z5468,(R (R Z1974 u104 104) u118 118)⟩⟩,⟨⟨Z163,(R (R Z2477 u16 16) u64 64),(R Z4576 u117 117),(R Z6212 u75 75)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R u121 Z2961 121),(R Z5142 u84 84),(R (R (R Z7253 u28 28) u75 75) u92 92)⟩,⟨Z1750,Z3428,(R (R Z5358 u26 26) u90 90),Z1750⟩,⟨(R Z2053 u56 56),Z3880,(R Z5580 u93 93),(R Z2053 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z2607 u116 116) u118 118),(R (R Z4774 u76 76) u86 86),(R Z6416 u95 95)⟩,⟨Z1049,(R u121 Z3045 121),(R (R (R Z5202 u26 26) u86 86) u90 90),(R (R (R Z7650 u28 28) u92 92) u116 116)⟩,⟨Z1814,Z3644,(R (R Z5381 u26 26) u90 90),Z1814⟩,⟨Z2187,(R (R (R Z4192 u26 26) u86 86) u90 90),(R (R Z5734 u112 112) u117 117),Z2187⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u107 Z2276 107),(R (R Z4310 u26 26) u90 90),(R Z5838 u112 112)⟩,⟨(R Z620 u14 14),Z2744,(R Z4897 u76 76),(R (R Z6596 u95 95) u116 116)⟩,⟨(R (R (R Z1392 u75 75) u92 92) u95 95),(R u62 (R u57 Z3130 57) 62),(R (R Z5273 u86 86) u117 117),(R (R (R Z1392 u75 75) u92 92) u95 95)⟩,⟨Z1899,Z3775,(R (R Z5417 u26 26) u90 90),Z1899⟩⟩,⟨⟨(R u65 Z70 65),(R u126 Z2382 126),(R (R Z4408 u93 93) u117 117),Z6076⟩,⟨(R u7 Z725 7),(R u57 Z2943 57),(R (R Z5088 u84 84) u93 93),(R (R (R Z6846 u28 28) u92 92) u116 116)⟩,⟨(R u65 Z1698 65),Z3339,(R (R (R Z5328 u26 26) u90 90) u93 93),(R u65 Z1698 65)⟩,⟨(R u7 Z1984 7),Z3861,(R Z5495 u117 117),(R u7 Z1984 7)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R u57 Z2512 57),Z4646,Z6248⟩,⟨Z940,(R u62 (R u57 Z2966 57) 62),(R Z5156 u84 84),(R (R (R Z7360 u28 28) u92 92) u116 116)⟩,⟨Z1755,Z3501,(R (R Z5363 u26 26) u90 90),Z1755⟩,⟨(R u121 Z2117 121),(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z5668 u117 117),(R u121 Z2117 121)⟩⟩,⟨⟨(R u7 Z341 7),Z2623,(R (R (R Z4788 u26 26) u76 76) u90 90),Z6440⟩,⟨Z1082,(R u121 (R u107 Z3056 107) 121),(R (R Z5208 u86 86) u93 93),(R (R (R Z7757 u28 28) u92 92) u116 116)⟩,⟨Z1822,Z3674,(R (R Z5395 u26 26) u90 90),Z1822⟩,⟨(R u107 (R Z2238 u75 75) 107),(R Z4248 u86 86),(R Z5739 u117 117),(R u107 (R Z2238 u75 75) 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2254,(R (R Z4272 u26 26) u90 90),Z5762⟩,⟨(R u78 Z473 78),Z2669,(R (R (R Z4794 u26 26) u76 76) u90 90),(R Z6476 u104 104)⟩,⟨(R u7 Z1146 7),Z3071,(R (R (R Z5231 u86 86) u93 93) u117 117),(R (R Z7810 u104 104) u116 116)⟩,⟨Z1831,Z3710,(R (R (R Z5401 u26 26) u90 90) u112 112),Z1831⟩⟩,⟨⟨(R u65 Z34 65),Z2344,Z4332,Z5856⟩,⟨(R u80 (R u78 Z680 78) 80),(R u62 Z2790 62),(R (R Z5068 u84 84) u86 86),Z6644⟩,⟨Z1564,(R u62 Z3191 62),(R Z5301 u86 86),Z1564⟩,⟨Z1925,Z3789,Z5448,Z1925⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z2401,(R Z4528 u112 112),Z6144⟩,⟨(R u65 Z845 65),(R u121 Z2954 121),(R Z5101 u84 84),(R Z6867 u116 116)⟩,⟨Z1729,Z3384,(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),Z1729⟩,⟨(R u71 Z2016 71),Z3868,(R (R Z5528 u93 93) u117 117),(R u71 Z2016 71)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u121 Z2547 121),(R Z4716 u117 117),Z6284⟩,⟨Z973,(R u126 (R u121 Z2997 121) 126),(R (R Z5183 u84 84) u117 117),(R (R (R Z7529 u28 28) u92 92) u116 116)⟩,⟨Z1761,Z3572,(R (R Z5372 u26 26) u90 90),Z1761⟩,⟨Z2136,(R Z4018 u76 76),Z5712,Z2136⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z2258,(R (R (R Z4288 u26 26) u90 90) u112 112),(R Z5775 u117 117)⟩,⟨Z514,Z2676,(R (R Z4842 u76 76) u112 112),(R (R (R Z6562 u28 28) u92 92) u116 116)⟩,⟨Z1341,(R (R Z3097 u28 28) u64 64),(R (R Z5261 u86 86) u112 112),Z1341⟩,⟨Z1848,Z3754,(R (R Z5406 u26 26) u90 90),Z1848⟩⟩,⟨⟨(R u65 Z62 65),(R u62 Z2351 62),(R Z4376 u93 93),Z5968⟩,⟨(R u80 (R u78 Z691 78) 80),(R u120 (R u119 Z2859 119) 120),(R (R (R Z5080 u26 26) u84 84) u90 90),(R (R Z6684 u104 104) u116 116)⟩,⟨(R Z1574 u32 32),(R (R Z3232 u55 55) u64 64),(R (R Z5308 u86 86) u117 117),(R Z1574 u32 32)⟩,⟨Z1945,Z3806,(R Z5460 u117 117),Z1945⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u107 Z2439 107),Z4558,(R Z6188 u75 75)⟩,⟨Z877,(R u121 Z2958 121),(R Z5128 u84 84),(R (R Z7133 u28 28) u92 92)⟩,⟨Z1744,Z3422,(R (R Z5355 u26 26) u90 90),Z1744⟩,⟨(R u119 (R u71 Z2022 71) 119),Z3876,(R Z5560 u93 93),(R u119 (R u71 Z2022 71) 119)⟩⟩,⟨⟨(R u78 Z291 78),Z2582,(R (R Z4762 u76 76) u84 84),Z6392⟩,⟨(R (R Z995 u24 24) u28 28),(R u57 Z3029 57),(R (R (R Z5198 u26 26) u86 86) u90 90),(R (R (R Z7595 u28 28) u92 92) u116 116)⟩,⟨(R Z1790 u43 43),Z3594,(R (R Z5377 u26 26) u90 90),(R Z1790 u43 43)⟩,⟨Z2177,(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z5728 u117 117),Z2177⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2262,(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z5817 u112 112)⟩,⟨Z599,Z2686,(R Z4863 u76 76),(R (R Z6584 u95 95) u104 104)⟩,⟨(R (R (R Z1388 u75 75) u92 92) u95 95),Z3124,(R Z5266 u86 86),(R (R (R Z1388 u75 75) u92 92) u95 95)⟩,⟨Z1879,Z3760,(R (R Z5411 u26 26) u90 90),Z1879⟩⟩,⟨⟨(R u65 Z67 65),(R u62 Z2362 62),(R Z4392 u93 93),Z6016⟩,⟨(R u7 Z720 7),(R u57 Z2939 57),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R (R Z6841 u28 28) u92 92)⟩,⟨(R u65 Z1692 65),Z3319,(R (R (R Z5323 u26 26) u90 90) u117 117),(R u65 Z1692 65)⟩,⟨(R (R Z1976 u104 104) u118 118),Z3858,(R Z5484 u117 117),(R (R Z1976 u104 104) u118 118)⟩⟩,⟨⟨Z164,(R (R Z2480 u16 16) u64 64),Z4584,(R (R Z6216 u75 75) u104 104)⟩,⟨Z922,(R u121 Z2962 121),(R Z5143 u84 84),(R (R (R (R Z7255 u28 28) u75 75) u92 92) u116 116)⟩,⟨Z1752,Z3443,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1752⟩,⟨(R u57 Z2089 57),Z3881,(R (R Z5582 u93 93) u117 117),(R u57 Z2089 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z2608 u116 116) u118 118),(R (R (R Z4784 u26 26) u76 76) u90 90),Z6424⟩,⟨(R (R (R (R Z1073 u86 86) u87 87) u93 93) u117 117),(R u121 Z3046 121),(R (R (R (R Z5204 u26 26) u86 86) u90 90) u117 117),(R (R (R Z7737 u28 28) u92 92) u95 95)⟩,⟨Z1818,Z3645,(R (R (R Z5390 u26 26) u90 90) u112 112),Z1818⟩,⟨Z2188,(R (R Z4200 u86 86) u93 93),(R Z5736 u112 112),Z2188⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2294 u76 76) u112 112),(R (R Z4312 u26 26) u90 90),(R (R Z5839 u112 112) u117 117)⟩,⟨(R Z623 u14 14),(R u62 Z2777 62),(R (R (R (R Z5057 u26 26) u84 84) u86 86) u90 90),Z6604⟩,⟨(R (R Z1393 u75 75) u95 95),(R u62 (R u57 Z3131 57) 62),(R (R Z5288 u86 86) u117 117),(R (R Z1393 u75 75) u95 95)⟩,⟨(R Z1920 u117 117),Z3776,(R Z5425 u93 93),(R Z1920 u117 117)⟩⟩,⟨⟨(R u65 Z71 65),(R u126 (R u78 Z2384 78) 126),(R Z4416 u93 93),(R Z6084 u104 104)⟩,⟨Z811,(R u57 Z2945 57),(R Z5091 u84 84),Z6856⟩,⟨Z1712,Z3351,(R (R (R Z5329 u26 26) u90 90) u93 93),Z1712⟩,⟨(R u7 Z1986 7),Z3862,Z5498,(R u7 Z1986 7)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R u57 Z2518 57),Z4648,(R Z6260 u95 95)⟩,⟨Z958,(R u62 (R u57 Z2970 57) 62),(R (R Z5172 u84 84) u112 112),(R Z7367 u95 95)⟩,⟨Z1756,Z3505,(R (R Z5365 u26 26) u90 90),Z1756⟩,⟨(R u121 Z2119 121),(R Z3990 u76 76),Z5671,(R u121 Z2119 121)⟩⟩,⟨⟨Z387,(R Z2635 u55 55),(R (R (R Z4789 u26 26) u76 76) u90 90),(R Z6444 u116 116)⟩,⟨(R (R Z1098 u24 24) u30 30),(R u121 Z3057 121),(R Z5210 u86 86),(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116)⟩,⟨Z1824,Z3675,(R (R Z5396 u26 26) u90 90),Z1824⟩,⟨(R u107 (R Z2239 u75 75) 107),(R (R Z4254 u26 26) u90 90),Z5742,(R u107 (R Z2239 u75 75) 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12081 ok12081)
