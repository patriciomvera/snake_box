import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s35506 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 909828288926007304) (lf 90117)) (node (lf 90067113590792198824411146) (lf 1008918473160097816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758931085) (lf 8412634131997808754742) (lf 13758931085) (lf 13758931085)) (node (lf 8121032777) (lf 1026938370301657174) (lf 8121032777) (lf 8121032777))) (node (node (lf 352267) (lf 774704907143184412) (lf 8560009908611962896406) (lf 352267)) (node (lf 11437512780695877238806) (lf 7896026204447548293148) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775720983) (lf 963886874261880890) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 137997836386312) (lf 2056419) (lf 2056419))) (node (node (lf 84022336846697872777953286) (lf 112159514902604) (lf 7969876233336327274528) (lf 84022336846697872777953286)) (node (lf 1597507) (lf 85769021243420) (lf 1597507) (lf 1597507)) (node (lf 1117012018962530504) (lf 1116998268757950528) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162371) (lf 1130507970812559392) (lf 3162371) (lf 3162371))) (node (node (lf 10671579287) (lf 774704900767711256) (lf 909834889216999492) (lf 10671579287)) (node (lf 8486466154191170060422) (lf 112161729380396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181475939) (lf 112157702963276) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 1130525565549002822) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138823) (lf 3441009) (lf 7969885227341442498568) (lf 1138823)) (node (lf 11611234445) (lf 117654858416152) (lf 11611234445) (lf 11611234445)) (node (lf 13893198023) (lf 9150548930943806783542) (lf 13893198023) (lf 13893198023)) (node (lf 61030076604459) (lf 125351842578522) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 918828891447050372) (lf 1116987274916986924) (lf 999900282413105174) (lf 918828891447050372)) (node (lf 9076653869361651826838) (lf 1026906483658801180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 7114276922) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 1130485979237498892) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261056275853262856) (lf 117656804737110) (lf 127555697704996) (lf 1261056275853262856)) (node (lf 8338874188302428700867) (lf 85769424027676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321741) (lf 112163608428616) (lf 6510321741) (lf 6510321741)) (node (lf 3260681) (lf 138003608223780) (lf 3260681) (lf 3260681))) (node (node (lf 87046201075363972919787536) (lf 94561892663320) (lf 1071984267011932264) (lf 87046201075363972919787536)) (node (lf 12101532535098123534344) (lf 1035922479141044268) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 128108474425541) (lf 126457528238156) (lf 128108474425541) (lf 128108474425541)) (node (lf 3547567) (lf 828739306377019400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 6272586616372495335436) (lf 4630618117)) (node (lf 11745452199) (lf 125351439925272) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 125356540198966) (lf 5839167571) (lf 5839167571)) (node (lf 15906676941) (lf 126458870415456) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433735) (lf 100064887177270) (lf 7305631313796454940698) (lf 1433735)) (node (lf 4094124077) (lf 7822320292945868685340) (lf 4094124077) (lf 4094124077)) (node (lf 53332287348761) (lf 7517061178) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775456441) (lf 1130488178931875862) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85772310036618) (lf 123154631360608) (lf 909828290939273254) (lf 85772310036618)) (node (lf 125907840344261) (lf 864785690750566444) (lf 125907840344261) (lf 125907840344261)) (node (lf 105784551419033653416149022) (lf 13422510152) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 1130512369530224682) (lf 3227927) (lf 3227927))) (node (node (lf 6644097059) (lf 1116992771199516696) (lf 7969885260326791331908) (lf 6644097059)) (node (lf 128106595131529) (lf 94565517049900) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407277777095) (lf 116555749474388) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539277) (lf 7010456377123196321800) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1630343) (lf 105562444922904) (lf 8191264172823892541452) (lf 1630343)) (node (lf 1466515) (lf 7527046286976412385308) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400632900) (lf 1035933474257109050) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 202317723713640) (lf 15435907174) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10403111059) (lf 136348502523962) (lf 1044923081459793952) (lf 10403111059)) (node (lf 864796144030826654) (lf 8412670146501176623132) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 103972048137830297584173080) (lf 8412634137495366893632) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 1007709) (lf 1130491477735243802) (lf 1007709) (lf 1007709))) (node (node (lf 990879889489084556) (lf 15435874315) (lf 8781695105466144456742) (lf 990879889489084556)) (node (lf 56630687899719) (lf 8412580083304722071596) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025212121) (lf 136352864600136) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244321) (lf 1130512370872401982) (lf 3244321) (lf 3244321))) (node (node (lf 127005875364007) (lf 954868679756480536) (lf 8781695125257353756746) (lf 127005875364007)) (node (lf 927853687049044106) (lf 7379562420672666271798) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7047274597) (lf 116555749605460) (lf 7047274597) (lf 7047274597)) (node (lf 3440987) (lf 972852292208590856) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155659) (lf 3408231) (lf 1071957875511640072) (lf 155659)) (node (lf 96218878664867) (lf 963886874261880856) (lf 96218878664867) (lf 96218878664867)) (node (lf 8707854107422429315212) (lf 7896161326730020814902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835899593) (lf 126458199326806) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1400971) (lf 85771235835932) (lf 999881586956861462) (lf 1400971)) (node (lf 105015777091735) (lf 8486322014807327686684) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 116555346772026) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859763) (lf 855758703843328008) (lf 1859763) (lf 1859763))) (node (node (lf 118209782145171) (lf 13690830859) (lf 7969885240535582031904) (lf 118209782145171)) (node (lf 5033746499) (lf 8412724189696705167388) (lf 5033746499) (lf 5033746499)) (node (lf 51133398278171) (lf 9150593972437638709312) (lf 51133398278171) (lf 51133398278171)) (node (lf 3227907) (lf 972865488697360416) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 900805692213133336) (lf 1071964475802632260) (lf 14966579351)) (node (lf 48933166964805) (lf 8486457131592242069548) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789603) (lf 8486511192379956658252) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 1130525565817438282) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3539313) (lf 8560199052099731406856) (lf 1204363)) (node (lf 129753983303820) (lf 123151745499160) (lf 129753983303820) (lf 129753983303820)) (node (lf 16040714439) (lf 100063075057718) (lf 16040714439) (lf 16040714439)) (node (lf 109412288167125515646877738) (lf 126451354222682) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 385041) (lf 100064886734902) (lf 7969849206241004863510) (lf 385041)) (node (lf 136902151184567) (lf 1116978477548388380) (lf 136902151184567) (lf 136902151184567)) (node (lf 8191327264458147414166) (lf 1026943867054456890) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 1130494775330652172) (lf 16577781975) (lf 16577781975))) (node (node (lf 50029859676187) (lf 14362402902) (lf 1044939574134423588) (lf 50029859676187)) (node (lf 55531042054213) (lf 10469900316) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241755165) (lf 8412670170690432434248) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 138001058676774) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454623) (lf 94564040146968) (lf 8560172060188781084734) (lf 123708011454623)) (node (lf 128106595147973) (lf 11543461932) (lf 128106595147973) (lf 128106595147973)) (node (lf 127558718603460) (lf 1117004865827897420) (lf 127558718603460) (lf 127558718603460)) (node (lf 3162439) (lf 5903633718300100444168) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 909804095509135372) (lf 13221568645)) (node (lf 16040452263) (lf 126451354222616) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 100063075188790) (lf 6107586627) (lf 6107586627)) (node (lf 1957999) (lf 136354475212896) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 12214951990) (lf 7305658335394219212826) (lf 1695919)) (node (lf 4094009373) (lf 109961632350236) (lf 4094009373) (lf 4094009373)) (node (lf 53332287332425) (lf 917562) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956054201) (lf 1130496975025029142) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 33537319477275) (lf 125353386180708) (lf 1071957877524906022) (lf 33537319477275)) (node (lf 125907571875973) (lf 94564040261676) (lf 125907571875973) (lf 125907571875973)) (node (lf 123160269340878) (lf 1026930673317609544) (lf 123160269340878) (lf 123160269340878)) (node (lf 3490073) (lf 1130531061228175402) (lf 3490073) (lf 3490073))) (node (node (lf 12013887651) (lf 116553870163992) (lf 8191327254005001420868) (lf 12013887651)) (node (lf 128107668906121) (lf 11543642156) (lf 128107668906121) (lf 128107668906121)) (node (lf 127008828350631) (lf 8486511196778003169364) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 8559982879317617229832) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1677860873) (lf 9328869400) (lf 8781650055176219508748) (lf 1677860873)) (node (lf 1507506) (lf 8264916049926136627228) (lf 1507506) (lf 1507506)) (node (lf 12544308438262711230532) (lf 12885426234) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 974947) (lf 136347495825514) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 954868683447631936) (lf 8560036935707285307424) (lf 14161240211)) (node (lf 175926223028284) (lf 9150539909450900865052) (lf 175926223028284) (lf 175926223028284)) (node (lf 123709622509781) (lf 954868680159297600) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020074998952721350716) (lf 138001058578458) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 4228128799) (lf 136348770959466) (lf 7969849217236121141290) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 9150449846254446313516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179297) (lf 954875278302806092) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309863) (lf 1130525565012131902) (lf 3309863) (lf 3309863))) (node (node (lf 1035927981531652230) (lf 1026926274868150296) (lf 8781695136252470034526) (lf 1035927981531652230)) (node (lf 113263322349706) (lf 864791190053584950) (lf 113263322349706) (lf 113263322349706)) (node (lf 66527500755017) (lf 14227996756) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244383) (lf 7010510420318724866056) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 7969849198544423469064) (lf 548883)) (node (lf 95668988559498) (lf 116555346771992) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731147) (lf 954863184077553718) (lf 7449731147) (lf 7449731147)) (node (lf 1117020816129425608) (lf 1117010363386036310) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42334217805837) (lf 10469212171) (lf 7305658333195195957270) (lf 42334217805837)) (node (lf 135802102669463) (lf 100066027552796) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 117653784674362) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958565) (lf 1130514566271811592) (lf 958565) (lf 958565))) (node (node (lf 963870385950048390) (lf 116557561593940) (lf 8191327234213792120864) (lf 963870385950048390)) (node (lf 13624713411) (lf 123155772080156) (lf 13624713411) (lf 13624713411)) (node (lf 104576584825608357357961242) (lf 125357211287616) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 137999849668644) (lf 3318163) (lf 3318163))) (node (node (lf 35736342732825) (lf 85767946993688) (lf 1071965575314260038) (lf 35736342732825)) (node (lf 48933166964745) (lf 116559775957036) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 123158993305676) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 1044953869060997208) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597587) (lf 3473779) (lf 8560289124092278980616) (lf 1597587)) (node (lf 7449468971) (lf 737304) (lf 7449468971) (lf 7449468971)) (node (lf 15101190345) (lf 8486511180285328752694) (lf 15101190345) (lf 15101190345)) (node (lf 7315742797) (lf 136347495776346) (lf 7315742797) (lf 7315742797))) (node (node (lf 647179) (lf 954863185621057590) (lf 8560172038198548529174) (lf 647179)) (node (lf 34638710399003) (lf 7822284264148849655836) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798001593970114710) (lf 1117015860944044090) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 1130511268005314572) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 9329000538) (lf 1071978764487606308) (lf 50031738740763)) (node (lf 97926681079912863791333380) (lf 7527091331768779194412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101304989) (lf 963880277460566088) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 1130514568285077542) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880453079196) (lf 1116987273641295896) (lf 8781541996272953114686) (lf 1008911880453079196)) (node (lf 13490512009) (lf 9150593961442522431532) (lf 13490512009) (lf 13490512009)) (node (lf 61029942616135) (lf 8412679184486756958292) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 7010438362724686807048) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 3473789) (lf 8191120057635816423436) (lf 1105927)) (node (lf 1425580) (lf 868376) (lf 1425580) (lf 1425580)) (node (lf 14295916739) (lf 12214730806) (lf 14295916739) (lf 14295916739)) (node (lf 13503521126143666798638) (lf 126459138850916) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 2214731785) (lf 9328869434) (lf 855785094605422618) (lf 2214731785)) (node (lf 34638576148527) (lf 8265060165114212745244) (lf 34638576148527) (lf 34638576148527)) (node (lf 48933972287513) (lf 900825484630753344) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153058410315055288) (lf 1130511268676403222) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10478164998020038606860) (lf 15301640203) (lf 8560145025396877279270) (lf 10478164998020038606860)) (node (lf 8412670172896167502018) (lf 94565516656684) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1008928926440472734) (lf 1035937872975020104) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244315) (lf 107764488560708) (lf 3244315) (lf 3244315))) (node (node (lf 6778363941) (lf 125351036928024) (lf 8560199086184591867974) (lf 6778363941)) (node (lf 50032947060803) (lf 963870381587251254) (lf 50032947060803) (lf 50032947060803)) (node (lf 8781695141208057757862) (lf 123159530176596) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359063) (lf 7010483398720960593928) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9195012228) (lf 7516389383) (lf 7010456384819777716246) (lf 9195012228)) (node (lf 30239992635415) (lf 774704905331245084) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916741) (lf 13422362682) (lf 14295916741) (lf 14295916741)) (node (lf 1007699) (lf 137999850315814) (lf 1007699) (lf 1007699))) (node (node (lf 1286277) (lf 918844284206678088) (lf 972878685319921696) (lf 1286277)) (node (lf 12953575609) (lf 8412679153700431380508) (lf 12953575609) (lf 12953575609)) (node (lf 136904298930391) (lf 9150539929242110165056) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105581) (lf 1130514567479771162) (lf 2105581) (lf 2105581))) (node (node (lf 6375596059) (lf 1138794) (lf 882809992917844030) (lf 6375596059)) (node (lf 127007486189767) (lf 900814490588217388) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709890961569) (lf 8412679180088710447180) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244331) (lf 1130512371275055172) (lf 3244331) (lf 3244331))) (node (node (lf 7046750217) (lf 963880277192015896) (lf 7046750217) (lf 7046750217)) (node (lf 12249124504285601103884) (lf 105565330604086) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129454227529) (lf 117655261102166) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408225) (lf 8560036922513145774088) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 7305793433487435923464) (lf 1138821)) (node (lf 33538124849165) (lf 117653784674328) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695947) (lf 8265105215404137693238) (lf 1695947) (lf 1695947)) (node (lf 61030211084331) (lf 1035951066443415642) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 112711552835717) (lf 963864887317676076) (lf 855785094336987158) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 954848888547131420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 1117010363385823290) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 1044909888595886088) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233367) (lf 117656804606038) (lf 1071947978161569828) (lf 48930482233367)) (node (lf 14161600707) (lf 125354795368476) (lf 14161600707) (lf 14161600707)) (node (lf 6241869909) (lf 136352327729216) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 138001863180324) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293657) (lf 85769423388696) (lf 1044953873154637912) (lf 53330676293657)) (node (lf 57729259970569) (lf 963864885371519020) (lf 57729259970569) (lf 57729259970569)) (node (lf 107598678076773038304280612) (lf 125358016593996) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440961) (lf 1071978764957499486) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 3408249) (lf 6272568601973985820684) (lf 872488965)) (node (lf 1433771) (lf 123152819290136) (lf 1433771) (lf 1433771)) (node (lf 15034073292) (lf 8486529194683838267446) (lf 15034073292) (lf 15034073292)) (node (lf 7584194605) (lf 16643981402) (lf 7584194605) (lf 7584194605))) (node (node (lf 1302667) (lf 1026920779927552054) (lf 8191327228716233981974) (lf 1302667)) (node (lf 94905178124558541550665770) (lf 864776897878818844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 15301640250) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164312) (lf 1130514566540247052) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85232590957989897477251082) (lf 1106010) (lf 8781415882289246978086) (lf 85232590957989897477251082)) (node (lf 117111747289283) (lf 819749697295401004) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008927826794610844) (lf 9150548940839411433544) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3293455) (lf 1130534359494672422) (lf 3293455) (lf 3293455))) (node (node (lf 2617548835) (lf 963870381587218456) (lf 8781623061066245931070) (lf 2617548835)) (node (lf 15638012101) (lf 9150611975841031946284) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798918) (lf 9150548947436481200212) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162443) (lf 5903651732698609958920) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 9059893259) (lf 7453340366678639755276) (lf 581639)) (node (lf 1466419) (lf 6715389547731715719196) (lf 1466419) (lf 1466419)) (node (lf 963886882651390098) (lf 954868679756480570) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 131407076245678) (lf 1117018059967430756) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1237139) (lf 126453166161978) (lf 747685501624156192) (lf 1237139)) (node (lf 11732412989545260630046) (lf 9150503880653881835548) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526963769369) (lf 109964048269376) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007723) (lf 1130522263792844822) (lf 1007723) (lf 1007723))) (node (node (lf 10537361549) (lf 126453166243942) (lf 8191246172719034187814) (lf 10537361549)) (node (lf 8412670172895966150788) (lf 7822284272944942678060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690018337) (lf 1117002666804592712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490077) (lf 138003608961118) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120685952352403462) (lf 136347495383064) (lf 8560289158177139441734) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 100062672142390) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 125358553464916) (lf 1908841) (lf 1908841)) (node (lf 3277145) (lf 7969714090555602108424) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13422895238) (lf 1105944) (lf 720658406167543830) (lf 13422895238)) (node (lf 65424633159703) (lf 7084369465202851627036) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804037) (lf 112157300195386) (lf 14832804037) (lf 14832804037)) (node (lf 2056439) (lf 1130480481410842632) (lf 2056439) (lf 2056439))) (node (node (lf 116558702723204) (lf 13422911560) (lf 7969849211738563002400) (lf 116558702723204)) (node (lf 12953526433) (lf 117658213859356) (lf 12953526433) (lf 12953526433)) (node (lf 136903762026697) (lf 8412679173491640680512) (lf 136903762026697) (lf 136903762026697)) (node (lf 17249018081) (lf 137999446999072) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805829787) (lf 1138800) (lf 999903583229689918) (lf 10805829787)) (node (lf 127008023044291) (lf 8412634126500250615852) (lf 127008023044291) (lf 127008023044291)) (node (lf 17248821409) (lf 117661435084876) (lf 17248821409) (lf 17248821409)) (node (lf 3457325) (lf 1130525565414785092) (lf 3457325) (lf 3457325))) (node (node (lf 1400875) (lf 1117002666804314136) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 109963377180726) (lf 13758980237) (lf 13758980237)) (node (lf 7047258185) (lf 1008923971792142422) (lf 7047258185) (lf 7047258185)) (node (lf 3539297) (lf 8560054936911655288840) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 972878683709308936) (lf 155653)) (node (lf 90068884478223274941366282) (lf 1026932871938015256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738445) (lf 8486421108292781178934) (lf 14832738445) (lf 14832738445)) (node (lf 136904835916005) (lf 9150611998930776129622) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 614411) (lf 819740903148535836) (lf 101165136379926) (lf 614411)) (node (lf 11437512784544503480342) (lf 819740900128636956) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48934106488855) (lf 116554273030202) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 1130494775062216712) (lf 2056403) (lf 2056403))) (node (node (lf 84023517438318590189256710) (lf 1026932874287022156) (lf 8191237162221244547104) (lf 84023517438318590189256710)) (node (lf 4765294659) (lf 85769423896604) (lf 4765294659) (lf 4765294659)) (node (lf 1117015867454570696) (lf 12885639232) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3187075) (lf 1130511269347491872) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 819740897712504856) (lf 972885284000301124) (lf 12819095707)) (node (lf 8486466157489772093574) (lf 7896161321232462676012) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7181492323) (lf 1117004865827717196) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 1130531063107223622) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3457393) (lf 8191246156226359771144) (lf 1204359)) (node (lf 15906218155) (lf 117655261069336) (lf 15906218155) (lf 15906218155)) (node (lf 14966972619) (lf 117659958689846) (lf 14966972619) (lf 14966972619)) (node (lf 58830516477995) (lf 1117018059967332442) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 918828892453707914) (lf 11543085067) (lf 1044936278686892054) (lf 918828892453707914)) (node (lf 9076653868811560468630) (lf 1035913683047759900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 7516930106) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 1130488178260787212) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573015638421454856) (lf 117657073172566) (lf 130854232637476) (lf 10330573015638421454856)) (node (lf 1613893) (lf 1116978477548781596) (lf 1613893) (lf 1613893)) (node (lf 6510321693) (lf 7896161336625625464904) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 138004279394340) (lf 3326217) (lf 3326217))) (node (node (lf 87046201075363972785569808) (lf 864785690750451736) (lf 7305793463174249873470) (lf 87046201075363972785569808)) (node (lf 12101532535098123517960) (lf 94565114265644) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 130307766132933) (lf 112157703094348) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178821) (lf 7010393326728413020168) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 828747003226963980) (lf 4630814725)) (node (lf 12819226795) (lf 125351842578456) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1035927977370370102) (lf 6107603027) (lf 6107603027)) (node (lf 15906676909) (lf 15033253984) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 1116992772206690358) (lf 882790193923653658) (lf 1695879)) (node (lf 4094124061) (lf 900805693421453340) (lf 4094124061) (lf 4094124061)) (node (lf 66526426882121) (lf 136347495776314) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775325369) (lf 1130491477466808342) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86871821664394) (lf 15033491552) (lf 972878685722574886) (lf 86871821664394)) (node (lf 112713432342661) (lf 918828887084318764) (lf 112713432342661) (lf 112713432342661)) (node (lf 12913153249393756454942) (lf 9150593976835685220424) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 1130514568553513002) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 12214255640) (lf 8191246189211708604484) (lf 11476983971)) (node (lf 15638143177) (lf 1116987273641803820) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777063) (lf 1117009263874228308) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342675) (lf 7231817306008113594376) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1122313) (lf 116557292929048) (lf 8560199054298754662412) (lf 1122313)) (node (lf 12282388643) (lf 7822194192156302082076) (lf 12282388643) (lf 12282388643)) (node (lf 12544308438262711230546) (lf 105560230330426) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 202317723697256) (lf 1117019159479058534) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 12013723795) (lf 136348770959418) (lf 828753601639006240) (lf 12013723795)) (node (lf 105015575691422) (lf 8486457122796149047324) (lf 105015575691422) (lf 105015575691422)) (node (lf 103972048106303450790821912) (lf 918839884214009920) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 893021) (lf 137999044345882) (lf 893021) (lf 893021))) (node (node (lf 1302559) (lf 15436177510) (lf 972878685991010346) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 8486367059599694495788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101321437) (lf 7896161338824648720460) (lf 15101321437) (lf 15101321437)) (node (lf 3277089) (lf 1130514569895690302) (lf 3277089) (lf 3277089))) (node (node (lf 819750800901554310) (lf 963875879145439256) (lf 8560289168072744091736) (lf 819750800901554310)) (node (lf 927853687049044106) (lf 7527136373262611120182) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66528037642343) (lf 1117009263874359380) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473755) (lf 1044909887320260616) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286731) (lf 3424615) (lf 7231979435594699227144) (lf 286731)) (node (lf 783720904639398026) (lf 1008922871206674456) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 8412670160794827784246) (lf 1695823) (lf 1695823)) (node (lf 1117020816129425608) (lf 117655261233238) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1663115) (lf 1026906486276390940) (lf 1044917583901655062) (lf 1663115)) (node (lf 135802505339063) (lf 819740901202378780) (lf 135802505339063) (lf 135802505339063)) (node (lf 65427317907527) (lf 116555749425210) (lf 65427317907527) (lf 65427317907527)) (node (lf 1728691) (lf 1130507969201946632) (lf 1728691) (lf 1728691))) (node (node (lf 118209782210711) (lf 963886877550231636) (lf 8191246169420499304480) (lf 118209782210711)) (node (lf 5570617411) (lf 1008892085552283676) (lf 5570617411) (lf 5570617411)) (node (lf 52232909905947) (lf 123158187999296) (lf 52232909905947) (lf 52232909905947)) (node (lf 3252619) (lf 1130522264463933472) (lf 3252619) (lf 3252619))) (node (node (lf 14966841503) (lf 918820090991050776) (lf 972886383511928902) (lf 14966841503)) (node (lf 57729259987013) (lf 954857686116761644) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504007363) (lf 1008918473831350348) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 1130531063375659082) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3359091) (lf 8191327221019652587528) (lf 1335435)) (node (lf 1433647) (lf 7114276888) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1116992771199811638) (lf 16040845519) (lf 16040845519)) (node (lf 1941613) (lf 1117019159478976602) (lf 1941613) (lf 1941613))) (node (node (lf 647185) (lf 864791193341919286) (lf 8191210135125922136086) (lf 647185)) (node (lf 16711688377) (lf 10469457948) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061571222) (lf 1035951066443415610) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 765688910721662988) (lf 16577781943) (lf 16577781943))) (node (node (lf 32437539397651) (lf 14362001419) (lf 1071961172301299748) (lf 32437539397651)) (node (lf 55531042086981) (lf 136349911810076) (lf 55531042086981) (lf 55531042086981)) (node (lf 105180088500219139439820828) (lf 954873079279550536) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3260685) (lf 1130507971215212582) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454621) (lf 1008900880973791256) (lf 7969885257028256448574) (lf 123708011454621)) (node (lf 110514274869385) (lf 8412724198492798189612) (lf 110514274869385) (lf 110514274869385)) (node (lf 129757741859012) (lf 13691125836) (lf 129757741859012) (lf 129757741859012)) (node (lf 3211591) (lf 675614713312362504) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155205) (lf 3391869) (lf 828753600296828940) (lf 1155205)) (node (lf 16040583343) (lf 1117019159478976536) (lf 16040583343) (lf 16040583343)) (node (lf 6107586579) (lf 1116992771199942710) (lf 6107586579) (lf 6107586579)) (node (lf 62129856929895) (lf 1035953265735155812) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 927837191354269830) (lf 109960491499578) (lf 7453232287984164061210) (lf 927837191354269830)) (node (lf 1564735) (lf 7822338307344378200092) (lf 1564735) (lf 1564735)) (node (lf 66526963769429) (lf 16643981370) (lf 66526963769429) (lf 66526963769429)) (node (lf 136904835801273) (lf 138001058545686) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129505521691) (lf 125353654616164) (lf 7305766428382346068006) (lf 51129505521691)) (node (lf 125908377247941) (lf 1026915279751823404) (lf 125908377247941) (lf 125908377247941)) (node (lf 1008928926440472734) (lf 1026930673720262728) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522841) (lf 1130534359763107882) (lf 3522841) (lf 3522841))) (node (node (lf 15235113123) (lf 117653516009496) (lf 8560262135479863541828) (lf 15235113123)) (node (lf 8560262138234951729288) (lf 136350985551916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131407143297191) (lf 1008922871877861460) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 720650709586149384) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852274697) (lf 125351036649479) (lf 693636808403271702) (lf 40133852274697)) (node (lf 1499191) (lf 8412490002516081475612) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 109957203165242) (lf 119311307530437) (lf 119311307530437)) (node (lf 974931) (lf 917610) (lf 974931) (lf 974931))) (node (node (lf 1286291) (lf 105562445135936) (lf 855785095008075808) (lf 1286291)) (node (lf 1441187619047702560) (lf 116558702215196) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 119311441764553) (lf 8412670166292385923136) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105595) (lf 1130507970409906202) (lf 2105595) (lf 2105595))) (node (node (lf 6375612447) (lf 868359) (lf 8560172049193664806954) (lf 6375612447)) (node (lf 118210990497987) (lf 105564659515436) (lf 118210990497987) (lf 118210990497987)) (node (lf 17248821471) (lf 954875278705459276) (lf 17248821471) (lf 17248821471)) (node (lf 3457321) (lf 1044939575409836094) (lf 3457321) (lf 3457321))) (node (node (lf 8486322024707295297670) (lf 105560632983576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 8265006136212335362102) (lf 1679437) (lf 1679437)) (node (lf 8121032807) (lf 136353669906516) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 7231871349203642138632) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3441003) (lf 8191210127429340741640) (lf 548899)) (node (lf 1417261) (lf 116555749425176) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 9150539923744552026166) (lf 6375989319) (lf 6375989319)) (node (lf 136355080093896) (lf 14362214486) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 80999653353768227677749252) (lf 94567328596012) (lf 7969741119849947774998) (lf 80999653353768227677749252)) (node (lf 105015642841255) (lf 864776894657544220) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 1008923970718318650) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958549) (lf 1130522262853320712) (lf 958549) (lf 958549))) (node (node (lf 963870386419851398) (lf 1117009264881107028) (lf 8560262115688654241824) (lf 963870386419851398)) (node (lf 14161584323) (lf 1026906484061798428) (lf 14161584323) (lf 14161584323)) (node (lf 104576584816600607743361050) (lf 126456722931776) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326211) (lf 138000118136868) (lf 3326211) (lf 3326211))) (node (node (lf 53328528777241) (lf 1008892084880637976) (lf 999910180299456586) (lf 53328528777241)) (node (lf 57729259986953) (lf 963864884297777196) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139018789) (lf 1026932872340865100) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 1130531064315183192) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3506547) (lf 8781695088973470040072) (lf 1597603)) (node (lf 4228243495) (lf 1026943867054456856) (lf 4228243495) (lf 4228243495)) (node (lf 15101173961) (lf 1008906379606097974) (lf 15101173961) (lf 15101173961)) (node (lf 7315742765) (lf 868442) (lf 7315742765) (lf 7315742765))) (node (node (lf 647199) (lf 954863185889493046) (lf 8191246163922941165590) (lf 647199)) (node (lf 34638576115755) (lf 7896071240443822080028) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 15033172026) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 1130512367516958732) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738707987) (lf 9329049690) (lf 1071984262045827108) (lf 50031738707987)) (node (lf 112713432342723) (lf 7822239236948668891180) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832804045) (lf 8265105225299742343240) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 1130522264866586662) (lf 3211535) (lf 3211535))) (node (node (lf 123158188531870) (lf 11543085080) (lf 7969903271426765963326) (lf 123158188531870)) (node (lf 128107668906183) (lf 123156845821996) (lf 128107668906183) (lf 128107668906183)) (node (lf 61029942616103) (lf 8486466160781729382484) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408201) (lf 7231799291609604079624) (lf 3408201) (lf 3408201)))) (node (node (node (lf 73735) (lf 3506557) (lf 855785093665898508) (lf 73735)) (node (lf 12886327468) (lf 136347495825432) (lf 12886327468) (lf 12886327468)) (node (lf 14295916691) (lf 136351656640566) (lf 14295916691) (lf 14295916691)) (node (lf 16040902830) (lf 125351842627684) (lf 16040902830) (lf 16040902830))) (node (node (lf 1204243) (lf 123154631229498) (lf 882806692369694746) (lf 1204243)) (node (lf 96111964126363120197550110) (lf 8412634117704157593628) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526426865689) (lf 8265042170506912530496) (lf 66526426865689) (lf 66526426865689)) (node (lf 1121531562716496056) (lf 1130512368188047382) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478164998020239958028) (lf 15301959780) (lf 8781505954281794551846) (lf 10478164998020239958028)) (node (lf 7822338331541218279556) (lf 1116987273641410604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 122609909481630) (lf 9150620998433449492552) (lf 122609909481630) (lf 122609909481630)) (node (lf 3375389) (lf 138001998348358) (lf 3375389) (lf 3375389))) (node (node (lf 6778298373) (lf 126450682773528) (lf 8191327255104513048646) (lf 6778298373)) (node (lf 58829979623499) (lf 100061598400566) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076843046387410583718) (lf 8486529211176512684116) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424599) (lf 7231844327605877866504) (lf 3424599) (lf 3424599)))) (node (node (node (lf 109960357789828) (lf 9060614168) (lf 7969687076654419230742) (lf 109960357789828)) (node (lf 34638307581975) (lf 9150359765465805717532) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237829) (lf 954875276826345530) (lf 121510599237829) (lf 121510599237829)) (node (lf 811091) (lf 138000118751274) (lf 811091) (lf 811091))) (node (node (lf 14295474309) (lf 109960491647048) (lf 999900283084193824) (lf 14295474309)) (node (lf 106115691389089) (lf 963856089278496796) (lf 106115691389089) (lf 106115691389089)) (node (lf 136903762043081) (lf 116561118134336) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105565) (lf 1130522264061280282) (lf 2105565) (lf 2105565))) (node (node (lf 4228112407) (lf 136348502524016) (lf 891817192172601406) (lf 4228112407)) (node (lf 127008023060679) (lf 109962706092076) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101304993) (lf 8486466156383682871372) (lf 15101304993) (lf 15101304993)) (node (lf 3260715) (lf 1130522266879852612) (lf 3260715) (lf 3260715))) (node (node (lf 7046733833) (lf 109957203165208) (lf 7046733833) (lf 7046733833)) (node (lf 13758980293) (lf 900819987072614454) (lf 13758980293) (lf 13758980293)) (node (lf 7584161893) (lf 1117010363385856086) (lf 7584161893) (lf 7584161893)) (node (lf 3440993) (lf 8781397851398063046664) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 7969876220142187741192) (lf 1204357)) (node (lf 11068532865973856059428) (lf 1008923970718318616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1695943) (lf 8412679167994082541622) (lf 1695943) (lf 1695943)) (node (lf 59930564976683) (lf 123152416637018) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112711552966797) (lf 94567328858156) (lf 882806692101259286) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 963856087936090140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881943) (lf 14362001466) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 1130531058946473992) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945346057) (lf 1026938371845161046) (lf 104465953177636) (lf 48929945346057)) (node (lf 15235342531) (lf 1035913683719208988) (lf 15235342531) (lf 15235342531)) (node (lf 6241869901) (lf 918844281186779208) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 138001997414436) (lf 3178761) (lf 3178761))) (node (node (lf 87045020344130017658339344) (lf 1116978477548142616) (lf 1071975470918910040) (lf 87045020344130017658339344)) (node (lf 57730333745161) (lf 963864885774172204) (lf 57730333745161) (lf 57730333745161)) (node (lf 107598678076771388835266596) (lf 1035940071595622476) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473729) (lf 1130534363252768862) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 828744804203675660) (lf 2483101701)) (node (lf 1433767) (lf 1117015860944044056) (lf 1433767) (lf 1433767)) (node (lf 15034073288) (lf 1026920777712959542) (lf 15034073288) (lf 15034073288)) (node (lf 7315693645) (lf 1026943867859796064) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433739) (lf 1035927978913873974) (lf 8560262110191096102934) (lf 1433739)) (node (lf 94905178124558541550665754) (lf 9150449837458353291292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603545) (lf 126450951569466) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693419988130267224) (lf 1130525561656688652) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 85232590957989897410068490) (lf 737291) (lf 855785095410728998) (lf 85232590957989897410068490)) (node (lf 125907840311491) (lf 819749697698054188) (lf 125907840311491) (lf 125907840311491)) (node (lf 1826911) (lf 117661166649416) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 138001058709546) (lf 3326223) (lf 3326223))) (node (node (lf 2885984291) (lf 1008906378532012056) (lf 8560289153779092930622) (lf 2885984291)) (node (lf 13490495625) (lf 125355869110316) (lf 13490495625) (lf 13490495625)) (node (lf 108203214782563847118798886) (lf 117661971955796) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 693629111821877256) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 85771235328024) (lf 7453367388276404027404) (lf 1122439)) (node (lf 3959873587) (lf 774704901707366428) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 963875879145439290) (lf 1744981) (lf 1744981)) (node (lf 131407076245678) (lf 15301738596) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1269907) (lf 9060565050) (lf 101165807468576) (lf 1269907)) (node (lf 105565935550638) (lf 112160655638556) (lf 105565935550638) (lf 105565935550638)) (node (lf 66526426767385) (lf 7822338327135587500096) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007707) (lf 1130525562327777302) (lf 1007707) (lf 1007707))) (node (node (lf 10805813389) (lf 1117019160485757030) (lf 8560262118987189125158) (lf 10805813389)) (node (lf 8412670172896167501956) (lf 7896071249239915102252) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1585320401457348696) (lf 13422641224) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522845) (lf 138004280049768) (lf 3522845) (lf 3522845))) (node (node (lf 100617059360931) (lf 475160) (lf 8781650087062056714310) (lf 100617059360931)) (node (lf 99740291179273090748661770) (lf 100063074795574) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243941) (lf 1035944470044786772) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342681) (lf 8191075019440519381000) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1138699) (lf 196619) (lf 828750302432985110) (lf 1138699)) (node (lf 11437260579116744491030) (lf 7379517370382741323804) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 990910679573217476) (lf 112157702848570) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023651) (lf 1130485978969063432) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 954875280248963148) (lf 8191210140623480274976) (lf 1237015)) (node (lf 17248559289) (lf 1008892084881145884) (lf 17248559289) (lf 17248559289)) (node (lf 136904298930377) (lf 963875880487796800) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018049) (lf 1130494776672829472) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805829783) (lf 16644104312) (lf 1044939579503476798) (lf 10805829783)) (node (lf 127008023109831) (lf 918828889097732140) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445746397716005191840) (lf 1008918473160212556) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522861) (lf 1130534361507938372) (lf 3522861) (lf 3522861))) (node (node (lf 58827026571307) (lf 13422362648) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 7822338321638029361206) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642313) (lf 9150593984532266614870) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375461) (lf 855785093397463048) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 999900281473581064) (lf 286725)) (node (lf 90068884532267570048622602) (lf 1117004865827602456) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906480269) (lf 9150503894947532996662) (lf 15906480269) (lf 15906480269)) (node (lf 128108608659657) (lf 125358687682646) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1155211) (lf 85771235573788) (lf 891795194289356822) (lf 1155211)) (node (lf 101717107957911) (lf 8264961085922410414108) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641470535) (lf 1008922871206674490) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056371) (lf 1130496974085505032) (lf 2056371) (lf 2056371))) (node (node (lf 84023517546408279848181766) (lf 112159515082828) (lf 8560172043696106668064) (lf 84023517546408279848181766)) (node (lf 5033730115) (lf 1116978477548650524) (lf 5033730115) (lf 5033730115)) (node (lf 1117015867454554312) (lf 8412724209487914467392) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195139) (lf 1130512368859136032) (lf 3195139) (lf 3195139))) (node (node (lf 14966579355) (lf 85765799510040) (lf 999906881764573252) (lf 14966579355)) (node (lf 8486466157489704943750) (lf 954857685043019820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504023779) (lf 13690945612) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 1130534361642156102) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3482023) (lf 8560181037701221892104) (lf 1335431)) (node (lf 130303739125901) (lf 1117010363385823256) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 1035927976699183158) (lf 16040714443) (lf 16040714443)) (node (lf 109412288176133265261609034) (lf 15301640282) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7527046286980775231620) (lf 11543863340) (lf 1071957876451164182) (lf 7527046286980775231620)) (node (lf 12953526455) (lf 85769020981276) (lf 12953526455) (lf 12953526455)) (node (lf 122609976533143) (lf 136347495645242) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 1130491476795719692) (lf 16712130775) (lf 16712130775))) (node (node (lf 1261056276323049480) (lf 117656804786262) (lf 972881979022753828) (lf 1261056276323049480)) (node (lf 46734412161093) (lf 10469851164) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 954873078205808712) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 138004682096676) (lf 3178765) (lf 3178765))) (node (node (lf 106113677910173) (lf 954857684640038936) (lf 7969876249829001691198) (lf 106113677910173)) (node (lf 13490512069) (lf 94565516918828) (lf 13490512069) (lf 13490512069)) (node (lf 1062977070778040516) (lf 1117004865827848268) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3195205) (lf 8559919828922833928200) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 7010456379322219577356) (lf 9463472261)) (node (lf 16040452267) (lf 1117018059967332376) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 9150620988537844842550) (lf 5704933443) (lf 5704933443)) (node (lf 15906480301) (lf 1117015860944175200) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433759) (lf 12214919222) (lf 828753601236353050) (lf 1433759)) (node (lf 4362575917) (lf 8265042150715703230492) (lf 4362575917) (lf 4362575917)) (node (lf 48934106505241) (lf 868410) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303956185305) (lf 137998775910422) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1286173) (lf 15033171979) (lf 999900283486847014) (lf 1286173)) (node (lf 125908377215173) (lf 954857684640153644) (lf 125908377215173) (lf 125908377215173)) (node (lf 12913148743045081579550) (lf 123158724870216) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293463) (lf 1130522265135022122) (lf 3293463) (lf 3293463))) (node (node (lf 12013854883) (lf 105557411708952) (lf 8560181070686570725444) (lf 12013854883)) (node (lf 14564270217) (lf 11543593004) (lf 14564270217) (lf 14564270217)) (node (lf 135805324288199) (lf 14227816532) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375445) (lf 7305604282303086018568) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1677795333) (lf 117656804573208) (lf 8781559983183671934988) (lf 1677795333)) (node (lf 12282388627) (lf 7895981168451274506268) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623812) (lf 105560632983610) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974965) (lf 15435956326) (lf 974965) (lf 974965))) (node (node (lf 14161207443) (lf 475147) (lf 7453232291282698944544) (lf 14161207443)) (node (lf 1581121) (lf 954848890023739420) (lf 1581121) (lf 1581121)) (node (lf 103972048137830297584074776) (lf 918839884616663104) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 892989) (lf 1130494776270176282) (lf 892989) (lf 892989))) (node (node (lf 2214846491) (lf 9329049706) (lf 1044936280029069354) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 864785693569187884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321433) (lf 954875277229064268) (lf 15101321433) (lf 15101321433)) (node (lf 3227943) (lf 1130522266477199422) (lf 3227943) (lf 3227943))) (node (node (lf 1035923583015338118) (lf 105559156588568) (lf 8781650096957661364312) (lf 1035923583015338118)) (node (lf 113263389532298) (lf 7822284278442500816950) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129454243913) (lf 14227947604) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490139) (lf 1071931485487136776) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3457383) (lf 7305766411889671651336) (lf 548875)) (node (lf 95669055742090) (lf 1026937269984591896) (lf 95669055742090) (lf 95669055742090)) (node (lf 5302214727) (lf 8486457137089800208438) (lf 5302214727) (lf 5302214727)) (node (lf 136355080093924) (lf 1117010363385987158) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1155085) (lf 85771236016156) (lf 828753600967917590) (lf 1155085)) (node (lf 101717107859607) (lf 819740901605031964) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 1117009263874179130) (lf 52232641372183) (lf 52232641372183)) (node (lf 1126035161941164210) (lf 1130511267736879112) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 819742003734659206) (lf 116557561413716) (lf 8560181050895361425440) (lf 819742003734659206)) (node (lf 6644359235) (lf 1008892085954936860) (lf 6644359235) (lf 6644359235)) (node (lf 52232909840411) (lf 8486529200181396406336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 1130525562998865952) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104918) (lf 954848888546885656) (lf 999907981276201030) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 954857686519414828) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007331) (lf 1008918474234003532) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 1130534361910591562) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597579) (lf 3391859) (lf 8560262102494514708488) (lf 1597579)) (node (lf 3154468903) (lf 7516930072) (lf 3154468903) (lf 3154468903)) (node (lf 13893214409) (lf 12214550582) (lf 13893214409) (lf 13893214409)) (node (lf 7584194667) (lf 15435874394) (lf 7584194667) (lf 7584194667))) (node (node (lf 253963) (lf 900819990360948790) (lf 8560145016600784257046) (lf 253963)) (node (lf 136352328261814) (lf 7379562406379015110684) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076770979996205891734) (lf 123152416636986) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577650871) (lf 1130496974353940492) (lf 16577650871) (lf 16577650871))) (node (node (lf 50029725442067) (lf 14362435670) (lf 999907975236206628) (lf 50029725442067)) (node (lf 97926681115943860034904130) (lf 819749694074175532) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101305045) (lf 9150539933640156676168) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 1130511269750145062) (lf 3293453) (lf 3293453))) (node (node (lf 105563922088092) (lf 1026915279751708696) (lf 8191246185913173721150) (lf 105563922088092)) (node (lf 14564270279) (lf 8486511174787770613804) (lf 14564270279) (lf 14564270279)) (node (lf 129757943210180) (lf 136353133035596) (lf 129757943210180) (lf 129757943210180)) (node (lf 3227975) (lf 6272568599774962565128) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 7453232280287582666764) (lf 13221601413)) (node (lf 12953444525) (lf 15435874328) (lf 12953444525) (lf 12953444525)) (node (lf 102157552558725185994768402) (lf 12214681654) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856929871) (lf 1035953266137808996) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1140957193) (lf 116557561364538) (lf 8560036932408750424090) (lf 1140957193)) (node (lf 35738356244535) (lf 7896125283639350624284) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287332377) (lf 7822320312737077985344) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153058410315186392) (lf 855766400424722454) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10478164998020239958042) (lf 1117018060974129252) (lf 7969849215037097885734) (lf 10478164998020239958042)) (node (lf 125907840311429) (lf 1035922479140782124) (lf 125907840311429) (lf 125907840311429)) (node (lf 123160269340830) (lf 9150611991234194735176) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162395) (lf 104465953628222) (lf 3162395) (lf 3162395))) (node (node (lf 1017911383730471075) (lf 6040272920) (lf 8560289157077627813956) (lf 1017911383730471075)) (node (lf 1663051) (lf 864791188308705334) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 1008922872280514644) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490133) (lf 6125039683181291503624) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4899151881) (lf 125353386082328) (lf 6125012669280108625942) (lf 4899151881)) (node (lf 34638307680295) (lf 8486276978811053899804) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368595) (lf 1008916274136809530) (lf 14564368595) (lf 14564368595)) (node (lf 974899) (lf 16643981418) (lf 974899) (lf 974899))) (node (node (lf 14295474323) (lf 12885426187) (lf 882806692772347936) (lf 14295474323)) (node (lf 175926223028256) (lf 963856088204754972) (lf 175926223028256) (lf 175926223028256)) (node (lf 136903762043093) (lf 8486457142587358347328) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056429) (lf 1130511268944838682) (lf 2056429) (lf 2056429))) (node (node (lf 2080595991) (lf 1106026) (lf 8560181056392919564330) (lf 2080595991)) (node (lf 127007083520195) (lf 7527172396562072010796) (lf 127007083520195) (lf 127007083520195)) (node (lf 15101321377) (lf 9150539935839179931724) (lf 15101321377) (lf 15101321377)) (node (lf 3522857) (lf 1130531062570352702) (lf 3522857) (lf 3522857))) (node (node (lf 2617548809) (lf 12885426200) (lf 2617548809) (lf 2617548809)) (node (lf 42336231399437) (lf 8412580088802280210486) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274569) (lf 1008923970718351446) (lf 7047274569) (lf 7047274569)) (node (lf 3318163) (lf 7305658325498614562824) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 8560145008904202862600) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 1117009263874179096) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731143) (lf 116560447045686) (lf 7449731143) (lf 7449731143)) (node (lf 136355080077512) (lf 136353804124246) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81000833945388945089052676) (lf 864785695783780396) (lf 8560036930209727168534) (lf 81000833945388945089052676)) (node (lf 105015642742935) (lf 900805692213379100) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 117654858416186) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 1130525561388253192) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 14228185172) (lf 8781695102167609573408) (lf 7896026205551422750854)) (node (lf 15235326147) (lf 1026906484464451612) (lf 15235326147) (lf 15235326147)) (node (lf 1810525) (lf 12885770304) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 16845832228) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293661) (lf 1026906483658555416) (lf 1044946176573243466) (lf 53330676293661)) (node (lf 57730333745221) (lf 8265105209906579554348) (lf 57730333745221) (lf 57730333745221)) (node (lf 59930162274341) (lf 1026932872743518284) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375425) (lf 1130534362850115672) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 5682272791614206427148) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 1035951066443415576) (lf 7449468967) (lf 7449468967)) (node (lf 123159128408264) (lf 9150593966940080570422) (lf 123159128408264) (lf 123159128408264)) (node (lf 7584194661) (lf 136347495825498) (lf 7584194661) (lf 7584194661))) (node (node (lf 647215) (lf 963870384875814966) (lf 8560181045397803286550) (lf 647215)) (node (lf 34638576115739) (lf 8265006121918684200988) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287348821) (lf 125351842578490) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264583272) (lf 909804098395127820) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85231410240267290920763402) (lf 136348502523994) (lf 828755801064947750) (lf 85231410240267290920763402)) (node (lf 117111478853827) (lf 819749696221659180) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832803997) (lf 8412679177889687191624) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 1130525563401519142) (lf 3244303) (lf 3244303))) (node (node (lf 123158188531868) (lf 918834384642424856) (lf 8191327250706466537534) (lf 123158188531868)) (node (lf 128106595147913) (lf 1026915280154820652) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731273252903) (lf 963886875604074580) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 7969669054559328321544) (lf 3457353) (lf 3457353)))) (node (node (node (lf 188423) (lf 3539325) (lf 972878683977744396) (lf 188423)) (node (lf 1573038) (lf 917528) (lf 1573038) (lf 1573038)) (node (lf 14430134467) (lf 900825483422728250) (lf 14430134467) (lf 14430134467)) (node (lf 131407076245678) (lf 1117018059967381604) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 125353654517818) (lf 1044936278955327514) (lf 1812127763)) (node (lf 11732417495893935505438) (lf 918820093004709916) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526963769417) (lf 8412616123096857378880) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058409375531192) (lf 909809595953266710) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10805813403) (lf 126453166194790) (lf 8191237165519779430438) (lf 10805813403)) (node (lf 8412634141899923931268) (lf 11543199788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 126457259802696) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 138002266783818) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 7114014744) (lf 8560262136579375169606) (lf 1368103)) (node (lf 58829979639883) (lf 1026920777309962294) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266164902) (lf 1026937270790029396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178841) (lf 7305631303900850290696) (lf 3178841) (lf 3178841)))) (node (node (node (lf 109960357789828) (lf 9329049624) (lf 8191048005539336503318) (lf 109960357789828)) (node (lf 65425170161703) (lf 94568469331996) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832836821) (lf 112156226453562) (lf 14832836821) (lf 14832836821)) (node (lf 679987) (lf 138002266234954) (lf 679987) (lf 679987))) (node (node (lf 1745053) (lf 1026930675263766600) (lf 1044936279357980704) (lf 1745053)) (node (lf 141300197744825) (lf 963856089681149980) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709622493385) (lf 963875879414054976) (lf 123709622493385) (lf 123709622493385)) (node (lf 1941725) (lf 1130525562596212762) (lf 1941725) (lf 1941725))) (node (node (lf 6375596055) (lf 136348770959472) (lf 909831590682116158) (lf 6375596055)) (node (lf 118211393151171) (lf 918828888023990316) (lf 118211393151171) (lf 118211393151171)) (node (lf 17248821465) (lf 963882477960216652) (lf 17248821465) (lf 17248821465)) (node (lf 3309867) (lf 999906877268279364) (lf 3309867) (lf 3309867))) (node (node (lf 162734700544036) (lf 1008916274136809496) (lf 162734700544036) (lf 162734700544036)) (node (lf 14832738507) (lf 8265042165009354391606) (lf 14832738507) (lf 14832738507)) (node (lf 66527500738633) (lf 14362034262) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490145) (lf 828755799051681800) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 8191237149027105013768) (lf 1335429)) (node (lf 11068532865973856059404) (lf 1026938369496236056) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1827023) (lf 8486466144289054965814) (lf 1827023) (lf 1827023)) (node (lf 61030076801099) (lf 1117015860944044122) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 774704907278172292) (lf 94567328989228) (lf 891813891356016662) (lf 774704907278172292)) (node (lf 9076653869361651925142) (lf 85767947239452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 125351037190202) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 1130534357481406472) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233353) (lf 1035945571099918422) (lf 108863999754276) (lf 48930482233353)) (node (lf 14161633475) (lf 9150620974244193681436) (lf 14161633475) (lf 14161633475)) (node (lf 6241869853) (lf 8265060189303468556360) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 138002265882660) (lf 3211529) (lf 3211529))) (node (node (lf 87046200935750735069642768) (lf 10469212184) (lf 1044957171689521246) (lf 87046200935750735069642768)) (node (lf 12101532535098123534404) (lf 9150548925446248644652) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 107598678076773038304034852) (lf 1035940071998275660) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506497) (lf 1130534363923857512) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 7453160222693544607756) (lf 4630585349)) (node (lf 1564847) (lf 15033171992) (lf 1564847) (lf 1564847)) (node (lf 15034056904) (lf 1026920778115612726) (lf 15034056904) (lf 15034056904)) (node (lf 7315693613) (lf 125359358771296) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695883) (lf 1035927979182309430) (lf 8781623039076013375510) (lf 1695883)) (node (lf 94905178115550791936065562) (lf 105563585773596) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287348809) (lf 1117019159478976570) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956299961) (lf 1044912087619141644) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 711654513434574986) (lf 1138778) (lf 882806693175001126) (lf 711654513434574986)) (node (lf 125908377182403) (lf 9150404810258172526636) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690034775) (lf 1035937872303833160) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 1130507971483648042) (lf 3162391) (lf 3162391))) (node (node (lf 2886000675) (lf 1026920777309929496) (lf 8781650082664010203198) (lf 2886000675)) (node (lf 128107668906181) (lf 9150620983040286703660) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608643271) (lf 1008922871206723668) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375437) (lf 6272586614173472079880) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1237127) (lf 94567328481304) (lf 7453376395475658784780) (lf 1237127)) (node (lf 1499315) (lf 7084324429206577840156) (lf 1499315) (lf 1499315)) (node (lf 48933972369477) (lf 1008911876090232890) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657386792662171752) (lf 136354743648356) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1466515) (lf 9329000506) (lf 855771894291660832) (lf 1466515)) (node (lf 105565935550622) (lf 954848888949997596) (lf 105565935550622) (lf 105565935550622)) (node (lf 103972048137830297584173128) (lf 918839883140268096) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1007675) (lf 1130531059885998102) (lf 1007675) (lf 1007675))) (node (node (lf 14832378013) (lf 1117019160754192486) (lf 8560289140584953397286) (lf 14832378013)) (node (lf 1630279) (lf 864785692495446060) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517664) (lf 1117002666804641864) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178785) (lf 138004682702958) (lf 3178785) (lf 3178785))) (node (node (lf 127005338427555) (lf 900825483422728216) (lf 8781695123058330501190) (lf 127005338427555)) (node (lf 99740291233317385855918090) (lf 1116992771199549494) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500755045) (lf 9150621005030519259220) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 8560009900915381501960) (lf 3359067) (lf 3359067)))) (node (node (node (lf 106507) (lf 1138712) (lf 7010483406417541988374) (lf 106507)) (node (lf 11437512784544503578662) (lf 7527091322972686172188) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 1117004865827602490) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 1130488177992351752) (lf 2023635) (lf 2023635))) (node (node (lf 30238650343447) (lf 954875280517398604) (lf 8560145022098342395936) (lf 30238650343447)) (node (lf 17248559265) (lf 1026906483659063324) (lf 17248559265) (lf 17248559265)) (node (lf 1008925627905638600) (lf 963875880890449984) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17248821441) (lf 1130496975696117792) (lf 17248821441) (lf 17248821441))) (node (node (lf 12819112095) (lf 16643981323) (lf 1071961177267748926) (lf 12819112095)) (node (lf 7896134315035445444742) (lf 918828889500385324) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859683) (lf 1026932871938129996) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 1130514570432561222) (lf 3359031) (lf 3359031))) (node (node (lf 58827831877675) (lf 954875276826345496) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738501) (lf 7896125297933001785398) (lf 14832738501) (lf 14832738501)) (node (lf 8121098345) (lf 123159664394326) (lf 8121098345) (lf 8121098345)) (node (lf 3391845) (lf 882806691161735176) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 1044936277747367944) (lf 548869)) (node (lf 90068884532267569981440010) (lf 13690830872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 112162400469046) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915977) (lf 9150621006130030886998) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1269899) (lf 85770967400476) (lf 972859988789985302) (lf 1269899)) (node (lf 105015777091751) (lf 8412535038512355262492) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641470487) (lf 1035944469373550650) (lf 52232641470487) (lf 52232641470487)) (node (lf 1859795) (lf 138001058430984) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 1117004867103031372) (lf 7453376406470775062560) (lf 84023517546408279781031942)) (node (lf 5570601027) (lf 10469720092) (lf 5570601027) (lf 5570601027)) (node (lf 52233044189211) (lf 1008911877164236864) (lf 52233044189211) (lf 52233044189211)) (node (lf 3219847) (lf 1130514567882424352) (lf 3219847) (lf 3219847))) (node (node (lf 12819095703) (lf 864776894657298456) (lf 1044942878038360132) (lf 12819095703)) (node (lf 1646665) (lf 8265096202707324796972) (lf 1646665) (lf 1646665)) (node (lf 15369789635) (lf 8412724216084984234060) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 1130522267282505802) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597575) (lf 3506545) (lf 7969903241739952013320) (lf 1597575)) (node (lf 15906218125) (lf 14362001432) (lf 15906218125) (lf 15906218125)) (node (lf 14966972615) (lf 100062672404534) (lf 14966972615) (lf 14966972615)) (node (lf 109412288176133265261609002) (lf 126450951569498) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 139275) (lf 100059450884103) (lf 7305766419586253045782) (lf 139275)) (node (lf 16711622839) (lf 85769423634460) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 737338) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 137998104821772) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1117010364392734806) (lf 999903577189629988) (lf 1269787)) (node (lf 55530505183301) (lf 1116978477548830748) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241820701) (lf 8265096218100487585864) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 1130496976098770982) (lf 3195149) (lf 3195149))) (node (node (lf 123705863954589) (lf 963864884028997656) (lf 8191237178713918963774) (lf 123705863954589)) (node (lf 119310502125765) (lf 1116987273641672748) (lf 119310502125765) (lf 119310502125765)) (node (lf 129757943210210) (lf 13691076684) (lf 129757943210210) (lf 129757943210210)) (node (lf 3342661) (lf 5682272789415183171592) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122437) (lf 3219847) (lf 7453178237092054122508) (lf 1122437)) (node (lf 12819226791) (lf 15301640216) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 126456051843126) (lf 6107619411) (lf 6107619411)) (node (lf 130307430383788) (lf 15033303136) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1695903) (lf 12214255627) (lf 7231871359099246788634) (lf 1695903)) (node (lf 4362575901) (lf 9150485866255372320796) (lf 4362575901) (lf 4362575901)) (node (lf 66526426882073) (lf 136347495825466) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956185273) (lf 1130494776001740822) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888236557) (lf 1035953267949748324) (lf 1044936279760633894) (lf 18143888236557)) (node (lf 117111478853765) (lf 963864884029112364) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025162911) (lf 8486529204579442917448) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326231) (lf 1130525563669954602) (lf 3326231) (lf 3326231))) (node (node (lf 15235080355) (lf 112155286781976) (lf 8560199085085080240196) (lf 15235080355)) (node (lf 15638012041) (lf 1116987273641852972) (lf 15638012041) (lf 15638012041)) (node (lf 128108608413863) (lf 8412724220483030745172) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391829) (lf 7969687068957837836296) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899020805) (lf 9060433944) (lf 8560262104693537964044) (lf 4899020805)) (node (lf 1515699) (lf 774704903854850076) (lf 1515699) (lf 1515699)) (node (lf 12544308438262509879364) (lf 1116998268757737530) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007735) (lf 136354877866086) (lf 1007735) (lf 1007735))) (node (node (lf 12013756563) (lf 1138746) (lf 7969741125347505913888) (lf 12013756563)) (node (lf 35738356260897) (lf 954848890426392604) (lf 35738356260897) (lf 35738356260897)) (node (lf 103972048137830297449857048) (lf 112163071557696) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 761917) (lf 1130496975293464602) (lf 761917) (lf 761917))) (node (node (lf 2214846487) (lf 136348502524010) (lf 1071957877793341482) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 864785693971841068) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345490649) (lf 8265096220299510841420) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260711) (lf 999903578733396030) (lf 3260711) (lf 3260711))) (node (node (lf 1035927981061849222) (lf 1008911876090232856) (lf 8781695132953935151192) (lf 1035927981061849222)) (node (lf 112163810721930) (lf 7896071254737473241142) (lf 112163810721930) (lf 112163810721930)) (node (lf 7584161895) (lf 1117009263874408532) (lf 7584161895) (lf 7584161895)) (node (lf 3178845) (lf 828753600028393480) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 7453340364479616499720) (lf 286739)) (node (lf 94569476931722) (lf 1035944469373550616) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 954863183674900534) (lf 6375989323) (lf 6375989323)) (node (lf 128108541542600) (lf 14362165334) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 24740152582149) (lf 1116978478823964700) (lf 7010510428015306260502) (lf 24740152582149)) (node (lf 135802102669479) (lf 9150404801462079504412) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907479) (lf 14227767354) (lf 65427317907479) (lf 65427317907479)) (node (lf 991349) (lf 1130512367248523272) (lf 991349) (lf 991349))) (node (node (lf 963857191810515078) (lf 1026937272333533268) (lf 8560199065293870940192) (lf 963857191810515078)) (node (lf 13356277955) (lf 9150593952646429409308) (lf 13356277955) (lf 13356277955)) (node (lf 104576584825608357357961290) (lf 1026926275673751616) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293443) (lf 1130534359092019232) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 963856087935844376) (lf 1044943977549987910) (lf 1318945)) (node (lf 57730333745223) (lf 9150539918246993887276) (lf 57730333745223) (lf 57730333745223)) (node (lf 1035953273856082082) (lf 9150593979034708475980) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277119) (lf 1130525566756962392) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 3424627) (lf 8781623031379431981064) (lf 1335443)) (node (lf 4228243499) (lf 136347495645208) (lf 4228243499) (lf 4228243499)) (node (lf 15101190349) (lf 8412724203990356328502) (lf 15101190349) (lf 15101190349)) (node (lf 7315742821) (lf 7517061210) (lf 7315742821) (lf 7315742821))) (node (node (lf 385035) (lf 918834388870463542) (lf 8191237156723686408214) (lf 385035)) (node (lf 34638710399019) (lf 7527136358968959959068) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002144061472918) (lf 123152819290170) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1117028512710705334) (lf 1130507969470382092) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 50031738724379) (lf 126453166162010) (lf 1044953867785797668) (lf 50031738724379)) (node (lf 97926090784102505085681668) (lf 7084369473998944649260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305037) (lf 116561655005256) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 1130512369261789222) (lf 3326221) (lf 3326221))) (node (node (lf 123156108132508) (lf 94565516541976) (lf 8560181067388035842110) (lf 123156108132508)) (node (lf 15638012103) (lf 1008900881645305900) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 8265105231896812109908) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 828744803935240200) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1613957) (lf 3441021) (lf 7453250294686092181516) (lf 1613957)) (node (lf 12886327468) (lf 7517061144) (lf 12886327468) (lf 12886327468)) (node (lf 14430150867) (lf 1116992771199991862) (lf 14430150867) (lf 14430150867)) (node (lf 61030076833871) (lf 9150621013826612281444) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731789) (lf 117657073008698) (lf 7453250302382673575962) (lf 2214731789)) (node (lf 35738356211759) (lf 918820091930968092) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526426865737) (lf 7896107289032050409536) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315186360) (lf 1130507970141470742) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127663781805736280076) (lf 1117018061242564708) (lf 8191210143922015158310) (lf 85837127663781805736280076)) (node (lf 125908377182341) (lf 94565114003500) (lf 125908377182341) (lf 125908377182341)) (node (lf 123160269275294) (lf 125357748158536) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195163) (lf 138001461477438) (lf 3195163) (lf 3195163))) (node (node (lf 6778298403) (lf 123151745237016) (lf 8781695121958818873412) (lf 6778298403)) (node (lf 50033081294923) (lf 954863182198292534) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870068535266394278) (lf 9150593983432754987092) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539285) (lf 828750301493461000) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760533807327459983364) (lf 126453166161944) (lf 828747003898052630) (lf 79791760533807327459983364)) (node (lf 34638307680279) (lf 774704904928591900) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832804051) (lf 1035937872303685690) (lf 14832804051) (lf 14832804051)) (node (lf 1007715) (lf 16643981424) (lf 1007715) (lf 1007715))) (node (node (lf 1745043) (lf 12886040640) (lf 891813892027105312) (lf 1745043)) (node (lf 175926223011872) (lf 8265105201110486532124) (lf 175926223011872) (lf 175926223011872)) (node (lf 123709622509769) (lf 954868681635692608) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056413) (lf 1130512368456482842) (lf 2056413) (lf 2056413))) (node (node (lf 4228112411) (lf 868363) (lf 8560262121186212380714) (lf 4228112411)) (node (lf 118211393167559) (lf 8412616112101741101100) (lf 118211393167559) (lf 118211393167559)) (node (lf 15101305049) (lf 116561923440716) (lf 15101305049) (lf 15101305049)) (node (lf 3195179) (lf 1130534361105285182) (lf 3195179) (lf 3195179))) (node (node (lf 7046750245) (lf 954873077803057176) (lf 7046750245) (lf 7046750245)) (node (lf 12249124504285601153036) (lf 864791191529979958) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 66528037642341) (lf 117654858448982) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375457) (lf 7969741112153366380552) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3506539) (lf 8781505937789120135176) (lf 1106053)) (node (lf 24741897609229) (lf 14227767320) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 963870381855916086) (lf 7449862223) (lf 7449862223)) (node (lf 61030211084363) (lf 1026943867054456922) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 81000834017446539126980612) (lf 954857688331354156) (lf 828755799991205910) (lf 81000834017446539126980612)) (node (lf 135801968320663) (lf 918820090991296540) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 117655261069370) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 1044909888193232904) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768329) (lf 14227767307) (lf 101166210138148) (lf 18143619768329)) (node (lf 13624729795) (lf 9150611967044938924060) (lf 13624729795) (lf 13624729795)) (node (lf 6510321755) (lf 12885819456) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 138001460477988) (lf 3514795) (lf 3514795))) (node (node (lf 53328528744465) (lf 1035913683047514136) (lf 999917876880851032) (lf 53328528744465)) (node (lf 48933166948361) (lf 8412679162496524402732) (lf 48933166948361) (lf 48933166948361)) (node (lf 107598678076773038304280644) (lf 9150611993433217990732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408193) (lf 1130531064717836382) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 3375481) (lf 675616912335618060) (lf 1089541)) (node (lf 7449600047) (lf 123152416636952) (lf 7449600047) (lf 7449600047)) (node (lf 13826097352) (lf 123157516910646) (lf 13826097352) (lf 13826097352)) (node (lf 7584194637) (lf 917594) (lf 7584194637) (lf 7584194637))) (node (node (lf 81605370723245044590002182) (lf 100064618561590) (lf 8781541974282720559126) (lf 81605370723245044590002182)) (node (lf 34638576050203) (lf 8412580074508629049372) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106603593) (lf 1117018059967332410) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583256) (lf 909804098797781004) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85232590831888008332066826) (lf 136348770959450) (lf 8560054953404329705510) (lf 85232590831888008332066826)) (node (lf 125907571876035) (lf 8486322023603420708908) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832738461) (lf 963880278534307912) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 1130531060959739942) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 954863182198259736) (lf 8560262132181328658494) (lf 1335331)) (node (lf 14564270277) (lf 1026915280557473836) (lf 14564270277) (lf 14564270277)) (node (lf 61029808136231) (lf 963886876006727764) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 8559964864919107715080) (lf 3490121) (lf 3490121)))) (node (node (node (lf 319495) (lf 3383707) (lf 1044936278015803404) (lf 319495)) (node (lf 1573036) (lf 16643981336) (lf 1573036) (lf 1573036)) (node (lf 14430134419) (lf 918839882200645690) (lf 14430134419) (lf 14430134419)) (node (lf 16040706222) (lf 15301689444) (lf 16040706222) (lf 16040706222))) (node (node (lf 5570256915) (lf 126452897726522) (lf 8191210137324945391642) (lf 5570256915)) (node (lf 11732417495893667069982) (lf 918820093407363100) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332287234073) (lf 900825486107148352) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056315) (lf 1130514567211335702) (lf 2056315) (lf 2056315))) (node (node (lf 88521223397517) (lf 126452897808486) (lf 7969885243834116915238) (lf 88521223397517)) (node (lf 8412670170696942895236) (lf 7379562415175108132908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332690051105) (lf 109958679838792) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440925) (lf 138003206307928) (lf 3440925) (lf 3440925))) (node (node (lf 6912663591) (lf 7516667928) (lf 8781623065464292442182) (lf 6912663591)) (node (lf 58829979607107) (lf 1035927976698921014) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870067985174806694) (lf 9150611997831264501844) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227993) (lf 7453205256490795139080) (lf 3227993) (lf 3227993)))) (node (node (node (lf 109960357789828) (lf 136348502523928) (lf 8559982887014198624278) (lf 109960357789828)) (node (lf 65425170161687) (lf 819740897981153308) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564368581) (lf 1035940071326974010) (lf 14564368581) (lf 14564368581)) (node (lf 111830139851395718072385586) (lf 138004682154094) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1745029) (lf 13422878792) (lf 1071957877122252832) (lf 1745029)) (node (lf 12953575585) (lf 9150548916650155622428) (lf 12953575585) (lf 12953575585)) (node (lf 136904298930389) (lf 8265105220901695832128) (lf 136904298930389) (lf 136904298930389)) (node (lf 140754267504860) (lf 1130534358689366042) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 6375858207) (lf 917515) (lf 972881985465417790) (lf 6375858207)) (node (lf 127007486173379) (lf 8265060173910305767468) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101272225) (lf 9150548943038434689100) (lf 15101272225) (lf 15101272225)) (node (lf 3391789) (lf 999906877670932548) (lf 3391789) (lf 3391789))) (node (node (lf 162734700544008) (lf 1026930672914726936) (lf 162734700544008) (lf 162734700544008)) (node (lf 15906480331) (lf 9150485880549023481910) (lf 15906480331) (lf 15906480331)) (node (lf 8121032805) (lf 8412724221582542372950) (lf 8121032805) (lf 8121032805)) (node (lf 3514795) (lf 7969759126551875895304) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 8560172030501967134728) (lf 1597573)) (node (lf 11068532865973856010252) (lf 1035945568885194776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1958095) (lf 963870383332311094) (lf 1958095) (lf 1958095)) (node (lf 61030076801067) (lf 15033172058) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 918820095354028164) (lf 94567329038380) (lf 972878684648833046) (lf 918820095354028164)) (node (lf 9076626847213796245654) (lf 1008892084880883740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 126450683035706) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 675616918174089228) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261056276323049494) (lf 1035945571368353878) (lf 118759604551716) (lf 1261056276323049494)) (node (lf 15235375299) (lf 126454307012636) (lf 15235375299) (lf 15235375299)) (node (lf 6510321749) (lf 918844282260521032) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 138003205521444) (lf 3227913) (lf 3227913))) (node (node (lf 87046201075363972919820304) (lf 819749693805658136) (lf 1071978769453793374) (lf 87046201075363972919820304)) (node (lf 99135754527523827993837576) (lf 1008900880974168108) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 130307766132963) (lf 9150621000632472748108) (lf 130307766132963) (lf 130307766132963)) (node (lf 3522881) (lf 5534653800828964536328) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 6125012663782550487052) (lf 2483134469)) (node (lf 1958063) (lf 1035953265466703896) (lf 1958063) (lf 1958063)) (node (lf 1728595) (lf 9150611981338590085174) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 1035951067114553440) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302663) (lf 100064887128118) (lf 7010483408616565243930) (lf 1302663)) (node (lf 4362575931) (lf 7527172387765978988572) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769431) (lf 15435874362) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 1130534357749841932) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86871888846986) (lf 123154362925152) (lf 891813892429758502) (lf 86871888846986)) (node (lf 117111747322053) (lf 100067101294636) (lf 117111747322053) (lf 117111747322053)) (node (lf 52232909938767) (lf 1117002666804461640) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 1130511270018580522) (lf 3211543) (lf 3211543))) (node (node (lf 3422871587) (lf 100063074762776) (lf 8781695118660283990078) (lf 3422871587)) (node (lf 119310502109321) (lf 126455380754476) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608643239) (lf 116555346821204) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457357) (lf 828747002958528520) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1368199) (lf 9328607256) (lf 7969903243938975268876) (lf 1368199)) (node (lf 1466531) (lf 7379472334386467536924) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 1026926274868150330) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657386792662171752) (lf 126451354255462) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1728659) (lf 9329049658) (lf 972865486348124192) (lf 1728659)) (node (lf 105565935485086) (lf 8265096193911231774748) (lf 105565935485086) (lf 105565935485086)) (node (lf 103971162662587912732344344) (lf 8265060184905422045248) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007725) (lf 1130534358420930582) (lf 1007725) (lf 1007725))) (node (node (lf 14832345229) (lf 15436144742) (lf 8781650069469870669862) (lf 14832345229)) (node (lf 47834058006599) (lf 8265006130714777223212) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401323098144) (lf 13422690376) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211553) (lf 1130511271360757822) (lf 3211553) (lf 3211553))) (node (node (lf 127005875298467) (lf 918839882200645656) (lf 8560262138778398425162) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 12214288438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 57731273498697) (lf 126458065109076) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391835) (lf 101164196855816) (lf 3391835) (lf 3391835)))) (node (node (node (lf 221195) (lf 774704906874748956) (lf 7231844335302459260950) (lf 221195)) (node (lf 11437512784544503578646) (lf 7822239228152575868956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775721031) (lf 13690830906) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 1130491476527284232) (lf 2023603) (lf 2023603))) (node (node (lf 47832447000599) (lf 963882479503720524) (lf 7305793446681575456800) (lf 47832447000599)) (node (lf 1153027620231119008) (lf 1035913683048022044) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117015867454570708) (lf 117660629778496) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 141303889002688) (lf 138001058627616) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14966595743) (lf 16644137080) (lf 891820490707484740) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 9150503889449974857772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6913040483) (lf 1035940071327088716) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 1130522267014070342) (lf 3408183) (lf 3408183))) (node (node (lf 58827831861283) (lf 112156226453528) (lf 58827831861283) (lf 58827831861283)) (node (lf 15906480325) (lf 8265060179407863906358) (lf 15906480325) (lf 15906480325)) (node (lf 7584161865) (lf 1026938369899003990) (lf 7584161865) (lf 7584161865)) (node (lf 3424613) (lf 891813890416492552) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p35506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d76043935ca6bf021c01c8eaf26bb036c0ac8140a6b7107c32b53599dce18847785227a44e39f29abc41f0cb54c0620f80caa5db01547a38f41260205d4976535384964d4c17153358826103c99a5355830e0a2417152ab81724aaa95dc05d030e4aea9a9c0c70cad4c8e9918ec102ca3b0a9a8c41907d14d3e02d934d876201e29a5cf4324c23d029a4c3e526520fac9a3c03901294d1641a8764a687016c97f53418ec24cfe41a871ea67b0174966533b9d224984747533980ba4c2e0c38289259901ee03d807f01023b94793818326154cde2088415266b3cc49308f2ea667015405b92f7020d4cb606980d526594cc642b8782a65f16cc2db8f82a65b4b3c772532b818e0b8a994c08b24c20f941fc8eb2a64f060c992c0db25394c8e0b3816d1dc14c862408deea5a31a1433c817d25a20a7c171531f9e6216dc7be531d908e1c9a960d2471d51482e33b86e9241620aa3fdc67725821fea039c3b100e54c262139308a63705940a380b7012a4c6639888450e4901ce02e804700e5491e20c9246a62f104420a8f7c8e171c2c98ac735016d4c4e05b83650e6a4c4641a87aca61f015c02c8f2ea48f0214923530d861212341b4530ba53a090c0178210a61312942a953078c420c2428683dea60b49847c053038e820402980c0d301aa4b3c77352ff808e01c297ec41901954bee97b80b6a5f320d43a052f78e8220d439a52f58c423b5a979c07f01023b9a978c08502b64aaa977c8450e791c1e02a8706a55f02dc957871aa5db12340834f199e323a041c68f1a9ebb070c10847038e064b847ae52eb874a0d52974c1bb010210041fc8f7b1f1a010c1828014a5cf16bc1b452e585ca066a971d2d90eb94b8617892df850e0b6a381cf250e063ce40f68e9d25bb011491952db85ca09ac16d52c9848e0a7a95fc15b0359055e0ab813e8e071c0c05c92be8e074b24376870304514afe11e92bf05bd4ace423874e8e073afc96492d51e1e033c959823d00fa084c1088f25005e00cc01f92cf1dee051c04987250e061d3495f82df018e062c0c383e91f363b7c7c680d50a1a04da96cc8450f514b5e3a788470e654b560be823d05ee0b7a964d2c91eb94b4e05b92af0eb904fe043813ea55b4ab40a380851d7d4a96342867900ba017c14f92a4a5a305f417982de8e0f035405b87310e661cd438187070e161d743a78741033a04dc29e8102a59f060c94e52cd81b20432965c74310321d9a964c23d258e0a9412752c785e20b6a962c23d05c54b0e11e82dea583215c41552bf85e23d7295cc0892571491e1fc83e48ed3022c92347118e221da295ec04500e120464268810a5770a2408652b98486083295bc28905e60b6a95ac08702aa04fa1dfc3bf00ed4ace0b1816502ce3bdc76f92b1810e03840a152af908a1cc2956c145028e3afc955c04b01394aa6209840f254f3e149308f8ca54b02fc06082e280ef016c03b4823854e1b3a38ac71510454a8e3768681009216aa950c04924394a7e3778683068a11ea94ec08702850b76341867906fe0e0421384aa85b70b7406282daa537031c16f5299867e1e06299847a8e331c643c0529789da1b4294ac1c5038e1a32949c1d504f94a4627c928f8c0e1b3235bc4630f9a1adc38bc71710814a3629181930ab90536097814ca4f349e43c1528b8d4e1bec15486d0a5131e74175528785d609fc3cac7950efb215c3be528581921542941c68f0d6d4a0607f827e905f20bc33b47578eae1f2641e87c88fbb1f7442b87528e931c5c3a4527f80da13147da47898fca1fdc3c4527d8f8a49ee42b87dca4f3215c41b47d190ae1f4293bc68d005e00c42c752758d421304939c0ff092549c6120820aa4df13dc37c86cc8897110c225832f002a1e8c4228700a4db1acc935c55b24d320ec41e87f2a4cf169437a847aa4cb1a4c25b844108c1498e00d803106a50f8618b83e0a4c3022c210831707d1497e2de868c8dab1be436a525da48a1b4a92dc427031212942a55259818e06ba92bc06106fe1aa41be52558f5e494e40c8742a4a30184210924f86fe16f42e2868ca49b02f40618034a4971ba43ff883d109d4926030842106f9491e21183e8a48b1a942a4524380b60f1403952418856032a91fc0df08b148f633d8687095548ee20e923982fe152a91bc6fb0da948d635186d2a467016c038523181b203e2917c6450ded48b62b692288783016c1e08074a4570be412a44af847e19621f0c08b08420f82254c4af0cfa12a22b9c5790ae61bda2b5c56b0ac61bda914c41d0875489e748850d1d29489625584a90d52153290dc08b0622486a2a6c41b00c20e94187837e8a9315340638548a44705fc2b69221883a153a90fc05b08360ec41bf521d80b60eec039521b87e610641f0521988360ec41be52178d1609a290ac6e905d2212c4268796a4271a6c26c86b6a4231914341920f8a6e1bda906c50f0dd21f74905c85710914826122820ca40f1a3c35a8599240b20e43fec84d0ff9480e3748779104a2142900c64523ff14bc37b51fd8db6146c1e98512a3f710c406551f98d0e19f42e985cd0492078a8fbc68f0c02135435d51f58d1e1a6c35b51f3a3e60afc1638aa6a3e72ae41618c6488a711442298034a3e318e433151ef8dba096c16682bf057147b628b86db0a7a111c28751eb83ae07d2359c68f0d65) (ReplayFast.packedGroup 6 0xfac10983e526ca3b5c76486210cae3b7a96fc08100fa3b249d18ea0a59b103c2098ed724c23b4a95bc14502814ad60c181791e0203440c28f6902c6031c05c805326ba036c757814100fa051405b840f08264d247b1476782c6031437682291df24b94127464f845a06f404087370ece02dc0ec85af0c9e196c9548f9a993b08f49b3406580ca07b464e8f149e4705e495a4f1f80ba05ec96647758fda1dd264ec06503da32741198f1725aa3c7a64ec6b100ca4adc0f68c9d1e2e3c7e77c933926d91e4606c849a8e730b5c3c68791106a1fb43b2873903b202dc2d78417095e4aa235cc6b91ded32763588c9d00ca4adc0f6806900da014c77c8117023a3b1477c81691e3e036496f82a51e454b7e24d8f2125623b8c03f805d021a044405c80c708fa127478d8413016e1cd441a87ad06c60c0418483e91e393c8e78f8f230d621a0437683c325be185423b85aaa73f032421d52df8d0219e41e182550c26140411f849d0bad126e02e81890936043a95bc6850cf24b5417c82ad054605ec0d6815b24561bb411c822904ad1ae615b8f4a80cb019403486b100a63ca496f8ee527424e9c35c807f1e66047477d817b27524adc9cf82f9016e06b4398814502b621147888ea90e4a024c1098217049e4eae11c8f26a75308ac91546b98d623ca49d093a701b2017479586b9046e08ac79c8657018e0954152810ca7434ce4763811725aa3bea35cd3a11d5201f496f8ee51e524adc64e806500d201b435880531e564e9c06c86b91df64e7c0a380d900ba01f479492b71e6e02dc98d87310e6a1cdc1f58845106a206439287ad0f1e024c10993a9021e044405c80c504d6083479382b705b14ea623e849d1e5e0d8c18083031e5a013c23b83bd06a51ae602e80fb09661a3c0c7817b023e043c3a5847d093a126c3d08f2f1e6a210c20986b9016e1a5c39d83670f631e4c3d853a78d0a19e476382a3022e0ab417c8efaa5bf021c95880db1d8e050408b81551df54ade95b8f2b02de05cc96f52b7a64e3b940b681651d8e4adc77d53a19e524d7477293a7274205b40b2816f1d8e3bec95b8f2aa74f08ac9d18f27045e3cac9d2c2f104a94e8e042822104194e8664e8f370d624d74772807f009601a40368053273e02dc39a88350f5a4e8423b83bd0a0211f49d1840106a54e8e180830f06c63cba9d0d39f0d021bb479685ab0c2a18341d985af1e5e0c0c1b2539f88164cdc79c939d847e195a98cd319016d4e6e39980b6a5af0adc05b92d7026932760f981f1193a3c429c0c0d1019a3bec0ab8ea8a5bf3b949588ec6993b17640f885f703e632749c986810dda4e5496f85a71e2e3c4c9c0935d1dc60adc65c5381a72a1bb41149380a733058c09f9322a72f3c4c9cac08912d94e4e3428268993b1a147888269054a017c34086ed0f064b8417c85a71e2e3be4015802f0066070c7898a47022e3b14958810d1dc6031c0c482b707d23c8464e850d1e393b669858ed8a7230adc09a538f80a60334049806f271b4cfc394538b81aa04029c4c2b704014e1e28b84470a7a14429c2c53d1c794e0e168883ea70308ec127537f858a0bba7aec23904213ba60cb8f5d054a3ba23c2c84d0f094dee02980d102ce066c08092f90ec13ba677492b1032e1a1433c932705393d7677481972562021c34286790dda4c9c9ae82a304763d74114824ea6db045c7624ee9a68639f49bd936d26f6065c34286791dd20a9414e4ee9a6f6065c34286791dd20a9414d4ee9832e0a34774537ba6de4dde772937583da3b8a396c7750fda1cb29b7c23b04a94b4e41d879892db070c12082108e1f1dd400a87ed0e1d1e0e11d81e28ed71ad429fc6e91072213442542d1904a1daa0cbc783198a065c04392b126ba036c0a0929d028a05540628163030a29444b582d10a7e045c0368c4d12da19e434180ff04e6383c6ad8efb09620dcc0f4453f8dda39e462682731d063d747408e850452085c5e242d1a6163b6433c86831d423b0c76d8e7b00fa033c029806d05a2383c25883ad1ab50b469b58c4d05a238cc29e853f25a6067a985cf0b1d86047473d4f0b8236046473f4ed99db23c2c08b8e92832f1e0c9b5936f032e3b04528930b268639f2985c1171dd20be4770496b817e4bfa0cbc78300ba03640868111018a031c0b1817b03123bd498581970cae3bda0cbcee108fa01743778237082e25bc4b58a511c8615640c981971de62c9405b849d02c21cd4777804b248e20d40388ef10f5a39f4184806d06c54c2e37786eb0af613bc03c8e7d14a201b46ad46b78d1e110c26985190d6d1c5e38b87cc8f071e0c66247df909a1f7a3c1c7831a2a25b44b8937514a24ddc77582f326163b8408b92ff1cf94dde06d932702824ddc0aa80f11e0201c408b8e8aa6eb4dd47a747838dae0afc626825b05761e0c42b87ef05ca0b6c7a7937701f63bac33c8683055a4dec29d8a5101fe38cc70784ab09da12cc2788de51c8614649bec1990abd4dee0438f69030a036c0a1483b907a20ea9bcc739016d4dde77592b11d9d4c2e98593271d811f1e42687c6a6eb4c9c774537387d23d8a9b8c2111e794dae172936b19894dbe9b58c62a6db0bc4774536b989a0b3468a53699ec610447b75365810e4d929b3c18305c54d96107820d005e4d8e062929c82af05e40ab53618bba481a958c1812561)) (q (ReplayFast.packedGroup 6 0x3bac97d807f01aa1c040a2816103361d843b193a3106a206479e87090e3e1d0439b822d020602dc23e92e700de00541c3835f06020df47b052e780763c5a380c27325f64aa40808eeb01aa01fc0c780fb031a045c0688163018e02e4029930300de1c6c42287010e7a0054081830108fa0fa42a48f630aaa4b9a981c0b9006e00e401e8eaf256e3d7a973c1011dd601fc068816300a601bc38d871f108a20d43808761002a067418292e71ebd4bee06280b9036e06f49b852a9831e03ec080818d070e4aa47af838d072e3d847b284990aca1522954c1011dd6035403f818f01f6063408b80d102c6031c02992a902061cf442287250eba4b9c0ce8555086a0fac20093471d5d4b9e05c81471d5e012c95bc401013d4aa606380bf08fa15242b28f6509063d84187837c9f2f1d443a78835108e1d043af81031f17067423e85550a911d9e16689da8e730b94972464f8072051c04942d7825e2c92167d3750203031c06280b90d0a19e49588183030a05e432782d7059e040415193811e6a3bec97392a91e4e4d941088213005e00cc0a083e9028a3cc40418c2d0e724e8c40c8ea90e56024a080c0c7018a4e547cb87271f160402393c08100fa020c75681fba48e3d0a080d395059e0b5c0bc818302c6014c0fd8f3d1dfa034408b8727016e1cd4080883500064c0a393d395018e031411b86571e95040616b8179272a3bf408b80d11f2e0b3c0b180c50172014c3988735108a20d4392875d0e82040495b80d305ca05040a2824f272e084c04941fb85ae05e40c181630172014c39381fb022e3c043b3822f0072036c05b81410e62051442287250126085c77c41fb8e4e0b3c16b818302c6014c0fd800326be040411792fa83f71c9c7cb82cf05ae060c0b180c7018a02fc05c805303f60504017803101a60fa4080874310321cdc3d780b7045e08c40f28f631ede16bc2e5930d1ec11c9e066872683f73e5c0c18163018e031402981fb0e4e4e5c05b822f0462195c7b75397859e0b5c0bc873710321d9c39c8a308ecf4d747524727824e3ba40bc80c7018a03447529247272e3c1a0fdc145272a049c774817902c6014c04680cd0e4e07ec10b80b70e6221143ae87668e4f03347cb82cf05ae060c0b180c7017e014c049938f0e521c9c1c38835108e1d043998105016e11f4246822f04623d847b785cb07053e5e9ca82cf05ae05e40c2818302c6031405c80531ed23c347a380d1022e02041178f97016e1cc439a8845106a1c943ae8741256e040417280d300060504127814526ba084c0498eba9f2f061406380c51eda3e249308f81082a195c7cd4f6d818e031420684111f023e6c2e1c5cb0cb50b3e167818504d6193c79a8f21272a3d1c0938ee9018e031405f80b903e6078c7cb80330b860fa47cd86211f110b3e16b864f02f2060c0b180c7018a02e40298f6d27023cac77d8117266a4b9c9548f2726ca0844109802f006605041f481451e62020c16788470e4e024c9d18ea8859f1ccc3af80b7059e066a954c64f266a060c7959381024e3ba40b180c7018a014c040822f016e1cd441a87ad25523cc4310936d8cae3ce2973c03926ba3aa295ac053007a0e6403752a98c9e4cd416b80c70172014c93083e91e5e0c04188848d06c60e347964f6d818e03147b68f8b882e195c9544f6da72a060c97387a90f5a211441a87250e6a4db47c58f3d256a08c47b781f30b863db27c5d36d25ce1eb441a8735272a05e40b18053275a3bf406881f31f163d2404185c3016e4ebe11b8f4aa75b4db497387ad106a1cd40938ee902f2058c06380c500a6020411780b701a23e2c9cbc6210cae3c3a9b6d2e70f5a20d439a81790306058c02993971e2e3be4040822f01a202da973c2d726da4b9c78cc0c70172014c0318f1d24c20fa478d83010622123478c8362a5cf4db47c541eb818e031405f80b91ec649841f48f6100660c0424692e703d53e2e9ca826b05ae05e40c281832562058c06380c5017e02e402986790d06078c0f4802f006605041f481451e0e3d8c7a180d1022e020411780b70e6207cc4228f8b0eba171c0cd8f7d09620b349d4c48d19354db69ca826b05ae049c77480c5017e014c9b686211e2607cc0f48f490b5e171c9868f40a6db09ac16b80c5017e014c0f485af261a3e0c7c28f250b8e07cc7ce4f838b96170c78d81f31f050b5e16b826b26d94e9e1c68364a59b16bc0f242d7a562061476d92cd03063b3c3278ec7272a3b2411781791d8603440b18053010202dc39b88190f1e058c06282d727430b9412a45c3818e03142e1865aa6db4ac43278ec7272a3b240938ee9018e031405f80b90f0607a4762803303e60fa476e8ed70b86188476f536783da3b1299cc4172551193e062864f04a94b7e78392611e091ce63b1874302c602e4029811702020414069853d028205140ce464f82f207b49b392df030a058c06380c50172014c17293390466193c7898f212746084475381b700fa1ce29b3c0d11df1193e11992df024e3ba40c28163018e0314029864f10321e3c16b52b782c602e40298117256d4ce60c18f16a56f04040cd80d3256d4b7e0c192df04e607b478b52e5818a095296fd2b1030a3b6c96681831d9e08cc0bc8ec301a2049c7748163018e031405c805325be02dc39888450e4a4d74750803901b605040a280950126) (q (ReplayFast.packedGroup 6 0x66a9d3c50d160d4e5e0b1817b02fe3b247a3848d0a1a1512758c22f275d0b3e9c0935f0202019c9ca92f302c6031c06280bf0172014c1e683e507d20fcc92383eb059e3d2c79f8237259a02da167c301003e00c401993810202019c9ca92f302c6031405f8053045e02dc16792cd1dda3ac415b8039272e4c6c0bd8f02a72f14ec1ae86790d0612c49d48ed0a59b1cd441a87ad060200cc029838d259a0d92167c10100ce4e54979938102c6014c11780b70e6a20d43d680c5017e4e5c0bf92cd059d4e5e0808067272a4bcc9c0816300a608bc05b8731108a1e8c3778161272e3c0c01e838d065e116c07c5397845e4e040808067272a4bcc029939703123bd47bc93a71d754e5e11793810202019c9ca92f300a64e5c7688ea11d824e9e01e931aa72f0404033939525e64e040b18053045e02dc39a88350e821cc4422871b018a02fc08b93971dda00f41c6806ea72f4e2c13581e2a7034d7c1ae8067272a04040b18053082a104c9828ef71e961c0c7cd92471ede05fc0c48ebf056e3c3c76f814726eb045c97d5373a65a3da40be8f0ca6e34b84765536d828e2a52968c6211989193e11782b70022004c09d83d7040d123e01981e284ef104413b42cf818e02e40298f8924c20fa47c0830106220b3a13bd2d1082e193a137c27704de482a243c0d50a1a187430b813b026e150c2a282b50a46123c243920a8c9f10540bf864e83d749847c4407b82c601ec05b8735106a1eb47b181eb24c209ac7b0848d2665080e03393951e7a040497980c70172014c01d81bb002a080c180862126e54cd608b937aa62f045c9c55305a62e3e142068f8ca5bf3da40c48ece9e9f1cc405b4e71a48e3d8a033c0c7018a195c033407b881e104c7b192611ec1019e03d818700ce309e6138235046e3caa613cf3904663dba033c0670e733ce40f68f2484eb491c75f40678e72019c13a8f348c9f4c147c442cfa74e3de213ac1ed1e41019e0808067059e3b92033c07b02f6019c99a8efa80cf105c96f816300a601fc05b8735106a1eb403382750e6e20643f58731108a1c9403d817b0202031405c8e711e9e309c2868f43041a4e8c109864f1d71309e03d817b02c6031c2a185550ab24db47a08c271e894db608080c50dde4e8c0b08b07028e07b47534f4f8dde3cc4793850d274605847548147160d39c620b92df02c6014c03f80b70e6a20d43d6806704ea1cdc40c87eb0e66211c3dd807b030e1a0433c86d706ba175c7a78e711e563cc4286830907be329c2a285431c5a160c30b82b50562122c242855724153d3e20b816300a601fc05b8731108a1c9406280b90b6e3cb410693a3042607b43278ea69e5b3d0c2868e2c84eb031c06280b900a60f341f4803306020c441088f3f1e4e0b9c9a54067882e4b7c0b1805300fe02dc39b88190f1e1cd441a87ad0e622114392807b02f6061c06380b904ea49841f283e907d60c0418892471e9e3cb40338eb3028e4d22796c07f1e5a3aa401e81470129019e03f80530b6e0d94033838d26363ac27a7c0531df63c1478182e78b6e4e9a13ac1630c9a09d47a78f6284eb1b5c15b82d5194e0b6466282e70a1a142c283861f0c323cc473a826d84ea09b4905464d8c9a3c029b3c62119414b7e03d817b030e1ce408080c501a203347708f011e1a3c3c75293a3248e3bf4326cf07056e18842868ca080f701ec3264f4f8a1a3c563108e328e7301ec0c4864da6ce3b1a03dc6850cf203ec03d864d0e723d3c16582a31e294b46208841525bd3c560f68ef903da09cc78a82f917e13d3e03d92d11e023d3c17c92e4a68f188479e52d1818a03ec03d864d25a24cd60f68ef8a65b05fc0c58f00905b21344168676a61b084c10053039dea05fc77052e7818e30a62bb8c27875a10ea326c07b01f6040406380c501721a1433c86831dca3bec968817f05463cac79a864d0e021434798926107d23cbc2588033091a084479382b719351c0661682cd194d193603d8efb02fe3cd406280fb25a23cac34286790546040477286830c9a3c9c15b8bdf194e14344ed8f3101fe49842588c9a8c9b01ec77d817f1e6a03140808ee5018e02e4108803307d23cc42868d0305f23ca203dc64d0e0201ec13592c71e5101ee39c864d0e02062c79a9335265a01ec0808ee5022e03440b180c7018a014c9c5937b0e86051c40c8ea90e6e4e8c05b8f2704624db23c6c47706a51c0697281ed05e23c52326c739022e0344080816300a61c043268eeb01aa4e2c9bd873d028a2114954871b25ce01ba326d3030e0207b407d86850cf20a8c39c81011dc6058c08b80d1046607b406380c500a601fc06a938b26f61d0c3a08819106a1cdc3c680b705a6195c0978f25184e193461453038e02063c07d8101031a1ce408b8163018a014c7728f2b27164c343a08ea9106a1e349d18f27045e0adc1694701831e03ec080818d0e72034402987011dca3cac9868ea9268e0514981535f818e031432b5347a61a3aa40808ee5022e03440b180c500a64bec15b93a31e4d4c360808ee500fe1ce408b80d102c6031405c8053028e066c97d8763056e2064793872b041a084c01c8092a60701fc0b180c7018a4e8c7938f11045e0adc0dd92ab0426080432b876f1e72211c99b939aa5f7035403f8f9702691c060c78101022e03440b180c7018a02fc02986ef04e6) (ReplayFast.packedGroup 6 0xb4c180838708fa0df2102c147016a04b409792a7255a3afc1ea83cf042631e41028f2525d21dc4311c8350e11186e9a584111e9500160c6818b00ce4e5438380050aaf3ac49e04005831a0624383812f028a01ec0808067272a4bcc0b180b900a602dc39887330e6a211442388350e361d743a7876f0f761d0476883df24c20014787932d1e0e193c31083db040a0fac048821301463a92002c12d0a3a04bc0a28189031601ec0808067272a4bcc0b180530dae05240a38557022e0b4c9c5847d088e09ac2a485550342186c00286190c3e18847b18e7504dd001608b810100ce4e549798053040e4dac00292a900dd186e13586d71cee3dbc953936b0c46186c13743df828a3c140a38eb325560f7c78d4ed18202019c9ca92f302c6014c05b8735106a1d0403d80c5017e3d0477e8ec9022e4e2c789826b03e607a42e38f488e0f01ec03380c7018a3e0c32d418d80f60404033939525e6058c02982031eda3b440c693070e0608c405b87310e6a211441a875d0e823c643838edb25b63c32383cf1900ce4e5403d820302023b440c693070e0608c47b692f302c6143496f92611e0e1c1c76b52df80f60404033939525e6058c7828ed30e0f045c3834f198202019c9ca92f300f63db40b1805304063b440c693070e0608c405b8733108e1dbc0a2812f1e324b7c7c04f19825e05140808067272a4bcc03d8f6d02c6014c1018ed1031a4c1c3818231016e1cd441a87ad0e66211c3b7850d26e649847838ed7028e3ae495582131e314dce28680c71e0a3df49b8c14726514c1e0338101031a4b8403d80c7018a170c7a94ed180ce01ec7b6939504060404979816300a6061c16782b7045e02dc7688733108e1d3c3b78135001e0804109810100ce4e54979816300a602dc39b88190f1e03149db82d49edb031c062865726723e047b681ea9da30514033939500f6080c0c382cf045e0adc08092f302c6014c05b87330e6e211c40c876f0f1e4d7c7688f811f364b7e7869261028e3e2475d86212556084c1024ed1859e08bc15b850d254e0b547688f0524c21932768c19113b50b3e7b08f6924c214347b14203a69614347a3407b8202019c9ca92f302c6014c9af938100f63bdc7739397046202da095c6211ec501ee095807b194e04ac03d9307059e058c02982031da2062c99693751d9d3b46095930727024d7c0808067272a4bcc0b18053031a1c0c76880b704624efc78bc0d51d913b46101812b1da1080e095930727024d7c096820303164efc78b412ba60e0b3c9af835d00ce4e5433c8683031e05f40bf93731e7a3dbc0958ecf096212347b186210a1a37ba03dc07b260e0b3c9c0935f0202019c9ca92f302c6014c96f9371016e4f0c1ae86790d0612c40c693bd0e054dc698382cf0202019c9ca92f302c61ccc423874f026e03549b88ecea5bf01ec98382cf27024d7c0808067272a4bcc0b1805302664b7c05b93bf2787062c9e0cf3d04623dba9dfc067272a04040b180c70172014c0c6870304623bf47648f47091a14341698f430e860fa440c830106221ebc1b1838d1e7d4b7e16781630e621cd442288350eba1d04768853b03164cb47c5d2df022e3e2c1694ed18e6a20d43a08731108a1d7498380670202058c029818d25c23bfc76892db822e066c96d938a9da34c1c9c08067018e031405f80b91db6143476b83e9259a0c447685307859e4e049af810100ce4e54979816300a603ec0c392df1e7a3dbc11880b70e66211c3dd812b260e3d8a095c10100ce4e54979938102c6014c167935f1ede3cf411880b7018e031405f80b907d24b341888f5e80f70b3c9af835d0202019c9ca92f300a619e4341812f02564efc0c7817b02fa05fc9b98ecf09623cf47b7848d046237bc310807aa77f080c0c5935f04061c0c0c3835d00ce4e5433c868309623c5c9dec23127773b247a393ad891a37d278bc203030e019c970938102024e54979816300a602dc39a88350e823bfc76582d3091a3d62101c145059e4e049af810100ce4e54979816300a63cf47b78f010462051c05b8eaf0e664aac4238f1704261c143b782029e330404033939525e6080410281bb1e4a3c843108f18a72f4e049af80670202031c06280bf01724ecc1f492cd06223bb2986c4770a094ade1f583e48aaf3b247508ec525560f7e0dd930c85a7014c08b8102859f0404033939525e64e040b1805326be3ac405b873710321fac39a88350e821ccc42387bb0e9e1cc4422875d0dae0b3c9d982d31e9639cc7a18309272e3bf49d692b725f63d1c28683df0a86329c09b85450c3a185c2ab82b50562035c245920aa56f0c2439988470f761c1439888450f464e040808067272a4bcc05c8053028a3c4c025803b256e027c79f83eb071a0f64198812d039e0052169d35f059e4ecc0808067272a4bcc9c0816300a63ac405b8733108e1dbc15b82d30402084c9dc42d3a6be0b3c9d982b70202019c9ca92f32702058c0298eb1016e1cdc40c878f018a02fc0db93951d62078c13593a105a54ee60628250a76f0b9412753b58d0614ec33c835d0962329c64d850d091a3b5a9d9c067272a04049d8cee926b23bda9d7c62107bd4ade05c92b6a5f7040403393951dce058c02992faa75b019c9ca8efd02023b9c0b180530dde3ab40b08147274e3d1c97dc1891d92045c9c592fb059a)))) (q (q (ReplayFast.packedGroup 6 0x3e341188171056e4e8416a45c39f1a1a0433c85c28c9b14341ef45c38bae4c7c65f44879ec6121c16f43df81120f7a243c2f11ea90f7e4b68f3103da3c7209dc4250cad04ae1788f58820308fc9ad40b5804e032a054c24b0cad01ee0448245042200cc21283e880d7107c033c2450cad001606280c70202001406680671d46491c32b93b280cf001406680c7018a02d40be817f00f64ca4054865700ce01ac7b48f891f360adc9b3406b8152329c03380c5018e001403d86570152033499480b502fe05f40bd86790d060adc7678f6f1ec6188403584ab26423d92035c0b502fa031c03d8067056e30a47b04067818e019c03d80a9016a05fc0bd9395017e3d047648f4700d637d42408f45075a35041be8383061e171c79f83991e9101ae033800500f64e5405a817f1e8e05ec76480d51e8202a4055816300a619e4341847d095615141d687e91a8220d40358741020502a600280cd018e01ec99480b502fe05f40bd8067272a19e434182cf040604ec15b80a91f1204ac2558f870902326a095c07b016a031c00280cd265202a46148f7c815301ec05a817f018a031c0338005019a195c0c69395040605f416782b702f604ec28686211f024b9c7c7811b13a901ee05a817f02fa05ec00280cd00ce4e549af807b01521c24341867906ba12c47b48ecf1ede3abc2469247025637ba054c6830cf20d7425893ba80f71a0c05a817f0cf205ec1ae84b102fa00140668067272a04e409d81fb056e0f7c03d80a887bf4ea41eed2471d7502a69da8f8880f7019c9ca8005019a02d40bf813902fa07ec15b817b027603549af80a902024bcc184850d1f36188403d8f2083f73da4757850d1ce104ee10292471d4104e67a38ead0a1a07ea05ac00501a2019c05a92e11dfd02d600280d1019a3a949238f0700ce4e5477e935f1e1e188478080b5056e0c146508f0307a2100463c40b5800a03440668ea5248e3c1c03393951dfa4d7c7878621015204049798f010c9a0adc78681891d86035477c807b80a600ec0dd870f040d00160338101018e031403d80051dde49842e193b2800b01ec0808067272a4bcc0b180c7018a014c00280b502f605f40bf83cf1eda02dc3998737108e20643a7876f0f761fac1ef85c3027604dc09c8f1682770f7c930848707ba39dc06a813b056e3c547b143dd9dbe0f747b744878dae39cc79e934b1d923d1c7a580d5027638cc161848687bf3b4c7a08f6107bb035413bc2b7027502d6002807b0202019c9ca92f302c6031c062805307ba062c0c483cf26be0f7c05a926104ee04e43a788470e663b2c05b4139826e04e406a82b71d9d09de06280c700ce01ec0c583cf02024e54979816300a6186c13b80b687bf4d7c1ee818b000a01ec063877107be1c1c9308ecb8e124da2383cf0526e24c121efc1450ee24d7c06280c700ce01ec1ee818b079e06240028101272a4bcc0b18053016e1cc43998845108e1c6c3a7876f0f761c1c1ef92611cee035409d82b71e023d8c9548117275e001c0374e779d9e3b5c32793ae87bf3d8415b83de8ee34d7c06280c700ce01ec1ee818b079e06249ca861b1da10f76033939507ba4d7c06280c700f60f3c381823125c23cea1eed35f00ce01ec7b6800502024e54979816300a602dc1ee92e1030e1c0c0808067272a4bcc0b18053016e1ccc42387bb000a1dc473b92611d96004406a93af1dad3b2e73b87711dfe49840808067272a4bcc0b18053016e1cd441a87410e66211c3dd8731108a1c6c0028ecb05a6045c23e8f13275e3d52789c0c7017e014c180800706fa0e1c0374e7780f63d4a3b8c067272a3cea1eec73710321fac39988470f761dbc3a792f302c6031c1ee8139026e004439d82b71ec23dbc93093af1ec51cee39b88190fd61ccc42387bb1e824d2c77e8f4707b20fac2a185550ab23d141d6843487bb058c05c814504de1c1c3848f611e0249840a38f631d5e188402583dd07d6027a384c2b7194d1c1e7878f6f255a0adc109813b001e0802137cefd1e8e150c0c98a3082671cec05b400580f60404033939525e6058c06380c5017e02e4029800502f605f40bf82cf079e080c7b682b7016e1ccc39b884710321d3c3c7935f026649840c6820504de035409a426f856e1b5c28e848f1f1239d42858cc505aa0b6430c861f058e09ba247c2b725a1081676d850d1dad06367cd850d254d04ce9ca8203056e3e042868f7d05b20fa4135848e800b01ec0338163018e03140c6818b031200141e781330e0e02d493085c326d20adc38f870904091c7e76f84111dad1c260299374816b06240c5807b0202019c9ca92f302c6014c7828ed3016a035408b8f968e0f4e547a085c30c350f3e1e7822f04623d842e18f6e879f4e5479e8f410b863ac2099c005031a06240c5807b0202019c9ca92f302c6031c0628053016e1ccc423874f0ede02d493085c304ee04cc09a800f01aa081c97a8ede8267063400282770e6a20d43a08731108a1d740c5853b02c604cc15b8f8b1e0109de39a88350e821cc4422875d0316019c9ca8f3d25f63bf205aced31e823d8406a9390800b06340c4800526be02d4102c2771e1d02d6033939500f6186c05a812d025e051408092f302c6031c05f8053028e081420893291dae3ae47be811725563c74109803b037608043b888350e121c7c3a0801500de) (ReplayFast.packedGroup 6 0x126476b8f8701aa046c0818741106a1d4409a8e7524463c1c0a38eb9010a08ec46b4e759dae0b2c34286791e620a8c46dc27317bd1dbe09c813b002630a4002840b056e10441ea88db11ba1dbc738c23b01951dbe002840b05961a1433c939d260a1dbc79c930904e60a8c5ec4c2986ba0404982461ba6820682009c13b045e05bc09c807f000a014c05b8735106a1d04009861b091e3df498484271dae154c06a847d0932040c08d8f868c37004c09d822f00fe05bc02980b70e6a20d43a081390c321dc4387861a8ee3001430c855308fa014c7c2876f09320354081811b1f29186e09c80050c32154c23e813b045e01fc0b78053016e1cd441a8741056e25b4173876f047e186a3b7cf8526123b7a173c16f00fe0b9a30dc6190596001434286790cae3e14030930911ae0a8c76f827311511866213842b1f09004e09d822f00fe05bc02980b70e6a20d43d68733108e0adc09c853b000a1b5c30d848f1cea196c2a9854f08fa081c0098362840f0e442b28f8680271dbc3a7807f0022004c1858135040e080428e82c90c32483232dc41d0271193e124935a8c3704e430d83d11f19186e09d822f00fe05bc02980b70e6a20d43d68733108e1dbc3a78139000a193c20e826d0aa6153c11f847d06c615941eec3911f2909b60028053083a154c2a7847d06c60da41c885af0cb615947ca413b82de04e403f826d0116108c1f4803307ba3d741e6934b082a3d2c11f813a87bb108c04583e900663d74211808b07d20c041e6805326960f743d688350e6a02dc115813b1d6109b609c800507a21dc41368415260a186c03080890472235a136c771046e05bc09c807f000a014c05b8735106a1eb43a0826d272a3d0c3b28f412612109c764855301aa11f424c810302363d123b2d395061210741eec00500a6154c2a7847d06c60e441ee426d8ee208dc0b7813904da1d924b6c00500a63cbc98484271d8e154c06a847d0932040c08d8f3285ab1594799426d811201fc02980b70272001411c8487041a08441098025036e09b446b82d51ef9235e21380ca85ab1ccc42387050e622114392807f00a63c6c759803b05a909b603f8053016e1ccc42387050e62211439288d7007607b47988ea9061209b246bc733108e1c1439888450e4a01fc0298f1d1d4e0c2401c826d84da024a3b2c23700fe05bc02980b70e6a20d43d680051e863c9c46b8f412612109c3b28ec891af001402983090b6e0da423e878f883a154a3b8c13907a21ce23b2c55301aa09cc23e93328e733d2c044896d0e711c3e124865687bb15947a243d188564e72173c0d504e64cca09cc10102720b9c1e881fb02563da20fdc3dd00fe05bc15b81fa87bb03341ee41fba4c21c3c7cd8f81082a08c402980b70e6a20d43d6876503f63e6c1188f81082a001402986810cf23cd42eb81bd0b6e076446b836704d609cc23e81131db50f4609c82e707a23d1a387d2611f020e3490d8f7887a3001411c82d885cf040409c8f9b1f120b9c06880cd1e1a3aec96a8f69090e0f42385c5b11975187e2db8cba890f08e49d142e782723e241738f69027204ae002823d02560b7a173c10102723e6c173939507a3123c7a342e7820204e47cd841100fe05bc0298237016e1ccc423876f1e6a0b9c7a38621056e06f410342e7827204047cd841100fe05bc0298237016e022439988470e0a1cc44228725027201fc0298239274608341088ebb042606dc01c82d58a16024c1e8826d825a005209cc26d03f604e2167c23b05b107ee11d861e827304e413681010e160b5416780cd047a07ea167c10104da04e438582d5011603241f48311060208ac99c817100fe014c05b8735106a1eb411e81010c9a014c1678f2b05ce3d7a16ac0c9045619e493086810bae4ce40b8807f00a60adc16a80b7019a4ca413a8cbf0b6e4b0216ac22b0cf21a042eb8171090e1cdc40c878f0cf21a042eb82d51e711c2e136861f800a0b660458419016b02d41f442d5997e075c16c413984da498400286790d0604e416a939504063cf412382e305be09ac14a82e525aa3b242588efd01aa123499a812f19350b5616a823905aa09b4045861e8c9b1c0c7b742d5827209b49308101267205c403f80531e963c9c79e82350e1e193438582d48e1f04e411e8f3c85ab1d0400282e304d64bb476493551e7504e616a823b05aa08e409c4487998a32fc3258cc8827304047a58487019a04e216ac26d0116040499c817100fe014c32682d500be4e541018eb1016e486c20c8f3f259a0fa2326c08b000a033409c8211004a4bf216ac1010596309c136808b267205c403f8053016e1cc4422872505aa121c30fc21100664d42285c039012d141e3258b1e890f040499c807f02e20b2c6138053016e1cc442287250cf209b493086810bae022c1018f270b6e32fc0978139083200e495b809485ab022c03f8f4b041a0844109803307ce3c941f583f90076025c75f426d8a1a121c136823d1ec509b6243823b020214347c6864d1e860adc243822b267205c403f805304da02dc03489da84db143479881bd056e331430f86191cea141c285817100fe1b5c3998737108e20643b7878f04020b6416a82c504d9121e080850d1f1a19347a18231267205c403f8053090e02dc0688f0704aa0be47aa4487820214343268f43000a121c39b88190f1e)) (q (ReplayFast.packedGroup 6 0x4c384873710321fac39988470f76001c11d9395002601fc00286d70e7239cc2a282d9194e38cc2a1848b090a3d0c15a82b10c3a185c18483d90a42482a13bc735106a1eb439988470f761d3c0039395002601fc002805303f6154c23e82cf06c607ac008827683f7004c03f8f9b1e8e07ec13a8f88879f24f406542d59da64c5c782427586124eba0f5c735106a1eb49ca87651e8504e60b781711ed1001e003823d000a0b7c17892a5002604e40f582d9273a032c7988703011224c43108f2683d7001c0098139273a1c0c11e800505be0bc495281eb1ea649847aa80cb011224c43108f3a83d704e4003823d000a0b7c17892a500261a0433c835d273a1c0c2eb85b7125e032a09cc007047a001416f82f10272106c7a94139800e08f400282df05e23ca433c841f0d020d742eb80070e06004c0944007800e004c0028139273a19340f58f6100c249847b18275019608e4614427581124d1c49841eb8c9a04b47954139800e3cac00986810cf2106c20f81391ec1001e00980050d0a19e40b78007081607ac2a9854f07a2155413a82d524c24c2424c82a30e3e1c041e7933707bb09cc61643cf80c61dc47ca92230e7a4c2c78788451d490b5620580050a9e004c09386ef260a022c1f292472436488c2b2843302c23dc43838f7f072e2b0a13ac40b000a153c009812706ba1054982808b07ca0b6490d8565086608e43b786b918d507ae13a93391f36105420881eb1d4109d6205939c800f05bc03f8053000e10741e88c27016e1cd441a87ad0e8209d416a896d000e10740b7807f00a6001400983d1184e02dc39a88350f5a1d0413a82d50e6221143ae854f0aaa154c23e80630d0a19e417392230aca0f3c98482a31d863b6438081a084eb00142a9847d0a9e014c3b8856507ba09d2003c013000a196c0038ca7127224f406582b72755001e0b7807f00a6196c9ce8c27016e1cdc40c87eb0e66211c3dd8731108a1c6c0098eb10e1249841ae8061000a3acc00383df26953ace7548f46800f05bc9ce80130a8a150c2aa8007070e10ea003c55508fa004c03f800707b20fac21c4065828e4e9a003cd4100c2014c34086790602001c1c2806f0b9e181c0328e389d63004c34086790bae3ac4750465b883e309c759841b0cb53ace0b7807f00a602dc39b88190fd6004c340867906ba175c7598f351e721514716847f06c216c47998d4107863cda759c0131d6304a400987090e7104b6340867906ba04b2757c8470f753aa6044823901953a9e04583e49d431a0433c8f850bae38b4719864b1c6d30a678a8f3c8cb73cbc1e7c1ed1e350d9e79384871d5109d61ae836306ce0c0418483e9263e3e3209cc64d025b175c094c5b71c59004e0028139002604a406880cd025a09d411e82df010a0bc420e8c2882533a8409c80050cb6153c09380630dde08ec911812905c60a542b28ed911ae021442f8161025e216a094c65b02523a8411d8657000a0b3c0099369079d3a963ae81a09d433a840948139000a196c2a78553024e1bbc3428679244608f42b282df05c60bc4952829f019612940428f051efe3acc0b0811d028e216a750cea10c9204a40098f611d4a49849b44ea18026193432d939c879f0f3c7504ea5984e3a860948139000a196c2a9847d002601fc0298f61261212647678f6501aa05b408d80b725ee040a3d4c0b70e621cd442288350e361eb4037800706c504b69118f0082530d7409c80050cb6153c2a9801300fe014c33c868302520b3c11d92230e1e1934982813b046239dc05b87a9025a3d8a73bc12702ca4c8c780829505c51ea6184823b00be11f400280530e6a20d43d683690b5e079401588d682774e542a785530cf21a0c79e812d8aca0b8c14a84ac8253196c009813900fe0014029939d0c9a105473b82d50f5a20d439a80b702ca04a49118f071e0208f416c41298026196c9ce864d082a01fc0028e7700a604e416a87ad106a1cd405b8129026205943d488450e4a049c37783cd027604b40468039012a0f4c552922302c10b5620a835d000a154c23e854f00a60b54180830907d24c7c103836687d3022c1f44e77845608c411a8c2705be3c9c178808918534a9406542d5882a00142a9847d0a9e014c1b18369072216dc16a40138272001434286790596004c06880cd025a0adc13a80851852107446b932924463c1c7828efb26124e741518ec31e1e39d61398e718c422f62614c139002603440668275010a04b415b80050cb6235c923813a91af017c7384275a4463a9209dc35d0d0219e49ce85d724463c1c7878efb0c42187a096d2231dfa121c752401382760adc009812d04ea04e4211939d0846498409386ef26520234911870702c22aaa13ac12d0272004c09d82b7082a09d4211939c8edf0e441c68f7284eb022c09c842307d20c44002854f07ca049c3778f7b07f209d41c6922308663c3c0b0936c825b04e400280130846153c2a9847d01160fa41888301027608bc0b7807f00a602dc39a88350f5a1d043b7812d059e25b2096c013011604e421183e906224984002854f0602154c23e813b045e01fc0b78053016e1cc44228735106a1eb43b78f71007a1ccc42387050e4a06f400a812d26911dbe029836307220e342b28f72802704ec15b816f027201fc00280530026102c2a9847d18521dbc7be80612612) (q (ReplayFast.packedGroup 6 0x11406793031dc214ec0bd924305463b0477984ab04e612046114065800a39f41f6921d1dd900de012809700ca00dc002934f1d2101960808c27006e009406280b90dde1a14340867900ca0a8c039817f011e121c1088161006601d403f80051d0639ec74e8e7f1d0239e402b8273082200fc0a380cf15164c6c1e98a82811f009403281010d0a19e4151896b027101ce342867900ca0a8c080803706ba009406280b90d0201cc1088033011e01d603a85cf243d023e0028e831cf6489c1ee407380e60adc047812880e73c9c76482730405019601b802502f60624039806482532f645e986210319019600286ef244e3a5473f87091d0a121c0b080651cf100de0128037012f00144b58e8a806f19e401280c7273a1a042eb8685006e3cc47c6931f03f6031c9ce8f8d263e19e434085d70dde05ec2e18e2d056e04bc7a18b1f090e058201bc025018e4e7433c86810bae4c3c03f80c5017e02e43778685025a0a8c01b817f012e04a40fc8487041a08440b08213036e04ec0f58f2f1d8e3bec1b38f11061203540a3803f019e0054098809283d700141398e7b1d8a0a540f78edc827700140f5813b1e5e3a0c2d882951e6d04ee0f5813b052a4cba0f5cbd7184a04bc544413b800a3a3c73c8e7f0b6e051c54441298cf21a042eb813902760a540f58f2f1e4e3cdc15b86210e15025e33c86810bae00143778e9d1e723b7c7c2829504e63e742da8bd7184a1ae4097848702c22a2201bc025018e4e7406280bf017208c40948037012e08420fdc2a304d907ae13982cf056e3b2209dc26f056e39c209cc0051d0a0adc13a412d804a031c9ce80c5017206240948231025a00de09d8f46804b00dc0448239042200940de813880eb009400e83b500e906f620d80ca825b04b41084139806e022411c8211004a040404b8129026b107406541298cf21a042eb80051d063a747479227025104c63118728825b009404bc01d00e1011698c8096806f1a0433c8037008a4ec40b7816d02723d8c7958f3d0c9a3b3c98486210bae3d840f585b7026232ea022c0451dd60f440fd404587a204e201bd2f3000a04b408093b1008a0b540308037269a3a2a01bc6850cf20a8c15b80371e62236c76b40378d0a19e4151822d06ba00dc15a8273091e3b7a047c7090a1a08141398f34806f0adc45388a917a62f641ea850d04ee18841eb80d51e723e6c30c81bd0aa611f417381070e861d0440c88350e1a1dcc3a88015040204d401b808f0426051404e8ebe85ab001416a83cfa6863a2a16ac67902021a042eb804527621a1409682a3056e0b547988ed71f1a4c7c1398bd685ab011408093b1056e1a1433c812d054608c413a841d00b619e4341854f0aa612b42778078859f09cc7698edf04ee187a15ac48f1e7109d60028e831cf639d474e404582024ec43428679025a0a8c11680051d0a3cf47a18f271d923d2c02d8273082209bc1ae8203084e154c23e82e724460ec477e80cf1d5a011403a4203840630b2137c6810cf23d042eb8275188d04b60968101276209bc158c05d25fd08c615b92d104623e6a14ac3c70c1e4a8c03a426f800a1a0433c8e831d163a4474e82b70c42328491393090bae187c74742318a1a1c22096c101025a488c0028e851dce01747a3934d02771a0433c8f410bae09d4796412d9e8604047a584111e4e015c0028e851dce017411692f31dfa04ec09680b7019e4af4756412d9e96104479380570e6a20d43d6812d2612154c7a0847d061209d41b4412d8e6e20643f58733108e1d3c7a584111e4e3d1c286826f026e04b4008873a82771a0433c813b083a106c13a8f470bae3cb2116c231045e08b4795423184623cf213bc2771dbd001e2b484ac800b04040028295272a08ec9928006852b00149928294800f001c77480051dee0b649ac4295800e4dda13bc6211d9109b61368ed684eb3d2c2db8f2684db09cc623423184663c9a103d2d90e3507ee0b981771db64ac477a41eb9e56193434086790bae3d842db8e26825720a4009c7a10f3e0bba003c013000e01a4518400780260014003805f047604ac20583ce8257001c11d8005025605bc73b92d5244604e2095c00704764e5402f8013024e0014377812b03f64b5416f82e305ca09ac14a81eb0cae1c0c10382d90196021449881610c42222478381471d71081e0028efd1d92045c06a80cb26f602140a38eac83d701fc029813b03d608c405b8735106a1d0420d82d483f704ac003823b272a017c0098005079e04ec384841b1ec107ae20f841b1f0904ee20d8f408257001c11d801300fe00141ae81eb05960b8c135829504da4e7438181fb01aa081c0958553027611f4118933284db07ac003800504760b8c14a8013083e1c0c0fd8207083a04aa103c35d0cf21a0c29d84b1275907ee0f58007000a08ec1718295272a004c03f80531d920b641188ed7016e09d4757873283d7001c11d9395002601fc0028053056a4e742ab80b70e661cd442388350f761eb41ef82b104ee07ec2a782cf03d6081c184827504d90ac603f8053000e4e5415a939d0aae0ac215ac007272a01fc02982b5083e155c05b83e5083a3da21f2c733108e1eec20f8007272a10740fd42b5800e08ec9ca801300fe0014029841f0aae02dc39988470f760ad41efcf3d0c9a0b6413a8f62856b01fc02982b1816e) (ReplayFast.packedGroup 6 0x118c33592829ce316242c3803497af148c5eb46e98dd215a2713c4cb08c525ae28c896a98d74b4c17541a7834e032a614d3310ea5309e29f86b287df020c03e83ee984b020c0408a8897b320ec4094bd780fe01f41638195029d2a2e41d928295131604314496d8dfa1bda4b5c4430a2524c618783a706f914ae384852a91b7013404f417782ee05b446d417782ee41c40ba90d682ef05cc0b7817720e9236e0b8816f215504d60bf8134914f00f41c683651113081c0374857a0ca16dc82e4855847e4d5a429c64508111f3604987cd03390f0602483c090a30604086484f84a2032421b4847908e4afa426c5750ded0f161e280789097062c2a8444b8786112a424c23f04a9211e17c92f102b6012c113809f0fb214cc4174845886601da41ec31b06321a32419d2f102b6012c1138832906b020411792d690671eb42b9882f036920c63bb8352905f0bf437b482b88360dfa414c44f08f520961d683828f43089c3d0481b85f61bda40cc25d04d120561d4837e901f01bc406d38d0129202e2b681b2900f062408648018f2a0ba23ffc23f049d1fde11f8250816f017405b47f5876201da04ec04b01391fb606281ac8fd7032421a47e78a661bda3f2c23d04a91f6e11e818b02691eee0c587ba8fb303e406e82688faf13ac22792988fa70c0c1b14205830e017410247cda63a1d7a3e1c77706ad1efe29286188f77092c92047b98316154a3dbc41b06f91ed620d84348f5b057c201809e8cb700cc1aa46518cb619423d3c30f027507ae187837e8363027c0f581b08f4b106c09d47a1880a02823cfc18726791e4e3a086188f17092c16f4783880202823bdc30f06ad1de630c874105d51dde18a83130d190a86150810e88971b2c30942a18d5a0a6a14cc2990cfe0a82022c07d00891126224844a8ee701849274771862e49423b7c08127111db603e938e85bb018416e41bd80c206f2169c16705a5142e03e850a8ecb0014913406f80a601ba314c6d90c51189e36c86268c4b1b64312450f8db6143a2cdc6910b3504de03f813686cb01641b2409380fa024a1edc08307b50d8e02c836286d301641b441d980ae0762083c055020d040e02a8102820b015408243d981060f6204ac07d01291196349846488d31a4c23444678d26119a231c69308c51ad634786b485731b7415c45138db6144a288c6db0a210af636e82bc85771b7415d46bb8d1e1aea230c69308c11676348859c8b2f1a442cb45998d2216623b1c83d105d1d6e41e880a8eb320f43e94755907a1ffa2e1c84d0b851d4642687768e9f21343aa474d906a1f5a3a5c8451e9d1d0e42287b88e831e843cf473d8f421e2a39dc7a10ef51ce63d0876c8e6f1e843ad47358f421d2a399c7f70fe91cc63fb87e48e3f1fdc3e647138fee1eda386c7f70eb11c2e41288148e1320944064707904a1efa382c8250f691c064128800891f215c24746e990ae203a36bc857100d11363c9844c8d731e4c3ed46778f261e9a32dc7ed1035193640c87ea8c4720643ec461f90321d8a243c847090d187642387a48c332154374461790a61ba22e1c84b0dd115a642486e88aaf21443744545909e1ba22a1c8330ced14ae4188676891f20ac33b448b8fce14aa226c7c3089900563898014890f1c1400a448580be1e0a1f3c6db270d0f96351929087c71a9494b43df811249c21eec0612431029604280a48143021405041e380be078a1ebc08b07c50f5604583e683cf017c0f341e580be07920f4c05f03d10846044821084170224105420d81120832107c089041d0dfe030837e821b0174086411380ba044a08ac05d022901e602d8078813f021404f409d810a0272051c0850145044602e8110821f0174087413d810e04f20a0c08702810e060308380870701841c1437d80c20df2080c3cd02010f460448f5c879f001499d4385862e49221b3c0051d390b9e0028e9485af001474942d5800a3a3a167c0051d190ad60028e84852b00147414277800a3a0213ac0051cfd09be0028e7a84db001473e4231800a3a2a116c0051d35081612593008407190437b4201823a06720fdc8250ef107ae2028572836f1bf48ff418d80ba05ec086417989e61a9436641438ada48ea09dc061070904e60bf8552820304a40128101254a4bfa098ce3305ae3312094c12d0203009403ac23d274901c6422874c804b01d402f80252562049c342867902020a74038410180ea017c0128127025201c60cb8783003a01c403a9395020104a603a823b054a095203ac025010e01d40bc8143005e3d74012807525621a1433c82a3010e05e40a1801b0046049c0948196825b0014743412980e204060028e911d0a18840808e9c80eb01d400283ce80eb009495886850cf20a8c9a18127032e4ac40028e831d2239fc73d80570466020c0b4827302023a7420886211d0a4d9424382131d0239e4067803f008a0f4c616402580ea00949ca8101276102de0bd80ca811f0924215865680eb0094002808f00ea3a2a047c025000a023c03a8e90811f04040128075011d025e1b984ac811f4e540028e9d091e3a1203ac23b272a017c3768251257a08a2039c189261101960449208806f1cdc05b4025800a1a1433c8683004a02e40628163006e3bac7788e7d1dca020c02b823302024ec477b8487041a08442088ee31d46084c00e803f00ca))))) (q (q (q (ReplayFast.packedGroup 6 0x45748ac85b122bd3dee7bd91d90b66476a7bdc5b50b6e47a27bcd18d0b6e467a7b9c0c30182018402f86a31ee3195c2ea4f6f818202fc02f805d05321a9c79d82de8fdf1fbc93a4f6d84e643f27b4c06100ba016c84e8fff022e43ba74ac6431d2a09a27b2c05f00ba097414f4f638c8616b27b0c5850ba51fbe3e887ee9ebf030c21d4f5d879201e27acc16d02de4a1a3cac79505d53d56343868b03993d4e181838906c50efe02483be9e9f49341bf4f4b818e06ca7a4d29503c53d1e0b680d5020d3d1618f868c9e870d3c2d54f4183323cc663586ba92f313bc33691fa92e34c940b047e38e161f8a4b1c8390ffa165a3eec7dd029d247e34b86b29183113c45fc6ad0d19194e31d86528f4b1e941e548bd86521c0e2c085968ca70c9c2fa859684971c0c125865291730ca4746470785921c1a050c6f502c2012c05048b38b0a3cc2383c63f0122155c38383f0915f1ab425348ad866e0d2401a46bf90be3cf44a788c112f21bec35f88bd123e22e445f857f0c6a021404485970452191413488af0cfe0c9c19586d1115a13e445948bf929e25e435f891f117218d445e88bf0ffa24b640f865e923f232c79e486fa31240241c691908d7f3cf446588c10df6217c35f86a51e2a183c79d46bf9e0a217c35f886f0176239c05c8089010e247c07f909720de0adc17190988d7f3cf446586be92473f9c89e838d227d1afe0eb885f1182258c05e80bb0caa217c473894f118225e401581e31e0a02e401680890d4a04ec1718f410d7e248c4b8892d0c9644e2491d08f22a6452c8a6864b0906248a496c087056e450c496906d090643227a0c089010e44dc86682b722a1258e37d8f3b0da20f0c30748c19e7a2304465860c92ab44d48a08621229123064a780bb0056078c42f89551182258c4ac4955929e217c05e80bb011602247a09165232a19544aa862123413d064a780bb10be02f432a80bb0056078c4b191a1117f192c45f496383ae451a4aec5e712b9253e4bc894f0bce258a4a7c94f0d4625e42fe897e929f176479e885f1e76253c4ba85f71196252a4a7c5fd10be176479d8f3d0be6232c4a74f3f8d463cee37d86ce9e73149c7904f318c0a1692796c8a50b4d16760e8859c9e371a4c73b4f1589e63c1a77fc0ff2141236605d88d58056078a469c0bd087523262788f06914b1a2413445438a86226e38f846091171ccc2af48758a3e157a42fcf05055625fc79d885f10ea2292442c443113521d6464887511963c6c34d86dd11a218ac3228885058614fc294851d1201221634d88851115234604280890451232e0428089119521d605d802b03c6021404488c110ea232e321822890eb0214044894b045217dc17c82f10dba022c0428019010e18ac37a864502c224144b2888d0b020b0c294923310ea232c3808597064624cc0978f391dfe3c5c78a48cb8d1e155a449c4f508f5217e78282ab12fe22a479d88931e361a6c7988f1d10be234c37e852d0dee18ac32188d511be22162fb8f3490bf3c6c44288d10a3a232c420873310be233e0c984d90abd233604280871e59232e34d91f523ee1ad425984bf0996232c2f588cf119a236422780978d52025a79ec0bb04a1254e2fb89529e7702ec10982509e7340d481f827320893cde54585449e6b3cbc74ece9d107d14fe347853e9e6716042cc4f31817602e404582e3004914fe29f8f2f8bfa1ad2796c53103560582739c51f0d1e132c30b85450e3e39ca795c3d30a1d3c9e22184629e4b1a849404f21888212ec2314f1d8052006407c4f1b810a0224043822905f23c6637a81609e2f09cc7d381ed20d53c5617882f920e248cc85f81171f811e1e31981fd057a189c38587869e27155c380859691df23bc4644f1181760952374c1fd0dd2189a44ecf1112ca18e444e4f118c5a18cc44f47198d361c62787c7850efd23be16688ee8e3309fc94187191085142e01c806f271a142a786c71708c53c1e35286d09e0b00a405c810c9cef39dc2a24e939d261182781c23b04a1072e0e481cb0d19205618788149e03020c207874a9dff432c1f690c69dfb08840504efb830604f277cc2f904ad3bd611c82509de7106c21b4eed80623b2c22980f89dd717d42f78d509dd3178c2f485dd1a95240e90286b491eb1154251831b0d1919b602e866c8b3716042cd48f191ea23c4194890291eb0cac19288f49dc70b1490a4bd997b2189a770c65f1dbf1c5441f488991120d8a76ec4e51db71ae4391466d80c212a2141d0b5216e16cc848427b84f619b41414ed78a1a0f62769c23d049d3b4639986169d9f022412180ca81cf039c94e4ecb8b163b26355868c9d8f16ac320864301493b1620a85b106c904560c080e102290d6e210835a9d87089c0504ec195320b1c62c4ebf8afe166275dc441096a118a759c6fb0ded3ac637c852d0ded3abe296847a82a31d5c0a84ea58cf21bda751c47b0d0e16921adc31706fd0d461a8801f06b53a862ab8e9d8e2a198a1fdc04d07f60c441a94e9b8d9a19ec2d34e958d1216aa749c71f0c2d3a4637c86f69d1f145c2ae4c258c5e3092746c7c70ffa165c33984609d171ab42584e878d5a0a72742c34b0b553a0e37e81ab05fd3a0638686169cff1fc42ad4e7d868a499a73dc589006939e638f8841250539de3e484629ceb090c16f47f38fe21fcc3e38e739076) (ReplayFast.packedGroup 6 0x3fec1f58095028a051c77d8fbe861b016c0308fff00ba3ebc2468413018603043d883690b5e16dc32c90088407094c1c3856f0406018402d82d50aea3c9a138c57512321bda101c2530382175403a855508e613dc27482030e22123449385fb127d080e1c382530baa15bc03a8271123205ac02e805b061a3edc7d280cf040524660618405086d0c36129847309ee15bc1868270909b018402f86a90ba511ce1298023002e03e40c7856f04e202fc239840506174a740b0427180ea009c4268252804f14ec06180bf00c2017402d802700461a0c33c826f07d24a74258848d0eca2462101c07d04a607042ea8075091a080c2098feb0aaa12cc1c3805b00a23a5c74c822d216a15d437b862b061613a44938271127e3dd677086ba8617016c80f853b070e140485785a91eea0c2a101c05b0046005c36584f10df213dc80f822d121603e419483250a62246c10188fe8e230e1c02e805b04de3ecc1c58fb70ade15d43884feb8baa0704129838700c2017c02d8fed1fce3fac1c58ff10ade15d4365805b00be0a5424845d584a640fc2ea85750ade408a85ac023002e11d407c85310a0940fe1c380c301821e364878436891316142d2430d88e60e1c1864473870e030c21b41c184a60e1c01380170f1a11cc12980750a760e1c030805d004e005c23b81c106ae12242d386cb0a0240fc3418679096140fe239802304a611dc00b8027070e0d5c0e080750a7612242d386cb261a03e429b903e891311dc34090af09121b24280493f927e13a449250b383fa47ba38bc7170d7542be030805d0d0e19ec258508f8a7a24a2239c38708e6016c0968253018610ec81fd02b109911ce1c38027002e094c23983fd06a54076345867f09613d7e7af8fff072e45fa7afc39107123ff2129c2530046005c7af88638a62218a80cc69925053e560118f77802e03e27afc2530dde1bd41c380c3086a1bcc85a48bb832a157a431c52d01f10e561c783952031094e1af80750a7619b41c380c300c2017402d825310c63ffc7d7900307123ff421d902b0ae6432c7e7486386be14ec33683870186018402e843b10c6462c84e84811175218e29d866d070e01741c68391213e460c246902b0ae63e54432425380ea094c17d8f7e8ac7158c8e0839b2389158e1cb839923a90b9e1c683930722472a129c53b070e094c2bd8f5e84a70d7c37b80c301820be421b864504a501d62ea807505ce218c1c3838d0722158c80e80051e4d158e7bb8563239140ae06181be90c70b9c2ea807510c6158c80e8005070e3c9e06180c11e4e10da811c0050ded218e80e8005070e030c03091d3072e470c4318858a03b1bf47bf4f77804e005c23c852f06a50b9e1c380c305ce10da47dd0250712407a173c5d500ea0b9c47d856b1eeb03044874f278dee243e322825091f7030c05f806100ba1a0c33c84ad0aa523c608c816703410b9e1c380c100c2016c81590230712407443182e70dfa0952431c027002e0ff423c835285cf016c030902320560e2480e82e7070e030c42cc6f7037f0ffc21b40758baa0e1c030805b004e005c03a85650ade15d4173900520462164818838b037e407242cc05b05ce1c463658491a07e1bda244c477211e070623b81c086bf030c02d802707d204a2185c8f111f60c9c48742798a323c9a03ac5d500ea0e641c6827909d213dc259806100ba15942bb90b32216045c43b88650d321acc41b87d10922111c4334279871a00141c380c300c201742b285770ade15d4859910b022e218c37b8329086e190443640758baa43242b280748383009c00b83570c820d4a03ac005070e009c00b80750aea07040dfc47706ae06fc1a941c18aee440a0dfc641211d01d6030805f00ea45640f6912c80eb034413c84b3070e017c02e8051072615bc2ba830b09d213dc23b886510b221dc8578f751eee46148aa836106be1a6424486b3106e06fc0e0823300ea469a185c00501860c2c8e691850d961bdc21b830d8c821852185c005004e005c1ab820306a509e60028387004e008c00b827908ee0d5c1a980f90c8215d4907427980ba15942bb90af022e440a0e0c167006e4de430f871102ce076413580ff055a0b940d041bf838206fc24742718b6e08d498a931106d20044186830b266609e413890d78d66123c41b50cb8232120c43250c98aaa175285fc5810c5e166285bc5850b4d42d6299908ea1371a1c33d84aca11f008c00b9075a41e03e2389c713108141b630a86130b0a16aa81fc0c10c2a3e7632182509efb1aa47be45d5870e3d7a2e8c5d50cf617427cdc391231d3e5e84d811721d93e5684f811721e13e3e23e855087b30c241ec4331807a01bc198861d0e39167631e859c9f1b03d40d74f3b81fe3eba154c6a705523cea7c5c6430ded3e1e0f682f91f0d3e2635382a71ec9229e18188a69f0f017402d8f85a10e3f8408b90de9f07017c02e805b1fde3e06849811721cd3df6030805d123b113c25648b59f0222d245dc11b10c922d645d8f7d00ba0184254805f232e4634850914509063e0c35186a7123a075c45a4f8381821b4437d82549efb030c05f854e9ee7400c08c8fae9edf076496581069dff045c87948bb9ebe21e405f80c309e615441e1805d1efa3e047b78f7311763bfc48e4f8185563dfe06082549efb030c060806100be16bc32c8f7b9ef6)) (q (ReplayFast.packedGroup 6 0x34ba9b4cdd109b2285a38bc71708c94d9e78f9224a6cb1a6c34b8c46a6c3160c32586269e6f1a3c79b5359936213045ce535589b212fc26a89f0a6a34d4426384db1a654d464fa84c314354d362c481cca6971a6c34c8be6a69306cc0b0534781920942933d2611d4e499c2584e318db61b647185271a4e21022991c6990d3630628f6c56924f647f273fd3230c6618b45e44da38a7a39fc8f64b7d9b4618c4319862d16f938be9a38e2f0c662e929a3c62d0c722e8a5e1cbc30c6218cc5bf4bc3978618fc6d2533b8c061b4a99cc5890b0a3d3a99bc43f08f54cd622784ed08f54cbe0ef932d8ba6173c214837ca433190490c53298db638ca991ce6b0c722f12921c51f0a2e36fa6d1d2431b4618fc5e0532186220f52921c6370c722dea3f0c44f24851d663ac87e0a63f1a6c626531b978a18f472b53198a7a308a921c4ed24854c5e355858d0d194c3e9878e1d0a3a2c3a987c5170a462c12985c06d02494c26343867d261136466c885170a4236126c8cd910a36387a984c1df0bad309e3478c26a60f11ec982c32312054c0e90286b2a5ff013c1aa459b8646166a97ec6a90d194a2638692889b1f363c56c8521161d363e29485231b1d361e6c385210a462b4a97dd2fb19be14a455a52fb8a42148c5574d879b0e14a458452f7a5ee36442948b10a5ef14842918adaa5eb371428d8d6e970b2e1428b8b8695bf4bd428b851d15bd4bd66de852315b9240e31789030e054bce31e85c2a39314648e452f190061c0a44dc329117a200e44d8802a5db110c2208df295f7149c57d51c986564722974c32b0652347a973c4191d4d4b7e2c485aa95f7146428f8afaa5b714642928d84a5af0cac74652d383aa174a968c1d1240d35ee28c85250a3e35ea38fc71f1005155e2928556a59b1b5c41b52cb8afe1a5c9b04e7b8b5a169c1a68e7aa5831d049bf4e938d263a4a95fc08d02a54af607f87cf0e6a047a95bc19126fd3d1618e8f4496f318bc5bc4bb5976a18f431d8b7a976b2ed431f8d9296f318cc3188b78a55b10fc23152ab884a175a568cad125562b2c2908adea557148c2948d6695a3149428f852715a14aa6318862f1b0d4a9e318862f15a51c7e38f8468a54b18ec1cf52a38d521732906c4432419492e9258598a52f130c4fb529185f248cc09648af915e12a2943c41908754a060ca8191146549f635485d6a4e310641f45155a2aa2ada934c4d509b227da47bc0c705c1009e01388f68f131e2415e5267818e043292ec02f0062084406483e8a43f0314063921e9cff1f7c73f52518996389c35d524f824e0582924c45500692a263178a889c4f20e43e38e26a41b1b642c18697105a4832921c6a5094d4906233923b8e3e200a913c12f12d5487e108803307d14876343867b094d48661a088b2a42712e479b520d90721ad2905c5c3241320e435d44898c0612228fbc811125947a635185cca25b133489651dba47e1a328e9c4570d194726221896b24fa11828e2ce8d1071011611b8044a38749ec4b54e799cf211a28e0c0c50365469e2af92690d7546363258ddea3130d842dc47638ec6204c314517f868216aa8afc6350c31457611c8254a2b320e43595155832627a289cc3c3075a174289bc3af0bae1832896c4c9096a27c2864c4bf14113d0629889708e0f14a43834ef789b23d023e6c0cf0f9920d60b78834873f17741cf478785821e1a100c0d10401158e20e8438829b0b0c0a642e785ce158a45ec62f11793bae2ee8eea87df18dc1f7476f845e1dba3b6c0390ed93bc636a925c912714b44494eef830a1752773c18502793b960bd810e8b3718bc2cd4ebb8a3e3aea428c0e110a101ee03f80831de2498477780811dce4e54772807b1dee1a0433c90c8a2070504018813f018e0fa40c18024a1db1a3c90950cb830a03a2464c6f911911eb602587aca19316dc2eb8960a16b20ec35a503f89ee1b4275fc3231d5d22be4578f1e911313ac23d47a98bc2074431e8ebe801b08ec0f440018f5200040068888a0471a242e94edf8cc63b7c35d46558d160a7a122c2450ca93b060c5854e95633b0415f82c315613fb615f82c315653fae57c82c319353ece3e38462959f14645674fa59f4a3ecc31b86351b253ece7d28e530c76368a7d2c62d0c6218bc6ca4fa1971618e46f04acf8a4e1494567498d931a2624267899a9e4f17c42f285fb1c9d3bee6aa864b1ab53ba635585850b99354e2fe85e71aa53b462ff85fd1a993a666ee832b1b3d3a5e2ed85f10bde354a6a3cd4d1dd2351a4b1c047246124fe0368a569233061409f414d8a3a0532397c68d0eee1c4e2c680348e230c3c3db43df83860f7a074c0e925391756211854e8aeb0364142810c8adf061c170449184760792239c4bb0982131c6e744598c76165a1cfc6970afe258c35a43699da2157a186c4590d1909c6177855f0e661e72129c641241d080e34582a2838315d42b786f6826705d4246810280eb0fb404a40518e260e7a013c387018610ec2ea81c104a601d4030805b00a204cc01385771fa9009e02d80270aee3f4a013c05b0aee0e2c7ee86cb0aea009c2b78387092104ce02885d504a6016c2bb8fce80a33fac2ea81c104a601d41c3806100b605ac101812d1ffe3ff420983030ade0c3402882711f41014639780c300b60144011807d019e01040998233086e) (q (ReplayFast.packedGroup 6 0x524e3558f64a9231aac2eb48b3868a22caa42c6a52909214e04d8852a7e318bc9f84adf95f62b7a381c62f0e053a163208e84a91f0ebc77943ef8a420fbaa36c64328d93b9606c8ee4a91b49840124eed80663bb27acc1651eb14bce34892f2a917093406554898a361512a43c04f24c603e2a42c4f10d994dee292937a98d731ac35a47578a3a110c231875702993696a428e690c6e3692a42c62d0c6236a2a41c229049a08429a4c087010a4d22a40c08501161022a22c2e720365114816547f821251f62569449095551ee084829e87b3103c28683d8a86b1e0ca1a5463859a0ba2674c587067a169266ed46319ba149467449018a3214944805479a5aa0092a3bc44308cd51d60c582dea8e7106421a54718d56174aa37c077025951b62c485a6a88f511c68c546ba27607b47fd53978d5a4e5aa34d12f205a07b48ad546182c203aca30546784ba3b2aa32c1fd0435518e28c851b19b54d669ac8bb09b47145c6d151d38d52474aa30c08700694d2605c9348a8af022ca2b545f8176093a024c04900ed51760c0810ea8b703141274e0d857e2d526bbcdf31aee3832a2cc35f02c2021c96780db264e013c0129457862200d2a0ac3d50b0e5052a2ac04f06a5514e26589c88487090c10852cf806600bc94e92cf018e51461f48024a89f0c741eb544d853e0a6c0c3810ea897091c0f25449884e0dfaa1bd4371795511e66582cd18a550c60789430a4171a3c90548bf84ba22fa150c2a1053151161c59020a8870b041628c68a8831aac3c1868ca87f0b34662543d8c7e087a9e3c30f28594d560cc937ea6a34d549a853c5a78a4f1aa1dc29f2873039434654379cda07f466554358d5a474a906c25b0d1e4832a19c5a70b0e1624a18c0eb006950b612f826100691e0e131942c809b01343c1542f818e0dfaa16c265006950ae20e8434a6e73edc2469024a6d714842af511fa286447c0f69002a11f250c8478938a25b44b49b9936aa8531a2c14d512d9ac237ac2648e4893df44b44f754279462509629e8a26800301640005423809e0d4c12e8776857b0afc15e4e918a623a42a10c0dd01be1a32429c53710a5507e4bd85eb12bd507662882cd1991506e07184aca83318dc29f5417813608a2a0ac3110b55504e298896ca82328c42688d40a5eb4b6c97a5407899e501aa07c519146150362638a12a817379c52984bb1c21502626989faa80f136c50b540589a62942504d405280e133c26d8a08a80f501469784d313e1501625c84c31a5d500ea0184b909a6269aa01cb83098e26929c7c4430a324e3a9ffc6a90b9d4ff69ff940327f934dea028a5109a212ec69b54059b6a28442628d2aa8035004a0189fb096e289aa01c4d1097634eaa00cd2f1b76131450b53ff9b7228542628d2ca7fb27e425b8a24a7f72e3c5ce84bb13614fe62568807094d194e2c08652a7ef1a6c62853f58c2a4662314c1f90c514fce33e847a8c530f3431453f18b02189205ac42501694fbe2ef8e629aef0f4c6bb53ed888611046f853eb81fe427a939c44124e54fa6191839ea313192c8c453e78dfa191c37b48f58d1a12b447a85bd10554e3e9c78568a76b4ed410f53e5855a09a29f1c2ab05fd47c63fe881f23e14f8635193e0a5e30ca42f892f0a7c31be427d928ea7bf110c2238db8842b176c32582149bef28cc2638df68fc71f8c8fe53db897e4f6a9eecdd91c4a1adc52353db89b22872933d39d24cd47b636c851b23d94f66354868d0e27162c38953d7a62e00d299bc323266d4f562638a3ca7a7134c51e53d18d363cca9e7c6a90e5d3cce2c0862f1e654f3607f907aa40b18bc9024493888e124a968c6b714a13cce2fb92d0925b1d0c39242158c7a1a4410a86278b8624b210ac65f103e1ff44088f33042a189a786c1d11e1a1aea902c6b31e1b48147994a1b89a612e450d45119e1a1aca249c6a101fe14f42498510a797201439c91ea8c9b10742a54037806e19342a053c98c5e17c419484d125e14f1e70f85191ba102d604580b4a78b147c28b8dc4a78708f412853c189e61b4a9dfc5f30cbd4c6e98d862d0c6618bc5db53bd81ea37129ddc51f1709189e2c08626a76f031c21d53b58e7620129d6d3ad0cc504ae0958662824703fc03681230abe4ece39a87f8a763160c34f864b0eb3075c2dd44938eb2124a91dc7e30c492ed6233923b0e052de65bc8bb49817302c50680ff1b612d760e88b5ca75f20f409d538d86564bc29c5c4ab095a109c2a74d2384923d224f7d38b1a4613044f74d33a71a34cc25d89f4a75b1c543cd53ab818e10d29d4c4d308c54e9e07281108fdf1fbc2ad53a58366031c21c4a8b8c962a2c410865ca7473c3435d53a1858a0664960d2c10c314e762118ea6a72f115434653918bfa3b7a9c7d27b0a214e3625b84d114354e2e25e84d71411209e3998826a713111c29e9274903b0d242d446d78dae20729c3c5251b194e0621183d6a6f70c9493253778db2170a951c58525454dd612481e2a65316142d452a386e64a8a909c699242535ee0cc82ee9acf35ec6b3526ba4d64a0a6dec01d00660d4a6b3cd670a42145c6b24d679ace146c6de4ec98b0a3b226c5c6d926512dde6c586310c662dda6c5cd8b0c7e2eba9b9c4cb099e134c4fa4bd997b21ad27d0cfa10c5a18cc5c653718db61b646df536da4c2129a9b5cdd109aa) (ReplayFast.packedGroup 6 0x252a4a3c9470be6256273dc6411cf553a633f8268a9cf19042d254e58db218c429485c2a6074c0c38154e395d2147c5874ae18a46147c57054e1960e148c70f4f438c863d0aa6fc09f0451537616485230b85535e1958702a9a74b643ea4207840e52d2226c1ab0af5005622680148ff71fec2cb54b18802236a6b8c6350c6e35c2635c69b18d537266e484d9141d528e26584d31469525e26584d3147151962698a1ca84f509c51e54358d560a8aa14d3ff24fa0dcc30a47598d3e1d625ecc5830c96178c5ec541b8c9619729ccc2cd24db1b7415f9214a313506c9fc4247848e07160f181c504d141c60e890bea04f0b04a32502586e64fe2810ce8d22b10a4e34685d7252a0a4a7fbc6490cb9196e00e865a8527091c14981e29fc300cc0f14fc784be09a27dec2571f77190c85b4fad8c86169a7d5c2bf28c53e9e299834b08f53dcea1a80349e5717948c44ed98d3214f493649718446095a47cd4510622009247ac52d09d223c6027847a91ab111c79548898d363cba440c42b015121fe32085ac90e7113c44448719c0e292c25d8ddc90db19f4a14485b8d3e075ca4b474d88360e0a397c32708b11c4634985270b85186e30d85eb0bee17f4726461b89ce39642f38e4e89cf17842f98e6286cb17e472c41a391aa032a0cfc03b00dd000e07a92a108ee41c4001861b05ca15541b2821301a6033c01f80930e56187c0cf816303450d96950847720e2000c1b280d2893f3dcc08e8117213d0d9600190710a5a1bf40c784770af64a841b283b90aaa0b94950861b08ee063c37e852d0af641c4001803f093e085c273811702323bd47fb44e789ce3bd47d644e7823a07cc85d449f819e21fc44080930fb61cac30f819f02d2059c7d8811d21510d960c78ed911f1068e0b2813f1f4d034e069811d2961034e7f081191f55000e838818f0c36033c95082e50aaa068c3b0875f25f24c741b280d301ea127c37e852d08ee15ec20e843707d6025400186f705ae4e6413782d50906040a24fc365031e127a270c02d06a9127e29686fd08ee15ec20e86ed10b1034e1b2818f0dfa14b423b857b011a1c442a3897101a600141b2830f031e1bf429684770af6107492b84710a9a013c067861b05ca15540d1875f263a00e404a83eb06aa1614346806110b650b2069c61b01a6233442d40d38a5a1bf40c784770af60d94388854708fa1534187841d24ae139c17285550c36033c0d1875f263a1d843a692f920e211c4950808d08b64c940b0886d09c2127c06980dd0e5e059c081472f84de1a3447a85851f6e17d44ca449f831e02340b08711061e018402780cf006a1cbc0b3849e8e5f0c3c030804f006a153420e925704de097c397449f88fa040c00180d5012623c424f8fbd042e3eea436cfb51f8e059c435c0d50205139e30d836501ea26221b2d21b05ca155430d80cf03461d8499f907108ee4a84046807d070e0d141dc83a529aa116c2aa82e503461d843a68387204a063c29693110eba1bf42bd94a3119a05840c2836510e621c452191fb045640842fb84e686cb233422d8555070e40941b2886d10d647ec11590210bfa139a810cfb52042409c0b3840d0e950d962f785db09ce40841b29026a94726542f98998a04b3edc81694db204941ce06a8136a0e314b423b86fd031e15ec06c94c3100d40ae0b3811703353f1635886149f4f534c7e3811720e5186e0c786fd0a5a186c23b857a8c37051437e852d0c360e1c950814711e223e620e885891e3440c136461b828e0514950818f0dfa0b94296855508b611dc2bd841d1f8a0ffc07788f905fe0a9421b83a51232201ca6b80cf294623c47d3907129aa05a430d48f99f8a14b423b94dd2056063c37e857b11f21f6aa6ec52d0dfa063c23b857b031603bc0a292a108b60e9409e86fd031e15ec0c581470aaa5374a61810ca9bb0b94a5188f105e241ba478c0cf023223c2a6dc48309bd53661d287109f8b14b437e818f08ee15ec0a381452542246413686f691e323c43b0933f0e9a535426f84831f89535ea6994a286cb0c242068364a9ab00e403754d3823a04647d354a3819e3f1c839803902ce045ca5181a0a9a3031c21b49f1890627c215dc25b0575533e0c48112a973020403f9040a8bb44fc1399172a443062491042418b0a180c2d341c3838609040f140e5a97207a407280c502190386070945ca99b044400d80768843108418b813aa997532c68589ed03262af2a65d4cb1622064451e54cb833206544ce538186224e0202bc05500ae0a02a64c0d90221521626985271e6d3a3e29e8e8ea8071be4a4253c18d4a4f025c3cb871356132c4d253fb971e2ec426689b0970f13642698b868b73500c9fd452b8a5616e2a63c4570959531616185c2a9870a9440c51f7a3ee18929b6c76926d953061fc8438a97f1be427d86cca97b0b0c1b454bb8b6e16cc8c744a38c8a095a24fc4a3093e072aa5cd29503cd52de2098f52a96b10341848362901f0e5c1f6880e840315640b58200a967038477347b38f8e1ecaa58c117210d52be8c5848d213d52b684c848d22e53bfe8508eff200952ae3568928a95345f42db9172a94f04bc1f354a58a2e148c443419b81a2066ca51d34100dd52860018102a93f017c02e949d8d1219ec14f549b9fce16dc7ff549989e619b2a4bc25b059a09f2a4ac46d0d19)))) (q (q (ReplayFast.packedGroup 6 0x531616482c316a54cce2119332a78f01849e354a3907a0df2a30c01d005e03e2a1cc02f006636f473d8356a7f703c40758712a7df013c3e153d78dba531226fc4130ab211fc1b194d309bd4f3e1668cd8a6830e5c10093411d0d3b5e2078ed6a76b07f489053a98a8a19bc2cb4bb586562ed2924c0df24914e3e12e946727ad4d8631d86311cad481e73890c69d030b0c740814c9e4f012c04f4d47907a0e02445c88b108117d6a6581b521e117a66a38f27240e17d42f48e4ca40f3c9c72c85911e4e4fba8b0d3b50b3144ce36e82c31e6d446673885a89fe70c7c1ea48e791ce458489981ed2065239e4738ff303e644627bac2cd032231aa798c32b08b125963379206903b1614302881c80a319ac333930880273dd470f80511c4a1a5c716869b185a1a646fa869504ba28c4a618d030bee4d845838191058e09a4798828d12ca1aec009884292cb1a5c71686991bea1a544b24f3184ba4e3ca1a82cb1e62259626d84d31a8237141b98964a71f097449e893901f604249c184b309b6134c6a08dc506e6113c75780f70bae1a049e753838d76047c3a48840a6c319ac07a8dc509a61c5c19583291b0a10cc6a040518d2e38b434c8df50d2a01440ea8a312706176430293611a814e0e2c28a310b9a0dcc6a0860126c3136c03686bb270607da028c6971c5a161434c8df50d2a175c9ff835d06e617646a09361064628c426d806d00a21aea9b0ce371a821a646fa86b120da4d843159390a6c3133c9b0844f1b894d8625984cf1d5e37127bacf751c3d43568bd9165056e435298ac3731ec13dd67ba85fd1c6d3dd671b869b185a097434c8df50c921a3c9af8e330c5a28c47ba8d4126c20a94681865f103e208441d86bb09a637143eb80f51b0a2c1c98a94e4a6c324f449c9361049247ea9b0c6950d3630b449e829b040a0a7a7baca3109b618b43248f74a68b01b4803533386220fa298ac2c7057e2a72984c5271ced4c062938ac288e711cc98084d309b236ba6e4d4a31b914c062398dfb08e613346dc4e138a7a384a50dce3d0c6a391a25aca1b1476285425a8a24a193061494e4a1ba192286c50550c989964322960c0c503c949e62c3883d061e48ee37685aaa3df191421b492f8932109c425449f893e24ba8f6c44f1f4d44863169360a18f190c2d550c3858a4bca837d4e30a4e148c6e7503b8db61a4c9c74fc38d1219ec14d4eeb9f86431c0f690c282bf09a406e804b02be027c29980f89d2f41bc0a3903a9a8f351c7758e971ab9436621b8fcd087619144b6507ba9860032820d29503c93f961e38078921f0954487881a9f9b10dc297843a9d8b0e4c7624f6f875e1eda7b6c26326124c5a74cc23f26013a1e068811d00dd39ce32281c083b3072c1084173860a0f6a005c17300aa09cc005931526664d1400781d8801700240058f6e9c9f038ca1c4a5f810208bc98a43dd907a0f724a9c189021d001e00384b0929f1814321906c9297134c26c8dc6928f344c65f82cd188d25066208d11059a32e2499cb6b167e0b345aa476793861d9c4f6492fa1e23f3c08d907a92232e1c9fd490d8f063a1a482c6ad095523f674c8e4e8a17033428548f380220d8a477c8eb2242451c0f6900691d723ac0f881ef1fbd23ae88b81f31fcd239e0f781f11fc9237646e90d903e23f2a46fd0811eda43a246ec1f303de3f3244fcc15191e0b34679489d9936308c1668cfe912f336416382bf1529225616282c714bd223631891ec8bf7113c97e42df888212e423141a3911a23bc16f81a3010a00a400c80870bb224cc2fd85e311e624bc85b93291e320d1407c488d911a068c2fe88de911b1b6c47782df03460084042802d003200ac44a8897111a232ca3080f5113a227c2988911058239cc4a048978bfa068a44ac8ef034600a400c814501f2232c43085fd113e252c044890490c319044304885a3ea49e48f740898116021404480870122413c82083d3025e2372430c5330696520242ec34510e50b7e47780b9128e06b40d980f505be23f4465889d11ce1b740d1868f10ba218447588e9112a134c22182c11ced0b7e05e80bb017200b432082df28a215ca42ec947017206b407a88e7057e232c44e86dd031e068c34786190e8221749bf889690bb1b7415f889d0d1e15143e4885d0dba0afc34792c090bb217444293a892030afc3bc48fd9202243428d88fc928f530c4a748ef92a6068e0d1897e8a1f0f4c318923b0a1d068e0d180bd005a00a400c802b0bb223bc7a7813b09e605e437994ed089e11ec1a28946a9db006401485d929da068c05e802d11de04ec0158f4f02f23c7437d86f3269123be2ec8f1105563cfa454c8ef115153b60d180bd005a17644bf940306fa4f8409d54eb8c8a483a7b8c67f0d121732771c6391dc50fc604883f092bb43ac08b9098914b09741538268904702ec05c82de834722940d18f710bb2257435394eb0df2208aa75c5d90d4e53ac12786f31045093e320824ea9d702f421c424f91a60d04a4041a38bb2093c05e80bb017200840d189758cae1742127c24f11963dc24aec95d12e9093e05d86bf049d408e33f90229ee322944a34965889e13a425648d9828e0672452c97f0bb2229446c495988ee0d5a46cc6a3017a02ec46c8f70914b02f405d85d9054e195c45291e89297227c4b281fd11bd251e4a385e10bce) (ReplayFast.packedGroup 6 0x1a24149860c924312cc8fa84f509de0e1c02e80fd01fe11161e190a281fb21043a488390f8e1554030805d1216248407e8445213a09cc4bc40fd81fa42840b5811e888b15547bf805d00b6008c00b84452b063bfa4bccf7f1ed20bdc853492180c2017c02e908d227e451407e844588261112010c87912f63dfc37e835f0182017402d8023002e127cabf81ab01f214b437b8021124a17f44448839107e1ff438a8f9d124a18ac030805f00b6246c490832311260f2c33e86871fee44da490c7031241008606080bf004215b44bc557f80ba016c24f80ff0ada55faac1c1ab01f143a602f805b11bb23748708fdd03da43a2a44c2a30d1612b23f4c64b2a59178e07a84fe8a83178ca44444584f215043f493110fa60d8c2228464a3630f0c8454509a37e454c2da91b0802b142400a54898d2e18b43258ee0a35b1b6ca4450aba35a42aa810c63b2041560615f82baaaff018402e909d213e11fc850545d80c2017c02e80f31d15448e2698914a23b448c88e50a780c2017c02e945d214d448e2db9122aafb18b4a0d557b8a3a4f5a85ec48d217955e68d690a8aaef15fc2ed8596aaeb148c6134f7185820b0c5394d238d1219fc342868b0ba6348c7b85573965a0b2453b4ea38c120d1427c86cd0de21bcc75151eb8bc247aa36bd3b10dae197a73ec67b0cfa13e473e4ed18a4e0b7a6aec73b204d0d961b285f71da218046a54365aae60d946ae55738be63b42ab8c35706a655be32090b6a08f01f40419046a1371ab4256909b0d061a2c25a51c987a64722a99c6992a6546d6040807d0106413a7b9c303262512d69cb8f7288e711cc25a51ada35a123424091aaa35b46b424191b4a627016420a9312aadb11fc84e4e77858639daa33c31d28cd553e5658ad9159a2b3c9095115a22a44342db90e8a73f4e7c12a554988e248fa5ecc69717b14dce9b99030a81b12e4a064d8daa922b5c2918d8c8ed71a3c3b552c9890221aa3fbc7f7083e436442451cfa5922aaa8e3c53d1a7545ae8e7916b0c42471a91ed54f2479182e2f4860b233152ee8d094bb228d55ae1648b44aad337ac2668e48a4ab49544355161858a18f40e89160aacf1494195871f1e61559623f8481214d108e0c28423253a00c41f455638cfe1a242e75265a4ca365c31f8bb8a4cb18f431d8b7e8c4b111c0978624896f12dc93287b307391cbe31b85688bbf177c2bf872eaac3528c2eb555f9f4e1a1c742555d8d2218d49eb555b859a200442d4f0f85763c3c42d503b89da47b273bc443025e1b7481d8e770ab23a02944c6352a190536944814c8ff3064c26c814d0e6e1fe42af5559899609e2270c01909c1555e30290b6aaab37843188d6aaaa7160c3ac55518c6e18d46cc554fa892426aaa3d5470ec124361f0944f0959103e05d8783121900de03f850d081e00daaa3d2f910d54b26aa38abc921b1ab4964890caa9b113c7574815835a15ea2dec5bd1029552e36e920aaa9314842948b0c85770b3415d5547859a2a42aa2cd690c5a35aaaa1ca330c5e28daaa0c62f1b4d54fe0cc8191153d54f661e862f189154eea9d8a430c5e293aa9dc6350c5a2902117c233045e44d2a9cca3913d606544cc55379ff6446c0f6800d227554d655681991589076633f86850d160762a99c69b184554c63508c52aa5f1a646fa48d982ca2362a96c6390cbd4b5e31d92d6a68300f49a050278c66409a46ac51b11a9202e0bf880a889b1bf422640138aaa004aa95c08511ad535606694d4a9831064a6054b788fe52daa94c15b1e4d52e603e94b891eb113c47a55278cf21a0442a85d30852498405480249ddb00b47765137a26e1852909c6932425150e3498542a8770994a1d52f18c5e4bc29c6c62f2719549631f9390842b1b6410a53fd8c724e42504ca0927f94eee2aa93baa673161c99c531784c64c5a767c3a50f69236606788d890d705b4435465583063b3a079c67d0ca903b607980ed0e2553e637d94f8a5d70c3c97549018dba2402810c5210656132c81051c5a38a1aea2bac4ed0aea0f8aa91c6a509da1b329c1c2cd1e493a3e07f938287fb0ff440d43e78a6a21ca0a4c3e702923a3aa90c6990996547e28f926aaa3b181c79f465d8c6e1972047c5851ec2023c2e6551b83be0732a8cc25910593c9612d8f24aa2f036408755158fb63a0a770cee10d694b5e29292d6a6131a4c984444d8a621132a89c6e50cc5544616486390a89543e26393eaaa1b0b1c2a25367a6ce3aba10dc6390435542e71b812f165154267338e6f0c9639b24aec95d1ff5480e87b90a5022e40226d7c41f0875087e16480910a52480c10f4d298d221a4c6944d338b1a0842505cdbb09a6289a4f7c9ef1a66349c50584c51b5d25660278958a6cf4d9c2bd55078b0a4bf2a82c4ad01b24fe2a81c1d72a0303fc14053b18bce4ec2a7fc0ff215153f6871908d022e3f9aa7dc5a30c1d53e615594f6985304bc1618191059a053461482baa9ef09a433f86d08fc71a0c23786f68dab13dc36a462587a61f8c3124575889e11ec027835500620c54188830f094e12b40c492bb021a15d401288c0a9eb1b7412d882ca9e720843ad8758a9e31bec1558f14a03312fc80c54ef9ac2351425f8d3aa9db0f0c21e54e382ce06729f1c6fb27c52a4e1a0887e94b72a4c52e82bf14b52a4e16282c11525534e16482c716bd)) (q (ReplayFast.packedGroup 6 0x3504697893510721f1c13c484d909a27dc56049358d6a1a6c5fc42bb857624d46a549f78a4e147469249f593ea2f844fa93cf18a927d663882cd17f125ee8549011022e43e23c4c1fd0f1125e60e5820e92e71a447894967a7961ea23b1c1fd0ec51e261e98447025e1e24289495f8a461daa3eec7dd0a25124e097849292b71a2c757495790024e0a4a6c12f23f9252628e85291a3524e623680ef1271250e28d8abe92731c4c3464935857618b46a4417b82f6044a0d6c0c70359034e069893521be046c83c493581a63f2a01dd02d225e42ec01d9112925335344fb84c71a69249e69f89f3098e34c23cac2cd03321e547924925a85e4cf2490c6870d1655820cdc0390335247e34c876a900b02448b0473983a21ea4402873923d5005e00b909a896b005c25a440f802e103a076c01701d9195600b86549237005ca8a4915802e4462489c017240d243e00b94389217005c9244713802e1c4a47fc01727b1231600b93fa9187005c9c748b7802e3a6245ac017288122c600b8e70915b005ca454899802e50ca44ac01728ad222e00b942c8f07005c3c14887802e39ea441c0171159220600b8ea890f3005c77641a7802e069a09ac01702691eee00b87ba8fb7005c3ed40cb802e032a43bc01723f500d600b803488a7005c2294867802e47e2404c81110111c66163848b83220bba175c09904510aee31786351aad052e44a8aad05922d5a09bc5270a3e2b12038c25b05760b3438c8f5905d603540a5813700e2122a401c6451d651166292832b204219a4335880308b1219696b91588bc7134c2f148638c7a18bc5b841518a32054413c484d8a324c02413c4d326111fce12c82688cdb19b485f47598c8a505a396c69b0ed519b66ae88048bc74b5c904455d85821daa222c6d91ab50ef630985a6842f06544fa40bf904e1972049c3390f0100fe01f82170376024c396876e804f005ca1840219c9e043a00bc017017e3dfc010802705563e24a7c84f70fb24b147414027804222d429d80272932423a1afc2c326110bce2c18f2a84070c0c19740c3898e3a3a060c6711f6501863218f2c80bf19040db405da316450c2db919a804718ec8d64021804e21e406180c10042250c02f901910821ccc25f847d0046080c03084ff116e017407f8881213d018628a89430a6a01844434203a032210439988370fa212fc29e8447251a49d4a9088830a6a22c2061c0c108fa017c01180211286030c05f805d10ee230c26080ff126a152c29e90b908ea13fa060c97b00be008c010894310f224a4462869b21da20e43e380c10a7619b427589152ab224e2060c4d90a2a49aa030c1930abd017e7bf82a51eca52ac4bd805d1efe0a9402f949f06be03cc45f9493004600844a184bf017e257ca0f891f10721f1c75d89150a6a11d40d780c080b71104a7a402380c2008c0108943017e016c2ec82f310e6080a179c06100b6008c01083bd017e3e34431405b80c2017c02d88ee840703d40d783c30183017402d849f10ee219443394a5097e3b62030c02106be030c060890f0871008e0118f7710f22454010897b088a178c4a1851f09b2063c46280610fe61572030cf7f00c2017c02e853b0eb251743568e8b05e6080a3accf7f00c2017427f8929054a52ba2f1c0211286147c4bd84d9088a063c44591f4807700ec81544458042178c22284ff0966250c030805f10f22264857897b118a245442687590c9249f44af81d70786018402f805d00b63fc484a8117222921362ec884d283d1d668fa883f0e1220e428f87c700c2017447f875912be1aa495684b091ff19cc23148998042250c2f18445096614ec4bd889911890bd617a86f691331a6ca8f8914888b017402d844510f200844a1889909b21334489489991022312431c05d00b611122f1c0211efe017402d82a51eca1ab42f18445893e21e2010cf7f00420a940108f7f0dfa0d7c44c88630dee190c22248638046005c431489981820942222d49f01860304030805f00b6195c47794910c19008601088c481fb1a5c35b402190f203f429d8021096613bc27a897b0d3647d441b87d1125249cc48a402180421114891897a888b2264010844501fa3dfc37e835f018602fc29686f70c5623fc439855291ff017402d83b9068a23fc7be861b21d2047408c8fb691ff249c492869b11c317f479a48998ada03f2010c02111033dfc02e805b05f20bc47c18f870ac33ed41399010888b00847bf805f00ba016c07f84450d423dfc37e835f0182131c25d8973122614b437b862b04a2190c4b3894d11c21a442f985810cc6207c3fe94f50e0610fc75f40fd80423dfc37e80fd089a3e5429682f90af511167da8f87212503f61af84b309de13d407e91f510721114492890b0bfa10cc0e093fd11fe226496b86431235111607f84450786018402f805d00b642549b981ed2115111606085d90bfa17ac2fb8957088a252207ec4ef018225cc49380ff01fa17642f385f312b62534222cfbb04a103f602f805d088a03f41e19094888b017402d83c31f6d03f60f6805d2361008602f805d00b6008427784f510f2158407e892701fe42347d781f1088903f627a84ef09660e1c02f805d00b647d407e892101fe42340f88fae8ac33dfc37e835f0182018402f805b0046005c2b080f91d061bdc128864304d223bc440868b0cfe) (q (ReplayFast.packedGroup 6 0x3ba401085d9149e284c89c86d90a4e484c51193fb9b8e4a8c124946103c5366e77485d927f62a4c6cd53fba4323eec5be40c1818220e29f9c5f71b294f662fb8e5aa7ab1aa41b99504a79f17dc52153cb8bee37529ddc1a30bb24cba9cbc8b31e6d4e3e2fb8e3aa70f17dc729532f9a460db44454d7d8bfa4cba569cad30a5235f289cc5eb14913a5e292898a9ad350346db84d3144530ce61984cb18211b865678e970dc1359628e8d6495bb2b74572852515a92b7629385291ad11b8637086e7159e2b74aa75137a26e44e29b3d2a30c9e371a997c5eb163532be0108cae983f00842fb8c3c9837306c26389bc937f307c26389be9b9b4cbc57385231b994cbe28f852716194c5634c869b183d32be2f58c4280e330cc6838071195d44e66b5852915cd44be2e891390b9e53649f945dd8bba28723c3c5830f0d2d8e5b182c5057e2d321d3c4ab074e12c2630d12f18c14c26682851f19d5307634b8c1ca60337642698a469f97377c2698a4c96c33f2c5b08ab694db4c0453682c316994c0616482c115454bf658f87111bbd3dde61884cb1819252e4a58f76a5e70b245aa528d8062007c07c527d8d520dcc2759275889e5412939cc070a4a3052924cc07247b339c1668c7ea41314945f145438656150a903c45527f146263459188a3fb30dc2658c149c1b09a4078888a965f510c7068b6a965b2cbc16282bf16592cbe5e682c1165d148629085230a522ffa8fdd1fb15d6149456d51fb8a4e3a5e2948d6e936f26dc29389829ce30b241608aaa94fb3a5c08f452194fa14845424e199c322fec2948a7e9c33149c2928a7c9b8f1aa498a4ae195c239c46e34d1f869a22623b1c25b0ec5307634c869b18391ba632486e896e7146c2908e1896db2dcc5b6863116e12dce319863f1a3d2dbe2228d45159253745b9486390c62dbc3198d489b0319143f34ad79b022b5c28d8b029b0314a428e8d80a3f3542c66451eb867a46c612f8eec95a72bf428d8ad296c30b245b04d7d8a3a35f23c7c78f0af5319663282bf058a2d42632cb67058231928b3cb3b05822f6a8b0d3c71a45456659d82c9151944de293852515ad1e2612d8788a25f0afc1628b4aa24707f444251198e26173a5cfc0d912a52e169dd8b850a322e7a857c33b29cd42a67938228a14f508407c4ddb8bd6376a850d5450c6e5552815c03511624e5a6cdc5eb1b36397c3188d9ca043115c83c4f898c8240827bec1fd22cd3d96321896c935f293c31989ae9b3718b431b8d9a9dff1b647304d519aa237342908d6a9aa3147c9c348b38db239aa387d4971b9a136450940219cf61764850870f1dfe00846a8834509ea224c22893430f49008673d90a10e1e3bfc2c281a30bb222cc376825d1d92114407b8f8903be008485748b39cf6161435581a30bb222cc67485a520564cb41a581df1efa429a77fc52d1cf6068c2ec86ad10ba113c27488f51aa23e9c7578585067a22d499080251eca0a1c77f470fa1be09748508e7b0d5644643768ec921521c3c2ec93290eee48fa854c5d92151446673d85d9216d3d862928d809dd317f43008d5e8e1f1aac2ec83731dd23d84218870ea22b0bfc3ed857a804316143558f610b9e0dc401050b98972134c85c408fa6520edc85b86f50de24ca42bd83a5011d38fe2fe85eb1c7e132c6ed50e9834617642d490198b0e4062850d0a121bf17f42f58e649aa7032421c4d518c021ac46a985eb1aa142e62fe8a2280431aac9af80a9004250d27bec3d51ef942be2c286ab034617642d393290dda0d3c19e932f1f1142a62c286ab0b4e4ca437686412845429e2c2834f1f1142862ec8e7b214e428490c8438a14f106c20f8ee8a1431764ab7843ca13b51b4776509b963e14742948d7ea11f17647dd50798d5a51fa3c5c1830f1540ae02485aca043068c2ec85ad0676221a80cc5891dd9390629e8e409fef161c91e410f821e0a7275fcebf28ca36c27e5c2c5058e29aa6d9c5251e6d283e7e58db3098e283a7e5c4d30972287a630cb610582317a5b1cb63058231822afc5230abd3dde51984cb1419296e52d8f7705860b245a04cbf977e0b0465f4fb5889e12c27cec7b728892b7628d8adc9f2b0b1c54d4f7f8b1a3dfa7c6c12f11193e2622988b49f0f0b1ca724f83830e545a1a1c3d5068602649384879803e21e27bfc58b1dd93df6012828702593bb607b8eec9eef0b1c52d4f69a9ca46b456e4f6591e201e409688b49eb3136c69d4a0b941612e42638a169e5b3cb46fe84d9144d3cb625f93d49e57106ca514f258316032a73dc5f71cf52d5e36e8b569bf33c946fc84c714713c9626c84bf14453bfea9385ce843f18fc10f4eed81de00d276cc44126113afe26384b914193aa60ef94709d331b6472b4e8f81b20a7a745d43b289939ee2fe8e5a9ce32b842938b089c9f0b1c3884d5d92164bf2693c0db01f12b06229809292931214a344137826e349c56049439292250c56148298a6a20a26a6c4d30a21352e07a8d2e9a63113c2968d309a7f0c8c69ac4e92a9934c627493669a4f04dc2918d269a4b0b249794d1b8a524f5a5abc2c125e527de04d853702c124d66b0836517f21a6c49a89f7088a353c6af8ac90c6a1dac28e8d40957f1bfc90749f793ee24d607a893493ef31c41618ac8926b0d9449a491b919a246c22649359ac224d4a048d2e926b) (ReplayFast.packedGroup 6 0x3ba20ffc69b260647d441c868f0db216044168307106e18bc5a2886508be07fc3964b45a3ea20e44088c250d364c0c90280430b0218bc36c8fb30e5a00540e88b44a6fb21946734be38a46482a589c62917c52b5656a8b12a24718b4a864ef79992448c5e44b438cfe4622442c0c118c21daa0ffc2bf058a2d0a06bcad30e5900568fa88370efa20e43c2869b0d1e096cac0888503fe53d402b80d700292eae89182cd1dee2eaa4f3d57513cd42ce33f918906d6222a4e8c9ad21662742940c62f25014d2e72583611a912266465864311314a062c09303064618a274bc5271d2d49c6a6490ba913303c444c49c58db203d44c387fd0c5e1c0c1918bd1138a1514a7a8523087e224c4f34d258db22d6c5598cf91a4a147467a51559d0a218480c4b0d95720664586509d81de03dc4894ce99196190c674909c9f2b3e5494091551a09203e066880e9fef16147fb51f78d6224d23cac2bf0f293c3e15f8f0e88b3132c22c51d98d3254c236fc6670dbd08ce015823297b318b45ec4887a15e221a8e6c6352aed39f63048e7c86270c4caa451a78dde5162857c587215d411e03f90469d031bb4713c3d104512ed628f8e26941f1a449d449658dba3a022bac6a50ae9199631d8bb480a31994028490f8c5a47da407c041101d1b7e36f896484670074487400b8466002a287c51b0a1d21c650788709fdb14949c649139196244a179c69d05e530eea9e86350c5a30ea314c7590c52214a7cacab7132a06645844aa5809e1f62531ca63058655aa531ca990582298a537ca6f05920b045524b4f85862962537cb4f058629ba596cfed1f2a2cb24d0c2c5057e26827d9cfb316b20b0462c4fb3858a0afc5a24c6397a2136c37382c7057e54fc8d38a9e97a32f4416382bf1309272e4e58c63098e338e4c382c9134532b6a698ab498c72d6c1648ab298bb0afc3738cad26fa27525e8c987058627125a3cab505863172596cfed18b5030e16382bf14ee2a6c4c2953f01852bce0c980c285bf2b9416f8af280b72f4435988370efa20e45968a5b0dce160407a8b4700b60b0462c8c6318b5016e3478ee916b6016c5a04b4794b62f4407a86b3106e1df441c8b2d0dce0b1415f8ee9168e318e2208fb296cb315c5b282c118c5315e16282bf169d278e26d89e293970b141638981098e299225ccc570972134c4e54c579392131c6404bd18d321a6c9a582bf17a12abe557886515612fee67182bf18f12abe5fd8c5705862aba66dcc8b057e33ba639c2bf191d194e35988390ffa1b9c37293031172194c63982bf19b537de16382bf15492fee16382bf152d2b560608ad510ca2b924fec01f0132013c938432786520c9c4fe8bfa9ac703046fb49fd93fa03fc6b15031a39a47641c69030a35346bc80a838d23513dd60608a51164a313468a8f7519894e3e23991989bef37dc90543598eee013c1ac53879b16482a9bac68d0eee11c4a2a53339b8e224a639c329064e31ca4f1c4c313c54c8e22788f501de23fa98acc070a522a42921c2ef24860ba2969cabd0a52339a921d2430ecd01c6291851d0a5201c222fc68f0b02240c22f848ea55b4fdc3b552a39b96148c57252438322473a903d2431c8535369e388fe904f03046a68826a2b3538428b851d162144e69309333096143b628e89a8a1bf14743b54afd8a2e148c57e50b98e5a30ba847c03106f2481a7b0d43f05d13ba65ac8b4517064e0c4d24e799bca1c445924827984e19ac34d89c3182a209c5484db59b6a03fc5084df78182353636e86670ce21b646448d4d13a9376e060872c9403148c50049b9a4161dac34c869b264613644dc4dc7866a3bb26d9d5330ed532be1b986a924e929c62288eec81833ba40608e7b14e236cc32185d90b5a0c8c1a285fd195e376c89c869b09a6317a6d9ce7b211e29c686f85fd00423ba473d80c10bb229c407a93f726ce35a499483231b3b317c6f44aa199920b045e44a718bfa00847748e7b018217648ac913726ce2a8485c91f510721f1c6ce8a711da22e6a6cec0c105922ca206dc1ab0a62036c0b04c5f8dce39e2573c4f52992543a550cae705922e32535ca6b15420b245a54a6b85820b0c5354c1f983e2a841638c5e9b374ab43464d7d8afa0d749694b5196a22a9c1608a7096a30b0c1648b50983f0afc1618ab697b74f6c6fb4a339466148c4ca4b3b941a149c4ca40c18bfa0302374cdc726ea4a8a232c5191ec1030606080f508ca4f2c60f93cf0dd24e3c28f90ed0bee389c549c4431c411ba69e784d31dd210cc9c386d9183e1a6c7d28db327e511967748a93243211943878d510bb2366c7dd88b31e6e22cc77480210bb21a3c334869b262a312459d8bdb0dd24a8a232c0211dd22a4c358881d27764f942ec8ee9152611949b38d6888cb03040d585d900423ba454988b31b364fdc90c9329011e0c8c35492831e6e20e43e38de908ca14942208d749527376c6be86d9195e44e434d84d31dd217646cd8f370a4a2a4c6ce5397a7863a0a433c0330632219a909c3b7089936762f58d9c81834f640608ee9226f0d148744d7d8bd6397a060d3d91b363ba401093f7018226645738b211afa134c36c9219226e3cda060c02127ee4f646cd9213272e376c29384d3290a03049415397a7b2366c77480210bb248649cb93fb1ad14e5e89b802127ee4e5a909d3d91b36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5413f84d301ea323a45cc8b913d923a607890b29173005407a88ab89a633ca13fc69b0d6a20dc3be82bf04b60b3413f811918d5219667b885d19a51fce69f89028c931ad441c86d90d1e1604481882d00b70c8c02d4015802a31343f98649002a37dc7ba47f381821a6c35988430e82005432487f318ae3d823f9c64901821a6c35988430e8220e43e380150d620ab43f988cb01ea3a547068fab06460cec6448c790a4a11a23f9c0150c921fcc43248858c6a395a432c0c10d361acc42187411ec11fce00a864901821a6c35986e501ea219444280150fe61b9c37288410e6620e406088b923ee10cc62e4865802a1b9407a8865110b4e447294865802a030434d86b31072219496b8bfa90cb00543f9c6e527223782324cd15002b00544e1864904ad194e3198f0c8c9303043298649002a1aec42187410e322a42329c649002a03043478a7917de1aec3168839179a55ec5f44649802a1ac415680c10c921aec41c87c70ca603d44658e951c1a0c8c19d87f30dc611a485047f39d2a0c8c35d883924e61f1c36c868f08d231cc2e146538182005461d80f518821aec41c88110ffa160438183230c52301c96b93911821192600a86b1055a030445586bb0c9220e45f687c701ea3a547068be506460cec90484688c93160431786bb10721ff440880f50e062f941919567162517ee52d924288cb222c1344015802a095a183c19316bd015e2c285fa802b015c00a86b1055a0c1c224caa51d290db60c88b0c860f232c74a91eb04d1015e5da8a55176a015c77b805701ea0054060869b0d66210c3a088390f8e1ac415688cb1d2a38347d583230676322c232846880af095c00a80c10d361acc41f87050d620ab44658e951c1a0c8c19b8056839f14149fc40c38cfe14148c44071a2ba1d6202bccd900da0e8a00ac0c10d361acc41d86d90d1e01c400a8057018654ec4ca89e916765432061c0c10d361acc4218741039e1a6c36c8ab719d6343c293862d183e14fa02bc01500e2015c0608a4701861a6c35988430e82073e38c8b1881871a6c359883f0e12030c68793b11a19005603880c10d361acc41c86d90d620ab431781cf002a0c1c79a8a131c9e2662183c62f0db2261c4f089eb0a4e221200ac1cf01821a6c31780710d620ab41838f350c5e1b648f9872d0fe60052183c0c10d3618bc79a81cf018218bc03886d919de2ae429391f32559073e060869b0d6601c402b88430e82073c1838bd124850c1e34d86b310721ff485f858110761ac4156868f130e07444d18bd1138a539430a89df23323d6c73941cf80ae030434d86b310721ff438183231a6a01c44218741039e0abc92141cf8d361acc41c87fd0e060c8c2c086b1055a1a3c1838d350d620ab40e78c5a860f53d421f889308910abe35882ad039e2cb2038cbb51cb601c4060869b0d6620e440887fd106e1b6435882ad0c5e42fc07a826904b20abc183928113420744396845f13490c1e34d86b310861d047d589c910ca271a157c071018218bc35882ad01ea09a412c93910c5e1a6c359883910221b6400a8f3718ca4a045ae40158d361acc41c87fd0e061a3c36c8581105a0c1c85f80431022309441b877d08be322c9c1801480e301c468840c393d21ac415680c319f2073e57380ff23ee1854851806d299a401a061c4e924fa4fd2038c0c10d361acc41c862f106e1b6435882ad0d1e03d4134825900e2170c22f8cf280e31a6c35988390ffa42fc35882ad01ea09a412c883f0e12074403893b104be1a2433f868b0e060c8c2c0862f1022030c3148b4081871a6c3598839106e1df43fe87030646204432991f726fa23a462c8ced004e0db419083cd27e22a2432482af2526175a038c6b310721ff438183230b0218bc4088c610c522d9a02dc43f1125015e060869b0db2015c02d953b00e22f443968b45130a148c4e740718db2261c5e889e680b71ac406082ad00ae06d40e780711f2a016a038c6d90c5e01c49c891f31b9a1cb2038c69b0d6618bc4218741107e1c2436c845b00e24ec438c80c3168a54fc17740c3857e030c5518c6324fa47da038c69b0d66210c3a088390f0a47cc3968b4500e22a9a0e7c0c100ae1a6c35988410e66073c6828f950abe2ada442c53f14b62abca3086450fb2074e0258e26839f030402b86d90c5e074c0e74449a3ee07fe30a80792689074e34d8e9d0d65073e68391f317c62ae202dd0f521e20f0c30a40578d620ab406080f500ae185477440578d62030407a88850d361acc41b877d107220443fe86d9055a1a3c1c38a93263627442c090bf0e06309479981cf03a60c8c9f2868b04b21a2402b805b105a11f40ff83eb0a6e11249a48e0d06d60c841e68a89170a2d246b182af24d92a4e06080f5110a1a6c3598c7b15262ed631693909527375471d8a93176931ee060869b0d6620e440886d90c5e4a049c88d5124162d7615f8cdb10ca31ea5acc0f50a092216060869b0db203d4654931b16824c244424b4181ea1a6c35988390ffa1a3c2c090bf1e662d645a094f508862d72654cd1101ea1a6c359883910224a049be8cf298c333bc4328ce4975701b403c90029697096ca8149d181821a6c35988430e8220e43c28c6113a22eac5a5935519513ba62829198968b47d4421874128c5016e8fa88370efa1a6c902862f0db2016c396845f03a2) (ReplayFast.packedGroup 6 0x2dc23f9d2a30a3e149c585472d8d6a20e441d87fd141d1ba636f876a8c931b7439645978ffa1f1c2cb867308cd18ce22787808c63181437445218c623da2267c6e30dc1117670b851d16110f9e4658e9504d20cdc1a4888a84ff1b642c08597266e123a12cc33b1115052e320906d10fd035e44190c6802b035c52880d7002a134c6f2814b002a136426d80d71c86356c69a83230a5a1f5c93e885d1b4e39849528e56829700542638e0f01af035c4e180d7002a134c60a8259002a136426d84c701ae12cc060814b04fe11741f3852d10ba2fe21f3d1ed0db22a145fa852117fe0b1c31883e688bb131c36c8a81058e305c28e89bf0c5a36ca13fcbe717c22fac296885c8297096400a84d909b6131c06b84b301822fc413f814b17f234d4191868f0fae49f49b286b5120620e45438f871801052e36c8c2f150a2fd40a5862f058e14541f3c76b0d2e32bc618427f898e2a0413f851d182d09fe1638c1b0c5e1b646d94259802a134c07a80d71829052e6178c1917ea18bc93e887327d230c206bc2590296035c36c80c104fe285c4d982c50c66503c396427f93da096600a84d309b6052c69780c104b2005406b814b09a61a6c26c827f190a2e4431986d9058a1dac157c43325e9096600a84d319e6052e06b80150296096407a82af0d36030435a883910760f9c36c84b30d1e133c319872d2abe1172267c0c107ce1b644c089a90a3a1cb431689ae855f03d40a580d70d361b6406089a3130e338c31990df13c909660a580d70d36005425980c104b21ad441c87fd055e113c07a84cf0fe61e02267c3e70d361b640608b79099e1cb21f3c2c7058a2602157c14b01ae1a6c00a80c101ea272c1f388b911d20aba1f3c01501ae052c07a89cb01821a6c36c83e70c661cb4267801509664a6434589a0899f1ad441d88390d1e117622e94e50a3a27fa22ec991235a262a1f3c6d9130226b431790ed0e590abe94b8a1c84b3052c06b89a327a227a20a5c0d70d361b6400a84b30182131c26d84d904b20abc13f83e70a5a11748f6885d16da03d40a589430ed5117600a80d7098e096415780c10d361ad4421874110761a3c07a89cb08ba18cc95b8aed235a4554566445d8db22e4c5328b9b0a3a448a1f3c0c10db212cc64991ed16ee31b41a2885d07ce145439682c7058a29a2157c259002a136426d84c701ae1a6c36c80c1055e14b422e885d19b1117634d868f16b633d467e86b5107603d4559851d2a210abe36c80c116be219431985150a6a32b43b54259802a136c06b869b0db2030434786b510721ff407a845d04b234d4191870323ee2d843eb8b7915a6170a12cc01501ea1a6c06082af0d6a210c3a084db098e035c267825923ed133e5cb92b715e10966358845d0d36030412c445d802a03d434d80c1055e1ad441c84d909b6131c06b868f08ba133c4318b6e899f1b6406087d716f2133c5b08d872171133e34d86b510721b64481832310e61454861872d058e29a222ec6d9002a2e545ed8aef218614746f642af802a136426d84c701ae1a6c060868f0d6a20e43fe82af01ea349469a83230e063442157ccd319ee1f5c07a8cdf195a539455a40d78d36030422e80d7055e133c35a88430e823eac4c286490c5a275a324c69b01821ad441c86d91c9e285a267c0d713d90abe3588649099e035c34d80c10d6a20e43fe82af1a6a1fce1918703148d0abe3f980d708ba1a6c00a80c10d620abc45c82c711d22874261892891d31b64358862f0ed6147449384c314310abe06b82af148d1fce26780d70d3603044f487f301ae00544f189dd055f133c34d80c1055d133e358864901ae117434d86d9002a12cc06089ed11d2113c267898f058e264c396862f24d2550a4c9c515260e28ca4c7c99309aa2622267c69b0d6a20e436c868f0fae133c4ce82c70ed6539450048e98db22f6c31788e9058e1dac291851d145123a64c984bf131d035e06b801509a6136c69780c1002a269413f80d711d2134c22e8a990d361ad441c868f058e53942198d6e934b035c455801481af1ac406b8649919642748f593e481af005426d91f70d3603044d286b510721ff4474868f01ae0b1ca7286491a6a1f5c19187031b31192600a84c71c0a0304474869b055f1ac412cc64904b24f9206bc69b0182269435a88390ffa005413f88e9098e117436c82af153634d43eb8323254e1c0c06b42af8d36030435a88390ffa23a422e89c511d2117406082ae934b005426d89a5132a33624d2c01509b647dc060869b08ba005426388e9134a1ad441c87fd0d1e2724a7289d11a6a1f5c191870319c127464748015098e1a6c0608cf90c92096c62d49c98182269435a88390ffa0b0c62d89c59a6a0c8c3818c1e934b2acc3f98ab691d3005447484d309b23742474c01509b2136c263845d0d36030434788e904fe1ad441c89a522aa265468e8f87158926966a2869b0db2269464987d725521cb428a8d87260a21ca4d2c2c7153d23a600a84d909b6131c22e869b018233dc4748cd2932b0d1484e48e98fae4bec66f86310db22d1c3b548b9931e130c4c444cf8c5e18c4501445d802a12cc35880f5117211744ca8a1711d2133c4fd445d91721a6c06086b51072005407a86d90d1e285c52385811206268422e951893431ac49f248e9919623a49f249959416005245cc8b90182)) (q (ReplayFast.packedGroup 6 0x348c35f42938dfa14b437b86130c2a277c02f859f0aee09a417f868b0cfe1fdca4782928bcb1794404c80909ae12f45124809947613146fd45e58a06202415280790bca21d42ff889b927e40b243ac5030bca21d430a85851d0a10f243ad50910aa184c2ff91e69013140c03c893f20051fee1a5843c8e3f19043f345e59c8a294c5938e11189e064c07f806d24fe05ec7ec452b87fe1f9a1afc2ab0df60d7c25986d1246e19f433c86a30bca272a1afc52b06bd15c677d8d5e8a570aac27b8f570bc90d7e1af89af27c50d7ea6189be85e7192c70441a99402391a091d401024606a428082f31a722b1c69689f91e721f3c39a835f054a1c7c5fb80ff0242518484381ed090a424a1afc501103227e469c94c927d62fda179c12303521404179835f054a295c6f5871f1c2a18b4220852b01fe15c238fc113299a031406382d70e0f4364128457180f249fa295ca8f0e0e2f721afc2f3024606a4280835f28c21124107943722c5141e07f8c3e896f36e407f8c1286bf17fc9fa432593ca460a179c123035214045298b271c22379c79c87cf0e6a0c9415282f2864b2eac52942f3989e03fc25b41a9855626840d48d3b0dfa0aac0d482f30c061a8c03c8d2f088217640968325240234847f68d4e864b1bf415583250da10bce0d4857105561bf442a8efb2336183c224832483530aac4d082ab298615c437e880903521a8c30186d105e61764a64835f1c0a1c7c57c435f80f204b431686fd0db211041d1920110ea03fc70c93c917aa0d7c54343a38dfa0c962bb819685e71764513844105e626f44db92f085e7110435087fb148d06a62b886fd1012176415594c32992215430794610892079c0cb820f035201e409f812d00be0c9417988bd07462be2179c52b01fe0bcc53b8a590a0e3df2295c9850a0e4292192c6d9064a289c74b852b11350c963498983136a0c944cf452b88821a4c36c86a104b629342c1864b0a5520262ec82ab2986532437e88090c0601e40968a17138e48044c749c786a221d4605832700da3ff24c7ca172992263c6408db1170619b60e8866c931f21d407f8c149013183c4c78449142e36ec07f8808931f21548c690a4930b3ce43e78735014629f245eca81117a2ff21d1c06d07463f9c0eb8d7285e73ce43e5870905e6300c45ec06d0745226e4e3898f13a51c7e293871e8ff71a4c31686d90b020ca497887fb0a4e096c4c2487580da3eba404cc0d179e2ccc1798809276915c66af86fd1bd215c457a8a230a4e01b443a8e010bf21c7a43ac2ab28c211245cd820f192e07f403c8ff48e3f0ca438f88bc8ae32ca4a618de914aa0aaca6485271e721f3c39a930b031e4f8c11e946100f2078ca7e85710bb23cfc42a92030b6601b479d8c428ae30aaca618a550882532444d806d1f5e03fc61e8449032d048e4f78a0f054a0aac5018123144215c452b88751655280e4f78d39158e34b46a189f917ee064c95e8f388ae328ec5878a030ae23ce2091d06f15d228546e78193142a373c6dc8123182528865128dfb10ea2bda507ca0f13de13f44d790f114ae287672481931655283e27e86fb29ed280e51d80ff186928067098e3693ff0324995452b86c214aa4f5cd15110a27224f4c34513cf181499448859cda221425994f8910b0aac37d8f15110a4a2ca64909f14a2313407f8e0e910b39ac59282ab0df63c5427c88850c122682442cde5110a383c2208cc50e0f149c36e82c31e350c96192870693cb400c1c6918a939334544f28e6d09660aac37d92371e0e1b4469b86790d46179430786d10cfa27224f2cd15026239b24f1d4c900f23eda1d1c527074527866ac85ff1cd1277e2d1895b92b609a24e8c9a90c29272e30789c99f4e10f2098d4c30261271615589a18df6268249cc0f7127104c615586fb026226bc17f89bfa76e4b124d7d259087526b631587e716f926a623b8e9490eb064c0368875276604923abc71f239904c609894f88bcb0aac37d86d10d4619f491b852d1d5e53ec37b41318556232427b94c3026231245278de11642382c6ab8527088203fc23185718f9e1cd425bc06d024104c615588c909ee530ca6481311422303c6958db500da0f147d7413185561bec09889a0832f4f0c17f41318eae215415588c9026213dc56e8197096e530ca6486fb0bca15c47ae812d1f162df45378d8b1e36110c2208dee8bcb3d747078a5124063bec0368faf01fe313225bce4b1b2637fc6a4934b0bca0c9425b41978b224ba430783510be6461a098d4c30a5e2694320896d0262065a4d2c6fb0556183c4d0d4e90d9d1d5e15588c909ee530ca648f3f0eae28446078d2b1b6a01b47ae8fae8eaf0aac79f86030bb213dc3ab8add1f4a26845208d931a9201b41d149a185563cfc30184f70eae0d4456e88c9298653242bb85d925d23a3440f8f511eba3ff47cb8a210882544c74947578a5e26840c78b25198a1d5c71949a185563cfc37d82ff1eba04b491793c2932753cc32e45db8bb61ece2bf956687470c941d187b308d1263e1928361096d262e4588783118124a65b98d7f0a2e3622493c51b0a522c1a290c6e70a42359456548e99c0a131c52348b9917214a428d8a669173298428e8b74916b22d4294851b153922d663a851d152d21fe7658713116901460288c2690cb30542938a9090c72dec5c58b9926f6) (q (ReplayFast.packedGroup 6 0x48c8aa835f8c26253c427433985f242020dec12301ee177c091815f10be03bc0de835f0556167c1b2822d006a0ce4323c43d08f221622efc12308ee06f22cfc12302be06f442f837686bf217c15583770c2906f60af885f05560a9409180ef02220d7c1d0864706be057c155812310be03bc1d08365045a0a940de8a710b3e099c3c080f7074612cc281862b0c8a0a4c60e86b310721ff41078edf10ea397c5e087a91ca5167e1af815f0556048c42f80ef07420d9411682a5037a29c42cf84b30a0614b44b6862b052630743598edf10721ff47328dab0bbe396a1d0c0f7122906f6091815f10be0a9415580ef02220d7c9948647037a099c1b2822d14e203dc389868d0d2a1e0425982930d6620fc38283a30c563bb41fb8edf06420d741d089a580da2952323c36513c247dc5fb8d3901fe422c4f181ed090a42520dec35f02be217c1528485109e09340de45c5a25245440f6901484e73edc1398ff08b3f048c23d86f502460e8c270ceaf08790e8e0af82ab0246140c23a896c86bf057c15586130246217c30a906d04ce1bb42cf80f708a603bc2e28eed06424554973429385ca0a4c4f5415f80f2048c0af8f3d04d20e8c8f5835f0a5a1a144b6825f1dda0ce432343a382460d7c134868b1d5e057c1d1435f824609a412f815f1e7a3bb4270835e89274c3c4d88ba7167a2d4c5d88b9d092629ca1afc35f024609a43458781087910d692c843490132024a774377867a3bb20afc123298609a4342825f02be079c1bb86fd0a5a3e2c30788ee86ef09a412f94c30d7e3bb41bb94f90c2601844e384e1867210f21bbc9a9134a140a0afc12301ee09a412f86852986057c37e852d24023e2c27084f713a21a2433f824d090a0ddc996415f824603dc134815f0dea190c322835f09c31a2ca6194f908f61854270916086bf140c1af812282bf09a412f948304d2097c07b80851dda1a2434294c3049a121404f815f06ee3a14401c8030c29271e4e385e913f2202420349f9a9de1e342a491e290134d4440449e5a286046c84643259ebe0c924f0d1f713f116d64f085b30b6a46424f0d13f0b6245220dec43729a206f420f85d093bf0d944a449d3a22640b408b90ba937f013c8534863809e4a341ab4827809e0d5a3f9c3f528e50b7e2db8f72824701e40914051964239a40288de0826330746134123824604c469b94f9298651844e98949024604c4a7c89d3298634dc16b82e50c2a27ac4df87f300be2df456e8d370d7620e43e3886305be0b2441347f39a6e1aec41c87c70c2a1fcc4db49bf826253e430a86130b0a048c69b82d7218e26fc09894f90c2a184c2c290c702460b944f589d31a6e1aec41c87c70fe71fcc19184691bc9274e06089e0938f0aac91b47d994de4e1a29cd31f184d04c609184b302621402028c52700a1048e03c8122880f1d34a2241238fb2518409186b114120304280853905ae530c4e38407137f017ca434407824603043588501141214e43ec94612986271c5528407041e26fa4e3d32903ce51a24dfd16f243636bc8ef862123cd1f664df81230d62140450482d70fb20d441ff81b68fb3048c3588501141214e43ec89c723ed1f6615287d8937f048c3588a090182140429c94c323ee54cc4df89c7a88a4a343db49bf8d6620e43e3832326062b84a648469181642ea3ecc53902461ac450485010182466229cc1230d6228247e2850105ae14e402f86130b0a518442790c70c8652c4a41453982461ac450487d9137e3f14309853901821aec41c87c70646271c37184691f41271e35d83230d1e1b6456f88390f8e20ec23489c69397099c6cd49c794c615124dfc1230d623f144dbc14b087914e62c290c7080f190c09186b10a02282416b881b0c865184a4184070a711f660918fc50d621f624cfc0c5035d263e21e88d3110d21d611686af10aa21d40e0864707ee26162f2916b071a26121bbd56320460ddc32b495b883610ea47dd3b9035d1f663ec8449009e267a2e2c5c510eb20f492694a28f1b35048e38d4485ef0bdc0cb41a181a206822f2d0291ff21884819429382460d7c2f2878d09660a4c03c8875131e3abc228889b117b1edc456c2e711f5226e3098615129e267a43ac2a5299214b403c886f296203bc44d83651f1217fc6748874913712cc11688598dfa0be442c841d0af521be152852d0c2a0d2c2d1896d264200943fbc9ff086d0a4e25985e500f204b4149895b00f253643fb83651f36401a3c6c12306be179437e878d00f221bc44d898f045a217c4db920129a222f420d88ac917b03bc42f852d0dfa08b415281110dee51142b29031115a088c45b8419130a45ac0a0838d117926f69ad85d0936f226c4378079131e3bd449f94371ff1217e152885e913721bc44d834b19d2213a44dc07906ca11dc44d49b590aa2686a8488e690df01e430a886f213a267e0a5884e931f43a41b24985a3ba4744310916c917b40a49b98fc90a1a37ca43aca53164e38445e38c4f1b5201b404880ff1f3d21be29685a312da11dc16b478d8bca14b437e8079025a1bdc43787b708365364228847b0aee0bfc11e878c90df01e409682930dfa14b437b8875288a15dc17f823d04a226a411190d906ca459420f8419232a1884437487580f204b414994b10fee0d948cc90570aee000c87a47f7867a0d3c13488191116) (ReplayFast.packedGroup 6 0x3d407586431d2a232c90b82691c1a0c3c33f81cf1d66057404c42f7873a001c1ba86fb05ed0dd6003804501ea0dd217bd4eb087906de325878681334f8c3cf84b1031613a2003c0452726530c003804501321bf40db8f8b089211e484e41b78132011409188c90c2a0de2003c04501321bf417b804504d219fc345865b268e3cf434480990dfa048c46482ff1e3e001c12881b7047e34d4853801f06fe50a402f884e813301140968098818718541de4099808a09a421e80c3008a14d4322825f0bca0264a4145e582461a9437d868907c6429a29ac6fb0a69030ea6180c28a733dc4a628aa886eb18541ba40c392b6030a1bac3650a71030e1ba80450246030c13445398a0a44b48cc4375808a14e4469812304d246c41ba843a8a73048c022826901de19fc9db810d24523ed229ac8fb032d13a696293e287eb36345a88c2686f309a4477825f09090d7e1bc8d22836f013c9e3404582460a9402281b706be06ac1fa82f1004a0ff693086ef0cf21a0c2b29247096221440b043f58cf21a0c02b82f100490d7e0db804505562d641af43bd86ca08b21afc0f5225a0b5a0dbc04506be0ef437e81b724020fd21fbc26727dd0fd60d583f504a2036c9b18f18877b0d7c02282fb29d60e769a3843a86bf011421e82f9282603c476194d11e8101460af857a808b0aac152812305e201143418679004a01441af83f30d0248ea1afc02524c224d41f982d5059e0e2c30a822c80af49849fc803126d90146933803107a9011629a804507fe0ff2022c53500ae0bec1558123008a42bc02f871f29ce14142c28ff71056488490e40458a6a015c17d82f905560144900864506ca1f9c282912d2396444c81680d100a600f417c911305e246dc0b4821307d643641fa8daf0816419c02291e680a30d7c29a805702460ef49a38251087608e411f84e9054a0aac49a931b06ca12cc028835d073a0aac736893f0bc90e7698d8edf27ee1acc41c883f0f8e1c146f48279073a0ca471040519b160aac1728985139229bc76f805087eb1014201881a877b0fdc1fa881a86bf015c29a835f08360bec15582a502460b9429c86f707ee0d9421d8f0304a234d40628239047e04fc49a9469280e27ac1de85e48a73106c7e6435f85560a941af45358a6a14e442cc477290d14e629c80571ec6213a29cc1230a6a14e41a884e90879196e11d8f488c8f045c84a45398a6a12cc02b82ab054a048c172884f21b20d9421e84190836107c27481c128c218ac1118d8b090a174449a898515ba272429c93651dbe2b541618cc08bbf15c447345358c8e177c02b82a50246196c37a85a7216e14d2323c123054a015c2ef85a9265214d22efc5df0c8e0d4232dc8590879177e02b82ab054a3bcc1afc2e712690cee16480912879015e2ef885f0556048c133805728c20d7c02f850506750d7e09182ab0bbe099c02b948706bd015e02b86128bbf0aac30a459f9f0a07b47c043958d52497ca8242e7a88a0b9c1ca88ac8b0f270c0eb8a4c877b0e5c0368eeb131a28bc09789d8867719040a5833b069a222c01a80d91fee474c1de45358d0e19ec2c38ff7124a541219cc03106ad07de23d86f50b5506f6882901f022e42c2091c07900d606f409181f701ea13f41558e83047a2334706803304861d6412841f7a98601ac0788123087a0aac74181ab04d21a147488ec3193a3c62091c06b024606f6a7c806b037a14dc19c81f7123603ac29a824f110d07de03581f7067206f442f85350c82347a29ac06b01ea28240fb83390466530c4ef433983ee01ac29a891b067214dc30a833b049e383229ac06b03ee18542d180f514120b5c19c83a38a6e206a19cc06b0c2a03d40fb85a314120b5ca09843c83ef07dc19c806b0746246c74a8f3d1c1a00c44c743a383ee0ce4035885f0b520d2e2c48587004d0ce60fb806b01ea0ce4226841d14120b5c02f94d10aa6113219cc43d03ee1904836429382b610220fbc06b01ea0a4c37e81f6852701ac07a8a0905ae06f429b920f052606ac466844d083a101430a836502c2061446b9468852701ac07a81f794121854a61893512b651120dec06b087a11340afc41d086d04f629a853706a1048e07a850080d701e409e81f700d6048c0af82a5037a00bc08882ab08ee0a4c1b289e123ee2fdc69c80ff13c649c408e8338827b07dc0af82ab024618542d1847908ee04f440482d7103507de03581bd0b3e057c152802f003a217c1558915126901ae091815f037a0aac035847903ee0d2c32d836507fe08b440d434b80d607dc09181bd052751b41a5884e83ef048c0af806b055618541a5843d027b0aac437406b837a00cc017801d02be217c155859f122a0d9403588bd1f3901ae2cf815f055606f400e885f005e24541b2822d054a044412f84b3074618ac0fb8645052601ac178800d04a23b7c2e280c5027a47e42ef8c5080d7191401987b71e0616342e8806b039907de2cf815f055606f400e885f005e24541b2822d074618ac25982a5022207dca6882f1001a22dc2e288e72a123b7c8fc8c51027e177e78b90cc83ef167c0af82ab037a007442f802f122a0d941168123074618ac259825f0b1a525434a85df03aa0a4c3598edf107e0b444d281f68bbf06f412f859f02be0aac00e885f005e24541b2822d0b1a0e8c0e68223109d167e0af82ab0c2a)))) (q (q (ReplayFast.packedGroup 6 0x1574470888916722cc434f8b3491132224380883917462ebc3e3955891c32e2c3808b328abb1a5c2ae485b90b623846558b4d133231da470cb7d0d2e238242dc85b190d1a7e2c188fc8bfb0b0434f455d8bfa15724ccc4cb2a49216e6448c8b0e022f3a3a7c5c30efe216a34fc69f241501861f3861300c11c2612d89a48dcb110c288469f939a1daa2dcc4d3139d03f607e85b90d3e362c56f86bb241620e441f82c30f8e1c2437282790e9d1fe63808a6c8e9f2bfc3808a828dcb2b8c9d88a7e8d3f2b7c6c586bb241620e416187c70d3d16e63168adf0d7620e43e385b90d3f2b9413c8b008b731f1c320869f0b7209e451545b98f8e1d3c37282790b72386c0c992bf29051a7e6e58dbf0ff2284207ec0fd0d3e47f43808dc88d3f03f44cc86bb107220fc3e3870904f21a7a4cccc9f0e022f4a07ec9d51942322407e8cba91fb192c1e9890e916722cc6ed48fbaae60b045a74877932a184c67447d98fb22c1428d8ad88fb314a428e8d828f931a3c2a28c270f9219ac34c869b08c630223e5c6051f751e2640e8605265d124e9ac84928ec7074438244e99b4a37746f3864b09d11c0644492cd27611a7e6458bcf2762321a224c2ad08911a767e381e68cbf093443b4625870e001a29fc53f18421a74622453f8d3e1a84703415196f229ac74c8ebf0a7e36546ea8e21176e2c5465a809102a1157636e855c8b7338bc13c8fa083fb14e45118bc306ea179c0fe44b9897216e22f2c5e509b212fc4d345e59356131c5ca459da68651a22a1d0e12116045c7f14507940a150c4ff85e525da118c3e587010a0e16743d488fc86ff0dfc3ec81d104f22e32283cb171c4632dc283899883fb363c29c8a2306ea160c32581fd167a264c5bf43758a721e220fec64b0cbe207c41088110eb64ed49d88bdc836f06dc4d88a72836f06dc5de8b53173a2e9c5bf85830c4906de97681b70a72362c4cd81fd11f61f2c79c8375184235dc3b148fb83f61c2c10e912111f526c67188b0515b22bdc5548b1d151e2c8c9ef83d30d3a1d8a4cdccbd17ba329463e8cc303ae0f4c04880a3209913a62748de28ec7160c3b14999825e41da2a1c543148906de4cd8a4b13b2270451781b7136123ee0488d9e8263133c60e80c1026216e425c88fa8263030460e8b7d0d6620e441b87c70fbe1df409889990fb209e46f083d31ad512e631c89c90aba12e24ccc9c7142628b44eb92271331271e60e87d9138e09e46db49c7888e271c289812f151a2d2c58d47d99be237047688b0288bb2bf422e43f59b16307406083f5026330740608d8b02621f645458a6c9253363c4948d86817f02fc9b5473d94022aec1618c6682a304bc0a846178c2e28045018c668c2f38c483785450c321cf430b4a03a0de283455d473d8f921cc439e8a1514a628ec5278a031481294e5748af71d762c3a527ca3b148239dc0979581186929066f98ebb1c3928ee6dc8dc3294e373a50acc8d19323aec65841b784b604bc0db49658a3a2592502c66f14091e2665e8b1d1c0e38ac6228d9f0f122ef2274cddd0b0613a2502c6db0dba19c474c8c75131a320a25bc693096e28522a1c9c113b2096c2a144b78d26370c6f184b71ada0f4c76a4543938228145258a25142a1a7c2bf84410a8528ce3a682e68a0f141c7014a239cd236a46278e11178e2c9c56b8e350f12331a312c64b0c49288646588b0941f2a3c6158c45189602441e98856941b34046788a039cee3422500c2c7057e2aa24ffcb7f177a2e3c2ed8bb893f3099c9ba4815806a242c06c84aa86df0dbc21c452195ba2b3c41c883b0a41057e0af8814861b1ddc1864815886e031c40a49eb81ee2b0477649e38b1e476a4f0c4ff271d22ae45589ec935306644d449df8cd21c124e8c8752a5a2e424e6c6970d363dda4e4c6db0dba27342638c90938f118c64549a9832229a248ac9151e6d269634784d30886435a438cc6905862af23fbc7f716d21fdc438498d865649047984985940e285c22c8a3c92534b2c494494fa50638fc35a493f927e047408c8fb0927f3f4408d907c924b3b3408d8e88922b37e45ed85ef137123ee6b4940a91ef045c85648e388ee218a46bc7b705cd234e70a8a5701fe314a3c3d1a90f0e402c1c991a28f0f0e641c5900c8cb703dc3c3434d91a60d3432d48d3a346402c1c891a4869b0e5c1c4900c84b30d3412c4409a50e1022050d0c9014122f606488f690df16cc2d8914a8f671ecc4378e58915b32cc68582cd186d21d66f4918d1bc921c61638a7290df18d431d8da8909f22840fe88e290371a443498a0c8fef0b241628aba8f6718dc31a8d968f0f114c9994621a36645a431091b88e3f1a2434591eb03ed085e10b89dc8e0b1a44925465ba0220e348d545e595d232345c78d6d1b8612dc048812f206914d69c28e2489d32ba46e18c8d1ada18946dc43fd823a43d21bac87106e9092ea84824a877b192c728439daad2295a1bfcdd504f238821bccda91cb2398c3d98de686eb38ac13c8ddc85ef1bcc17e8160842b401c87a81172145073e7248e390a7a38520aeca7517922eecaae8b54824719fc1e183af231102665a88a6b14de0854536400780f2001a022c83d0959001ea618007008a048c04c81ab123605741fe812882bb001c04c80451d061bf49cb92010fed02660229393000e0114091839d05ee) (ReplayFast.packedGroup 6 0x1ae01d806b01ea030400a80072aae18ac05081971415028690c8323032e02840fa8edf1bd107d638b8525088235e20cbc60526cd02866c595330d6620e43e384690f922e441608c8e80771ac401d8d8b00d603d406080a1298607d45be8261032d07d629b86410c8e52041a5419783ea362c0cb85251b561aec5c0883f0e2a36843f48da6832f2df435d883f0e2a482c5b28b6328363192050c03b00d603d435880c11e7a0d2c32385ab032e12cc00a80eb043606ac050844c832f00ec03580f5018216ac37881fd056e359c0cb8014856f2df46c5920b15424d9465f82b9058223843258cc4832f06ac133819683fb00ec2d58b7d00d64d9407a80c104d203c435988390f8e0adc0fe42b9997e2f143808b3e856f09e407586f50dda005400386b125ea272c35782b7035613bc2268ec30a8e0c2a15bc511194617f4714403b82ba00ea130cb2f025f3f2c97a812e83eb1aec41f871513a237a201dcf3d002a001c1a4806b066e222c07588b1068203d4060803b043606ac02691a703e9086e9b291fd170e1c3c6e488e10e02501443a41f5800e1ac410d81f50a221c3a0fac5310356484c2a3804d061500ee0358f3d002a001c19b8e0d06824d9419180f501821acc41c87c716fa07f42348d6724264e040fa803a83fb4d9443a8ee11bd100ee060806b01ea005479e800706920cdc44586b101d622c41a0838705ca0c8c0a281fd0356484ca099343100e168c10d84ef0075086e357830c83fb4d942888d9d0ab907d69638024825f1a5c097406b80d60576a61825682a33b4c012414199ce06445034131982a37a43808de480d73cf435880c100d6455400a800724324d94323868100be1ad441c8d8b0d1e04c473f85c325fa39e443287011b9902963288744813330542f189c280d701ac04c80a51cf604c45bc814102ba0542098c13125e62aaa0aec0070a2a47ec439832324fa0e7c84d415182a21b743b586690d361c140e88b3e82a32f7c5aa869b03a21ba20a0cb7914d62b4c65c86491881029673d80a525a64c5434d86b510861d042fd40a594b6029436e8b790ed619a434d8c0717e22a446208805167d02965bc8a5b197231a45ef8aab18fe2d542fb88050d3619bc3b5409980d6026400a8007014a1b7409891fb28c218c49b28b7d025d04c616082c314e904be3b58f370bd63f2a052d1fb191e2f7c5558c7f16aa1a6c164863f13b6134c0fe409980d6113c00a800701de0d1427580f7116207da035c09900d6097c10780a3299204ba04cc09902ba01ac04c8015000e362c345825f266654cc0a0409980d60054003878902621a24130825f000e220c2d4868b03ee3bb41d993471d4e0c82035c06b0132036400d80a5005e083c097cb2b1b5a2f2c4699437012240e204cc09927ca057400395331b1603040a8860516fa4ca419186e10ed62d4453184b918bd0266077806b813204bc10d80a3022203e40fa881d00d6095a10dc12f013203e49f28007103a05720fed2831e6e20e43e381fc82bb2de4a9991fb14161a3c94188390f8e05742e181fd8dba19c42318c8e83eb2cac6d68bcb11a607f413e414196f24bdc796891504364a0a097c11102820dd40fa812e84fb024481b412f99962cac71c88d303fa04bc83541f5813204440a0837527ca03dc3899533000e03dc0fa82b716f254cc1bc931515a622d456b825b0bde1ad441c88370f0a1df415c827d03f207540e6865b25ed07d6a9981f5056f2d44797821b907205763738e7102b907d65bc953306f24c5445c8ad3116a2b5c2f786b5107220fc919875105a2074410d81f5056e3c5a1bcd5331b161dac79b85f711d10dd604c93e513d2001a0fece5d03a22f2a0dbd46b223505465be8d8b2a6603048fd87f90ed502669f281b702a22de4494861b000e362c1ba8099137207f44424375892617941fa41b782a21abc1ba837928c204440db43798a920b6c00a8bc3288e073c7b3861686eb03dc9f288b1000e0d142d586ed0d1a00342298ef51ea90546051814106ea4f940038111096e03e49468047009e48fc26786af0c1a186c3d2822d09661a342be81510a0e0de20a8c61b16f2133ca9986b302a220e43fe87c70b323cd41bf44b7a7ca0dd407b92330a5a183430d822d27cd0dd69f2811106ea51840dbd28d03ce0f54003813116fa14e4442853f09d2288c25b81b686eb4f9437e8007136244dc27a865b253e4d344d681d511f6001c4d388850a7e1f64511950906ea160c2dd875b104255f24d8c9b128c2083a4d8d3e5000e07e405186af01ee44dc1a284f50cb622c42d5929f006618ac032820d07aa03249d789b111f714e43fccb5111f61fe453749b1800e269c442853f0fb2288ca8483752242160c409875b2aa616ec59e8a0f1809269e6c595330ed63cd456b49299b0e24a40e888b89337190ca3088fd87a242a246fc6410b0a26fc2d546478c8223f42d345e58bca4d62274c4e91bc5150e6a9825484e7150c46f864704e64052323c1ed0c8d266651b8a3514721c044dd43d39b2e388c1e98e5491fb45fc30948e18c723b82459c5f31b5122262f98e6890b7375c2f98de68d3f1364a2945fd81821a5c2ae82c122ce2f045c6920d174915765be80c11b16359c4598c33184d14460608d8b1ace2df442d855d0bfa2e2459b8ba1175a1a6c22184cb0a2115765be80c11ace)) (q (ReplayFast.packedGroup 6 0x1ff48388b5719890fd634d82151b1626cc5aa8bc504b616044d28ba887bf147c9038653176508563fe8b9120e237920cdd0f5200e0854851905702ce066a1a7c6bb0d6a1a6c1a743a38c8a0e8a1cfc69f0b7232121a7cc3723fa135425f8bf90fae308a185c63d0ec505260a4801484c346bc2db91508293164473d8131000e0524335869b2a661f5c4328c15086647f49d1414984c204c400386910d6a20e441b88410fa21ccc1fa86d90c5e0c2c3eb8f2d22b21dac8ac87df069e3fac1fd814927ae329a185c26107ea18bc36c839f0dce160431786d90d6a20e4348830b07be2aac575899d0e122c1a1fac2610262001c1fa87d71c862c946268a5115e6383a1fdca91133a4e2458343f59bca4b4471943dfa7ae329c64786b713b50f462198006873f1dac57d8aeb12be3742185cc15138630b426986e484c3001c219813082a7342c1638b10826300ec0988d9902a6098401d81310d1e2c645238e25197206444b2426180764d820a9c09900763444098c13107ea0f7c09841418656119a098c13102a602643478c7f15b605044b28d8480d71a3c3cb879900d6170a0a9c30b25ee0f44130830b0c76008419b839f0646026401094cb036a097401d868f1b160fec3b5861924161a5439b84b31e5a113c23d81530dde0fb446088191fe6443c7f28fd703da439494a828d0b7e01142c743fb9622267455584d92a950c2e1e88261124e18ec010839f064634d43478d8b06161dac33586992a5e326c7c68e0e86172aac57c86dd123d098631d83d100420c2c568839f04c20cac36c8aeb1ba22f8c26c898486170f4431d80210d1e362c185866b002647ec1cf8569065649ec6478aeb129a37921fac2c7057e2aaa1efc09910e10f4604c8014873f1a3c39686690cce3c4a178c25d16850a7e0189020841f1634107409388a2024a039ce7d1d4500669309479004a109c76086eb0dde062c2a98499047a51d4178911503461a14039867905c60a7c00c87f5045a0ebc46485c70c250dfe2a4843325ce009421887b885874ffc897414d858605321a1c01f06850de625d8ed882e314743ee403782e200da1bac5250cc90ade22788ae84ff074419b42619c8611646f241318c76550204cc03b1cf604c4a61809901ea09fc4c282b7180e35bc34d8260856f03d431d85e31ba237a426c8ede84ff04c404c80f50076396c4a595511dbd02660988007298600ec34792f701320adc35a883904fe36ac56d8c7f2aa24f5a13fc03b02620264a618007056e1ad4420873304fe20fc38a883925ee1a3c31d866316524f5c664434f96224f5c659427fa5ee2c6471e88cf148d04c6a61803b1cf609fc07a834f02621a6c60a89c30bc6301a098c03b1cf609fc6c594c301ea0d3c0988c071ade281c63f8da704b616044d28d84826300ec0038e7b298609fc07a834f0d6a20e43fe8d8b0d1e0dd42f181311bca305464780eb0b02096c416843f1b8a111c6dd84ef0d5240921baca1729ae29421a7c03b1cf609fc1a4d4c301ea0d2213fc007298600ec1a780991f4a0adc34786b504fe20e456d8c7f2af6361215bd36524fa54ca13fc4f50a5a1a3c35a8839106e1ff415b837506f209fc48183231a6a0dfc611825b19350dfe2638ede86f338cc592957b19890dd64ce8d1b13b50ade71b8b292af6332204cc34f298600ec04c42618d6e361204cc099056e1a6c60a4099a3f602646038dab140e2b6c63f869b2aa2134c8994099a3f618ec04c832b238a1a6c130434fa98600ec3478c4116322b4c34d8e5b2aa23cbc41c93d719710d26620869b27b90cde36f89df0ed504be097849086430c8426384c313f50c867ac8a2686171a3c35a85210ed50b46064929a8573113c19e9079069e0cf44c54263804a0bc4096420f84c6546a032c6ab25720f7c107820d00ca25e40e480c91eda50d4250892083fb5054012408f8c0a023a0fcc1d71bbd076e44e89f506c2251a0e9c185019501ae33390b4807700ec465805f11320d2c863806b0772001a050c4cb27a501ae01d88cb00be0d2c863889901ea1ac400a825d103203c4038806b0966028430286ab10620d4c504868324f20c4407e40a18076017c035807101ea0282097c1db04a903f6356868d095a0a2401240a19b1607e445584d313b6295450382bf0c6e04ba035c03b00be232c1a590c701ea0304038832300d637a46b78637272101ae35d88390f8e01aa02fc03b0142431c34086b1213a1a2433d85850b12074c4cd805f298604c407e84d30996266207ec03b0142427486385850d621a04344867b0b12074ca61813126ca266c02f894f10721f1c060827901fa38da0e9c643092211243f282a301b2074c07c41f99bca377c2a08de8814300ec32180c1064607f400394c3132a1f2c1a4834129be07e48fd80a126ca1acc41c87c708d204c2130d1fb056e134c503899d13b6098452a42b7a3f6323c6b78aeb1bd2098636e82c3283107f601d804f03fa1a2433d85851442162406c80150922086e3f282a283fb1ac401d88cb1f5a07f43028079043645548f58471002a4c840948ec8843701e42249461290e1aac46f8e8107f604a20fec03b0d62013c321864710ee537ca3083d083eb0f0c22641318262377a050c0a109a63f2c5288bd914a902867e58de517b237a2035d2f508d100ee0ae803b00d64ca400a8605000d) (q (ReplayFast.packedGroup 6 0x4cea211c6a30845130e16d913a897f0a9c02844b788fe123485d44a3804235821cec0a1073912668ab84812121124e3569488827b04f4279807886db2c340c9836d1a0d1096378825725ca22041144413893a0442201d0050a1a3efa19bc021066d0fa629a8e04870b046408d8fdc86f30de41c583991fa90d863e58006864f1a4c2ab42f385b6009216fc0c7018a09541e1870682674bbc96c848d082623cc099413d8222006c9194069827a532413386cb0d8e1b0402882ab078e01a416f825729d6150a16fc6071d220b7c12b82271e32049c4f689db149a3c3c4e142df8ece0b6c748800d109206fc2518971275e202c1cf8a510c420c9cab28a2680d3182430385d900d1092649f897a82ef5594855406985b60e1c006884904ae06fca7593af06b210e412a8e91045608e43158227073e46d40348403128e250444e889f0afe12ecab3859f180e15847f7406985b6063c0aa880b02ee0b6c1248069128e250444f857f2ace4922034d011235645348d291b900d20b7a124c36104920bcc373812b19b90d8616d84bb10ea227cab291bc85e70b6c44e892504920d84179912b22a607b480b436199f6240464a42499c02382c6ba8db727da0dd209ec2670d82014430486070931014600382ad027a1a8c028868105b600941c283610d9647a42e9842504923f841f44361800e014416d8025079a532403c826f04620f3c16b84831139014600382ad027a099c02883610d961a8c24984b71e56193c8f444b78d0e231405d8f488927001c2498f111189124e346886726590d8602880f500f2099c00382ad027a1a8c1b086cd0de21bcc37c90b7269227bc9f788c50d1a219c46b84b686c3014400382ad0d8e095c0df94eb086d01460038f1104ce001c156813d0d46014449c836086f343fc1c98fd286c313f4003834d8382057e12b836104a90146028813d000e0ab435184930d9901460288137800e4e7a028c007055a04f413386c7026e1a8c07780f70e261a343f1846f000e128c0284137800e0ab4363813d04ce04da028c0510fda48aa09bc6030d464fbc9468079000e057c0da89ef026e1edc25f82db069a1d9c8e78193115906fe0648254826f27bc0da844513ea225c694813705b643e48928379234a06fc7ca415f800e133c003815f28c2130a267c52f245e095a1bcc44513ba335466b8ccd155a333c31a83788987095c37a88fc827b001c09e807905b600941e6823103b60f3a25fd10122120e347ec4403927e167c8084327a24e404c0f6914e837f165490a413d837e100c1938007055a04f413380f527de0d4435e83ff1d490c9e0df8403064d101e97281b2864f001c156860f01ea01e425f84071d22099ca648467146611e43618d470aee215419381e906c303248f743278c1e11a416d87870ece251c44e8941037a0d841938282880f27bc27e8406897f01e430788550ae20e0600688e6837f100c0df838088f31be4900433980360ce20dfc007055a218c4718479037e095c9cf86f91b0201420dfc1b5035a06fc2b944b99e8a0f5a234c5ff0bda17e4726438188060e042348007055a1b0c1338499a51a51844f14469800e0ab41c084f70d9211d437b84a308790e06201846900f2183c946838105ce51840f38498896f0b6c4fa91b7224a07cc80844998c1e21542ef4469880601e4133860f000e0ab423486f90d7a15246a382e705b627d43c69127237607cc809446988ce183c00382ad0d9a360433e84e088133d2c21d4403881203d42018007055a11a444c825688d3013c13386c10d8e094c41844098806001c15684090d9211dc42c846309f910262018007055a119c321846908123a6c249c6f9273d1026027840888d333a423c86c71f15102636085a1214d100e003840301d603c448982568807001c156849308d210f48aa864128c21bdc201840904ad124e37886c70b5911a600382ad0df2118c2338f270c8645741144467800e095a231c64123fd117ea9a81930322334a22cc26524ed0d3e33e834e88a744fc20991448893213c4b444318c1a186c11644238c061b3a070c0e11dca3c62204c6431c4d06be0d782fe87f7190c96f43f58df60f8a1d1c6ad07450f7e35386f90d9d0aa62c1850e853b18e4313429b88860dd2087c6a7021e1be481f410f84ba02f405c86a7021e13b41f1844f0a9e1b4c37586f30d1a1f842de9334821f00ac14d86a7021d0a6e12e86a70df60aa40038f150c0e0a6ca258e8f28990a6e14e829b2582545a1eac40908790e8e132947a873f3d141ea434f8d0e1a2c74543439b5a0cac6f542fd8396537a087c25d005202e4411810e842b208c2df8fc2833700540a4c5f701321ac40a4821507a2001c07a82fd033611ca17ec007069e066e0cd82fd0c8a14dca7592111d4a4b54012834300ae48cc1e1822c83370f4404d8537000e0e1c172814502c203c40438851073e1bac1d18e0d06660dac4298eef246612a41e1819a873f191429b94eb1d4a0e7c993948c869f0f4407a834e814302849b4439fa9d648449938025084612c21a7c6450a6e001c1c384ff069e0f1c16b882f05ae026c1098145074653248019055093e1db21a7cf930746466210ac00708660d3c41b883902920f7c07a86b1122247f41cf869b04b62d5c6c5821508be481a1efc14901ea0d3c41c821507be0fec1fa8b3e87f7) (ReplayFast.packedGroup 6 0x45020e4c04d0391076630a8365228d06c68a18011225a48a435881d91e0e1bc437986fb01e611f48a29143009a44f40078f29007a0e5c11090e307aa4edc025815b036108862ac8edd1d0d07668a1801113dd01360ec8011009a27bc8a141d9802213f4026c221077e10f4110847d009a076489f8011001e3ca47f3840107e60ffc825914104060e4c8a38505009e1b1483a422188fa076489f914300923f9c11b8220849f48c48464237801e10041f9904b045e4502110c1d9227e0e44008800f28aa0c448a0822f296a412c3d7952911b6187c8718145040250ac8a24205a5c652d2026c1d90022037c06c804d040a450c25686a52259081602680110672141479486a500f250842d088ee809b004406c908d03b244fc027804d09fa450a026c4831a760e4402641d9802207640b7cf1d009e05ba0ecc011009e0c3c1a9877b0a6e093c1878e0c82df0c3c23240f380f23f9a04fc47f090645145cf908c8023003c00880f3227a05bc8a08305013e1ed4a1581d9078a248c4fd41d9a28a44fc22d800f22860e2423f84df1a760adc871409f81e605bc8a0809f070e44f4182845b001e11f443987ad209601041f6832f0f4619dc96c8723296a535489f83b11fcd05be0088102813f003c2a4809e8287254c8a240f3802203cc081c419087103ce07983bb1fce0e1c0088ecf227e11dc8a1845b2282040c2b1914482070c24007847f09be08bc8719529209503ce008843c809b01dc7f340119e5201340b78103227e14ac20d80930a663ca489e87810cfa1a1c345844f0da23cac1ee813b1ede3f9c90c91470586068c008925b040a451443681a4802319f4368844f211a03cc0a1801121c5050e0a19145034b073c0cd83e8820705bc049914307d6116c00781d921c6088489e878107120c0c22784df034a4514216854b02c6062c0c281890532431484680d50906040c39f87470c3a1ae4196819b09c508860ec90e302de450c22d800f08020fcc8259141061208849508fe7072208bc26f847d020108be1c8820284430fcc8a081d921c605bc8a1845b211a08841c7914707220f047f3422189060c2400784df296a45143d7841d0a9e494c0c2820790d643120ecc16f009a3ca429581d88407081ca6a41d9a286003c89e8781089e050c7918ee5228a4314846848124aa52da0b7c3eb08b6003c79483c508ee3f9c89e803d02de076489f8923040619dc391820ba9aa20cc82541d9875a256a0b7d13d078a3f9c0b790e2834b1edc89f83891a76120c23f908d020314448a2404d8de20fac22d804d21c606948a1810125420cfc1f98fe7228207644ad913e83b3003c1c8830909be48a48a24101a28614cc0078f29227a52043c0867d0d0e1a2c22780df069e044484681d900223f9c02383c7076204048a386d3227e174c2418a1f0bba2892008c38722860fac22d803d1d0e1c6c38e92ef0c3a0cbc00882d3090215248a241d9a286003c79480791e5644fc19289f0834b116c1e284771fce44f40b7c0d102de06940e4c95b12450696068816f007a003c037871b0e3a4bbc30e8203065e44fc180801108360df423e849d05a642320b7c03d001e0e1c1d6806f227e1c7430e8202809b01343eb800f0286027ea139144809b14cc007804d08ee0fcc8a19141245a451479190c50a1a28a44f984d5097a28bc50c83f508110136378843b08320a4c92c400f801e438c9a18fe7009a2794045c8191e3d01369a1804d078623ac8a3404d801e438c2bb89af001e438c2bb804d20964d0c7f38039019a3ca40a2809f081210ec21e80c90816106c20c841f07d614dc89f91412292025418487290e4a4c443a18ec507b6451c4aa820d0116200a04fc3b7227a0eb489f83030786451c1c3800f21c615dc04f81552189027e0d1913f009a412c9a18fe7019a01f400790e3080e4b540d2913b116e05bc8a485b5046e4c4a026c00f21c63ca4419400f801e00fe9a18fe6801f09a412e800f2096018c0c794fd01a215043cf8851018a43140a390c52276445c01f81d92269003e344867f00c6063c08e91430aa645140b594fd01b203440298f29009615cc0c38181218a0974a648413001e027c8538e8508ee13ac3f089231269003e229847d227603140a2800f03920884105400fa27e01fc89a822f106a297c9bc8011001e4c443ba876f06c6084c02689228ae709742a0456181aa423224bc3b3062e0df424b87708abf05140a3813f2189157677390c48aaf3bbc86245538f2253f22a0d33d29f914fe34886350ad114e60e889668a6b0aaca8e80068a43191455f451fa75a0ba2033c5cf0ba610a4033451183121932287c6a30d99141e42488e686db0db4a9c44e18d023eb434286810cf21a0c27083c107e604a227fc08b00e108e690f929c811708e404580bd119a214c1a0843a8473190c3ac834b0b5608e41a0800704a913a6a78800689c316ac376868c890b45e48b9847f22ed063625384a908ae06320bbc1772af1112e18283ed1dae24b404a43cf883a3c921b3c1930abd040645894e6816b007c03b812d016a12141b3801f00ee1a0433c8031006604a40809261112a0f3c2eb82cf07160e24116844b05ad1216019848486cf007c03b8033090a0d9c05ad35326be009411f80b486cf1a0433c83670ae2175c18b812889b3001c16d435f805a0d7c6ae44cf8d46))))) (q (q (q (ReplayFast.packedGroup 6 0x3c79487610eba4cfc78092b50456451c16f80ca80b3051c225404d800215948a280370836013402393431fce003c79480070ffe452420b80590732451c24b825d0ece130a02cc0010aca45142bb90e302d6011c9a18fe70082412c01c80cd00fa014c007806f0e361d2c1158250809b0eb401b4047800200dc794841b075a47bc0e0404180020044794809d1ce63c9a01bc037008244f400894b1209611dc02780010aca45142bb90e3001e216469383f3218a45040a3850d132101069a18fe7006e44fc007838d13f500de89f800126863f9c0078577076e15941e190e3227a114c8a380d1114e16bc42a85b4802300dc89e80112096056c8718159218a059400081450aaa003c79480411fce00f4068819d0ec24cfc0378387072e248c8a1841b086e10140e040418022412c02587f50022412c0258001227e211401b913d06060f148a180590022412c0ac90c500fe012c0008f290f423bf42b59117226a451402181bb296e1eac24382b10ac100de008904b02b6438c0ac90c502ca012c0a28001080201d401b92a11fcd00de89f8555001e3ca4068819d0ec24cfc88b819f0722450c3d081c08023011c862803721c601047f38011227a0004794804d228611dc1db81c107fe0d442d188ee809b021c06681450aaa003c0268075227e0e44a6a87210c3e06741008169228a1f6c89d4075874a3bca026c039019a3ca41f583ff012a15ac39591450c3e0802023c037011a0004298924e806f01047f38011227a05140008155218a011c8468ee508fa03340298555001e15b42bb921b228a450c8a0822f006e143489f822b10d2106c0d34047801e05b42b68577228a450c964873f256641cc286921b2281010600892a12279004600880cd007d004600080112286013484683c500820c8c0a28555001e3f9c2bb90e3008e538a026c011228601041918001028a155400780d9093645141588fe70aee438c0b5819d008f1d843af933f263a535495a80951246451c1f5948e80230514008908d008e0134031d0c5096601040008555001e0e5c03a880f29aa0fac8a087210832187c46c90e30ada3c7c77286ad289e0f842534047802242340a28047227e0e2403183eb07da4b9c8a040638082003c03a804d85623f9a023c15521c600448468041028a00042aa800f008e0fac04a872b0c3e06740b58169228a44ec2528f82808f05548718087008205140008555001e013404a87250e561d0c30f819d016605ac0b491452276109c1f086550f7645044aa81728023004423e8483090244fc8a28427008205140008555001e018c1f5804680c7109c0008041028a1554007804d008f0254395861f29c604e48714011800212cc48d8041028a011c3d7872b0022025489f83eb009b0fb41f09140808f05140008555001e494c30f886b29c643140aa90e280230c0c1c480410aaa003ca5b8363228a02cc20a856d2292438c3e682130ffd0006007804d070e000489e8011008e051403183eb07f2412c02080751fce0f141d882b1228644fc846848301160254394872525f204cc43585572289022e026800f070e011c0a2806307d600441fc904b000244f402080751fce0ec489f83c522860ac484684830156033c7a990e30f5e0554929820680eb5354066880c80c7040c00840478022011c1fc8f26808f00fc82580110832000489e804d070e011c1d7913f06060334007911708720fac28581d10661011e03188ee8023013402382b10022450c1e188ee8023011c15888ef008e0ac47f39141009a0e1c00783af227e0044825820308fa11fc0804011a28201341d7913f081a000489e804705623f9c01e805301060e1c0428011028a056c0ac90e3218a0344743934102ca1c6c8a2874b083a062411580ca8023012c0089231008f4504000913d009a0e1c007908d008e0f0c1d783c7228644fc7f38483007a080ca5a904b0f5e1ec4929872310d63a1c862815721c5011e045914300ea011c477408b878a23ba03ad08d00ea11f4240914509660044778847280eb42348a08001227a01341c3800f11de0ec489f94b50f561ebc98e925310d64314045814502aa0564871904b0082033c03a408b801e01341c383b1227e52d43d7925310d643140088d26800301341c3800f076e0eec1d291431fce44fc000908d0906022c8a08203296a412c3d794b124a60564103408b9fce44fc8a1908d090608dc081400180020fcc0814001809a022c87183a5227e0eec7f383b722860e1c0079141000206040e4814502b206c48259145040610747c741c98302003ca58904b040611f423f864d2289000600880d9009e03e402683b9228e068c04590e3218a05941d2913f228210341dd8fe701a20edc8a18387001e05140d89145083a0624065822b1f1e00020d8c47f040a080204fc47d013d01360e480110362085c87184fd08fa013489e80791fce256c89f820b0e364b643e9922d08a5082e0078f290415072603c81c8842f01e40e4800f0526001c10b8988852706c41e28fe701a20a648628293056e1c6c3a19229087a10eca6091450836450489f83eb07b10ade026913d03620f147f3803d001e07240374293809a44f40d883c51fce00f40a2800f05250a66026913d03620f147f3803d028a003c0ac8293a0960a4c04a8729267e0724a6a429387d60fb49d587eb05b2) (ReplayFast.packedGroup 6 0x1da4012841d1d810706356844f096203b693081288033234412e86ad089e11dc2568905061e512400c8011889e230443f80ed0021054646880fd04ba1ab4227810902a211dc027807703821ddc1aa803503961d64a58822883830704188936c82a303f4452844f02a203d410186ef08f61274132801d13fa23f2132c68100ee04b4116828d28e217a2101c0f51a6a2294356844f0036360400386fe8037006c47e41c1825a4aec0124151914a41b207ec25d01fa230432188d1203103f6377885d0d023d0c07e8077025103f627086432829025e012868101fa0a2416e401b803a0bf2008c01b02121ab40a894c707520704a0184570756025c008843108b107060e094c32995070600d81090d5a0544a6383a90756115c04b94c3002206d413a845882a30edc00dc031003603bc413408d9f2a17cc1b6402993a60e14101401b803601dc22b810904ca00c43568029081e0e8c0969507208100a600d8457021209940188029005e1ab404694c7102a0a7c00c8ec8811b00a4018802f1dda498ca6182a708ae0424356930d227202342708150811b19040e0405f811a017a127c57f0bc20c2a11bc6a9211d08be8ec8e14844308842f085e71485088651f85f31491085e844847f2109082e0bd94cf0af5081e3048e9a813f4e9c04f868c84073edc08e908082733cc43398138816b02d4a28406b807623a41038a0b1e5a066c10180c100d60c8410584c710fa021407a82a517a1082e07a8fea80d718bc36c876b00d61a6451380f529862be438c89ed098e33fa103ca51098e383a102cdbb0a4a35e2101ca0b01ea080c263899d0a3a131c518420395f214746fa420181ea4f120fccb1115f214f458341d9930e260caad899682070a9ca5f8102839315fc09141b18a6a180c7de41a789da13e425f41a1858e1e4c38c411ba2023f4c08d907e833f0afc177419d833a26044d18195135506764d4830714b9060626087ee82831a9413382a727de05041ca860e82e71a8c947416f80421ad2026c62d0bce01320b6c2bf0e9d050633e844f097e1b42067c379019d04e62928140826714a409c40e3858a04ca04fc0e3013d05ae2c68ea882d31464a3b416582da41ca0abc3450571011622a804482ab179c4c9414784ba42ca0a1c6370cc504e631f83f0826718e410e41238a4a263208bc25d0245041636782a727c2040ea018050820306fc21b40f38d3a01d206fc6031f75037615386a704ba012409693ee819f4434882838d1fb9032e2b4927b1c7238546d688d51cd902cea618148806f182401b40ab8c06143a04fc2850221027601d8d60812b16d4a5d4093910e0d5a046c1ed2239022e68c8e49032a2caa042c0f70cb600cc232407583ae0002031cc51188e192c626405fa936402202cc69d0001014e80a88f721f9013632586d6808f420c7ef811721b500460cb8047006e0042023c0472686095c9a384af20f6239a023c037268651b47d685850922010601d89b4807b07e460a403782f21bc401b92a10b5900de01b84f3280600f41e583410ac500f601b84f302f21bc490e85a6807313343b3403782f21bc41d285ac802300eca84400f80a60e5c06892af008d0006020913f007200dc0008f29001e00442968d3508f619f4345845107ba3dbc4774011807a423401c913d006e450c00889631fce0e5c023820b21c5003e020913f083600f48468039227a00dc8a180110002155400787210c46013402c837d08fa34d44b18fe7072e13940088001008244fc1be88c900be076202cc041227e00e401b801100020c64757928c809b010489f83af076223ba01ec041227e3ca401e803101ba037c9a188ef007f106c1d78772807b00e489e8037228600f41c3839701e500f601e90c5009a00fc8718039227a00dc8a180110002155400780470e42187c46c904b010a012c79380f9012646c4134404d800201342b69144809b00f486280372286003c96492530e42082c01f403d9e4601348a28175006e450c2408041227e00e489e80010aaa003c871934f1fce00f402382210e361c84977861f020a068413582e5002901360088918808f00f47434041807244f401b9143002200042aa800f0712010422d852d08f6037c023908d0906536c3ea92ef026621ac2ae9144808f0004020852d007200dc23d80df1a6a116c89e830322860e240078ee521c6137c0a140418022011c825804b049e01040008037228600e489e8389090601342198d3a809b00dc07d80410022011c825809d0c8a0d740008f290ad612a2023c041006e450c01c913d07120d7400880010aaa003c2198047211a120c69d84a90a8e15b409f90e3009a4312020c0111e4e412c1ae8037228600042aa800f008e4234241804108a615b4871804d12324312026d54711b1011e01b9143007244f41c480110002003c4b18fe729aa1c6c96c94b7228a15b40c494b321c6157c0314041802200dc8a18039227a0e240008555001e120c3e987af0c4604c42724039806e450c008800f007244fca58904b243645049508fe7013e08ba01cc03700220004a6c83a5119205bc23880751f4e076201bc011006e00e489e847702dd00e6023800126863f9c020904b0072033401b8555001e15dc2b2841b21c645140b5804d22820164862808b03420b94008945b027d022e066803900b24314043816b00a6)) (q (ReplayFast.packedGroup 6 0x1c071810701d3037c0744107812e0e1c71286911c6e18d43128d0300fa371408684bf034e03d40838b0722b206d4a658e1f058e3c241b4410d946201b471286251a0601f46e28097070e01e480184f7273d03f607e8b0681c738dc71688a501c630b204bc4b3070e24f4518941109b6135c2628dc51c72387c6fa94f90df2113c46488f51a6a340c0838e2501560cf4716921b194e0afcaad8c2d0f06025c0ab41079192500c69a86f90b220a9c352927502824984179407d9b1638dc31a807d020e2c1a03ece370be638cc03e82e5194e19b40388ba8820f0b1c388879701fb1c6451840e981ce2ea203ece371b0a4b6c31a807c81cf084c12b40e3809a38ca06bc26b01ae38e429a80cb03ae38b206bc26b0292035601d8e2481970aac29a80588163532427982ac815f075c4e140ad9f5a035c30940a7883a074a044c99501ea029c43088a1111e24dc48384490111029e1a280f5132a03dc07780a7116210fc228844f08de11b4aaf89e91d8e16ac42a95090fb2399c3788465015a02bc29d8ef90af502be6d68e39055239b2056cbc31c62073c2a491e5226241a47cc85e50432032a053c0ef068a224c07b88b122aa0e84a7681f6814b160c32585e7121d020e34987be81030b0414e407f8592093a03ec5f30656165c40f814280eb267c09a401b89a6276a004c96f0102006c00480c1184a204c41d875502621aec38184b300d60c8c03a882900f901d600480c10036309440987550e060c8c41d86bb00d6205c398807f010634d403a408180360024060896f184a204c41d87550d761c0c259806b064618cc48b84d310f501f600489170996251200dc01b001101ee316937680eb24ec4b58916803700ec4a8400980ea23b4004801b1145002600482c700fe01f404080a500f60874371814f0e1a1e749bf40a5814a002203dc1fb0f364dfa004c0091121006e004807500fe020c03e893b112223b4163801b122e110c053401b92fa01ec4a286f90012224403a88ed058e24ec06a807f010601f4296801b1256111c053c171014b064443d407b80122244291807511da2f5c0a3875280171a448af400992fa01d403d800900fa020459788ed1146002c3cb875101c625da005c9451af621ea004c0fd02a203a4823807d0106020482780090caa4162004c08301d201f40a8800b20ca043482392b1207a039c8308eb51d6e002405880ad015e01fc0ac847d01ea23b4472893b1212364448b8147059a0afc22181070e5e2234052400b821a03f40a880e9208e4ac4073808300fa1e2c82c817f0d4a002c25484b109e6115c053400b88fa020c03e9047256240f4040904f00160912053d3ab2539002e05380b1010601f42d785cb001641320bfc15100fa020c074904701fa4ac481e80e720c224ac246848120ba417c498905b030a05fc1f486430911061603e808301020914827417f80fa020c2e090630b264122086c151010601f4074897709fe3adc07a88ed11ca24ec4a893c5057e043429f40fd82a203a4823808300fa020482780c9018e4a74017821081d303f403e81510102039c82894b91d563ab40ac894511da239449d80e9057e145c08684ff12a214fc4bb40fda43e39d407e815100fe01f482288ed11ca0b3446382a72085056649589450a7a24ea073c151248a039c063818502fe062482389f702c2152448684f30fe5039e0a885d5248a020c03e8eb9208e4a7407390cb005e1a342a7807d0106020482780c90856109c699896110ae07948264151813625dc03f8083128a24ec48483ef01ea1ef48e18916828f24ec086d33124f601fc04180810a2623944768675057903a695883e10d4a407425884b9018e03a203dc07f01060204086807b1d220544112814702b2433a0a8c6f900f653ac0a892e72369054603d82231d21051e03d86f929d64b9a03dc08300fa020403d81471d5a03f475c414780f64b3c04d87270486084401280c91d4d043603a825681fb497411c40d5a20601ea03ac97d055614d4452800d12c201d446340438086066c31e821303a2530c52d9159066d010e07a80b304262cbc0cd8021278a18f413f401b9b0200647c58574803303d400c833509d61f5c008844f07720e9495082f1026209a4077927d27f2003433d86a5055a217c77681cd04124d6c4d0401990e61bcc2758d350022113c00d80431e2a03bc972810d0031010e00888730dea006c46882ad09d603dc0a3826880371f5c008927d1a6a13aca7c88770c1a4d0c1b783ca80330ab4352938a802303d400c94c309d61f5c12e844f0262006c23d88f10646206406a80431e22004206ac6ad0dda23f4a6f932104120094a3a8289074d010e4528e310fae03f412e86ad118215f442a95090c1a186c3d9839f0fb2478439e897307a5006e00c87d70d5a113c37a86ef0035006600c800702bd006607b88d10d5a113c021801901aa4a5477640d58032234477680d504ba010c46080190b1a20aa06ac1510d5a097415180431182527422784ad1f6a11d40c582f52585006612e80431182054403b80191a6a03f445286ad0b16011423a80d5293a0a8c17a80f5299606d430888dc81ab010c12e88c10b1600cc248404382a201dc00c8d3504d611f413b82cf04de010c02a81c100660c04713935d00f609b47a380d50e7e121c0dc81bb052a4e5415a41c18382) (q (ReplayFast.packedGroup 6 0x1a0c02b82f2816f005c0038029011601dc74889f505b601e41184029802e001c66c8029016e353c3488bf91abe18d49cc8c708053080401440b7813a02a6045824100ed00a66a2809d00ee2b2401481b11a9d00a60ca80290a461114050cd5f00170bbc3a0800a813b024c6aa4029858e00a2049c01717f2356c0268d5e8117119c3218007002e27d46a786910c8a18ac0148d2118e249b42928d4b128501de6b0809d002e47da035c6db0a3a170a033c47f217901260bb8e0900921422032cf4b016d012e05c80bd0aa1012643782608087180c37c9403097e108a00dc52f09c23d92007c0210d7601ac007801701ea1f5c098400f802e05bc01086bb0076003c00d866b0cd210cc26993010246281a007c03b00360abc01094c31bd2376467986bb00860afc00740438c6a00840b786670d1e3a8200dc02101421aea007c01b191d0026004800e804b00249cd4017802e20641538025013a1852014c00719b1009e31a86910341009600b8025000e01e409785710a0d0096013825d08ce22940038fbb1e220d9401280f501e2231402184b50a02282401440438d56077c033820e8053035c2ce402588ce22947dd836500f2005c4fd8007005200940da845f0a0a44b48894029800e005c23388a504ba3584098802710f23c44355802926463bb40ef858d265900a6322825d28c2389c02580f901b2389c0df92e52a56086a013c079114a005c251822c804b005c4fd825d114a09a4003801101ea140c40481b50b3a0a340144017800e009c00b834d004901060e88e5c802f01e400b807705ce2064153889a8057001c080402780f21bb440c82a7002e01dc16a82cf071641b41164025802e206415389b700ee005c40c82a7004a01e430a82e6804b2064153801700ee001c281850501ea00440da8079004a033c21e814b0c290096045803b0055005e00b807704ba010435580430b0a20641538289051a0094764877700764dd423889bf09fe25fc0138065041d010e02086ab0092005c12e80070086024c096804f01b24fbc238868d042a21fa049c043054e1852012c68111f24aac01240438082024c03b816b0d56012400b825d06ca030c3bb80a9051a17449ad80bb0085024e355804904ba0a9c06e9235025a043c2358f7f0d19010645280410c1e0124234822d002e01dc12e8093052e0a343bb80a9a31e401c4ac80ec8127005c0038093030e4b0a049c01701b201043078469009201dc12e8093231e401c1508391021603a43054093802e0104307804908d208b412e800705221ddc9f792ff01ea0ffc3f394b10dfe10bc21240418092005c07e809310320a340204093854e0f7c06c898e802f206415380170c26005c40c82a700ee09743558467012650d40ef85bf0151010e3bb80428153013c12e80070c2a3c441bb8097284240ac1864093854e001c35582870c2a0b442c280a90bad010e77693ee8057022c0ce80431f29005e024807704ba005c355816b005608b43bb8093000e013c06a957081271ddc7dd93ef25fe3bb4017c64511a100ae03b801702d6206412e81a308ce3eec027802b10c603bc23894b11d0221fa015c04f1f7605ac355825d01ea03ac46287c3112a51c49708024802f005c23b801710320a9c024807704ba08cc28086ad01c608b401782a303ca02ec015402f8466001c411802b854e1404356850504ba013c48584b10ace4fbc2319422802f2064153807704ba001c0158823051600bc1198017141204d402482d727dd005e0278016805f024c48e802e812703d400388230d0e1a0418a804f01de3bb40e588b1062a52c400392ff07fe08a4769402f8092486c09483130d1900ae03b8819054e097408382a3092619e433d8125005600bc0198093021a03d406480e7021104960248125141204d42f49468826b00ec73388552a1217b48f34125800e03d47888049000e0ddc4f585e90262295c01481ad086d043601580330126073407a810928da0832084d4b1000e4bfc1ff87e7037e1092083c81904ba0a3c11d81e5005600cc0e3809308e21a3490d802481fb229430940ed87224662074c4770a01039e443843681c700842f68e6681ab517c7764093805e00740498dbc80ef097406a8033005a00c400f831706320c6c03b802501cd01de06a831b0632007c018802d0066097403b80e328de039e25a887f0e99038e18b825d051604a441e40d5800e057c06a88d128bd03560038257000e027c41580790f6e03b412e80d5117e1284a1a80d783c2095206ac00702be20ac3db841b04ba16342e494350212042c01a888105d6040204fc0070fc9025e32184e103f901f645e884a8027004c71c88a501c603545d48a31185a035c68180131c72025c6a0893d27c2181c35180e91c3e389403e8dc507ca13e400c86eb0da63dfc6fa8e37013e03fc26085f32175038e6168e2d1c66013471b40d5985a035c07340138026038c5d4804301a9038e071869b185a0084a97866b0026387c04b8d41003237149e2925081c700ec71285f703361ad4a6188431a061d0403e8a311b8a03d438c8b06802700ec71280130166340a009c03b1c4a38dc009807d1e5e371442180f50e8203f204bc0e3070e001c6818e390c02025c35d88410e9228c40368107160e06440924107820e38941c380071a0601f49de410781c600ec71c40e3870e) (ReplayFast.packedGroup 6 0x3acc0da4075a4361d92014c075000e176400180d90d4649bc0144075810a4a84009921b00ea02640c391070a1a430204ccfb90a1a3f5a042c5d900060364351926f276e04fa03acfdb030e442a014cf9502b20db2001c003068a001c00b81850bb20ab40144003801e17cc0c280d9034617641b283bb074a038c00c80f901ea52c403a81f31b8e02140b582ad2992050404c80ff1f3e000c17c8fa880eb03641dd83b7074a038c07a801901f2068c2ec8dc702d653240a0809901a603fc03a8217210d038e05e80e9001e0c8c07181d1026603d4073413382661f0439d833a830b03740c585f3001d060606d80770122008a014c4770051036606c818b030a06020c5c3450ff506160ae83450309036606c8345030206162f985e71ca1060672d85e11cc905be2ec861b297e1a9c0b78c430be630e20b7c5e70bc230f206cc5d901b2500c25f86d481b3060409a4029a54204b401481a30daa05040b79003030e462c20d830f29b207ac92b88f5089e062c24f80d91a9905be950812d0052068c36a814102de06147ff841b061e53640f5925711ea113c0c5849f094a205490d93170026400442884028317113c47a856d0af234c498b881480531b540a092a1200e11dc8cc802907fa463c2b6857929b2005c698406f870e01ba082c387020904061c3810081fb0e1c07e4029872200a20c3c393005106161c7802880db01b401441818bda00a20bfc5f9005105c6268802882df0e6c0144161897a00a20afc4c9005105762ff802882b317c40144069854e01a2032d1c100c9055e15f955a80eb15b403a41538c6a4efa0a8c41b104902260398088829f179c29c414d83da3eba0a5c0130a3a01da0a4d1b7090642b2033c06702960524141414b8b6212da033c067050612048eb4149893212042d991d4828f1c640a0400f801e39720a1c00f1439024e00780928083003c0204089801e02220a0c00f14ad04e6007822e826b003c7334131801e139a097c00f0e7904a600787f6824f003c3d94125801e234a087c00f24c9043600795088217003ca234109801e38c2083c00f12fd041600784dc8203003c27140fd801e139207cc00f1c2103b60078d6c81d3003c6d440e7801e2c9a071c00f178d03860078d1881bb003c73740db801e36b2060c00f199502ee0078e148167003c72440ad801e37aa04cc00f189d01de0078b2a80af003c736403b801e0c8c1958e5d0f960fec1a580ac805f003c6294023801e2f2a00ac07700ad003e01d800f002900863e38098801f036c00780210691003e00780bb017a00560108e571cb64c045da400f802a003c41f8715004203046cc81431cb50086017813101ea066c017800f1072008c01087c7140e134c04cc2790025008600788390f8e1ff40108138804700bc6b78023298631cc6794023801e20ec3478023002500be05980bb013200ba04ec31f003e00cc12e812d28ce12d404e4099806602f4322928d0136389a017c02f0336008400788390ffa530c059862f0db21a3c05d80bd10221c0c1918433278a170c2c086290f8e004c04c955902a502660cd8021001e20e43fe94c3102218bc05985810e060c8c31480bb017a2ac2017c19b005e02ec05986b1013210cc0cd94c3001e20ec05d80bd278a362c5928e6b01ba345204cce0d08660a94078809b0eb248cc29080990252487c0d9402f805e02ce059825681b704c405e80ba814f0ebc2544025a566009200ec6ed014e389c04c801d2521029e04d92dd01b64d7400992470ec9026637786ed1c4e4b3c0b04097800e02642988f650c86038caab803b0496025a04cd343000e038c1e8824d013219e43408431014e036c0fa83ad26b6173206dd39d04c5029e466844d0cbe151c1bf4099849a23340d5853112da089c0b08099014e113204cc53112da089c00384ef01c213d425981ab02c2004c09380db07a2038c04c8e5d14ae3d0486480e924260b7c07340e990b622248e488b281cf0d0c0de40e389f653e206ec6912511035e40f866281ab46148c0850d21a5030e9f08e088177005c05d40bd818613e4a7c80d5086602f43eb94c901ea01cc00980d701ba07e41f481a90a7a532c348863512ca326a06ec2db036a03743b391cf113a064c260911081bb06d406e40d785b606d445680d701bb532c87d40d7a84e4d0c12440d58fae10cc2a440cf8d425402061c0bd0866030c0cd80f50fae54cc8aa8bdb08ba06949358e3c818710cc07a8013017a1f5c9878a570112073c7248e1509823854223855b03021fc46278c3f151e55745ee40bd82ba10cc07a80f724662294a6181b50dfe3604a658274817700ec0cd86b1000e00a41568a4706ca07fa05bc6a30df20412021d3e1008502a626b802880a3005c02840a1865200a2045c01700a2069c0458d34813b18344f040938112005a045c4bf0d8e050203bce570c96396a02bce4b077a3932014c0b71592001c66c805700ee02746af80a91a9e00a437c808b00f204b437b851513f611140134057800e005c4fa8007002e01dc25f808b00521a9427880571d6227ec00380b7112e024c222884d1a5e1a4c0508c5518de2a54054819105761de2050c007016e225c05080bd0175028600380b70126111469e8cd1158602a40c880a11a9d02f605b800719b230a456440bb816e005c0038be114f62fcc0c8814c80af)))) (q (q (ReplayFast.packedGroup 6 0xbc12b8e9507ce09a44658259003e10f2017c03301ea00bc3b3806d00f2007c45691cf036a064c7e74033803e22b40178033113a058403c876709fa01b48014033805e00cc0078941005e004444f80a1003e22b40af8079025a05fc80390031ffa1b141a888e329d6095a019c06d0ecd00be00f88ad005e00cc44e8011113e00e40078607128e01640eb88a90d3a13cc00f884900ba0dac70685f48067003c0178607128e007c45687670982016434e9343223e0ecc424805e805f003c9e0889d003e22b4165802f006603d43b394c9113e12ec75d87c50f9e1df439a803b007e2fc40cc90f517be3c8c86a403f807e250201dc0ff212e428c08f8121033207c463482b3019d00ce00793c1003e22b48e7804100ae00cc01d4057913a250400f85f30ece53240da836d279901068e78941003e22b4019803b007f17cc628403b803e06d487a402f838600ba019c1930ecd00be9a188ee804747c43d4401f801e1be400f84fb29ed007e00786f9000e005c03c812d003e1a8c21186d109ee008c44f8767128201b40508fdf1ffa07441a892011265008e00b800705b601e49b781b6803f003c03c8017000e232400f81db0ece01b47ff81bf0705007e0038079002e0b6ca9b401d801e53e429685330a85006e0da94cb11b9003e00e8011001e006c4658089213a47ac02882688037006c12b400f803a03d400f802300ee006c0978127001e1a440a581090c321d0424581408047006c070401f803e003c00e80bd02fd007e00f801d017a185200fc01b003a02f4008801702160b6c028917a8037530c003801f0066008c00d8141003a02f4044800f0d22049c017403381ea0072011c01d01ea01dc00e8007017a028c0198011011203bc088800f0d22049406d802300823a7c10f403380ee007400380bd0046024406d401f803a001c05e8089024e007c0078691028203d4017c1090296007400880bb00ee050c05980c1098252f200fc01d00221bf400384f50a5a082c09c8089001e05040838125005e196c7bf825f003e03749a185f304de25b402b801d002202ec060825b00661dfc06781d504460732019c5810d221ff4a7a805b0e05007e00e80f500ee001c05e80db0112028c011804104f9007601f80dd000e007c056801d0bce17cc09a800f0282530c0178197027202ec0928f2109761f143e7877d0e6a04840f8828104b6030200ec03b015a1a4c00e8023003e00cc06e403b807600fc0038061021a065c05d8605015a279c0a094c9024a12ec1db90ba80c300740078023018219b402b403ba98600fa019c10901020302014c0c52509007e01f93c507a201fa00ec03f2986007c00e80ad01b600fc1b0800f01ba17cc01480318886004a014c37500ad007e01f801b026a1afc086802f007e001c0a093c501ba179c00e80ad01b602cc1ce865d02aa02fc40f867302861f1c23080eb0075007600e86930159007601f80c1003a01dc0a58007005210cc05993d70fe205041ce8366803b00fc00380dd012e0074a75809b09fe0bec0308e0d006600c400f80130666214c1e6831f063a48cc02b80b3073a022c0528da3013a04d405d835f022e23fa030c08705ed00fe06e80ad007e052c3498057025e01ec3cb8077028e038201fc02900e6037401f80ad01b60304070809300461494349806100ae01ec3cb937f031e0424193870b01061cec81393b5026a1aac01180170082023c0a093a10165024e07080c102120afc292869301163a82039c0c100e60382045c5d90be622640074073807e01cc03fc07f01da1464009407f8a36004a039c2db021600a41568f4d24d900fe038825680530374316805680333904704401180520064008800705b6042c0a082ad00f201b47fd402da67a257200cc4eb0022113c9ea8029003202f409a8089001e183430d80f5014600b40a5802300fe01da016c1811d7900a627680110d4a49d401680bd005203dc97593350de60ebca91402d805a13b400886a524ea113c01f830f013207aa01fc4ed29f2004401686a524ea0d6c179844f266a1bcc1f1952304ce20f401f402d89da00443529275089e4f5411b837b005a4cd437986ef07c6548c1338772805b13b400886a524ea0dec22793d501de03dc01494f905b623e46a680b91e0a12ac2a7926f01162322014c093207601cc35284ed29f2004422780f701de49d401493390d1a097c38f802d1e9d0266063933d28f9024e81d80730d4a13b426780ab0c06161437886eb13f2169201ac8d105fa00d2008c011012601cc00b40938126004645294c3001e004407a88a502520044452804100261a4400b80f5089e004407b88a5029602f408780ef0db615143aa8099117e15f438281a3118604c204cc6ef00ae166c439408582ba198a030c2c501c1006e03080990c86006c04b808507f623f2042c6430772236ca368e2680c3184c04c810d10aa021403040418082008a04cc60d0c36043442a91a1010b0a949a1838080eb110c091404f865605a2014c3e105e5000e2ec80d900061a8c937818b01ea00a400180d9074a02f42ec86a324de354c0d1935b1efe47a2014c029083a176400180d90d4649bc21d4029809e176400180d90d4649bc0d18029061e5364276844f2a46205491293b70dd64c5c99e40298bb2000c06c86a3254249bc042801300ea00a421a853307fe) (ReplayFast.packedGroup 6 0x2c6058800081730404000406980d2000204ec09d0001026e04d80008133099c000407b80f6000202ec05d0001012602083b9017a02e404c922300223b9405a885501ea03340f480488173030c07b40b5800202e4040922d00f6025405a948f0066063401f40b58172020405f841b087603cc01980e309b202d2079cef9000102fe00080b9010248b403d8095017e00cc0c640bf8172020401f40b9806604442bb80f3075a02fc084897503c6195c2c680b88223025405480a3010e044408ac07101ed044604a80a9014604241284007937a025405486eb26b6001a087cda11b56192c6d34067802205ea024c089009100960128aea8093012406480d900ce3dea05bc0b7180d0296052800080a3025c02840a1805e0284065401b803a004409d87a708a211ea004c009003504360048542816f002491e400f816e003a06fc0df001d042e0048f1081630024058410980124702083c1b1001d040e0b9800e8203040c00740f98012076201bc037001d03de00493a481e7002420440ed8012101a074c13d001d039e00481be81c711e400740e180124b92034c069001d037600481b280e3002403840db801222b206cc009113903560048b2e81a700248e740cd80121fb2065c009128103260048946818f00243b340c58012532a061d4bf001d0306a01800e817f00247a540bb9d22003a05cd1e9001d02ce0bc800e815b13ec00740ab89e6003a054c6cd001d0296363800e81471be4007409d8d86003a04dc6bd001d0266353800e812f1a9400740958d46003a049c4f9001d02460048ce6811f0024634408d801233fa045c00919e5022600482da810f00240da4085801227b2041c603001d0206303800e80ff002412b407d8c12003a03dc6cb001d01de0048b6a80e700245f8406f8012345a032c0091a2101860048d1280bf0024685405d8d92003a02dc4f7001d0166004808c80af003ca0180c280530024014405580120192025c0090fc9011e0378edb0201010e0b880a91ba10106008803f80a2000200bc009001e391c000801700f2136425f88ad147a05740368011202a3744365803d82e2404201cc637010900960048033182a33cc01c8dd1004a285c3ca8c8e807300240078033182a009423e8cf3058e00040288a1727c203fc01e802f100209ea017c009113d00b600786430df2000402884fb040d00a63f68254804b009428e8012804b00946ec800f1b7600dc00b800f001236ec01b8cf3058e227c6f4815d05d21e6c38a8137008621d43304025801233cc6f48a1700261b6c013401f81421d5a00ccbdf01fe326a004c039001d001e00781e91e921a1c8f440019032003c00080070012006416d82e329f213a429a80cb138a53240be8e090792311c52680ff029a011a000c019003e07a40078001005e06dc0128f5d29f2095200fc00f000e00bc3038019038a00940004007800e006412a40098012136403c80190b5e07a401781b68013003c00484e905b6003c2d7800900964f0400c81e9000200bc1d794a88013003c2d78019005e00b402094f90012196445e842b08521212004c00f008253e401680190b5e07a4000802f003e00a4210803f00fa109c2a8923922fa45dc8ba87a702c643ac11a85b3082245c4004917b076a3fea01fc00f0b5e00b40208029084253e400c802f007e04542b790d122ea45e42868012807f00b40208029003216bc0f48001005e01542d9803f22ee42642409178807f003c00c81e9000208d421094f9003e22f417087a702c6060c0be801301aa00fc8cb919d232643cc1da84110012100a01fc061007d0156852919f0902466a014c00f29f200642d781e9000200bc00f94a90ade01f40144041803216bc0f480550082016202ac02d003216bc01780550cb2031c2158429022652b48bc4055803216bc9958658805b16bc016804b80324d5a016c0190b5e07a4017801f005a012c02a8057079e45f202bc0010b66015c02cc3c30129015e017801f125e0ecc8bd4055801e00642d781e9000200bc00f94f900fa45f4a5485b3075e45ea016c0190b5e07a4000801f005a01046fe805500ae16cc02c83af233901662ac83af2331015e8cd8559233d015600794f9003200bc02b917d00aa43da02bc00f29f200642d781e9000216cc1d78019005e45ec87a805582fa0b82020c5af02a100b600c85af03d20004017801f012a3de46fe94a90786003c00094f900ba1564170817d21de16dc87b4029800201747bc84812ad9006611e80c9003e10ec007802f0032181c012823b000100968bd81ef22350066007802f003e01640149179018a044c84c817500aa0064115802d0df60bfc0d78041028a3fec11f917d082e056c791905321a203340128164805b007c06291c1005a015a02cc00f00be4f0430380578b0e016200cc00f018a007c02b807300ee006429a91c1005a509451e401980ee015c02d801f01e6006203bc07300ae017c007802f003e13a48e090eb147a15648bb84f3273d01ce00f805b00ae091c00082db001e13a429a806183ae006202bc0c50192007c2a7805680b7016c4e1805f801e13a400f91c1018a0b6c016c02f268600b202dc0c50192007c2a7803f00af00bc11e91788083003ca7c8f5d138900fe98c8c368077075c031402f801e00bc01cc00729f20f0c4e2402f805e00ce452800e805f)) (q (ReplayFast.packedGroup 6 0x242aa800300020044259802d0066003400e80090aaa03b449f802a803b00242aa803300220074782800300aa3f442ac901303124cf2004c01f0066002200fc011003e28f4019808901da036c49f401f803e009400080e100660224014804f0bb20044259802d0866004c017933d1f6100be019802f0886003c01980c90196072405b40298002003c04b8033002212cc01680fb023200e401d800f000201fc02785d9006600a401780c9019615fc03880b7007b00c4091403b88663c2c04c805b005e032c05b832b023500e6000800f01f6025c0198011096600b4044824904620264022807f01ce038442a80e3108e405c1eb805b1f46043c80783ed20150096000801f08fa004407e87d525de0092015ca4d006602bc0448fe8804b000404b8033002212cc0168089018e08c40128fb101ca161c7f44025800200cc0638089009e11f400884b301f621ac7e080a70a8e4c9200fc033000e022401280c7003d009601980890022001c00f802f0976036200fc23100b90046008807b000d0046008804b2021005e0198c50802300cc000802d0022032442a800d205e3fbc32581d71899003e00f8001806601e4003807b002e00bc063817100da000404180c9001e003401d8fee8003009403c800700f600cc00b80c7005e05c416b806d0bb20004041806700d2014200bc02b010a00ac4ed803d057e0ba43cd87150072281c01e8007008e183c01589db057e010c34986dd013e01e4118803300b203e42938ee300fa005c07189b280fb010c293802b13b60afc174879d0e66057c45d4047807a010c00385d90106011c31a807c808f00ac4ed82bf007a001c2ec851e8087011c015c09f00f208c4003807b00da4044021807f01c600aa03ec09f00f200cc06580c3148d00f601a809f00f200cc003801100f600f452a4051a03e01ec80d400380060142021c003008501a600180be80cf000c050402d805a040a032c00327890176001806880b7000c1ac4059805a094a02bc00328c100be001802e80a700b4a75404f805a02ca024c0030115011e0018a168083000c6ef403f8006305201bc0031bc900d60018de8801f05c4007402d814a001a012c60f000d007e03e8006801f01b442a8079205d0026070933c800f00240018033000e031c4ed81c301ce038403f800d2a56003c0838229278a206c315926d010900260038033018e002401980890216038400393430b8a088404a80b5001e237402c80f101d622dc88c400980fe3eb444c93430cf602e4004401d80661e7a00dc003004900560268e56801730dc0268e42800f005403f8033000e000403c800b01be000c044806d02ba405411680bf0142407a005c003000e000405c93c5006a01e40198089002a01fc0ae806d205a405401780c9003e027406540078066005403f80070182003c05c802d0cf2038c00580030182022400d801d0d2612ec046805701b235c47b58c23193608140b6401d80060224017885510ea46fa00dc0030be6179c00e84bb1ba5002e003807f017219e407180c1005a02b400780330112005400591b7299205bca7f801c8017000c01780c90196176c05b4007800600cc044801500fe002c045869300be1334039808f0dba096c01f803700360254003808d08823aec07f86a10f8a1df43e8848f019e35f424a401b80660034001807f0066002c045805f099a01cc00a8089007e00dc06481d70036456c07680b104e5006e006915b01d202ac00d9094807f00cc039803f00c2179c0eb80cc807f00cc05a80df00ca17cc00393432992014a003c03301560dcc9a1894928d207740034037806617cc2f380cb1f760322005c033001632cc06d82bf006e30dc4ab8dfc806f00dc00cc0031ba21a4c9e28033186e286c9cc400b80064f1400a819900324dc401f8037191e376415f800a807f00cc0018dbb191e1e5460a4019833200cc2668041007e3aec3e787410e6a067c00c811e808300dc0558003099a06649e280330112005403f8041197217cc7c891b72226009c08a80d280830afc138403f80061a4c9e28033002a308c64d93990c5a383a01ac0030966010c05180a8802b4d0c00180e1006a00cc008808900de01fc118803f031e02d406e82ed001a215406080e3005a1e5c3e388e7002621d46d5804f002900fe01980110112010401f80c1015a044c12440419fa243f40f990dc807f06647234035800202e409b401d8bce015a00dc0ff01190046a0e806e800700cc02080bd0006155408640038006004401a80db0a5a011c02d805c8007004401f80930022006c0448003078e532400e8249008f03d4014401d8036004451340038126007401a801108b602a433e847b2992012400183bb00a646dc856901521fa041406881670faa011c97794a080370224008801b0082532405e809300ce0ebc2b1817680cf024c00e8035015219f423d83a5000605248d7401b80b614b4044801b006a004402ec0e10f1d006e02d80b50ada019c00d8176806b01fc02e8041066a0d1c07a80bd0dd6026c37880ef08e200d202ec0f30082029402e9343079503ce02e80f30037106c00d40f3808202f40518371087103360069150818701b40b8901500f6404204ec09d01723d8ca368899077e079c004403d80da00f2028c0c7005e133406d4049816a1534024400180a2000205fc3f70001) (q (ReplayFast.packedGroup 4 0x4c2f0857f03ae2ca4000801b000600140c88017099a391c2198010802f001c03d801b2ace439c6d580e3010d004e00b8739179100360048003000a002c00e803300ae079c006863500361a4400c801f0bb6004a00fc00700f600cc03280c5010e439c78481d7004e2a4200cc00f0c6a006c34884cd003e004c00c8cb2802700042198adb058e1c64009806b0f2d007e00d85e10afe00f200ec001003617842bf8033010a015c0f3801d099a017c219801300ea024200ec03300e6053c03b81d7000e01ec00d85db0122038c062808721cd002e00480330006001400e801f001600840248073029e01dc02985db012100862f08021004600cc59f815716a900862f0803300a6008401f8c0725ae207c0318152804301340ab8cc4803f00cc006c9c3009a2942005c005023a002c019803f009a00da005c033099a002c2f0857f006602ec0188123001a02440398645029e01da006c00d003e191406a401f8066301c0268da6803b00242f0857f0066000c002803518a21ce45e480530023004c03a8daa8013000c732800f1ca218d42f9800901ae00840204009801e39442f9800900c201045268005023a00341628bbf00a6004c730829b1b4100362f9863502550026007804100c239445268b1f0a4e399477f8026800700cc04480110066) (ReplayFast.packedGroup 1 0x268600040018081000d000e0048003001e00cc62080151cb5000e006806f001a29540068009001600cc02b81e718a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35506 : (runProg 6 (evenMask 217) (s35506,get4 s35506 0) p35506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h82 h84 h88 h90 h93 h94 h104 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u10 := (R u74 Z440 74)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s35506 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R Z6842 u28 28),(R u1 Z4 1)⟩,⟨Z1044,(R Z4852 u76 76),Z1044,Z1044⟩,⟨(R u104 Z1963 104),Z5458,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u20 Z2686 20),(R Z5804 u120 120),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4056,Z7200,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1365 u28 28),Z4957,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2196,(R Z5542 u93 93),Z2196,Z2196⟩,⟨(R u121 Z2958 121),(R Z5976 u82 82),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z514,(R Z4524 u109 109),Z7464,Z514⟩,⟨Z1659,(R (R Z5032 u109 109) u117 117),Z1659,Z1659⟩,⟨(R Z2292 u76 76),(R Z5630 u109 109),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3317,Z6316,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z742 71),(R Z4734 u76 76),(R Z7742 u28 28),(R u71 Z742 71)⟩,⟨Z1815,(R (R Z5267 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u57 Z2512 57),(R (R Z5729 u109 109) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,Z6644,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3828,Z6865,(R u65 Z24 65)⟩,⟨(R u88 Z1105 88),(R (R Z4872 u76 76) u117 117),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u71 Z2016 71),Z5479,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2735,(R (R Z5825 u109 109) u120 120),Z2735,Z2735⟩⟩,⟨⟨(R Z296 u72 72),Z4248,(R Z7254 u28 28),(R Z296 u72 72)⟩,⟨Z1392,(R Z4973 u93 93),Z1392,Z1392⟩,⟨Z2230,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2230,Z2230⟩,⟨(R u57 Z3034 57),Z6036,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R Z4606 u117 117),(R (R Z7529 u28 28) u82 82),(R (R Z570 u10 10) u28 28)⟩,⟨Z1706,(R (R Z5051 u117 117) u120 120),Z1706,Z1706⟩,⟨(R u62 Z2362 62),(R (R Z5662 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3355,(R Z6392 u82 82),Z3355,Z3355⟩⟩,⟨⟨Z783,(R (R Z4770 u76 76) u93 93),(R Z7768 u28 28),Z783⟩,⟨(R Z1843 u40 40),(R Z5287 u109 109),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2589,(R (R Z5746 u63 63) u127 127),Z2589,Z2589⟩,⟨Z3620,(R Z6721 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,Z6920,(R u1 Z42 1)⟩,⟨(R u71 Z1167 71),(R (R Z4890 u76 76) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),(R (R Z5498 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2815 126),(R (R Z5846 u63 63) u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4360 u120 120),Z7300,(R u71 Z328 71)⟩,⟨(R u62 Z1509 62),Z4992,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2249,(R (R (R Z5581 u93 93) u117 117) u120 120),Z2249,Z2249⟩,⟨Z3106,Z6172,Z3106,Z3106⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4664 u120 120),(R Z7591 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨Z1750,(R Z5222 u93 93),Z1750,Z1750⟩,⟨Z2423,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2423,Z2423⟩,⟨Z3425,Z6468,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z827 1),(R Z4811 u76 76),Z7799,(R u1 Z827 1)⟩,⟨Z1860,(R (R Z5307 u117 117) u120 120),Z1860,Z1860⟩,⟨Z2645,(R (R Z5765 u109 109) u120 120),Z2645,Z2645⟩,⟨Z3679,Z6770,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4000 u76 76),Z7024,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4926,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2157,(R Z5516 u93 93),Z2157,Z2157⟩,⟨(R (R (R Z2903 u24 24) u40 40) u64 64),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R (R Z2903 u24 24) u40 40) u64 64),(R (R (R Z2903 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4414 u93 93),(R Z7409 u82 82),(R u65 Z424 65)⟩,⟨(R Z1604 u127 127),Z5015,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2265,Z5602,Z2265,Z2265⟩,⟨(R u62 Z3182 62),Z6236,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4707 u63 63) u127 127),Z7632,(R Z702 u94 94)⟩,⟨Z1773,Z5241,Z1773,Z1773⟩,⟨Z2481,(R (R Z5707 u63 63) u127 127),Z2481,Z2481⟩,⟨Z3471,Z6576,Z3471,Z3471⟩⟩,⟨⟨Z961,(R Z4828 u76 76),Z7842,Z961⟩,⟨(R Z1919 u109 109),Z5431,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u20 Z2670 20),(R (R Z5783 u117 117) u120 120),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3737,(R Z6802 u82 82),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R Z6847 u28 28),(R u1 Z12 1)⟩,⟨Z1050,(R Z4859 u76 76),Z1050,Z1050⟩,⟨Z1975,Z5464,Z1975,Z1975⟩,⟨Z2706,(R (R Z5810 u63 63) u127 127),Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4092 u109 109),(R Z7212 u82 82),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1373,Z4961,Z1373,Z1373⟩,⟨Z2204,(R (R Z5547 u93 93) u117 117),Z2204,Z2204⟩,⟨(R u121 Z2962 121),Z5993,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z535,(R (R Z4551 u63 63) u127 127),Z7470,Z535⟩,⟨(R u1 Z1672 1),Z5036,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2302,Z5636,Z2302,Z2302⟩,⟨Z3321,Z6335,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),(R Z4739 u76 76),(R Z7747 u28 28),(R u71 Z749 71)⟩,⟨Z1820,Z5272,Z1820,Z1820⟩,⟨(R u121 Z2542 121),Z5733,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,Z6664,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,Z6872,(R u65 Z28 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4876 u76 76) u109 109),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u71 Z2022 71),(R (R Z5485 u109 109) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2744,(R (R Z5829 u109 109) u120 120),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z305 7),(R Z4316 u93 93),Z7261,(R u7 Z305 7)⟩,⟨Z1427,(R Z4977 u93 93),Z1427,Z1427⟩,⟨Z2237,(R Z5566 u93 93),Z2237,Z2237⟩,⟨(R u121 Z3058 121),Z6052,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z603,(R (R Z4618 u63 63) u127 127),(R Z7537 u82 82),Z603⟩,⟨Z1726,(R (R (R Z5055 u63 63) u120 120) u127 127),Z1726,Z1726⟩,⟨(R u62 Z2368 62),Z5666,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3375,(R Z6412 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z794,(R (R Z4776 u76 76) u109 109),Z7774,Z794⟩,⟨Z1847,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1847,Z1847⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z5750 u120 120),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3642,Z6749,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R Z6953 u82 82),(R u65 Z65 65)⟩,⟨(R u71 Z1174 71),(R (R Z4895 u76 76) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),(R (R Z5503 u117 117) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2825,(R (R Z5852 u63 63) u127 127),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4368 u63 63) u127 127),Z7325,(R u71 Z332 71)⟩,⟨(R u62 Z1520 62),(R (R Z5001 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2253,(R (R (R (R Z5585 u63 63) u93 93) u120 120) u127 127),Z2253,Z2253⟩,⟨Z3116,Z6188,Z3116,Z3116⟩⟩,⟨⟨Z655,(R Z4682 u120 120),(R Z7596 u28 28),Z655⟩,⟨Z1754,(R (R Z5227 u93 93) u109 109),Z1754,Z1754⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5694 u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3437,Z6488,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4816 u76 76) u93 93),Z7812,(R u65 Z854 65)⟩,⟨Z1864,(R (R (R Z5311 u63 63) u120 120) u127 127),Z1864,Z1864⟩,⟨Z2655,Z5769,Z2655,Z2655⟩,⟨Z3710,Z6777,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4020 u76 76) u109 109),Z7035,(R u20 Z158 20)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z4930,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2162 u10 10),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u57 Z2939 57),(R (R Z5869 u117 117) u120 120),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4432,Z7421,(R u65 Z431 65)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5019,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨Z2269,(R Z5609 u109 109),Z2269,Z2269⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6256 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4716 u117 117),Z7656,(R u7 Z713 7)⟩,⟨Z1791,Z5245,Z1791,Z1791⟩,⟨Z2487,(R Z5713 u117 117),Z2487,Z2487⟩,⟨Z3505,Z6592,Z3505,Z3505⟩⟩,⟨⟨(R Z968 u84 84),(R Z4832 u76 76),Z7852,(R Z968 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5435 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2674,(R (R (R Z5787 u63 63) u120 120) u127 127),Z2674,Z2674⟩,⟨Z3753,Z6809,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,Z6852,(R u1 Z16 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4864 u76 76) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5470 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2716 u84 84),(R Z5814 u120 120),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z267,(R (R Z4119 u63 63) u127 127),Z7220,Z267⟩,⟨Z1377,(R (R Z4965 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2210,(R (R Z5551 u93 93) u109 109),Z2210,Z2210⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6008,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4580 u120 120),Z7483,(R Z543 u76 76)⟩,⟨(R u65 Z1692 65),(R (R Z5041 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2318,(R (R Z5642 u63 63) u127 127),Z2318,Z2318⟩,⟨Z3326,(R Z6352 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z770,(R (R Z4743 u76 76) u109 109),(R Z7753 u28 28),Z770⟩,⟨Z1827,(R (R Z5276 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2560,(R (R Z5737 u63 63) u127 127),Z2560,Z2560⟩,⟨Z3611,Z6695,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,Z6881,(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2061 104),Z5489,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u62 Z2780 62),(R (R Z5833 u109 109) u117 117),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4330,Z7270,(R u7 Z310 7)⟩,⟨Z1450,Z4981,Z1450,Z1450⟩,⟨Z2241,(R Z5570 u93 93),Z2241,Z2241⟩,⟨Z3071,Z6072,Z3071,Z3071⟩⟩,⟨⟨Z615,(R (R Z4636 u109 109) u117 117),(R Z7565 u82 82),Z615⟩,⟨Z1735,Z5211,Z1735,Z1735⟩,⟨(R u126 Z2390 126),(R Z5672 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,Z6428,Z3382,Z3382⟩⟩,⟨⟨(R Z808 u72 72),(R Z4782 u76 76),Z7781,(R Z808 u72 72)⟩,⟨(R u104 Z1851 104),Z5296,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2619,Z5755,Z2619,Z2619⟩,⟨Z3651,Z6755,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3877,Z6979,Z88⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨(R u121 Z2117 121),(R (R (R Z5507 u63 63) u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2849 u63 63),(R (R Z5856 u63 63) u127 127),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4392 u93 93) u109 109),(R Z7353 u28 28),(R u7 Z339 7)⟩,⟨Z1564,Z5005,Z1564,Z1564⟩,⟨Z2257,(R Z5590 u109 109),Z2257,Z2257⟩,⟨(R Z3120 u122 122),Z6204,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z677 u10 10),(R (R Z4691 u63 63) u127 127),Z7603,(R Z677 u10 10)⟩,⟨Z1759,(R (R Z5232 u93 93) u120 120),Z1759,Z1759⟩,⟨(R Z2452 u127 127),(R Z5699 u120 120),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3445,(R Z6539 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4820 u76 76) u93 93),Z7821,(R u20 Z877 20)⟩,⟨Z1876,(R Z5422 u93 93),Z1876,Z1876⟩,⟨Z2662,(R (R Z5773 u63 63) u127 127),Z2662,Z2662⟩,⟨Z3716,Z6784,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4037 u76 76) u120 120),Z7179,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1355,(R Z4934 u120 120),Z1355,Z1355⟩,⟨(R u74 Z2171 74),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u57 Z2943 57),Z5902,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4470,(R Z7449 u28 28),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u88 Z1637 88),Z5023,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2274,Z5615,Z2274,Z2274⟩,⟨(R u126 Z3201 126),Z6272,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7733 u28 28),(R u7 Z720 7)⟩,⟨Z1797,(R Z5254 u117 117),Z1797,Z1797⟩,⟨Z2493,Z5719,Z2493,Z2493⟩,⟨Z3521,Z6604,Z3521,Z3521⟩⟩,⟨⟨(R u20 Z980 20),(R Z4840 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1950 u40 40),(R (R Z5442 u63 63) u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2678,(R (R Z5793 u109 109) u120 120),Z2678,Z2678⟩,⟨Z3759,Z6816,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z6856,(R u65 Z20 65)⟩,⟨Z1093,(R (R Z4868 u76 76) u109 109),Z1093,Z1093⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5474,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2723,(R Z5818 u109 109),Z2723,Z2723⟩⟩,⟨⟨Z292,Z4218,(R Z7248 u28 28),Z292⟩,⟨Z1388,(R Z4969 u93 93),Z1388,Z1388⟩,⟨Z2220,(R Z5557 u93 93),Z2220,Z2220⟩,⟨(R u57 Z3021 57),Z6023,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z553,(R Z4590 u109 109),(R Z7500 u82 82),Z553⟩,⟨(R u65 Z1700 65),(R (R Z5046 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2354 62),(R (R Z5652 u63 63) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3339,(R Z6372 u82 82),Z3339,Z3339⟩⟩,⟨⟨Z777,(R (R Z4748 u76 76) u120 120),(R Z7764 u28 28),Z777⟩,⟨Z1834,(R Z5281 u117 117),Z1834,Z1834⟩,⟨Z2582,(R (R Z5742 u63 63) u127 127),Z2582,Z2582⟩,⟨Z3616,Z6705,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,Z6905,(R u1 Z36 1)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z4886 u76 76) u120 120),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),Z5494,(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u62 Z2787 62),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4348,Z7287,(R u71 Z324 71)⟩,⟨Z1469,(R Z4988 u120 120),Z1469,Z1469⟩,⟨Z2245,(R (R (R Z5576 u63 63) u93 93) u127 127),Z2245,Z2245⟩,⟨(R Z3095 u28 28),Z6080,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z623,(R (R (R Z4646 u63 63) u109 109) u127 127),Z7577,Z623⟩,⟨Z1743,(R Z5218 u117 117),Z1743,Z1743⟩,⟨(R Z2396 u109 109),Z5678,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3388,Z6448,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z814 1),(R Z4804 u76 76),Z7793,(R u1 Z814 1)⟩,⟨(R u104 Z1856 104),Z5301,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2634,Z5759,Z2634,Z2634⟩,⟨Z3661,Z6764,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3895 u76 76),Z7003,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,Z4922,Z1235,Z1235⟩,⟨(R Z2131 u109 109),(R Z5511 u93 93),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z5860 u120 120),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4404 u93 93),(R Z7398 u82 82),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1579 u63 63),Z5010,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2261,(R (R Z5597 u63 63) u127 127),Z2261,Z2261⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6220,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4700 u120 120),Z7615,(R u74 Z683 74)⟩,⟨Z1763,Z5237,Z1763,Z1763⟩,⟨Z2461,(R Z5703 u117 117),Z2461,Z2461⟩,⟨Z3456,(R Z6560 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z943,(R (R Z4824 u76 76) u93 93),Z7830,Z943⟩,⟨Z1893,(R (R Z5427 u93 93) u117 117),Z1893,Z1893⟩,⟨Z2666,(R (R Z5778 u63 63) u127 127),Z2666,Z2666⟩,⟨Z3729,Z6789,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7188 u82 82),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1361,Z4953,Z1361,Z1361⟩,⟨(R u74 Z2180 74),(R (R Z5538 u93 93) u117 117),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u121 Z2954 121),Z5956,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4512 u63 63) u127 127),Z7457,(R (R u74 Z488 74) u76 76)⟩,⟨(R u88 Z1649 88),(R (R Z5028 u63 63) u127 127),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2282,Z5619,Z2282,Z2282⟩,⟨(R u126 Z3302 126),(R Z6296 u82 82),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4728 u63 63) u120 120) u127 127),(R Z7738 u28 28),(R u71 Z733 71)⟩,⟨Z1805,Z5262,Z1805,Z1805⟩,⟨(R u104 Z2500 104),(R (R Z5724 u63 63) u127 127),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3531,Z6620,Z3531,Z3531⟩⟩,⟨⟨Z1023,(R Z4847 u76 76),Z1023,Z1023⟩,⟨(R u104 Z1954 104),(R (R Z5453 u63 63) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u20 Z2682 20),(R Z5799 u120 120),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3764,Z6827,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R Z6844 u28 28),(R u1 Z5 1)⟩,⟨Z1046,(R Z4853 u76 76),Z1046,Z1046⟩,⟨(R u104 Z1965 104),Z5459,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2694,Z5805,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4062,(R (R Z7205 u28 28) u82 82),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1366 u28 28),(R Z4958 u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2198,(R (R Z5543 u93 93) u109 109),Z2198,Z2198⟩,⟨(R u121 Z2959 121),Z5980,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z515,Z4530,Z7465,Z515⟩,⟨(R u1 Z1663 1),(R (R Z5033 u109 109) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2293 u76 76),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3318,Z6320,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z745 71),(R Z4736 u76 76),(R Z7744 u28 28),(R u71 Z745 71)⟩,⟨Z1816,Z5268,Z1816,Z1816⟩,⟨(R u57 Z2518 57),(R Z5730 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z6648,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3829,Z6866,(R u65 Z25 65)⟩,⟨(R u88 Z1106 88),(R (R Z4873 u76 76) u120 120),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u71 Z2018 71),(R (R Z5480 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2738,(R Z5826 u109 109),Z2738,Z2738⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4251 u63 63) u127 127),(R Z7255 u28 28),(R Z297 u72 72)⟩,⟨Z1393,(R Z4974 u93 93),Z1393,Z1393⟩,⟨Z2232,(R (R (R Z5563 u93 93) u109 109) u120 120),Z2232,Z2232⟩,⟨(R u121 Z3046 121),Z6040,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4608 u117 117),(R (R Z7530 u28 28) u82 82),(R Z571 u28 28)⟩,⟨Z1712,(R Z5052 u117 117),Z1712,Z1712⟩,⟨(R u62 Z2364 62),Z5663,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3359,(R Z6396 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z784,(R Z4771 u76 76),Z7769,Z784⟩,⟨(R Z1844 u40 40),(R (R Z5288 u109 109) u117 117),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2598,(R (R Z5747 u117 117) u120 120),Z2598,Z2598⟩,⟨Z3632,Z6722,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R Z6922 u28 28),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),(R (R Z4891 u76 76) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R Z5500 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2816 126),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4362,(R Z7312 u82 82),(R u71 Z329 71)⟩,⟨(R u62 Z1510 62),(R Z4994 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2250,(R (R Z5582 u93 93) u117 117),Z2250,Z2250⟩,⟨Z3107,Z6176,Z3107,Z3107⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4670 u63 63) u127 127),(R Z7593 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨Z1751,(R Z5224 u93 93),Z1751,Z1751⟩,⟨(R Z2425 u63 63),Z5691,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3427,Z6472,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4812 u63 63) u76 76) u127 127),Z7800,(R u65 Z849 65)⟩,⟨(R u104 Z1861 104),(R Z5308 u117 117),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2646,(R Z5766 u109 109),Z2646,Z2646⟩,⟨Z3706,Z6771,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z141,(R Z4010 u76 76),Z7025,Z141⟩,⟨(R u121 Z1276 121),Z4927,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2159 u10 10),(R (R Z5517 u93 93) u117 117),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R (R Z2904 u24 24) u40 40) u64 64),(R Z5866 u120 120),(R (R (R Z2904 u24 24) u40 40) u64 64),(R (R (R Z2904 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4416 u93 93),(R Z7413 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5016,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2266,(R Z5604 u117 117),Z2266,Z2266⟩,⟨(R u62 Z3191 62),(R Z6240 u82 82),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z705,(R (R Z4708 u63 63) u127 127),(R Z7648 u28 28),Z705⟩,⟨Z1787,Z5242,Z1787,Z1787⟩,⟨(R u104 Z2482 104),Z5708,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3472,Z6580,Z3472,Z3472⟩⟩,⟨⟨(R Z964 u84 84),(R Z4829 u76 76),Z7849,(R Z964 u84 84)⟩,⟨(R Z1920 u117 117),Z5432,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2671,(R Z5784 u117 117),Z2671,Z2671⟩,⟨Z3738,(R Z6804 u82 82),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,Z6848,(R u1 Z13 1)⟩,⟨(R Z1072 u117 117),(R Z4861 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,Z5467,Z1977,Z1977⟩,⟨(R Z2713 u120 120),(R (R Z5811 u117 117) u120 120),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4100,(R Z7213 u82 82),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1374,(R Z4962 u117 117),Z1374,Z1374⟩,⟨Z2206,(R (R Z5548 u93 93) u120 120),Z2206,Z2206⟩,⟨(R u121 Z2963 121),Z5996,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z538,Z4554,Z7471,Z538⟩,⟨(R u1 Z1674 1),(R Z5038 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2308,(R (R Z5637 u63 63) u127 127),Z2308,Z2308⟩,⟨Z3322,Z6336,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z751 71),(R Z4740 u76 76),(R Z7750 u28 28),(R u71 Z751 71)⟩,⟨Z1821,(R Z5273 u117 117),Z1821,Z1821⟩,⟨(R u121 Z2547 121),(R Z5734 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z6668,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,Z6878,(R u65 Z29 65)⟩,⟨Z1129,(R (R (R Z4879 u76 76) u109 109) u117 117),Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z5486 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2772,(R Z5830 u109 109),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z306 7),Z4320,Z7262,(R u7 Z306 7)⟩,⟨(R u90 Z1433 90),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2238,(R Z5567 u93 93),Z2238,Z2238⟩,⟨(R u121 Z3059 121),Z6055,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z605,(R (R Z4619 u63 63) u127 127),(R Z7538 u82 82),Z605⟩,⟨Z1729,(R (R Z5056 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2370,(R Z5668 u117 117),Z2370,Z2370⟩,⟨Z3376,Z6416,Z3376,Z3376⟩⟩,⟨⟨Z800,(R Z4777 u76 76),Z7778,Z800⟩,⟨Z1848,Z5292,Z1848,Z1848⟩,⟨(R (R Z2611 u82 82) u122 122),(R (R (R Z5751 u63 63) u120 120) u127 127),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3644,(R Z6750 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3874,(R Z6961 u28 28),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u71 Z1175 71),(R Z4896 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2102 57),(R Z5504 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2826,(R Z5853 u117 117),Z2826,Z2826⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4376 u93 93),Z7326,(R (R u71 Z333 71) u72 72)⟩,⟨Z1553,Z5002,Z1553,Z1553⟩,⟨Z2254,(R (R (R Z5586 u63 63) u93 93) u127 127),Z2254,Z2254⟩,⟨Z3117,(R Z6196 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z656,(R Z4684 u120 120),Z7598,Z656⟩,⟨Z1755,(R Z5229 u93 93),Z1755,Z1755⟩,⟨(R Z2449 u109 109),(R Z5695 u120 120),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3439,Z6492,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4817 u76 76) u93 93),Z7813,(R u65 Z856 65)⟩,⟨Z1868,(R (R Z5312 u63 63) u127 127),Z1868,Z1868⟩,⟨Z2658,(R Z5770 u117 117),Z2658,Z2658⟩,⟨Z3712,(R Z6779 u82 82),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z159,(R Z4025 u76 76),(R Z7174 u82 82),Z159⟩,⟨Z1341,Z4931,Z1341,Z1341⟩,⟨Z2164,(R (R Z5524 u93 93) u109 109),Z2164,Z2164⟩,⟨(R u57 Z2940 57),(R (R (R (R Z5870 u63 63) u117 117) u120 120) u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4440 u109 109),(R Z7444 u28 28),(R u90 (R u74 Z472 74) 90)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5020 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2270,Z5611,Z2270,Z2270⟩,⟨(R u126 Z3195 126),Z6260,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4717 u63 63) u117 117) u127 127),Z7665,(R u7 Z714 7)⟩,⟨Z1793,(R (R Z5246 u63 63) u127 127),Z1793,Z1793⟩,⟨(R u104 Z2488 104),(R Z5714 u120 120),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3512,Z6595,Z3512,Z3512⟩⟩,⟨⟨Z969,(R (R Z4835 u76 76) u120 120),Z969,Z969⟩,⟨Z1924,Z5436,Z1924,Z1924⟩,⟨(R u20 Z2675 20),(R (R Z5788 u63 63) u127 127),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3754,Z6810,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,Z6853,(R u1 Z17 1)⟩,⟨Z1076,(R (R Z4865 u76 76) u120 120),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5471,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R (R Z5815 u63 63) u120 120) u127 127),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z268,(R Z4200 u93 93),Z7223,Z268⟩,⟨Z1378,(R Z4966 u93 93),Z1378,Z1378⟩,⟨Z2212,(R Z5552 u93 93),Z2212,Z2212⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6016,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z544 u76 76),Z4582,Z7484,(R Z544 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5043 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2320,(R (R Z5646 u63 63) u127 127),Z2320,Z2320⟩,⟨Z3327,(R Z6356 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z771,(R Z4744 u76 76),(R Z7756 u28 28),Z771⟩,⟨Z1828,(R Z5277 u109 109),Z1828,Z1828⟩,⟨Z2576,(R Z5739 u117 117),Z2576,Z2576⟩,⟨Z3613,Z6696,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,Z6883,(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R Z4883 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2067 104),(R Z5491 u120 120),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u62 Z2781 62),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4332,Z7275,(R u7 Z315 7)⟩,⟨Z1458,Z4982,Z1458,Z1458⟩,⟨Z2242,(R (R (R Z5571 u63 63) u93 93) u127 127),Z2242,Z2242⟩,⟨(R Z3092 u64 64),Z6076,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4640 u109 109) u120 120),(R Z7566 u82 82),Z618⟩,⟨Z1739,Z5212,Z1739,Z1739⟩,⟨(R u126 Z2391 126),Z5673,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,Z6436,Z3384,Z3384⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R (R (R Z4783 u63 63) u76 76) u127 127),Z7783,(R (R Z809 u72 72) u76 76)⟩,⟨Z1852,(R (R Z5297 u63 63) u127 127),Z1852,Z1852⟩,⟨Z2620,Z5756,Z2620,Z2620⟩,⟨Z3653,Z6756,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R Z6992 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u88 (R Z1232 u72 72) 88) u120 120),(R (R Z4901 u76 76) u120 120),(R (R u88 (R Z1232 u72 72) 88) u120 120),(R (R u88 (R Z1232 u72 72) 88) u120 120)⟩,⟨(R u121 Z2119 121),(R (R Z5508 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5857 u117 117) u120 120),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z387,(R Z4396 u93 93),(R Z7354 u28 28),Z387⟩,⟨Z1574,Z5006,Z1574,Z1574⟩,⟨Z2258,Z5591,Z2258,Z2258⟩,⟨(R Z3121 u122 122),Z6208,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z678 u10 10),(R (R Z4692 u63 63) u127 127),Z7604,(R Z678 u10 10)⟩,⟨Z1760,(R Z5233 u93 93),Z1760,Z1760⟩,⟨(R (R Z2453 u109 109) u127 127),Z5700,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3451,(R Z6544 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u20 Z880 20),(R (R Z4821 u76 76) u93 93),Z7827,(R u20 Z880 20)⟩,⟨Z1879,(R (R Z5423 u93 93) u109 109),Z1879,Z1879⟩,⟨Z2663,Z5774,Z2663,Z2663⟩,⟨Z3719,Z6785,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4038 u76 76) u120 120),Z7184,(R (R Z189 u72 72) u76 76)⟩,⟨Z1358,Z4935,Z1358,Z1358⟩,⟨Z2173,(R Z5532 u93 93),Z2173,Z2173⟩,⟨(R u57 Z2945 57),Z5906,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4484 u109 109),(R Z7450 u28 28),(R u74 Z484 74)⟩,⟨Z1638,(R Z5025 u117 117),Z1638,Z1638⟩,⟨Z2276,(R (R Z5616 u63 63) u127 127),Z2276,Z2276⟩,⟨(R u126 Z3202 126),Z6280,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4722 u120 120),(R Z7734 u28 28),(R u7 Z722 7)⟩,⟨Z1799,(R (R Z5257 u63 63) u127 127),Z1799,Z1799⟩,⟨(R u104 Z2495 104),Z5720,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3522,Z6616,Z3522,Z3522⟩⟩,⟨⟨(R u20 Z986 20),(R (R Z4841 u76 76) u109 109),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z1951 104),(R Z5446 u109 109),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u20 Z2679 20),(R Z5794 u109 109),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3760,Z6817,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,Z6859,(R u65 Z21 65)⟩,⟨(R Z1098 u24 24),(R Z4869 u76 76),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5475,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2729,(R (R Z5819 u109 109) u117 117),Z2729,Z2729⟩⟩,⟨⟨Z293,(R Z4224 u109 109),(R Z7249 u28 28),Z293⟩,⟨Z1389,(R Z4970 u93 93),Z1389,Z1389⟩,⟨Z2222,(R (R (R Z5558 u63 63) u93 93) u127 127),Z2222,Z2222⟩,⟨(R u57 Z3022 57),Z6024,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z555,Z4598,(R (R Z7522 u28 28) u82 82),Z555⟩,⟨(R u65 Z1701 65),(R Z5048 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2356 62),(R Z5655 u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3351,(R Z6376 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z779,(R Z4749 u76 76),(R Z7765 u28 28),Z779⟩,⟨Z1838,(R Z5282 u120 120),Z1838,Z1838⟩,⟨Z2585,(R Z5743 u117 117),Z2585,Z2585⟩,⟨Z3617,Z6708,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R Z6907 u28 28),(R u1 Z38 1)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z4887 u76 76),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z5495 u117 117),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u62 Z2789 62),(R Z5840 u120 120),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4350,Z7288,(R u71 Z325 71)⟩,⟨Z1470,Z4989,Z1470,Z1470⟩,⟨Z2246,(R (R Z5577 u93 93) u117 117),Z2246,Z2246⟩,⟨(R (R Z3097 u28 28) u64 64),Z6092,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z625,(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z7588 u28 28),Z625⟩,⟨Z1744,(R Z5219 u120 120),Z1744,Z1744⟩,⟨Z2401,(R (R Z5679 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3390,(R Z6456 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z817 1),(R Z4806 u76 76),Z7794,(R u1 Z817 1)⟩,⟨(R u104 Z1857 104),(R (R Z5302 u63 63) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2635,(R (R Z5760 u63 63) u127 127),Z2635,Z2635⟩,⟨Z3663,(R Z6765 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3976 u76 76),Z7010,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1248 57),(R Z4923 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R Z5512 u93 93),Z2136,Z2136⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z5861 u63 63) u120 120) u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4406 u93 93) u117 117),(R (R Z7401 u28 28) u82 82),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5011 u63 63) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2262,Z5598,Z2262,Z2262⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6224,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u74 Z689 74),Z4702,Z7628,(R u74 Z689 74)⟩,⟨Z1764,Z5238,Z1764,Z1764⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3458,(R Z6564 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z954,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),Z7831,Z954⟩,⟨Z1894,(R (R Z5428 u93 93) u120 120),Z1894,Z1894⟩,⟨Z2667,(R Z5780 u120 120),Z2667,Z2667⟩,⟨Z3732,Z6790,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z7192 u28 28),Z194⟩,⟨(R Z1362 u28 28),Z4954,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2183 u122 122),(R (R Z5539 u93 93) u120 120),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2955 121),Z5964,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z493,Z4514,Z7458,Z493⟩,⟨(R u88 Z1650 88),(R Z5029 u109 109),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2285,(R Z5621 u117 117),Z2285,Z2285⟩,⟨(R u126 Z3303 126),Z6300,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4730 u63 63) u127 127),(R Z7739 u28 28),(R u71 Z736 71)⟩,⟨Z1808,(R Z5264 u117 117),Z1808,Z1808⟩,⟨Z2503,(R Z5725 u109 109),Z2503,Z2503⟩,⟨Z3534,Z6628,Z3534,Z3534⟩⟩,⟨⟨Z1027,(R (R (R Z4848 u63 63) u76 76) u127 127),Z1027,Z1027⟩,⟨Z1957,Z5454,Z1957,Z1957⟩,⟨Z2683,Z5800,Z2683,Z2683⟩,⟨Z3775,(R Z6839 u28 28),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R Z6845 u28 28),(R u1 Z6 1)⟩,⟨Z1047,(R Z4857 u76 76),Z1047,Z1047⟩,⟨(R u104 Z1966 104),Z5462,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2695,(R (R Z5806 u63 63) u127 127),Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4068 u93 93),(R Z7208 u82 82),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1370,Z4959,Z1370,Z1370⟩,⟨Z2200,(R Z5544 u93 93),Z2200,Z2200⟩,⟨(R u121 Z2960 121),Z5984,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z518,(R Z4544 u120 120),Z7466,Z518⟩,⟨(R u1 Z1666 1),(R Z5034 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2294 u76 76),Z5632,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3319,Z6324,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4737 u76 76) u93 93),(R Z7745 u28 28),(R u71 Z746 71)⟩,⟨Z1817,(R Z5269 u109 109),Z1817,Z1817⟩,⟨(R u121 Z2535 121),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,Z6652,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,Z6867,(R u65 Z26 65)⟩,⟨Z1112,(R Z4874 u76 76),Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R Z5483 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2740,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2740,Z2740⟩⟩,⟨⟨Z298,(R (R Z4252 u63 63) u127 127),(R Z7256 u28 28),Z298⟩,⟨(R u90 Z1421 90),(R (R Z4975 u93 93) u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2233,(R (R Z5564 u93 93) u109 109),Z2233,Z2233⟩,⟨(R u121 Z3047 121),Z6044,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4610 u120 120),(R Z7535 u82 82),(R (R Z572 u10 10) u28 28)⟩,⟨Z1723,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1723,Z1723⟩,⟨(R u62 Z2365 62),(R Z5664 u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,(R Z6400 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z787,(R Z4774 u76 76),Z7772,Z787⟩,⟨(R u104 Z1845 104),(R (R Z5289 u109 109) u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2607 u122 122),(R Z5748 u117 117),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3633,Z6729,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,Z6923,(R u65 Z62 65)⟩,⟨(R u71 Z1171 71),(R Z4892 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),Z5501,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z2818 126),(R Z5850 u120 120),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4366 u63 63) u127 127),(R Z7322 u28 28),(R u71 Z330 71)⟩,⟨(R u62 Z1515 62),Z4995,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2251,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z2251,Z2251⟩,⟨Z3114,(R Z6180 u82 82),Z3114,Z3114⟩⟩,⟨⟨Z652,(R (R Z4671 u63 63) u127 127),(R Z7594 u28 28),Z652⟩,⟨Z1752,(R Z5225 u93 93),Z1752,Z1752⟩,⟨(R Z2427 u63 63),(R (R Z5692 u63 63) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3428,Z6480,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4813 u76 76) u93 93),Z7801,(R u65 Z851 65)⟩,⟨(R u104 Z1862 104),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2647,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2647,Z2647⟩,⟨Z3707,Z6772,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4014 u76 76),Z7026,(R u20 Z155 20)⟩,⟨(R u121 Z1277 121),Z4928,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2160 u10 10),(R (R Z5518 u93 93) u120 120),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u57 Z2933 57),(R (R (R Z5867 u63 63) u120 120) u127 127),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4419 u63 63) u93 93) u127 127),Z7417,(R u65 Z428 65)⟩,⟨Z1606,(R Z5017 u117 117),Z1606,Z1606⟩,⟨Z2267,(R Z5605 u120 120),Z2267,Z2267⟩,⟨(R u62 Z3192 62),Z6244,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4712 u117 117) u120 120),(R Z7650 u28 28),(R u7 Z707 7)⟩,⟨Z1788,(R Z5243 u117 117),Z1788,Z1788⟩,⟨(R u104 Z2485 104),(R Z5709 u109 109),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3501,Z6588,Z3501,Z3501⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4830 u76 76) u109 109),Z7850,(R Z966 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5433,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2672,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2672,Z2672⟩,⟨Z3739,(R Z6805 u82 82),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,Z6849,(R u1 Z14 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4862 u76 76),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z5468,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5812 u117 117),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R Z4112 u120 120),(R Z7217 u28 28),Z247⟩,⟨Z1375,(R Z4963 u120 120),Z1375,Z1375⟩,⟨Z2207,(R Z5549 u93 93),Z2207,Z2207⟩,⟨(R (R u121 Z2964 121) u122 122),Z6000,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4560 u109 109),Z7472,(R Z540 u76 76)⟩,⟨(R u1 Z1675 1),(R Z5039 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2310,Z5638,Z2310,Z2310⟩,⟨Z3323,Z6340,Z3323,Z3323⟩⟩,⟨⟨Z754,(R Z4741 u76 76),(R Z7751 u28 28),Z754⟩,⟨Z1822,(R Z5274 u120 120),Z1822,Z1822⟩,⟨(R u121 Z2548 121),(R Z5735 u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z6672,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,Z6879,(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2057 104),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u62 Z2774 62),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4324,Z7263,(R u7 Z308 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z4979,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2239,(R (R Z5568 u93 93) u117 117),Z2239,Z2239⟩,⟨(R u121 Z3060 121),Z6056,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z606,(R (R Z4620 u63 63) u127 127),(R Z7549 u82 82),Z606⟩,⟨Z1733,(R Z5208 u93 93),Z1733,Z1733⟩,⟨(R u126 Z2386 126),Z5670,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,Z6420,Z3378,Z3378⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z4778 u76 76),Z7779,(R (R Z805 u72 72) u76 76)⟩,⟨(R u104 Z1849 104),Z5293,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2612 u82 82) u122 122),(R (R Z5752 u63 63) u127 127),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3645,Z6752,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z6965,(R u65 Z68 65)⟩,⟨(R u88 Z1210 88),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2105,(R (R (R Z5505 u63 63) u117 117) u127 127),Z2105,Z2105⟩,⟨Z2828,(R Z5854 u120 120),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z335 7),(R Z4384 u93 93),Z7330,(R u7 Z335 7)⟩,⟨Z1554,Z5003,Z1554,Z1554⟩,⟨Z2255,Z5588,Z2255,Z2255⟩,⟨(R Z3118 u122 122),Z6197,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z675 u10 10),Z4686,Z7601,(R Z675 u10 10)⟩,⟨Z1757,(R Z5230 u93 93),Z1757,Z1757⟩,⟨(R (R Z2450 u109 109) u127 127),Z5696,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3441,(R Z6533 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z859 u82 82),(R (R (R Z4818 u76 76) u93 93) u109 109),Z7815,(R Z859 u82 82)⟩,⟨Z1871,(R Z5418 u93 93),Z1871,Z1871⟩,⟨Z2660,(R Z5771 u120 120),Z2660,Z2660⟩,⟨Z3713,Z6780,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4026 u76 76),Z7175,(R u20 Z161 20)⟩,⟨Z1352,Z4932,Z1352,Z1352⟩,⟨(R u74 Z2166 74),(R Z5525 u93 93),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u57 Z2941 57),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4467 u63 63) u127 127),(R Z7445 u28 28),(R u74 Z473 74)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R Z5021 u109 109),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨Z2271,Z5612,Z2271,Z2271⟩,⟨(R u126 Z3197 126),Z6264,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4718 u63 63) u117 117) u127 127),Z7671,(R u7 Z716 7)⟩,⟨Z1794,Z5247,Z1794,Z1794⟩,⟨(R u104 Z2489 104),Z5715,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3515,Z6596,Z3515,Z3515⟩⟩,⟨⟨(R u20 Z973 20),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1931,Z5437,Z1931,Z1931⟩,⟨(R u20 Z2676 20),(R Z5789 u109 109),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3756,Z6811,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,Z6854,(R u1 Z18 1)⟩,⟨Z1081,(R Z4866 u76 76),Z1081,Z1081⟩,⟨(R u7 Z1996 7),(R (R Z5472 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z5816 u63 63) u127 127),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z269,Z4204,Z7225,Z269⟩,⟨Z1384,(R Z4967 u93 93),Z1384,Z1384⟩,⟨Z2213,(R (R Z5555 u93 93) u117 117),Z2213,Z2213⟩,⟨Z3018,Z6020,Z3018,Z3018⟩⟩,⟨⟨Z545,(R (R Z4586 u63 63) u127 127),Z7488,Z545⟩,⟨(R u65 Z1695 65),(R Z5044 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2348,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2348,Z2348⟩,⟨Z3335,(R (R Z6364 u28 28) u82 82),Z3335,Z3335⟩⟩,⟨⟨Z774,(R Z4745 u76 76),(R Z7757 u28 28),Z774⟩,⟨Z1832,Z5278,Z1832,Z1832⟩,⟨Z2579,(R Z5740 u120 120),Z2579,Z2579⟩,⟨Z3614,Z6700,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z6901,(R u65 Z34 65)⟩,⟨(R u7 Z1148 7),(R Z4884 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R Z2078 u72 72) 104),Z5492,(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨(R u62 Z2783 62),(R (R Z5835 u109 109) u120 120),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4334,Z7276,(R u7 Z316 7)⟩,⟨Z1459,Z4984,Z1459,Z1459⟩,⟨Z2243,(R (R Z5574 u93 93) u120 120),Z2243,Z2243⟩,⟨(R (R Z3093 u28 28) u64 64),Z6077,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z620,(R Z4642 u109 109),(R Z7568 u28 28),Z620⟩,⟨Z1740,(R Z5214 u109 109),Z1740,Z1740⟩,⟨(R u126 Z2393 126),Z5674,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z6440,Z3385,Z3385⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4802 u76 76),Z7791,(R (R Z810 u72 72) u76 76)⟩,⟨Z1854,(R Z5299 u117 117),Z1854,Z1854⟩,⟨Z2623,(R Z5757 u117 117),Z2623,Z2623⟩,⟨Z3656,Z6760,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R Z6997 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R (R (R Z4902 u63 63) u76 76) u120 120) u127 127),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨(R u121 Z2123 121),(R Z5509 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z5858 u117 117),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4400 u93 93),(R Z7360 u28 28),(R u1 Z398 1)⟩,⟨(R Z1577 u63 63),(R Z5008 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2259,Z5592,Z2259,Z2259⟩,⟨(R Z3123 u122 122),Z6209,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u74 Z679 74),(R Z4696 u117 117),Z7609,(R u74 Z679 74)⟩,⟨Z1761,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1761,Z1761⟩,⟨Z2454,(R (R Z5701 u63 63) u127 127),Z2454,Z2454⟩,⟨Z3452,(R Z6548 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z917,(R (R (R Z4822 u76 76) u93 93) u117 117),Z7828,Z917⟩,⟨Z1885,(R Z5425 u93 93),Z1885,Z1885⟩,⟨Z2664,(R Z5776 u120 120),Z2664,Z2664⟩,⟨Z3725,Z6786,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4040 u76 76) u120 120),Z7185,(R (R Z190 u72 72) u84 84)⟩,⟨Z1359,(R (R Z4936 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u74 Z2175 74),(R (R Z5534 u93 93) u109 109),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u57 Z2947 57),Z5930,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4490,(R Z7451 u28 28),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1639,(R Z5026 u120 120),Z1639,Z1639⟩,⟨Z2279,(R Z5617 u109 109),Z2279,Z2279⟩,⟨(R u126 Z3207 126),Z6284,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4724 u120 120),(R Z7735 u28 28),(R u7 Z723 7)⟩,⟨Z1802,(R Z5260 u109 109),Z1802,Z1802⟩,⟨(R u104 Z2497 104),(R Z5722 u120 120),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3524,Z6617,Z3524,Z3524⟩⟩,⟨⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R Z4842 u76 76),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u104 Z1952 104),Z5447,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2680,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2680,Z2680⟩,⟨Z3762,(R Z6819 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,Z6860,(R u65 Z22 65)⟩,⟨(R Z1100 u24 24),(R Z4870 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5476,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2731,(R Z5821 u109 109),Z2731,Z2731⟩⟩,⟨⟨(R Z294 u72 72),(R Z4240 u117 117),(R Z7250 u28 28),(R Z294 u72 72)⟩,⟨Z1390,(R (R Z4971 u93 93) u109 109),Z1390,Z1390⟩,⟨Z2224,(R (R Z5560 u93 93) u109 109),Z2224,Z2224⟩,⟨(R u57 Z3032 57),Z6028,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z564,Z4602,(R (R Z7524 u28 28) u82 82),Z564⟩,⟨(R u65 Z1703 65),Z5049,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2358 62),Z5656,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3352,(R Z6380 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z780,(R (R (R Z4750 u63 63) u76 76) u127 127),(R Z7766 u28 28),Z780⟩,⟨(R Z1839 u40 40),Z5283,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2586,(R Z5744 u120 120),Z2586,Z2586⟩,⟨Z3618,Z6712,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z6911,(R u1 Z39 1)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R Z5496 u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R u62 Z2790 62),(R (R Z5842 u63 63) u127 127),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4352,Z7289,(R u71 Z326 71)⟩,⟨Z1472,(R (R Z4990 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2247,(R Z5579 u93 93),Z2247,Z2247⟩,⟨Z3104,Z6095,Z3104,Z3104⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7589 u28 28),(R Z646 u93 93)⟩,⟨Z1746,Z5220,Z1746,Z1746⟩,⟨Z2402,(R Z5682 u109 109),Z2402,Z2402⟩,⟨Z3422,Z6460,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z823 1),(R Z4807 u76 76),Z7795,(R u1 Z823 1)⟩,⟨Z1858,Z5305,Z1858,Z1858⟩,⟨Z2642,(R Z5761 u109 109),Z2642,Z2642⟩,⟨Z3671,Z6767,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3984 u76 76),Z7016,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4924,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2138,(R Z5514 u93 93),Z2138,Z2138⟩,⟨(R (R Z2899 u40 40) u64 64),(R (R Z5862 u63 63) u127 127),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4408 u93 93) u117 117),(R Z7402 u82 82),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5013 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2263,(R Z5600 u109 109),Z2263,Z2263⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6228,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u74 Z691 74),Z4704,Z7630,(R u74 Z691 74)⟩,⟨Z1765,(R Z5239 u109 109),Z1765,Z1765⟩,⟨(R Z2477 u64 64),(R Z5705 u120 120),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3469,(R Z6568 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z956,(R Z4826 u76 76),Z7832,Z956⟩,⟨Z1895,(R Z5429 u93 93),Z1895,Z1895⟩,⟨Z2668,Z5781,Z2668,Z2668⟩,⟨Z3733,Z6791,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4048 u63 63) u76 76) u127 127),Z7193,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1363 u28 28),Z4955,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2189,(R Z5540 u93 93),Z2189,Z2189⟩,⟨(R u121 Z2956 121),Z5968,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z499,Z4516,Z7459,Z499⟩,⟨(R u88 Z1652 88),(R Z5030 u109 109),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2290 u76 76),(R Z5622 u120 120),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u126 Z3306 126),Z6304,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4731 u63 63) u127 127),(R Z7740 u28 28),(R u71 Z739 71)⟩,⟨Z1813,(R Z5265 u120 120),Z1813,Z1813⟩,⟨Z2507,(R Z5726 u109 109),Z2507,Z2507⟩,⟨Z3572,Z6632,Z3572,Z3572⟩⟩,⟨⟨Z1032,(R Z4849 u76 76),Z1032,Z1032⟩,⟨(R u104 Z1961 104),Z5455,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u20 Z2684 20),(R (R Z5801 u63 63) u127 127),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3776,(R Z6840 u28 28),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R Z6846 u28 28),(R u1 Z7 1)⟩,⟨Z1049,(R (R (R Z4858 u63 63) u76 76) u127 127),Z1049,Z1049⟩,⟨Z1968,(R (R Z5463 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2700,Z5809,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4090 u109 109),(R Z7211 u82 82),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1372,Z4960,Z1372,Z1372⟩,⟨Z2202,(R Z5546 u93 93),Z2202,Z2202⟩,⟨(R u121 Z2961 121),(R Z5992 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,Z4548,Z7468,Z519⟩,⟨(R u1 Z1668 1),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2299,(R Z5635 u120 120),Z2299,Z2299⟩,⟨Z3320,Z6328,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z748 71),(R Z4738 u76 76),(R Z7746 u28 28),(R u71 Z748 71)⟩,⟨Z1818,Z5270,Z1818,Z1818⟩,⟨(R u121 Z2541 121),Z5732,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z6660,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3831,Z6870,(R u65 Z27 65)⟩,⟨(R u88 Z1118 88),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u71 Z2021 71),(R (R Z5484 u109 109) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2741,(R (R Z5828 u109 109) u117 117),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z302 7),(R Z4313 u93 93),Z7258,(R u7 Z302 7)⟩,⟨(R u90 Z1424 90),(R (R Z4976 u93 93) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2236,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z2236,Z2236⟩,⟨(R u121 Z3048 121),(R Z6048 u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4614,(R Z7536 u82 82),Z599⟩,⟨Z1724,(R Z5054 u120 120),Z1724,Z1724⟩,⟨(R u62 Z2367 62),Z5665,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,Z6404,Z3373,Z3373⟩⟩,⟨⟨Z788,(R Z4775 u76 76),Z7773,Z788⟩,⟨Z1846,(R Z5290 u109 109),Z1846,Z1846⟩,⟨(R (R Z2608 u82 82) u122 122),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3641,Z6748,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3868,Z6926,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u71 Z1172 71),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),(R (R Z5502 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R (R Z5851 u63 63) u120 120) u127 127),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4367 u63 63) u127 127),Z7324,(R u71 Z331 71)⟩,⟨(R u62 Z1516 62),Z5000,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2252,(R (R Z5584 u93 93) u120 120),Z2252,Z2252⟩,⟨Z3115,Z6184,Z3115,Z3115⟩⟩,⟨⟨Z654,Z4676,(R Z7595 u28 28),Z654⟩,⟨Z1753,(R Z5226 u93 93),Z1753,Z1753⟩,⟨Z2434,Z5693,Z2434,Z2434⟩,⟨Z3430,Z6484,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4815 u76 76) u93 93),Z7806,(R u65 Z853 65)⟩,⟨(R u104 Z1863 104),(R Z5310 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2649,Z5768,Z2649,Z2649⟩,⟨Z3708,Z6775,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4018 u76 76) u109 109),Z7032,(R u20 Z157 20)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z4929 u109 109),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R Z2161 u10 10),(R Z5519 u93 93),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u57 Z2938 57),(R (R Z5868 u63 63) u127 127),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4420 u63 63) u93 93) u127 127),Z7419,(R u65 Z430 65)⟩,⟨Z1609,(R Z5018 u120 120),Z1609,Z1609⟩,⟨Z2268,(R (R Z5607 u63 63) u127 127),Z2268,Z2268⟩,⟨(R u62 Z3193 62),Z6248,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4714 u117 117),(R Z7651 u28 28),(R u7 Z710 7)⟩,⟨Z1790,(R Z5244 u120 120),Z1790,Z1790⟩,⟨Z2486,Z5710,Z2486,Z2486⟩,⟨Z3503,Z6589,Z3503,Z3503⟩⟩,⟨⟨(R Z967 u84 84),(R Z4831 u76 76),Z7851,(R Z967 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5434,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u20 Z2673 20),(R Z5786 u120 120),(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3742,(R Z6808 u28 28),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,Z6850,(R u1 Z15 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4863 u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5469 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R (R Z5813 u63 63) u117 117) u127 127),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z259,Z4116,Z7218,Z259⟩,⟨Z1376,Z4964,Z1376,Z1376⟩,⟨Z2208,(R (R (R Z5550 u63 63) u93 93) u127 127),Z2208,Z2208⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6004,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z541 u76 76),Z4566,Z7477,(R Z541 u76 76)⟩,⟨(R u65 Z1689 65),Z5040,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2316,(R Z5640 u120 120),Z2316,Z2316⟩,⟨Z3325,Z6348,Z3325,Z3325⟩⟩,⟨⟨Z758,(R Z4742 u76 76),(R Z7752 u28 28),Z758⟩,⟨Z1826,Z5275,Z1826,Z1826⟩,⟨(R Z2556 u117 117),Z5736,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3610,Z6692,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,Z6880,(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R (R Z4881 u76 76) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2058 104),Z5488,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u62 Z2777 62),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4328,Z7269,(R u7 Z309 7)⟩,⟨Z1449,Z4980,Z1449,Z1449⟩,⟨Z2240,(R (R Z5569 u93 93) u120 120),Z2240,Z2240⟩,⟨(R Z3069 u127 127),Z6068,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z609,(R Z4632 u109 109),(R Z7562 u82 82),Z609⟩,⟨Z1734,Z5209,Z1734,Z1734⟩,⟨(R u126 Z2388 126),(R (R Z5671 u63 63) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,Z6424,Z3380,Z3380⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R (R Z4781 u76 76) u120 120),Z7780,(R (R Z806 u72 72) u76 76)⟩,⟨(R u104 Z1850 104),(R Z5294 u117 117),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2613,Z5754,Z2613,Z2613⟩,⟨Z3647,(R Z6754 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3876,Z6976,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨(R u121 Z2112 121),(R Z5506 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2837,Z5855,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z336 7),(R Z4388 u93 93),Z7337,(R u7 Z336 7)⟩,⟨Z1558,(R Z5004 u109 109),Z1558,Z1558⟩,⟨Z2256,Z5589,Z2256,Z2256⟩,⟨(R Z3119 u122 122),Z6200,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z676,Z4688,Z7602,Z676⟩,⟨Z1758,(R (R Z5231 u93 93) u117 117),Z1758,Z1758⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5697 u63 63) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3443,(R Z6536 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z4819 u76 76) u93 93),Z7817,(R u20 Z868 20)⟩,⟨Z1873,(R Z5421 u93 93),Z1873,Z1873⟩,⟨Z2661,Z5772,Z2661,Z2661⟩,⟨Z3715,(R Z6783 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z163,(R Z4032 u76 76),(R Z7178 u28 28),Z163⟩,⟨Z1353,(R Z4933 u117 117),Z1353,Z1353⟩,⟨(R u74 Z2169 74),(R Z5527 u93 93),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u57 Z2942 57),(R (R (R Z5872 u63 63) u120 120) u127 127),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4468 u63 63) u127 127),(R Z7446 u28 28),(R u90 (R u74 Z476 74) 90)⟩,⟨(R (R (R Z1632 u24 24) u28 28) u64 64),Z5022,(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R (R Z1632 u24 24) u28 28) u64 64)⟩,⟨Z2273,(R Z5614 u120 120),Z2273,Z2273⟩,⟨(R u126 Z3198 126),Z6268,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4719 u63 63) u117 117) u127 127),Z7683,(R u7 Z719 7)⟩,⟨Z1796,Z5252,Z1796,Z1796⟩,⟨(R u104 Z2491 104),(R (R Z5716 u63 63) u127 127),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3519,Z6600,Z3519,Z3519⟩⟩,⟨⟨(R u20 Z974 20),(R Z4839 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1948 u40 40),(R Z5440 u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2677,(R (R Z5792 u109 109) u117 117),Z2677,Z2677⟩,⟨Z3758,Z6814,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3808,Z6855,(R u65 Z19 65)⟩,⟨Z1082,(R (R (R Z4867 u63 63) u76 76) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z5473 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2722,(R Z5817 u109 109),Z2722,Z2722⟩⟩,⟨⟨Z270,Z4216,(R Z7228 u28 28),Z270⟩,⟨Z1387,(R Z4968 u93 93),Z1387,Z1387⟩,⟨Z2217,(R (R Z5556 u93 93) u120 120),Z2217,Z2217⟩,⟨(R u57 Z3020 57),Z6021,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z551,(R (R Z4587 u63 63) u127 127),(R (R Z7491 u28 28) u82 82),Z551⟩,⟨(R u65 Z1698 65),Z5045,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2351 62),(R (R (R Z5651 u63 63) u120 120) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3337,(R Z6368 u82 82),Z3337,Z3337⟩⟩,⟨⟨Z776,(R Z4746 u76 76),(R Z7763 u28 28),Z776⟩,⟨Z1833,Z5279,Z1833,Z1833⟩,⟨Z2581,Z5741,Z2581,Z2581⟩,⟨Z3615,Z6704,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z6903 u82 82),Z35⟩,⟨(R u7 Z1149 7),(R (R Z4885 u76 76) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R Z5493 u63 63) u127 127),(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,⟨(R u62 Z2786 62),(R (R (R (R Z5836 u63 63) u109 109) u120 120) u127 127),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4338 u109 109),Z7277,(R u7 Z317 7)⟩,⟨Z1461,Z4985,Z1461,Z1461⟩,⟨Z2244,(R Z5575 u93 93),Z2244,Z2244⟩,⟨(R (R Z3094 u28 28) u64 64),Z6079,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z621,(R Z4644 u109 109),Z7576,Z621⟩,⟨Z1741,Z5217,Z1741,Z1741⟩,⟨(R u126 Z2394 126),(R Z5676 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3386,Z6444,Z3386,Z3386⟩⟩,⟨⟨Z811,(R Z4803 u76 76),Z7792,Z811⟩,⟨(R u104 Z1855 104),(R Z5300 u120 120),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2632,(R Z5758 u120 120),Z2632,Z2632⟩,⟨Z3658,Z6762,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R Z6999 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R (R Z4903 u63 63) u76 76) u127 127),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨(R u121 Z2125 121),(R Z5510 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4402 u93 93),Z7367,(R u1 Z405 1)⟩,⟨(R Z1578 u63 63),(R Z5009 u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2260,(R Z5595 u120 120),Z2260,Z2260⟩,⟨Z3124,Z6212,Z3124,Z3124⟩⟩,⟨⟨Z680,(R Z4698 u120 120),Z7614,Z680⟩,⟨Z1762,Z5235,Z1762,Z1762⟩,⟨Z2458,(R (R Z5702 u117 117) u120 120),Z2458,Z2458⟩,⟨Z3454,(R Z6556 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z4823 u76 76) u93 93) u120 120),Z7829,(R u20 Z926 20)⟩,⟨Z1888,(R Z5426 u93 93),Z1888,Z1888⟩,⟨Z2665,Z5777,Z2665,Z2665⟩,⟨Z3727,Z6787,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4042 u76 76),Z7186,(R (R Z191 u76 76) u84 84)⟩,⟨Z1360,(R Z4952 u93 93),Z1360,Z1360⟩,⟨(R u74 Z2177 74),(R Z5537 u93 93),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z2948 57),Z5950,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4510 u63 63) u127 127),(R Z7452 u28 28),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u88 Z1640 88),Z5027,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2280,Z5618,Z2280,Z2280⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6292,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4727 u63 63) u120 120) u127 127),(R Z7737 u28 28),(R u7 Z725 7)⟩,⟨Z1803,Z5261,Z1803,Z1803⟩,⟨(R u104 Z2498 104),Z5723,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3528,Z6619,Z3528,Z3528⟩⟩,⟨⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R Z4843 u76 76),(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨(R u104 Z1953 104),Z5452,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u20 Z2681 20),Z5796,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3763,Z6825,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,Z6861,(R u65 Z23 65)⟩,⟨(R Z1102 u24 24),(R Z4871 u76 76),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5478 u120 120),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2732,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2732,Z2732⟩⟩,⟨⟨(R Z295 u72 72),(R Z4244 u120 120),(R Z7253 u28 28),(R Z295 u72 72)⟩,⟨Z1391,(R Z4972 u93 93),Z1391,Z1391⟩,⟨Z2226,(R (R Z5561 u93 93) u109 109),Z2226,Z2226⟩,⟨(R u57 Z3033 57),Z6035,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4604,(R (R Z7527 u28 28) u82 82),(R (R Z569 u10 10) u28 28)⟩,⟨(R u65 Z1704 65),(R (R Z5050 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2360 62),(R Z5659 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3353,(R Z6388 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z782,(R Z4769 u76 76),(R Z7767 u28 28),Z782⟩,⟨Z1842,(R Z5285 u109 109),Z1842,Z1842⟩,⟨Z2587,Z5745,Z2587,Z2587⟩,⟨Z3619,Z6714,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,Z6919,(R u1 Z41 1)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z4889 u76 76),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2083,Z5497,Z2083,Z2083⟩,⟨(R u62 Z2792 62),(R Z5844 u120 120),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4356 u117 117),Z7298,(R u71 Z327 71)⟩,⟨(R u62 Z1504 62),Z4991,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2248,(R (R (R Z5580 u63 63) u93 93) u127 127),Z2248,Z2248⟩,⟨Z3105,Z6100,Z3105,Z3105⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4662 u120 120),(R Z7590 u28 28),(R (R Z649 u93 93) u109 109)⟩,⟨Z1749,(R (R Z5221 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2412,(R Z5685 u109 109),Z2412,Z2412⟩,⟨Z3424,Z6464,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4810 u76 76) u120 120),Z7796,(R u1 Z825 1)⟩,⟨Z1859,(R (R Z5306 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2643,(R (R Z5764 u109 109) u117 117),Z2643,Z2643⟩,⟨Z3675,(R Z6769 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3996 u76 76) u93 93),Z7023,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4925,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2141,(R Z5515 u93 93),Z2141,Z2141⟩,⟨(R (R Z2900 u24 24) u64 64),(R (R Z5863 u117 117) u120 120),(R (R Z2900 u24 24) u64 64),(R (R Z2900 u24 24) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4412 u93 93) u120 120),(R Z7407 u82 82),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5014,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2264,Z5601,Z2264,Z2264⟩,⟨(R u62 Z3181 62),Z6232,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u74 Z696 74),(R (R Z4706 u63 63) u127 127),Z7631,(R u74 Z696 74)⟩,⟨Z1770,Z5240,Z1770,Z1770⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R (R Z5706 u63 63) u120 120) u127 127),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3470,Z6572,Z3470,Z3470⟩⟩,⟨⟨Z958,(R Z4827 u76 76),Z7838,Z958⟩,⟨Z1897,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1897,Z1897⟩,⟨Z2669,(R (R Z5782 u63 63) u127 127),Z2669,Z2669⟩,⟨Z3735,(R (R Z6796 u28 28) u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4054,Z7194,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1364 u28 28),Z4956,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2194,(R (R (R Z5541 u63 63) u93 93) u127 127),Z2194,Z2194⟩,⟨(R u121 Z2957 121),Z5972,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z503,Z4518,Z7461,Z503⟩,⟨(R Z1655 u94 94),(R Z5031 u109 109),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2291 u76 76),(R (R Z5624 u63 63) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6312 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4732 u63 63) u127 127),(R Z7741 u28 28),(R u71 Z740 71)⟩,⟨Z1814,Z5266,Z1814,Z1814⟩,⟨(R u57 Z2509 57),(R Z5727 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z6640,Z3574,Z3574⟩⟩,⟨⟨Z1041,(R (R Z4851 u76 76) u109 109),Z1041,Z1041⟩,⟨(R u104 Z1962 104),Z5457,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u20 Z2685 20),(R Z5803 u117 117),(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3778,(R Z6841 u28 28),Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35506 ok35506)
