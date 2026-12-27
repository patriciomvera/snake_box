import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s39209 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900805696709787676) (lf 1044923084815204378) (lf 90117)) (node (lf 123705863905425) (lf 8265096191712208519192) (lf 123705863905425) (lf 123705863905425)) (node (lf 127007083520195) (lf 8265006136212335362102) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507057856689) (lf 6051162634893771505672) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7379382255801213173892) (lf 1035927979182309430) (lf 891800691847708704) (lf 7379382255801213173892)) (node (lf 102815948431523) (lf 8265006121918684200988) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132676) (lf 918836585276473402) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3178773) (lf 738667307118788620) (lf 3178773) (lf 3178773))) (node (node (lf 14027202705) (lf 1035945571099918422) (lf 1044931881982099498) (lf 14027202705)) (node (lf 106114751766673) (lf 1008908577555300392) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 8855491103254022799424) (lf 1761367) (lf 1761367)) (node (lf 3408193) (lf 1044942875085275148) (lf 3408193) (lf 3408193))) (node (node (lf 85231410240267290920763402) (lf 981868287690604568) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 7379517379178834346028) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603345245796859940) (lf 8855401042256591503444) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3482023) (lf 1900564) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 109960223064104) (lf 7453250302382673575962) (lf 1597575)) (node (lf 11476967587) (lf 1053925882802765848) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 7822338321638029361206) (lf 110514274869385) (lf 110514274869385)) (node (lf 15168323762) (lf 1044917586049024008) (lf 15168323762) (lf 15168323762))) (node (node (lf 81000834017446539126980612) (lf 1116994971229945914) (lf 6272640672762163413028) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 8486421093999130017820) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62128917192781) (lf 1080966172667314234) (lf 62128917192781) (lf 62128917192781)) (node (lf 3375389) (lf 82472767504396) (lf 3375389) (lf 3375389))) (node (node (lf 46731190542357) (lf 1053965467167572064) (lf 127555698294832) (lf 46731190542357)) (node (lf 12550856883) (lf 954873077803057192) (lf 12550856883) (lf 12550856883)) (node (lf 14698569883) (lf 8486457146985404858440) (lf 14698569883) (lf 14698569883)) (node (lf 3490125) (lf 738675003700232212) (lf 3490125) (lf 3490125))) (node (node (lf 18143888236565) (lf 6863008534118911098904) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 8265006130714777223212) (lf 1597507) (lf 1597507)) (node (lf 132506789404873) (lf 9150593984532266614870) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539321) (lf 87970996813846) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483200005) (lf 128652189450280) (lf 7674737332057157451802) (lf 2483200005)) (node (lf 94569074278532) (lf 1035913683047612444) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 8634058111277509328950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2039992) (lf 828752500516749320) (lf 2039992) (lf 2039992))) (node (node (lf 385041) (lf 1053947875249963072) (lf 909828290805055524) (lf 385041)) (node (lf 1062946280693858444) (lf 1035913683048103964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1008921229187940496) (lf 8265060184905422045248) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3309863) (lf 7231844329804901122060) (lf 3309863) (lf 3309863))) (node (node (lf 118207768879251) (lf 1080990361923141643) (lf 13154844740) (lf 118207768879251)) (node (lf 101717107957927) (lf 963886874261880872) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843419) (lf 9150566955237920948296) (lf 1843419) (lf 1843419)) (node (lf 3473755) (lf 909815090625380372) (lf 3473755) (lf 3473755))) (node (node (lf 1302559) (lf 8264979098121896673304) (lf 1302559) (lf 1302559)) (node (lf 42336097181763) (lf 8486421102795223040044) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772442827) (lf 9150666044325327929434) (lf 15772442827) (lf 15772442827)) (node (lf 702645114081869848) (lf 1044928582104989718) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1237127) (lf 1116987274648551468) (lf 7453232291282698944544) (lf 1237127)) (node (lf 22542605918217) (lf 8264961085922410414108) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920055308) (lf 9150666024534118629430) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3383707) (lf 101164197068808) (lf 3383707) (lf 3383707))) (node (node (lf 5435957261) (lf 1117002667811340360) (lf 1044931881713664038) (lf 5435957261)) (node (lf 35737416622121) (lf 1035922479140667432) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 8265123235300205346880) (lf 14430134419) (lf 14430134419)) (node (lf 3359031) (lf 93467883945996) (lf 3359031) (lf 3359031))) (node (node (lf 1261025489527685128) (lf 7822122132363240767512) (lf 936859778536783934) (lf 1261025489527685128)) (node (lf 136902151184537) (lf 1117012562409111592) (lf 136902151184537) (lf 136902151184537)) (node (lf 123709823778976) (lf 8486457149184428113996) (lf 123709823778976) (lf 123709823778976)) (node (lf 3359079) (lf 11811553300) (lf 3359079) (lf 3359079))) (node (node (lf 53330676293661) (lf 7527172385566955733016) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 9150620983040286703660) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 909801899371872264) (lf 1925351) (lf 1925351)) (node (lf 83572212662296) (lf 1044943975268007958) (lf 83572212662296) (lf 83572212662296))))) (node (node (node (node (lf 286731) (lf 85770967482396) (lf 738675005445144602) (lf 286731)) (node (lf 8264866511433774596240) (lf 9150539907251877609496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1035937878814244998) (lf 8855301946572114755638) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 958563) (lf 76974940848136) (lf 958563) (lf 958563))) (node (node (lf 106507) (lf 1080963975456096310) (lf 7305793446681575456800) (lf 106507)) (node (lf 6862972516324592599178) (lf 8855301932278463594524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 9150539925943575281722) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3211543) (lf 882782497342128140) (lf 3211543) (lf 3211543))) (node (node (lf 1812111379) (lf 1117010364392734806) (lf 909820588183765034) (lf 1812111379)) (node (lf 864788446912544912) (lf 1116994970222805032) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134423) (lf 7896125307828606435400) (lf 14430134423) (lf 14430134423)) (node (lf 3522881) (lf 1044943974596919308) (lf 3522881) (lf 3522881))) (node (node (lf 120407194837147) (lf 1053925882802274328) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581121) (lf 8633895976193365557292) (lf 1581121) (lf 1581121)) (node (lf 13208400238163494748198) (lf 8486511196778003169364) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391859) (lf 6272586621870053474326) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335443) (lf 112159514787880) (lf 96767358402586) (lf 1335443)) (node (lf 12013854883) (lf 8855473066865280729112) (lf 12013854883) (lf 12013854883)) (node (lf 128106595131529) (lf 8633995060882726027318) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121147495) (lf 693629113566707720) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552868493) (lf 918839886160166976) (lf 91270471270436) (lf 112711552868493)) (node (lf 130304007577771) (lf 8043735265026314502172) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553310987325458780586000) (lf 9150639005135377612858) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3522845) (lf 6493947545257412608012) (lf 3522845) (lf 3522845))) (node (node (lf 10182981044251920580612) (lf 1117015862219309152) (lf 107763951239216) (lf 10182981044251920580612)) (node (lf 12550824083) (lf 109957874253864) (lf 12550824083) (lf 12550824083)) (node (lf 15101305051) (lf 8043744296414825070664) (lf 15101305051) (lf 15101305051)) (node (lf 3375445) (lf 882790193923571732) (lf 3375445) (lf 3375445))) (node (node (lf 1279039888305635348) (lf 7822239225953552613400) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97322144410151951708749891) (lf 9150449846254446313516) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 136355549880550) (lf 9150621006130030886998) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391869) (lf 6493992586751244533782) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074084997) (lf 136348770959400) (lf 1044949473094664218) (lf 11074084997)) (node (lf 56628540137507) (lf 7084324429206577840156) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314768067) (lf 8486511180285328752694) (lf 129207314768067) (lf 129207314768067)) (node (lf 1933532) (lf 6272640657369000624136) (lf 1933532) (lf 1933532))) (node (node (lf 1302673) (lf 918844284475113544) (lf 7453376408669798318116) (lf 1302673)) (node (lf 4228259887) (lf 9150620974244193681436) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 8855355995265201438784) (lf 1728595) (lf 1728595)) (node (lf 3522857) (lf 87970325725196) (lf 3522857) (lf 3522857))) (node (node (lf 118209782210711) (lf 1080992562489983082) (lf 127556637884486) (lf 118209782210711)) (node (lf 828762948696850582) (lf 1053958868151468072) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1794207) (lf 8855446071655795523656) (lf 1794207) (lf 1794207)) (node (lf 3408225) (lf 765702099425329172) (lf 3408225) (lf 3408225))) (node (node (lf 2080595991) (lf 8855274908481676066840) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 9150539918246993887276) (lf 46734412161093) (lf 46734412161093)) (node (lf 1062978719843958954) (lf 1117015860944076896) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 819738704125280280) (lf 1044931880639922198) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 22541666164741) (lf 864791193341919286) (lf 828755800662294560) (lf 22541666164741)) (node (lf 1333088032240467976) (lf 9150404801462079504412) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912724082829) (lf 9150449853951027707962) (lf 114912724082829) (lf 114912724082829)) (node (lf 3260681) (lf 909801896486092808) (lf 3260681) (lf 3260681))) (node (node (lf 3288604689) (lf 1035940071326973963) (lf 107763280150566) (lf 3288604689)) (node (lf 62126769446957) (lf 900819985864507432) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 1008911876358930496) (lf 1744981) (lf 1744981)) (node (lf 3359035) (lf 7453277316283856453644) (lf 3359035) (lf 3359035))) (node (node (lf 101715094462601) (lf 8486204919017992585240) (lf 1900606) (lf 101715094462601)) (node (lf 32439015923739) (lf 1080987063388209192) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778806339) (lf 9150566957436944203852) (lf 6778806339) (lf 6778806339)) (node (lf 3506535) (lf 111055640969236) (lf 3506535) (lf 3506535))) (node (node (lf 87046201075363972919787536) (lf 900803495069286424) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 954873085387358340) (lf 7084387493895012302902) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1974385) (lf 747685506925772832) (lf 1974385) (lf 1974385)) (node (lf 1080947482513244184) (lf 114359276273686) (lf 1080947482513244184) (lf 1080947482513244184))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949681536499740) (lf 828753601236353050) (lf 77978150488493595035746308)) (node (lf 8265006124671490523280) (lf 9150548914451132366872) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1646665) (lf 7896107283534492270646) (lf 1646665) (lf 1646665)) (node (lf 974899) (lf 101164196724744) (lf 974899) (lf 974899))) (node (node (lf 1155211) (lf 900822189384204346) (lf 7453376406470775062560) (lf 1155211)) (node (lf 8633913991695749628042) (lf 7896107269240841109532) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 8265123232001670463546) (lf 5302214727) (lf 5302214727)) (node (lf 3326231) (lf 9395404812) (lf 3326231) (lf 3326231))) (node (node (lf 10403111059) (lf 1035947767908483083) (lf 7674737340853250474026) (lf 10403111059)) (node (lf 1080969475564880016) (lf 981890277923356712) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 190221619183690) (lf 8486421118188385828936) (lf 190221619183690) (lf 190221619183690)) (node (lf 3162439) (lf 15570403340) (lf 3162439) (lf 3162439))) (node (node (lf 102815008776339) (lf 6862963498122637312024) (lf 102815008776339) (lf 102815008776339)) (node (lf 1441187619047604256) (lf 7379535393577343860780) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15638257831) (lf 1053958868151599188) (lf 15638257831) (lf 15638257831)) (node (lf 3539315) (lf 7305604289999667413014) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1089541) (lf 119856096297000) (lf 12349292570) (lf 1089541)) (node (lf 8338730055520019054755) (lf 9150666008041444212760) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8560226109437932765320) (lf 8486457137089800208438) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798647) (lf 6125039683181291503624) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552966797) (lf 981890280943468608) (lf 7453250307880231714852) (lf 112711552966797)) (node (lf 97318390243469) (lf 8855401011470265925660) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 7896107289032050409536) (lf 132506252353741) (lf 132506252353741)) (node (lf 3277089) (lf 7305604284502109274124) (lf 3277089) (lf 3277089))) (node (node (lf 30238247673875) (lf 128652189450340) (lf 111062486171696) (lf 30238247673875)) (node (lf 12349489316) (lf 1117002666804314152) (lf 12349489316) (lf 12349489316)) (node (lf 15101305045) (lf 8634040106774604464200) (lf 15101305045) (lf 15101305045)) (node (lf 3490133) (lf 10334978068) (lf 3490133) (lf 3490133))) (node (node (lf 121506840682651) (lf 8486322012608304431128) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235326147) (lf 8043681230626878980140) (lf 15235326147) (lf 15235326147)) (node (lf 136355549880520) (lf 8855446081551400173658) (lf 136355549880520) (lf 136355549880520)) (node (lf 3506557) (lf 6272640665065582018582) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221798021) (lf 864785695515344940) (lf 6493992592248802672672) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 774704904525938716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173196812426) (lf 1053942375477182518) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 3227907) (lf 91268592222216) (lf 3227907) (lf 3227907))) (node (node (lf 1302663) (lf 109957874253831) (lf 15570599972) (lf 1302663)) (node (lf 11879702699) (lf 837764092583575592) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 8486457142587358347328) (lf 6107619411) (lf 6107619411)) (node (lf 3260715) (lf 90169349013516) (lf 3260715) (lf 3260715))) (node (node (lf 7896026205551489900678) (lf 1117024658043895920) (lf 127557308973136) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 117654455762984) (lf 12416639129) (lf 12416639129)) (node (lf 23623114832) (lf 1080973869248708680) (lf 23623114832) (lf 23623114832)) (node (lf 3514795) (lf 882796790993436692) (lf 3514795) (lf 3514795))) (node (node (lf 10805829783) (lf 7822284261949826400280) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021381) (lf 9150566939844758159404) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175177933) (lf 9150666047623862812768) (lf 16175177933) (lf 16175177933)) (node (lf 864774700399067160) (lf 127555698081814) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 79791760533807327459983364) (lf 954863185621057590) (lf 7305703374689027883040) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 837755299309240348) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 8043681238323460374586) (lf 130305886871693) (lf 130305886871693)) (node (lf 3244301) (lf 108860778528776) (lf 3244301) (lf 3244301))) (node (node (lf 10805715085) (lf 1008922874092453972) (lf 1044943976341749798) (lf 10805715085)) (node (lf 62126769446929) (lf 1008906378532012072) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544308434414017740820) (lf 9150593972437638709312) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3506491) (lf 909828289194442764) (lf 3506491) (lf 3506491))) (node (node (lf 101165338640520) (lf 774702701744554008) (lf 114362363281476) (lf 101165338640520)) (node (lf 102816351084699) (lf 136347495727144) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007363) (lf 1035940071327170636) (lf 15504007363) (lf 15504007363)) (node (lf 3441003) (lf 13153894420) (lf 3441003) (lf 3441003))) (node (node (lf 106113677910169) (lf 9150485864056349065240) (lf 106113677910169) (lf 106113677910169)) (node (lf 56629748359235) (lf 8264979114614571089974) (lf 56629748359235) (lf 56629748359235)) (node (lf 202317723467824) (lf 101166881873968) (lf 202317723467824) (lf 202317723467824)) (node (lf 85771235426332) (lf 6272613645666841002010) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 1335429) (lf 100064618266664) (lf 91269800181786) (lf 1335429)) (node (lf 2886000675) (lf 8634085116382599184408) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 8486403093894271664182) (lf 44535120437257) (lf 44535120437257)) (node (lf 13651122103079349665842) (lf 5682272789415183171592) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1155085) (lf 1008908580441292858) (lf 7674755349754201849888) (lf 1155085)) (node (lf 24741897609229) (lf 8486403079600620503068) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 8634085135074296856634) (lf 62128917192783) (lf 62128917192783)) (node (lf 3195163) (lf 6124994649384040972300) (lf 3195163) (lf 3195163))) (node (node (lf 14161240211) (lf 1117012563684425818) (lf 1044946175633473578) (lf 14161240211)) (node (lf 1499315) (lf 1053947873035026472) (lf 1499315) (lf 1499315)) (node (lf 14832853203) (lf 7896161336625625464904) (lf 14832853203) (lf 14832853203)) (node (lf 3408201) (lf 101165136265236) (lf 3408201) (lf 3408201))) (node (node (lf 8043618172539944263818) (lf 774702705502683160) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953518256) (lf 7379562415175108132908) (lf 12953518256) (lf 12953518256)) (node (lf 127008828350631) (lf 9150639019429028773972) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424633) (lf 1044919786011836438) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630585349) (lf 9328951336) (lf 10335272986) (lf 4630585349)) (node (lf 55528088969221) (lf 918820090991149084) (lf 55528088969221) (lf 55528088969221)) (node (lf 1663051) (lf 8486466144289054965814) (lf 1663051) (lf 1663051)) (node (lf 206716307161204) (lf 87970057289736) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7527046286980976582794) (lf 105562176782400) (lf 792723698531827748) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 8486511165991677591580) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085524113) (lf 8486403099391829803072) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162407) (lf 6051252709085342334988) (lf 3162407) (lf 3162407))) (node (node (lf 47832447000599) (lf 136348770959460) (lf 1507390) (lf 47832447000599)) (node (lf 34638307581975) (lf 112156897542184) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 981894676641169480) (lf 14832803997) (lf 14832803997)) (node (lf 3490135) (lf 101165807435796) (lf 3490135) (lf 3490135))) (node (node (lf 120957017759898) (lf 7379535382582227583000) (lf 120957017759898) (lf 120957017759898)) (node (lf 14161633475) (lf 8633977040986658373676) (lf 14161633475) (lf 14161633475)) (node (lf 199018785882154) (lf 1080983764853358682) (lf 199018785882154) (lf 199018785882154)) (node (lf 85770966892555) (lf 1044926383081701398) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 188423) (lf 963864887317676076) (lf 6494001599448057430048) (lf 188423)) (node (lf 1035927981061849222) (lf 9150359765465805717532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 8855473083357955145782) (lf 42336231399437) (lf 42336231399437)) (node (lf 3449251) (lf 93467615510536) (lf 3449251) (lf 3449251))) (node (node (lf 1187857) (lf 1035937874518523976) (lf 828759099599880230) (lf 1187857)) (node (lf 1433771) (lf 954857684640038952) (lf 1433771) (lf 1433771)) (node (lf 14295916739) (lf 8486466149786613104704) (lf 14295916739) (lf 14295916739)) (node (lf 3522861) (lf 7453232280287582666764) (lf 3522861) (lf 3522861))) (node (node (lf 13745439023113) (lf 6715317487938654404632) (lf 127556502716478) (lf 13745439023113)) (node (lf 136901614297241) (lf 1117010363385823272) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305041) (lf 9150620998433449492552) (lf 15101305041) (lf 15101305041)) (node (lf 3424613) (lf 792726996127137812) (lf 3424613) (lf 3424613))) (node (node (lf 1302679) (lf 8486367048604578218008) (lf 1302679) (lf 1302679)) (node (lf 117111747289283) (lf 1035922479141126188) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175161575) (lf 1117024657037197412) (lf 16175161575) (lf 16175161575)) (node (lf 963853892201398296) (lf 107762206408726) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 110510650499205) (lf 1008906381418037302) (lf 101165807681568) (lf 110510650499205)) (node (lf 90068884532267570048622602) (lf 7527136358968959959068) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301325) (lf 8633977048683239768122) (lf 121510062301325) (lf 121510062301325)) (node (lf 3244303) (lf 114358336749576) (lf 3244303) (lf 3244303))) (node (node (lf 11879456905) (lf 1117009264881107028) (lf 15570616358) (lf 11879456905)) (node (lf 91882494649641645491159056) (lf 1116992771199516712) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14765695186) (lf 1116998268758032448) (lf 14765695186) (lf 14765695186)) (node (lf 3277119) (lf 9395748876) (lf 3277119) (lf 3277119))) (node (node (lf 32437673631771) (lf 900803493189976088) (lf 1044949476047454278) (lf 32437673631771)) (node (lf 102816283967642) (lf 1080992560946429992) (lf 102816283967642) (lf 102816283967642)) (node (lf 1053968771877191842) (lf 9150621000632472748108) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3375473) (lf 936859778536783892) (lf 3375473) (lf 3375473))) (node (node (lf 106113677893777) (lf 8486421091800106762264) (lf 106113677893777) (lf 106113677893777)) (node (lf 47834057990211) (lf 9150422830154240180278) (lf 47834057990211) (lf 47834057990211)) (node (lf 16175145169) (lf 1900661) (lf 16175145169) (lf 16175145169)) (node (lf 837755301658050588) (lf 7305631313796454940698) (lf 837755301658050588) (lf 837755301658050588)))))) (node (node (node (node (node (lf 155653) (lf 918820094950866972) (lf 6125057707475405668378) (lf 155653)) (node (lf 123708011454617) (lf 954846690597830680) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023060679) (lf 864791190724673590) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057660081) (lf 6272523563778688778248) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 900799099506311300) (lf 1053942377423388726) (lf 909815090625626144) (lf 900799099506311300)) (node (lf 129205167038635) (lf 864776897073512476) (lf 129205167038635) (lf 129205167038635)) (node (lf 8117504253868195217548) (lf 8855355991966666555450) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3195157) (lf 747674506507747340) (lf 3195157) (lf 3195157))) (node (node (lf 7674638256168252833928) (lf 1053959969609433174) (lf 909828291207708714) (lf 7674638256168252833928)) (node (lf 132504104607917) (lf 102261292744744) (lf 132504104607917) (lf 132504104607917)) (node (lf 1540295949585891398) (lf 9150639008433912496192) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3440961) (lf 7453376395475658784780) (lf 3440961) (lf 3440961))) (node (node (lf 85232590831888008332066826) (lf 1008889885857480728) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935505438) (lf 7527091331768779194412) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1892455) (lf 9150548947436481200212) (lf 1892455) (lf 1892455)) (node (lf 3506545) (lf 5903651740395191353366) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1204363) (lf 112155286634503) (lf 93468823470106) (lf 1204363)) (node (lf 12013838499) (lf 1080947480969642008) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147913) (lf 8265060179407863906358) (lf 128106595147913) (lf 128106595147913)) (node (lf 991349) (lf 5903651732698609958920) (lf 991349) (lf 991349))) (node (node (lf 81000834017453136398098442) (lf 1116994971498381370) (lf 828753601907441700) (lf 81000834017453136398098442)) (node (lf 1351106279510409228) (lf 8855355975473992138780) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192777) (lf 1116994970223149114) (lf 62128917192777) (lf 62128917192777)) (node (lf 3440925) (lf 6051225687487578062860) (lf 3440925) (lf 3440925))) (node (node (lf 46730922074117) (lf 1053965467436007520) (lf 891809487940730928) (lf 46730922074117)) (node (lf 12282388643) (lf 963880277192015912) (lf 12282388643) (lf 12282388643)) (node (lf 14698504347) (lf 8634031099575349706824) (lf 14698504347) (lf 14698504347)) (node (lf 3539277) (lf 747682203089190932) (lf 3539277) (lf 3539277))) (node (node (lf 18143888236557) (lf 7084369463003828371480) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 864785693166534700) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915977) (lf 1080981565830103126) (lf 136904835915977) (lf 136904835915977)) (node (lf 3187075) (lf 1044923084546768918) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 131950455947304) (lf 7674755346455666966554) (lf 4630683653)) (node (lf 30239321546787) (lf 1080949679992406044) (lf 30239321546787) (lf 30239321546787)) (node (lf 120410282221763) (lf 8855419040162426601526) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712007864) (lf 7453223270889304653832) (lf 16712007864) (lf 16712007864))) (node (node (lf 81605370723245044590002182) (lf 1080969472745799744) (lf 127555698196516) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 1080949679992897564) (lf 1433647) (lf 1433647)) (node (lf 1080978823225868432) (lf 918839883811356736) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3408169) (lf 7305631306099873546252) (lf 3408169) (lf 3408169))) (node (node (lf 100615985488019) (lf 1080990363735162982) (lf 127556503666756) (lf 100615985488019)) (node (lf 101717107859607) (lf 981901273039798312) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843415) (lf 1008916274405441608) (lf 1843415) (lf 1843415)) (node (lf 3490139) (lf 936836688792256532) (lf 3490139) (lf 3490139))) (node (node (lf 2214846491) (lf 837753100285984792) (lf 2214846491) (lf 2214846491)) (node (lf 46734143692867) (lf 9150503889449974857772) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772442795) (lf 1035951066443448416) (lf 15772442795) (lf 15772442795)) (node (lf 83571943735320) (lf 7305703369191469744150) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 1368199) (lf 1116987274916986924) (lf 7674593220167616217120) (lf 1368199)) (node (lf 26940786663433) (lf 819740900799725596) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 7379562422871689527354) (lf 114912724082885) (lf 114912724082885)) (node (lf 3178761) (lf 909828288926007304) (lf 3178761) (lf 3178761))) (node (node (lf 2214731785) (lf 1117002668079775816) (lf 909828290939273254) (lf 2214731785)) (node (lf 62125695688745) (lf 1053936877918584872) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569923) (lf 8486484164185122619456) (lf 14698569923) (lf 14698569923)) (node (lf 3408183) (lf 1044928581433901068) (lf 3408183) (lf 3408183))) (node (node (lf 1261025489527668744) (lf 7895909108658213191704) (lf 13556596798) (lf 1261025489527668744)) (node (lf 1116998273120780440) (lf 123152013983784) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1859683) (lf 9150539935839179931724) (lf 1859683) (lf 1859683)) (node (lf 3408231) (lf 127555160375316) (lf 3408231) (lf 3408231))) (node (node (lf 53330676293657) (lf 7822320290746845429784) (lf 53330676293657) (lf 53330676293657)) (node (lf 954875284611965122) (lf 8855491092258906521644) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1925295) (lf 127552745021452) (lf 1925295) (lf 1925295)) (node (lf 1035911486239457304) (lf 7674755344256643710998) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 548875) (lf 85771235917852) (lf 7453223280784909303834) (lf 548875)) (node (lf 8265006124671624773784) (lf 8265105198911463276568) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8486466154191170060422) (lf 9150449851752004452406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 958547) (lf 1044912088490803208) (lf 958547) (lf 958547))) (node (node (lf 221195) (lf 1116992772206690358) (lf 7674728328156437577760) (lf 221195)) (node (lf 8633859947400709554314) (lf 9150449837458353291292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 8265105217603160948794) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3227927) (lf 891789696731086860) (lf 3227927) (lf 3227927))) (node (node (lf 1812127763) (lf 1117010364661170262) (lf 7453367404769078444074) (lf 1812127763)) (node (lf 1080969475564880044) (lf 900825483422728232) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430036119) (lf 8043699260418551283784) (lf 14430036119) (lf 14430036119)) (node (lf 3547567) (lf 7674755338759085572108) (lf 3547567) (lf 3547567))) (node (node (lf 102814874558611) (lf 1080947480969150488) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 8855256905078282829868) (lf 35738356162593) (lf 35738356162593)) (node (lf 15638257891) (lf 8634085149367948017748) (lf 15638257891) (lf 15638257891)) (node (lf 3424627) (lf 6493947550754970746902) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597587) (lf 116557292929064) (lf 1044931880908357658) (lf 1597587)) (node (lf 15235080355) (lf 9150620972045170425880) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035209) (lf 8855355989767643299894) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121147479) (lf 7453178234893030866952) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049477) (lf 918839886428602432) (lf 1044926384021225508) (lf 95118293049477)) (node (lf 95119232770189) (lf 8855392004271011168284) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 9150666026733141884986) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178785) (lf 828747003226963980) (lf 3178785) (lf 3178785))) (node (node (lf 10182981046450943836164) (lf 126452897726564) (lf 7674737344151785357360) (lf 10182981046450943836164)) (node (lf 12416606373) (lf 1035937872303685672) (lf 12416606373) (lf 12416606373)) (node (lf 14832853205) (lf 8265105225299742343240) (lf 14832853205) (lf 14832853205)) (node (lf 3391829) (lf 891797393312530452) (lf 3391829) (lf 3391829))) (node (node (lf 1279039888305635340) (lf 7896026202248525037592) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 7527172396562072010796) (lf 13356277955) (lf 13356277955)) (node (lf 131957033582792) (lf 8855491115348650704982) (lf 131957033582792) (lf 131957033582792)) (node (lf 3416479) (lf 7453223278585886048278) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 819749699241558060) (lf 15570518042) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 7379472334386467536924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981896882577490058) (lf 8855446061760190873654) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3162371) (lf 828753600028393480) (lf 3162371) (lf 3162371))) (node (node (lf 1433745) (lf 954873081494143048) (lf 7674737337554715590692) (lf 1433745)) (node (lf 3154468903) (lf 9150638988642703196188) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 9150503900445091135552) (lf 5839167571) (lf 5839167571)) (node (lf 3162411) (lf 6272631652368769122316) (lf 3162411) (lf 3162411))) (node (node (lf 6715326495144419672198) (lf 1080992562758418538) (lf 936859785516154954) (lf 6715326495144419672198)) (node (lf 101167352037526) (lf 1080980466318344232) (lf 101167352037526) (lf 101167352037526)) (node (lf 1761439) (lf 9150593976835685220424) (lf 1761439) (lf 1761439)) (node (lf 3440993) (lf 792723697592205332) (lf 3440993) (lf 3440993))) (node (node (lf 4228112411) (lf 9150422813661565763608) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 8855401020266358947884) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177963) (lf 8855473106447699329120) (lf 16175177963) (lf 16175177963)) (node (lf 819738704393715736) (lf 101165136592918) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 22541666230281) (lf 900819990092513334) (lf 7305676353091263610912) (lf 22541666230281)) (node (lf 1333091880732508168) (lf 7084387479601361141788) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 121509793849541) (lf 7527172404258653405242) (lf 121509793849541) (lf 121509793849541)) (node (lf 3293449) (lf 9127313416) (lf 3293449) (lf 3293449))) (node (node (lf 5436088337) (lf 1053954472319729740) (lf 1044942876830105638) (lf 5436088337)) (node (lf 35737416572945) (lf 918834384642424872) (lf 35737416572945) (lf 35737416572945)) (node (lf 46734814781461) (lf 8486511185782886891584) (lf 46734814781461) (lf 46734814781461)) (node (lf 3391803) (lf 96766418878476) (lf 3391803) (lf 3391803))) (node (node (lf 101715631349897) (lf 8633778871607937433624) (lf 108864805060676) (lf 101715631349897)) (node (lf 1414164371814629418) (lf 1117015860944044072) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181492323) (lf 8486511192379956658252) (lf 7181492323) (lf 7181492323)) (node (lf 3539303) (lf 507924) (lf 3539303) (lf 3539303))) (node (node (lf 88521357631641) (lf 8486403077401597247512) (lf 88521357631641) (lf 88521357631641)) (node (lf 954875284410613892) (lf 7379535399074901999670) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 24696987728) (lf 101165808132128) (lf 24696987728) (lf 24696987728)) (node (lf 1116976279532273688) (lf 15570485270) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 1106053) (lf 1080949681804935196) (lf 7231871359099246788634) (lf 1106053)) (node (lf 1335331) (lf 9150566928849641881624) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 8043681236124437119030) (lf 44535120453701) (lf 44535120453701)) (node (lf 811091) (lf 909801896485748744) (lf 811091) (lf 811091))) (node (node (lf 1269899) (lf 918836587893719098) (lf 7674737335355692335136) (lf 1269899)) (node (lf 1417261) (lf 8043681221830785957916) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 9150566947541339553850) (lf 1712209) (lf 1712209)) (node (lf 3490073) (lf 5682272791614206427148) (lf 3490073) (lf 3490073))) (node (node (lf 12013723795) (lf 1035947770391609434) (lf 108863060230186) (lf 12013723795)) (node (lf 1080969475564863632) (lf 1008911876090232872) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 190221619183642) (lf 8633995070778330677320) (lf 190221619183642) (lf 190221619183642)) (node (lf 3227975) (lf 693636807732150292) (lf 3227975) (lf 3227975))) (node (node (lf 120409073868947) (lf 7084324427007554584600) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441187619047604256) (lf 8264979109117012951084) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608413863) (lf 1117009263874310228) (lf 128108608413863) (lf 128108608413863)) (node (lf 3252619) (lf 7453178242589612261398) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 123154362794024) (lf 127555698114586) (lf 872488965)) (node (lf 1351717) (lf 774704900767809564) (lf 1351717) (lf 1351717)) (node (lf 1044945627757707400) (lf 8634031089679745056822) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986667575) (lf 6493974564656153624584) (lf 7986667575) (lf 7986667575))) (node (node (lf 6346382602072256233604) (lf 981890281211904064) (lf 93469494558756) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 9150548916650155622428) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 8043681241621995257920) (lf 123709085556881) (lf 123709085556881)) (node (lf 3359011) (lf 7453178237092054122508) (lf 3359011) (lf 3359011))) (node (node (lf 47830433718291) (lf 131950455947364) (lf 114361021104176) (lf 47830433718291)) (node (lf 1458340) (lf 954875276826345512) (lf 1458340) (lf 1458340)) (node (lf 15101305037) (lf 8855401035659521736776) (lf 15101305037) (lf 15101305037)) (node (lf 3539285) (lf 738678302235164692) (lf 3539285) (lf 3539285))) (node (node (lf 121506572230797) (lf 8633895965198249279512) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 8265042159511796252716) (lf 13624729795) (lf 13624729795)) (node (lf 1925227) (lf 9150593986731289870426) (lf 1925227) (lf 1925227)) (node (lf 3539325) (lf 6494001593950499291158) (lf 3539325) (lf 3539325)))) (node (node (node (lf 882795696314450053) (lf 864785695783780396) (lf 7305649331493499338784) (lf 882795696314450053)) (node (lf 127005875298467) (lf 8486276978811053899804) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1080963973644058678) (lf 1679437) (lf 1679437)) (node (lf 3260675) (lf 1044926382142177288) (lf 3260675) (lf 3260675))) (node (node (lf 1433735) (lf 109960223293512) (lf 6494019617145101828134) (lf 1433735)) (node (lf 11879702695) (lf 864785690750451752) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 8634031095177303195712) (lf 6107586627) (lf 6107586627)) (node (lf 3309867) (lf 1044925282898968588) (lf 3309867) (lf 3309867))) (node (node (lf 7896026205551422750854) (lf 1117024658312331376) (lf 1900728) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 1035945568885194792) (lf 16711622839) (lf 16711622839)) (node (lf 23623114784) (lf 1117002666804543560) (lf 23623114784) (lf 23623114784)) (node (lf 3539297) (lf 909818389160312852) (lf 3539297) (lf 3539297))) (node (node (lf 1319071) (lf 7896071238244798824472) (lf 1319071) (lf 1319071)) (node (lf 97926090784102505085681668) (lf 8486511174787770613804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175177901) (lf 1080990361923141732) (lf 16175177901) (lf 16175177901)) (node (lf 900803497418096664) (lf 909809593067487254) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 79791760605864921497911300) (lf 963870384875814966) (lf 7453277327278972731424) (lf 79791760605864921497911300)) (node (lf 58827831861283) (lf 8855274910680699322396) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510062301381) (lf 8265042167208377647162) (lf 121510062301381) (lf 121510062301381)) (node (lf 3293453) (lf 1044943974328483848) (lf 3293453) (lf 3293453))) (node (node (lf 11879456909) (lf 1035944471588290644) (lf 111061815083046) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 100062269456424) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531287650685190164) (lf 1035933474257403968) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3522875) (lf 936849886958714892) (lf 3522875) (lf 3522875))) (node (node (lf 828750302635278472) (lf 819738698689347608) (lf 1044949475913236548) (lf 828750302635278472)) (node (lf 12550815914) (lf 1053968763756265512) (lf 12550815914) (lf 12550815914)) (node (lf 15504007331) (lf 1080976068271964236) (lf 15504007331) (lf 15504007331)) (node (lf 3457387) (lf 127556502716436) (lf 3457387) (lf 3457387))) (node (node (lf 88521223381137) (lf 7822338305145354944536) (lf 88521223381137) (lf 88521223381137)) (node (lf 47834058006599) (lf 837769592960401462) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177961) (lf 936845487368699952) (lf 16175177961) (lf 16175177961)) (node (lf 774704906874748956) (lf 828750302701420570) (lf 774704906874748956) (lf 774704906874748956))))) (node (node (node (node (lf 1597573) (lf 100064886702120) (lf 1044926383350136858) (lf 1597573)) (node (lf 6644097059) (lf 8855446045267516456984) (lf 6644097059) (lf 6644097059)) (node (lf 1477224663142137864) (lf 8633977046484216512566) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1859795) (lf 828744803935240200) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 102263910334522) (lf 111061412429856) (lf 42334217805837)) (node (lf 26941055082509) (lf 8633977032190565351452) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 8855446063959214129210) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244315) (lf 6272568601973985820684) (lf 3244315) (lf 3244315))) (node (node (lf 945853788618670227) (lf 123154362826848) (lf 15570649130) (lf 945853788618670227)) (node (lf 1532083) (lf 1080969471201902632) (lf 1532083) (lf 1532083)) (node (lf 14832853195) (lf 8043735289215570313288) (lf 14832853195) (lf 14832853195)) (node (lf 3244363) (lf 909809593067159572) (lf 3244363) (lf 3244363))) (node (node (lf 8043618171440365453450) (lf 8486276976612030644248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953518240) (lf 7527136367765052981292) (lf 12953518240) (lf 12953518240)) (node (lf 15503777959) (lf 9150666041026793046100) (lf 15503777959) (lf 15503777959)) (node (lf 3449251) (lf 828750302432985110) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 126452897726504) (lf 7305793443383040573466) (lf 1409392645)) (node (lf 10773096719422698307588) (lf 954848888546983964) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 58829979623499) (lf 8634040096878999814198) (lf 58829979623499) (lf 58829979623499)) (node (lf 25233924212) (lf 1044923083607244808) (lf 25233924212) (lf 25233924212))) (node (node (lf 7527046286980775231620) (lf 1035933476472012864) (lf 96768029491236) (lf 7527046286980775231620)) (node (lf 1062946280693907620) (lf 8634085118581622439964) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178546321) (lf 8633977051981774651456) (lf 132505178546321) (lf 132505178546321)) (node (lf 3211559) (lf 6125039685380314759180) (lf 3211559) (lf 3211559))) (node (node (lf 84022336846697872777953286) (lf 1053968765702455398) (lf 15570763838) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 1035940071326973992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832738461) (lf 8486484168583169130568) (lf 14832738461) (lf 14832738461)) (node (lf 3359067) (lf 87965091233812) (lf 3359067) (lf 3359067))) (node (node (lf 990879889489084556) (lf 7527109335172172431384) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235375299) (lf 8855337969871575646252) (lf 15235375299) (lf 15235375299)) (node (lf 1630361895557480490) (lf 1117012562409193562) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 100064618266635) (lf 6494019608349008805910) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 319495) (lf 94567060504620) (lf 828753601639006240) (lf 319495)) (node (lf 1035927981531652230) (lf 7084369465202851627036) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 9150620988537844842550) (lf 44535388872717) (lf 44535388872717)) (node (lf 3482023) (lf 828759097586614280) (lf 3482023) (lf 3482023))) (node (node (lf 1140957193) (lf 1053952273028038728) (lf 7305703377987562766374) (lf 1140957193)) (node (lf 1433767) (lf 963864884028997672) (lf 1433767) (lf 1433767)) (node (lf 14295916691) (lf 8634040102376557953088) (lf 14295916691) (lf 14295916691)) (node (lf 3178801) (lf 91268860657676) (lf 3178801) (lf 3178801))) (node (node (lf 18143619768329) (lf 7084252369413516525592) (lf 909835981346619454) (lf 18143619768329)) (node (lf 12953526425) (lf 1008926169741606952) (lf 12953526425) (lf 12953526425)) (node (lf 15101304993) (lf 8855491107652069310536) (lf 15101304993) (lf 15101304993)) (node (lf 3457381) (lf 909820588183601172) (lf 3457381) (lf 3457381))) (node (node (lf 1318945) (lf 8633941001194523066392) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 1080958476085919788) (lf 117111747322053) (lf 117111747322053)) (node (lf 1974507) (lf 9150639029324633423974) (lf 1974507) (lf 1974507)) (node (lf 981868290710913048) (lf 7453376400973216923670) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 110511187370117) (lf 100064618643510) (lf 891813892027105312) (lf 110511187370117)) (node (lf 90068884532267569981440010) (lf 7822284264148849655836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323533) (lf 8855337977568157040698) (lf 130306155323533) (lf 130306155323533)) (node (lf 3260687) (lf 1044949471886704648) (lf 3260687) (lf 3260687))) (node (node (lf 14026940553) (lf 1117009265149542484) (lf 828759099868315690) (lf 14026940553)) (node (lf 106114751783085) (lf 864793387331960872) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295908548) (lf 8634112159970596012096) (lf 14295908548) (lf 14295908548)) (node (lf 3309887) (lf 7305793435686459179020) (lf 3309887) (lf 3309887))) (node (node (lf 50031738724379) (lf 918817891967893528) (lf 15570878534) (lf 50031738724379)) (node (lf 102816283967642) (lf 1117021358502264872) (lf 102816283967642) (lf 102816283967642)) (node (lf 1603345245797105732) (lf 8855491109851092566092) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3408241) (lf 13556596756) (lf 3408241) (lf 3408241))) (node (node (lf 123705863938193) (lf 8633995044390051610648) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630151012419) (lf 7379562420672666271798) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175145137) (lf 630578715964833800) (lf 16175145137) (lf 16175145137)) (node (lf 837755301926486044) (lf 7453205266386399789082) (lf 837755301926486044) (lf 837755301926486044)))))) (node (node (node (node (node (lf 286725) (lf 954848891969896476) (lf 6272631660065350516762) (lf 286725)) (node (lf 123708011454609) (lf 8486457120597125791768) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023044291) (lf 8486367065097252634678) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789224625) (lf 6493884492663606050824) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 900803497552822404) (lf 1053942377691824182) (lf 10737926176) (lf 900803497552822404)) (node (lf 129205167055019) (lf 8486367050803601473564) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707800064226900869260) (lf 9150503897146556252218) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3227925) (lf 765688905285664780) (lf 3227925) (lf 3227925))) (node (node (lf 1204243) (lf 1080981567373705302) (lf 12349423658) (lf 1204243)) (node (lf 132503030833297) (lf 1035930175722176552) (lf 132503030833297) (lf 132503030833297)) (node (lf 1540295949585891350) (lf 9150666030031676768320) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3473729) (lf 7674737324360576057356) (lf 3473729) (lf 3473729))) (node (node (lf 85232590957989897477251082) (lf 83569594925080) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732417495893667069982) (lf 8264961094718503436332) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1612353544697692230) (lf 9150566961834990714964) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3539313) (lf 6051225692985136201750) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1335435) (lf 112159246352424) (lf 1044928582373425178) (lf 1335435)) (node (lf 15235063971) (lf 1116976278525476888) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035269) (lf 918834386253217846) (lf 128107132035269) (lf 128107132035269)) (node (lf 958565) (lf 6272586614173472079880) (lf 958565) (lf 958565))) (node (node (lf 95118293082253) (lf 900825487650652224) (lf 7305658340891777351716) (lf 95118293082253)) (node (lf 97318390292645) (lf 9150503880653881835548) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750363153) (lf 8855473085556978401338) (lf 53331750363153) (lf 53331750363153)) (node (lf 3473693) (lf 6125012663782550487052) (lf 3473693) (lf 3473693))) (node (node (lf 10182728842672787832836) (lf 1080987064931844192) (lf 909823886718648368) (lf 10182728842672787832836)) (node (lf 12282388627) (lf 981894675969933352) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 8855392028460266979400) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178833) (lf 765696601867108372) (lf 3178833) (lf 3178833))) (node (node (lf 15944730714125) (lf 7379517368183718068248) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 8486367059599694495788) (lf 5033730115) (lf 5033730115)) (node (lf 136905372803273) (lf 1117010363385938006) (lf 136905372803273) (lf 136905372803273)) (node (lf 3219847) (lf 6125057705276382412822) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 131950724382760) (lf 111061009776666) (lf 4630814725)) (node (lf 56628540153895) (lf 1116978477548240924) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206375243971) (lf 9150566945342316298294) (lf 129206375243971) (lf 129206375243971)) (node (lf 3113076) (lf 90169080578056) (lf 3113076) (lf 3113076))) (node (node (lf 1187979) (lf 1116998269764829248) (lf 909817289648881700) (lf 1187979)) (node (lf 3288719403) (lf 1116978477548732444) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898653840) (lf 8486421113790339317824) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3424553) (lf 7453205258689818394636) (lf 3424553) (lf 3424553))) (node (node (lf 118208171532435) (lf 1117019160485757030) (lf 909835988728627270) (lf 118208171532435)) (node (lf 101167352135846) (lf 1008922871206674472) (lf 101167352135846) (lf 101167352135846)) (node (lf 1843359) (lf 8486511190180933402696) (lf 1843359) (lf 1843359)) (node (lf 3318163) (lf 10737680404) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 8486340027006813945880) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128323) (lf 8265096202707324796972) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772246187) (lf 1053965465221365856) (lf 15772246187) (lf 15772246187)) (node (lf 83572212170776) (lf 7453277321781414592534) (lf 83572212170776) (lf 83572212170776)))) (node (node (node (lf 1630343) (lf 837769595577647158) (lf 91270202834976) (lf 1630343)) (node (lf 26940786647049) (lf 8633895967397272535068) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301387) (lf 8265006138411358617658) (lf 121510062301387) (lf 121510062301387)) (node (lf 3211529) (lf 12349145096) (lf 3211529) (lf 3211529))) (node (node (lf 3288473609) (lf 1008918475777507404) (lf 12349390886) (lf 3288473609)) (node (lf 35737416605737) (lf 1116987273641295912) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 8855419045659984740416) (lf 14698569875) (lf 14698569875)) (node (lf 3424567) (lf 792710504392294412) (lf 3424567) (lf 3424567))) (node (node (lf 88520954929289) (lf 8264843990133075312664) (lf 127556905418814) (lf 88520954929289)) (node (lf 1531963) (lf 1035951066443415592) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 8855401037858544992332) (lf 6913040483) (lf 6913040483)) (node (lf 3424615) (lf 111063023042580) (lf 3424615) (lf 3424615))) (node (node (lf 87045020344130017658339344) (lf 7896107267041817853976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7822338331541218279556) (lf 9150638997438796218412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892527) (lf 765696606900404250) (lf 1892527) (lf 1892527)) (node (lf 1035911486507892760) (lf 111060741341206) (lf 1035911486507892760) (lf 1035911486507892760))))) (node (node (node (node (lf 286739) (lf 1053928083772227612) (lf 90170288537626) (lf 286739)) (node (lf 8265006124671624773776) (lf 8486466127796380549144) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035945575462789254) (lf 7527172402059630149686) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 974947) (lf 693629111150739464) (lf 974947) (lf 974947))) (node (node (lf 352267) (lf 1116992772475125814) (lf 107762877497376) (lf 352267)) (node (lf 8633913991695816810634) (lf 7527172387765978988572) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465227) (lf 8855401027962940342330) (lf 5436465227) (lf 5436465227)) (node (lf 3277079) (lf 909804095509004300) (lf 3277079) (lf 3277079))) (node (node (lf 5570224147) (lf 1008926172627337306) (lf 1044942877098541098) (lf 5570224147)) (node (lf 1080961229026328720) (lf 918839882200645672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211594469526) (lf 8265060189303468556360) (lf 118211594469526) (lf 118211594469526)) (node (lf 3457347) (lf 111060070252556) (lf 3457347) (lf 3457347))) (node (node (lf 120407060603027) (lf 1116976278524985368) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028272) (lf 9150404810258172526636) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643271) (lf 8855446078252865290324) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473779) (lf 828747003898052630) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597603) (lf 116557561364520) (lf 101165405028378) (lf 1597603)) (node (lf 12013887651) (lf 8855491081263790243864) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249747652) (lf 9150503894947532996662) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121147447) (lf 84671522357256) (lf 8121147447) (lf 8121147447))) (node (node (lf 112710479093893) (lf 954868683179196480) (lf 6494019616045590200356) (lf 112710479093893)) (node (lf 130303739125925) (lf 9150539909450900865052) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178579145) (lf 7527172407557188288576) (lf 132505178579145) (lf 132505178579145)) (node (lf 3211553) (lf 693631312589963276) (lf 3211553) (lf 3211553))) (node (node (lf 10182981046451145187332) (lf 126450683117579) (lf 108863462883376) (lf 10182981046451145187332)) (node (lf 12349489316) (lf 1053952271081603112) (lf 12349489316) (lf 12349489316)) (node (lf 14832853197) (lf 963880278131654728) (lf 14832853197) (lf 14832853197)) (node (lf 3424597) (lf 909811792090447892) (lf 3424597) (lf 3424597))) (node (node (lf 1279039888305586188) (lf 8264961083723387158552) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624713411) (lf 7822320301741961707564) (lf 13624713411) (lf 13624713411)) (node (lf 136355080093896) (lf 9150639020528540401750) (lf 136355080093896) (lf 136355080093896)) (node (lf 3441021) (lf 90170020102166) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074117765) (lf 819749699509993516) (lf 6125057710773940551712) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 7822194192156302082076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053954476615417994) (lf 9150593966940080570422) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 3187075) (lf 7305658325498614562824) (lf 3187075) (lf 3187075))) (node (node (lf 1302667) (lf 963880280480464968) (lf 111061680865316) (lf 1302667)) (node (lf 4228243499) (lf 9150666010240467468316) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 8265096213702441074752) (lf 6107603027) (lf 6107603027)) (node (lf 3195179) (lf 738667308863750156) (lf 3195179) (lf 3195179))) (node (node (lf 7895918115861830975622) (lf 1117021359509012586) (lf 13557497930) (lf 7895918115861830975622)) (node (lf 100617260679318) (lf 1117009263874179112) (lf 100617260679318) (lf 100617260679318)) (node (lf 123159933796510) (lf 1035937872303915080) (lf 123159933796510) (lf 123159933796510)) (node (lf 3473761) (lf 909817289648668692) (lf 3473761) (lf 3473761))) (node (node (lf 4228112407) (lf 7379562404179991855128) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 9150548925446248644652) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906726093) (lf 9150621011627589025888) (lf 15906726093) (lf 15906726093)) (node (lf 837753102634795032) (lf 909828289865531414) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 40134926082057) (lf 918834388602028086) (lf 7453250305681208459296) (lf 40134926082057)) (node (lf 1333091880732491784) (lf 7379535384781250838556) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 130305886871749) (lf 7822320309438543102010) (lf 130305886871749) (lf 130305886871749)) (node (lf 3178765) (lf 107761266884616) (lf 3178765) (lf 3178765))) (node (node (lf 5436219409) (lf 1117004866834595916) (lf 7674737338654227218470) (lf 5436219409)) (node (lf 62126769446953) (lf 954863182198259752) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531287650685304900) (lf 8634085138372831739968) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3440955) (lf 1044931879968833548) (lf 3440955) (lf 3440955))) (node (node (lf 87971199107208) (lf 8855139800492854706200) (lf 1044943978355015748) (lf 87971199107208)) (node (lf 1414164371814629402) (lf 126450683117608) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913024067) (lf 8855446073854818779212) (lf 6913024067) (lf 6913024067)) (node (lf 3359083) (lf 909834881834975252) (lf 3359083) (lf 3359083))) (node (node (lf 106113677910173) (lf 8633977029991542095896) (lf 106113677910173) (lf 106113677910173)) (node (lf 954875284611965060) (lf 7527109351664846848054) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 24696987696) (lf 792724801734443046) (lf 24696987696) (lf 24696987696)) (node (lf 1116976279800709144) (lf 6051252716781923729434) (lf 1116976279800709144) (lf 1116976279800709144))))) (node (node (node (node (lf 1138821) (lf 1116978478555529244) (lf 7453232287984164061210) (lf 1138821)) (node (lf 2617548835) (lf 1008889886126374936) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 8265042165009354391606) (lf 40136939708425) (lf 40136939708425)) (node (lf 811059) (lf 9126969352) (lf 811059) (lf 811059))) (node (node (lf 1400971) (lf 954865384644313146) (lf 108862389141536) (lf 1400971)) (node (lf 26941055131685) (lf 8265042150715703230492) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412365) (lf 1008908577824047162) (lf 53331750412365) (lf 53331750412365)) (node (lf 3522841) (lf 5903633720499123699724) (lf 3522841) (lf 3522841))) (node (node (lf 14161207443) (lf 1053962168901124186) (lf 7674755355251759988778) (lf 14161207443)) (node (lf 1466419) (lf 105559827677224) (lf 1466419) (lf 1466419)) (node (lf 190221619118106) (lf 8855355999663247949896) (lf 190221619118106) (lf 190221619118106)) (node (lf 3293511) (lf 720658405899026452) (lf 3293511) (lf 3293511))) (node (node (lf 6862900449933387776138) (lf 7379472332187444281368) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926222913568) (lf 8855274919476792344620) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007367) (lf 8855473099850629562452) (lf 15504007367) (lf 15504007367)) (node (lf 3375481) (lf 7674539171474529533974) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409359877) (lf 123154631229480) (lf 909811792090742810) (lf 1409359877)) (node (lf 55528088969251) (lf 864776894657396764) (lf 55528088969251) (lf 55528088969251)) (node (lf 1044949476249747592) (lf 8855392018564662329398) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 206716307161204) (lf 828750301493461000) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7526974222789667537028) (lf 1008911878707740736) (lf 1044928583044513828) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 9150566931048665137180) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178579089) (lf 8265042170506912530496) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195173) (lf 7674539165976971395084) (lf 3195173) (lf 3195173))) (node (node (lf 30238650343447) (lf 131950724382820) (lf 15570698288) (lf 30238650343447)) (node (lf 1507492) (lf 963882476215304232) (lf 1507492) (lf 1507492)) (node (lf 15101304989) (lf 9150548940839411433544) (lf 15101304989) (lf 15101304989)) (node (lf 3359063) (lf 747685501624123412) (lf 3359063) (lf 3359063))) (node (node (lf 121506840682637) (lf 8855256894083166552088) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161600707) (lf 900814490185564204) (lf 14161600707) (lf 14161600707)) (node (lf 199018786078794) (lf 1035947767908565082) (lf 199018786078794) (lf 199018786078794)) (node (lf 3383707) (lf 7453232285785140805654) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 900814492534374444) (lf 7453223284083444187168) (lf 1105927)) (node (lf 819750800901554310) (lf 8633850931400998748188) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 1116992771199893558) (lf 44535388921925) (lf 44535388921925)) (node (lf 3318163) (lf 6494019600652427411464) (lf 3318163) (lf 3318163))) (node (node (lf 1433759) (lf 109957874253835) (lf 7453250308979743342630) (lf 1433759)) (node (lf 1450159) (lf 900814488306286632) (lf 1450159) (lf 1450159)) (node (lf 14430150867) (lf 8855392024062220468288) (lf 14430150867) (lf 14430150867)) (node (lf 3375405) (lf 6494001588452941152268) (lf 3375405) (lf 3375405))) (node (node (lf 1253401) (lf 702645107438092312) (lf 891820483057057854) (lf 1253401)) (node (lf 106115288719513) (lf 1053959967663112232) (lf 106115288719513) (lf 106115288719513)) (node (lf 193520556703776) (lf 8634112164368642523208) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375461) (lf 11140382740) (lf 3375461) (lf 3375461))) (node (node (lf 10671579287) (lf 8265006119719660945432) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342723) (lf 8855446056262632734764) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906480301) (lf 1117019159478976612) (lf 15906480301) (lf 15906480301)) (node (lf 918817895927611416) (lf 10066837526) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 79791760605869319544422404) (lf 981884783653765174) (lf 96767761055776) (lf 79791760605869319544422404)) (node (lf 90067113590792198824411146) (lf 9150422815860589019164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323589) (lf 900822186766958650) (lf 130306155323589) (lf 130306155323589)) (node (lf 3162383) (lf 7674755336560062316552) (lf 3162383) (lf 3162383))) (node (node (lf 14026940557) (lf 1035944469373550603) (lf 114360350015526) (lf 14026940557)) (node (lf 91882494582086001678942224) (lf 1053942375476805672) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510330785989) (lf 1053947873035321408) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211583) (lf 12349177868) (lf 3211583) (lf 3211583))) (node (node (lf 101165808427144) (lf 837753097467265048) (lf 15570862148) (lf 101165808427144)) (node (lf 12550815898) (lf 1080990361923141672) (lf 12550815898) (lf 12550815898)) (node (lf 15772442819) (lf 1117004865827799116) (lf 15772442819) (lf 15772442819)) (node (lf 3506539) (lf 909835981346619412) (lf 3506539) (lf 3506539))) (node (node (lf 106113677893785) (lf 8265060162915189489688) (lf 106113677893785) (lf 106113677893785)) (node (lf 56630151028807) (lf 8633913996089433210934) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175177937) (lf 127555160940592) (lf 16175177937) (lf 16175177937)) (node (lf 819740903148535836) (lf 720660606935629850) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 1204359) (lf 102263909990440) (lf 6494019610548032061466) (lf 1204359)) (node (lf 87650737709102135901454371) (lf 9150593950447406153752) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 114912455614661) (lf 8855337975369133785142) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859763) (lf 7453160220494521352200) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 1053944576715079738) (lf 114359947362336) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 8855337961075482624028) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843418185) (lf 9150593969139103825978) (lf 62127843418185) (lf 62127843418185)) (node (lf 3277083) (lf 6493929530858903093260) (lf 3277083) (lf 3277083))) (node (node (lf 15944596496403) (lf 1035951068658057312) (lf 909828291610361904) (lf 15944596496403)) (node (lf 1466531) (lf 1116998268757737512) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 8265096218100487585864) (lf 14832853147) (lf 14832853147)) (node (lf 3342667) (lf 10066509844) (lf 3342667) (lf 3342667))) (node (node (lf 8043618172539877081226) (lf 8855211858086892765208) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953452704) (lf 7822284272944942678060) (lf 12953452704) (lf 12953452704)) (node (lf 1044962122311188646) (lf 8855419057754612645974) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3473785) (lf 7305631311597431685142) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483134469) (lf 126450682626059) (lf 1044942876024799258) (lf 2483134469)) (node (lf 11611185315) (lf 1008892084880736284) (lf 11611185315) (lf 11611185315)) (node (lf 58829979639883) (lf 8855401025763917086774) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040040) (lf 6272631650169745866760) (lf 2040040) (lf 2040040))) (node (node (lf 139275) (lf 1035933476740448320) (lf 1044931881579446308) (lf 139275)) (node (lf 1062946280693907596) (lf 8855446047466539712540) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353681) (lf 8855337980866691924032) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227943) (lf 6272613637970259607564) (lf 3227943) (lf 3227943))) (node (node (lf 84023517438318590189256710) (lf 1053968763756265483) (lf 909834889216999492) (lf 84023517438318590189256710)) (node (lf 11437512784544503578646) (lf 1080976068271767592) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8265136760400524181660) (lf 8634058121173113978952) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391835) (lf 882793492458504212) (lf 3391835) (lf 3391835))) (node (node (lf 120956816408716) (lf 7822257240352062128152) (lf 120956816408716) (lf 120956816408716)) (node (lf 8338874188302428700867) (lf 9150485875051465343020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906726115) (lf 9150621008329054142554) (lf 15906726115) (lf 15906726115)) (node (lf 123154362793995) (lf 7453250300183650320406) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 581639) (lf 1035922479140667403) (lf 7231871362397781671968) (lf 581639)) (node (lf 8486322024707295297670) (lf 7379517370382741323804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104516) (lf 8855491097756464660534) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3514795) (lf 96766150443016) (lf 3514795) (lf 3514795))) (node (node (lf 2214731789) (lf 1080973870792310856) (lf 7453277330577507614758) (lf 2214731789)) (node (lf 1450033) (lf 1008900880973791272) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 8855401031261475225664) (lf 14698602707) (lf 14698602707)) (node (lf 3211569) (lf 1044926382410612748) (lf 3211569) (lf 3211569))) (node (node (lf 18143619751945) (lf 7379400274593406222360) (lf 936857579513495614) (lf 18143619751945)) (node (lf 16711688377) (lf 119853479051304) (lf 16711688377) (lf 16711688377)) (node (lf 15101206689) (lf 9150639012831959007304) (lf 15101206689) (lf 15101206689)) (node (lf 3506533) (lf 11408850964) (lf 3506533) (lf 3506533))) (node (node (lf 35736342732825) (lf 8855301930079440338968) (lf 35736342732825) (lf 35736342732825)) (node (lf 112713432342661) (lf 1116987273641754668) (lf 112713432342661) (lf 112713432342661)) (node (lf 1974503) (lf 9150666050922397696102) (lf 1974503) (lf 1974503)) (node (lf 1008889888475185176) (lf 7674737329858134196246) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 110511187435657) (lf 100064887078966) (lf 909828290536620064) (lf 110511187435657)) (node (lf 102816082665643) (lf 7896071240443822080028) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793800333) (lf 9150485882748046737466) (lf 121509793800333) (lf 121509793800333)) (node (lf 3293455) (lf 15570370568) (lf 3293455) (lf 3293455))) (node (node (lf 11879587985) (lf 1008923973335646294) (lf 7453277332776530870314) (lf 11879587985)) (node (lf 132503030849709) (lf 900822184887795752) (lf 132503030849709) (lf 132503030849709)) (node (lf 120960574963908) (lf 8855473088855513284672) (lf 120960574963908) (lf 120960574963908)) (node (lf 3350935) (lf 7453367388276404027404) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 954846689523728408) (lf 15570911306) (lf 50031738740763)) (node (lf 35738356244535) (lf 1117024657037197352) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603345245797105700) (lf 9150639015030982262860) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3441009) (lf 127556905418772) (lf 3441009) (lf 3441009))) (node (node (lf 123708011454621) (lf 8855355973274968883224) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 7527136373262611120182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16174948529) (lf 5682227753418909384712) (lf 16174948529) (lf 16174948529)) (node (lf 864776899690758172) (lf 7674566195271317061658) (lf 864776899690758172) (lf 864776899690758172)))))) (node (node (node (node (node (lf 548869) (lf 981870490002604060) (lf 6493992588950267789338) (lf 548869)) (node (lf 7084274890716363292816) (lf 8855392002071987912728) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 963880284776317062) (lf 8633941017687197483062) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1085497268139327664) (lf 7453115184498247565320) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 900803498022609030) (lf 1080963975187660854) (lf 127554086748192) (lf 900803498022609030)) (node (lf 129205167022243) (lf 8633941003393546321948) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898132620) (lf 8265096210403906191418) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3162391) (lf 76969974857740) (lf 3162391) (lf 3162391))) (node (node (lf 1543675923) (lf 1080981567642140758) (lf 127555698245674) (lf 1543675923)) (node (lf 132504104607889) (lf 1080966172666970152) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134471) (lf 7822338331533634011208) (lf 14430134471) (lf 14430134471)) (node (lf 3506497) (lf 108861046964236) (lf 3506497) (lf 3506497))) (node (node (lf 102815008792731) (lf 1035911484024356888) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 819749696892747820) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1612353544697692198) (lf 1008922871475208276) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3359091) (lf 6125012669280108625942) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597579) (lf 112155286634507) (lf 7453277323980437848090) (lf 1597579)) (node (lf 11476983971) (lf 8634112137980363456536) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 8486421108292781178934) (lf 114912455598217) (lf 114912455598217)) (node (lf 958549) (lf 828747002958528520) (lf 958549) (lf 958549))) (node (node (lf 112710479126669) (lf 900825487919087680) (lf 7453232293481722200100) (lf 112710479126669)) (node (lf 97318390292621) (lf 7896161312436369653788) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192721) (lf 9150620990736868098106) (lf 62128917192721) (lf 62128917192721)) (node (lf 3490077) (lf 6272586616372495335436) (lf 3490077) (lf 3490077))) (node (node (lf 83418980732527781374738436) (lf 1117015861950873696) (lf 127555160490032) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 1008916274136809512) (lf 12550824099) (lf 12550824099)) (node (lf 990912328639266970) (lf 9150539933640156676168) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244369) (lf 84666556301332) (lf 3244369) (lf 3244369))) (node (node (lf 18143888187405) (lf 7527091320773662916632) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 8633941012189639344172) (lf 5033746499) (lf 5033746499)) (node (lf 1117024664621465800) (lf 8855473100950141190230) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375485) (lf 6272631657866327261206) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9463472261) (lf 136348502523944) (lf 1044946174559731738) (lf 9463472261)) (node (lf 30239724199971) (lf 6715389547731715719196) (lf 30239724199971) (lf 30239724199971)) (node (lf 129207314784459) (lf 1008906378800791606) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941725) (lf 1044925282630533128) (lf 1941725) (lf 1941725))) (node (node (lf 1187975) (lf 1116998270033264704) (lf 7453367401470543560740) (lf 1187975)) (node (lf 3288719399) (lf 8855473069064303984668) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898621072) (lf 8633995066380284166208) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3457321) (lf 7674566187574735667212) (lf 3457321) (lf 3457321))) (node (node (lf 118209782145171) (lf 1117019160754192486) (lf 13289062470) (lf 118209782145171)) (node (lf 101167352135830) (lf 116554944118824) (lf 101167352135830) (lf 101167352135830)) (node (lf 1794263) (lf 8634085142770878251080) (lf 1794263) (lf 1794263)) (node (lf 3375457) (lf 127554086502420) (lf 3375457) (lf 3375457))) (node (node (lf 4228128799) (lf 8633913979596758794264) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021443) (lf 8855392013067104190508) (lf 55531042021443) (lf 55531042021443)) (node (lf 129207851638955) (lf 1080987063388242016) (lf 129207851638955) (lf 129207851638955)) (node (lf 774702707851493400) (lf 96767089967126) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1122313) (lf 864791193073483830) (lf 1044926383752790048) (lf 1122313)) (node (lf 1333091880732508196) (lf 8855256896282189807644) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 130306155323595) (lf 8855301948771138011194) (lf 130306155323595) (lf 130306155323595)) (node (lf 3227913) (lf 127555697967112) (lf 3227913) (lf 3227913))) (node (node (lf 5435957257) (lf 1035940073541779532) (lf 127555698212902) (lf 5435957257)) (node (lf 62125695672361) (lf 864791188308672552) (lf 62125695672361) (lf 62125695672361)) (node (lf 8043744303020015894674) (lf 9150566950839874437184) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3522871) (lf 7305703363693911605260) (lf 3522871) (lf 3522871))) (node (node (lf 101715631349911) (lf 702645111464624152) (lf 13959299134) (lf 101715631349911)) (node (lf 34638576050203) (lf 1053965465221333032) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 9150548943038434689100) (lf 7181475939) (lf 7181475939)) (node (lf 3457383) (lf 1507348) (lf 3457383) (lf 3457383))) (node (node (lf 87046200935750735069642768) (lf 8265042148516679974936) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 918844288368394372) (lf 9150666019036560490540) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131957100691630) (lf 909811794976522266) (lf 131957100691630) (lf 131957100691630)) (node (lf 1053925884748972056) (lf 1044946174291296278) (lf 1053925884748972056) (lf 1053925884748972056))))) (node (node (node (node (lf 548899) (lf 1053928084040663068) (lf 6272640667264605274138) (lf 548899)) (node (lf 8265006124671624741008) (lf 8855401009271242670104) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1035945575395639430) (lf 7822320307239519846454) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 974931) (lf 720650709317615624) (lf 974931) (lf 974931))) (node (node (lf 614411) (lf 864793392365174842) (lf 1044942876427452448) (lf 614411)) (node (lf 8633913990596238000266) (lf 7822320292945868685340) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 9150548933142830039098) (lf 5436465223) (lf 5436465223)) (node (lf 3293463) (lf 936825693675880460) (lf 3293463) (lf 3293463))) (node (node (lf 5570256915) (lf 119856096378970) (lf 7453376411968333201450) (lf 5570256915)) (node (lf 8855301943827497320592) (lf 954868679756480552) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794139) (lf 918844281857867848) (lf 1794139) (lf 1794139)) (node (lf 3227973) (lf 114358605185036) (lf 3227973) (lf 3227973))) (node (node (lf 120409073885339) (lf 6715389545532692463640) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028256) (lf 7084387488397454164012) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638257863) (lf 9150593983432754987092) (lf 15638257863) (lf 15638257863)) (node (lf 3506547) (lf 693636810148102166) (lf 3506547) (lf 3506547)))) (node (node (node (lf 7158066364012550996100) (lf 117657073008680) (lf 909828290133966874) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 9150638986443679940632) (lf 15235113123) (lf 15235113123)) (node (lf 936859236700815496) (lf 8265096208204882935862) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986798679) (lf 6051252706886319079432) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552835717) (lf 963875882433953856) (lf 765702100767555620) (lf 112711552835717)) (node (lf 130303739125901) (lf 8043744272225569259548) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724066449) (lf 7822320312737077985344) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244321) (lf 7231817308207136849932) (lf 3244321) (lf 3244321))) (node (node (lf 1237015) (lf 126453166162020) (lf 1044943977012838448) (lf 1237015)) (node (lf 1507506) (lf 1080973869248479272) (lf 1507506) (lf 1507506)) (node (lf 14832853149) (lf 8486466154184659615816) (lf 14832853149) (lf 14832853149)) (node (lf 3473749) (lf 936833390257324052) (lf 3473749) (lf 3473749))) (node (node (lf 88521223397517) (lf 819738701776470040) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 7896107278036934131756) (lf 14161584323) (lf 14161584323)) (node (lf 1117024664621465800) (lf 9150666042126304673878) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3473789) (lf 1044925283570057238) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221601413) (lf 837764098019508268) (lf 6272631663363885400096) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 8264916049926136627228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173263995018) (lf 1035927976699265078) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 3195139) (lf 7453232278088559411208) (lf 3195139) (lf 3195139))) (node (node (lf 1433739) (lf 1008916276754251848) (lf 114360215797796) (lf 1433739)) (node (lf 4228243495) (lf 819749693805658152) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 954868680830386240) (lf 5704933443) (lf 5704933443)) (node (lf 3244331) (lf 7453223273088327909388) (lf 3244331) (lf 3244331))) (node (node (lf 7896026202252887867526) (lf 1117021359777448042) (lf 13960151120) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 981902372551442472) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 1053952271081832520) (lf 1843297) (lf 1843297)) (node (lf 3490145) (lf 11006148628) (lf 3490145) (lf 3490145))) (node (node (lf 10805829787) (lf 7527136356769936703512) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 8855419034664868462636) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726061) (lf 9150639026026098540640) (lf 15906726061) (lf 15906726061)) (node (lf 837753102903230488) (lf 12349259798) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 79790579942186610048679940) (lf 918834388870463542) (lf 93469226123296) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 8264979100320919928860) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 7896107285733515526202) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195149) (lf 1044942874816839688) (lf 3195149) (lf 3195149))) (node (node (lf 9731940489) (lf 1117004867103031372) (lf 108862791794726) (lf 9731940489)) (node (lf 62125695639569) (lf 963870381587218472) (lf 62125695639569) (lf 62125695639569)) (node (lf 1531287650685304852) (lf 8855446067257749012544) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3473723) (lf 882806691430170636) (lf 3473723) (lf 3473723))) (node (node (lf 101165808427158) (lf 9150287705672744402968) (lf 1044946177378304068) (lf 101165808427158)) (node (lf 1414162721943142426) (lf 131948912345128) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772475619) (lf 9150593979034708475980) (lf 15772475619) (lf 15772475619)) (node (lf 3391851) (lf 936856480001851412) (lf 3391851) (lf 3391851))) (node (node (lf 123705863954589) (lf 8855337958876459368472) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 7822257256844736544822) (lf 1630279) (lf 1630279)) (node (lf 202317723467824) (lf 127554489851942) (lf 202317723467824) (lf 202317723467824)) (node (lf 85770966990876) (lf 6125039693076896153626) (lf 85770966990876) (lf 85770966990876))))) (node (node (node (node (lf 1204357) (lf 1116978478823964700) (lf 7674593216869081333786) (lf 1204357)) (node (lf 2885984291) (lf 8486511163792654336024) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 900819987743703094) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 127552475791368) (lf 679987) (lf 679987))) (node (node (lf 1663115) (lf 981886982677020730) (lf 1044943975939096608) (lf 1663115)) (node (lf 26941055131661) (lf 900805694092541980) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412361) (lf 8486511182484352008250) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162395) (lf 6051207673089068548108) (lf 3162395) (lf 3162395))) (node (node (lf 12013756563) (lf 1117012563415990362) (lf 111062083518506) (lf 12013756563)) (node (lf 3959873587) (lf 1035933474257109032) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 9150503904843137646664) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342663) (lf 747680004065902612) (lf 3342663) (lf 3342663))) (node (node (lf 8043492070650799079562) (lf 8264916047727113371672) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288670369) (lf 9150422824656682041388) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007335) (lf 9150621005030519259220) (lf 15504007335) (lf 15504007335)) (node (lf 3408249) (lf 84672461881366) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483101701) (lf 9060515880) (lf 936833390257618970) (lf 2483101701)) (node (lf 55528357437477) (lf 900805692213231644) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044949476249731208) (lf 9150539923744552026166) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 206716307161204) (lf 7453205256490795139080) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7527046280383705464964) (lf 1008911878976176192) (lf 828759099465662500) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 1008892085149630492) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353737) (lf 900825485301841984) (lf 132506252353737) (lf 132506252353737)) (node (lf 3227941) (lf 84671790792716) (lf 3227941) (lf 3227941))) (node (node (lf 47830836387863) (lf 136348502524004) (lf 111063023042622) (lf 47830836387863)) (node (lf 1499191) (lf 1008918473160097832) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 8265123239698251857992) (lf 14832804045) (lf 14832804045)) (node (lf 3424599) (lf 765699900402040852) (lf 3424599) (lf 3424599))) (node (node (lf 87971467575436) (lf 9150404799263056248856) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235342531) (lf 8486403088396713525292) (lf 15235342531) (lf 15235342531)) (node (lf 199018786078762) (lf 1053962166686482522) (lf 199018786078762) (lf 199018786078762)) (node (lf 83571943604235) (lf 91269531746326) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 73735) (lf 954857688062918700) (lf 90170691190816) (lf 73735)) (node (lf 1035923583015338118) (lf 8855211860285916020764) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 8634112154473037873206) (lf 44535388921869) (lf 44535388921869)) (node (lf 3326211) (lf 7453250292487068925960) (lf 3326211) (lf 3326211))) (node (node (lf 783713206245867654) (lf 109960491728968) (lf 1044928583178731558) (lf 783713206245867654)) (node (lf 11745452199) (lf 918828887084204072) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 9150539929242110165056) (lf 14698586323) (lf 14698586323)) (node (lf 3457325) (lf 7231871351402665394188) (lf 3457325) (lf 3457325))) (node (node (lf 18143619768341) (lf 6346382606463792283672) (lf 13153894462) (lf 18143619768341)) (node (lf 136902151184567) (lf 1080981565829988392) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556703776) (lf 8855473093253559795784) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391845) (lf 127554489204756) (lf 3391845) (lf 3391845))) (node (node (lf 1302683) (lf 864774698050256920) (lf 1302683) (lf 1302683)) (node (lf 117111478853827) (lf 9150593961442522431532) (lf 117111478853827) (lf 117111478853827)) (node (lf 1080994218401956012) (lf 1117021358502264932) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 954846692946640920) (lf 7305793441184017317910) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 79791760605869320014209030) (lf 1008906381149601846) (lf 1044931881311010848) (lf 79791760605869320014209030)) (node (lf 90068884478223274941366282) (lf 7379562406379015110684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 8486403096093294919738) (lf 114912724033677) (lf 114912724033677)) (node (lf 3211535) (lf 111059801817096) (lf 3211535) (lf 3211535))) (node (node (lf 10805715081) (lf 1080980467862077524) (lf 1044949473899970598) (lf 10805715081)) (node (lf 91882494649641645491191824) (lf 1080963973643681832) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 120960574963908) (lf 1080969471202197568) (lf 120960574963908) (lf 120960574963908)) (node (lf 3244351) (lf 909804095509348364) (lf 3244351) (lf 3244351))) (node (node (lf 1269787) (lf 864774695634141208) (lf 114362497499206) (lf 1269787)) (node (lf 12550750362) (lf 1117019159478976552) (lf 12550750362) (lf 12550750362)) (node (lf 15772442787) (lf 8855473095452583051340) (lf 15772442787) (lf 15772442787)) (node (lf 3285391) (lf 13288128532) (lf 3285391) (lf 3285391))) (node (node (lf 123705863938201) (lf 918817893578801176) (lf 123705863938201) (lf 123705863938201)) (node (lf 56630687899719) (lf 8855274924974350483510) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177905) (lf 111058526748734) (lf 16175177905) (lf 16175177905)) (node (lf 819740903416971292) (lf 7231844337501482516506) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1335431) (lf 105562176487464) (lf 765696603209416730) (lf 1335431)) (node (lf 11208532131) (lf 1035911484024848408) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 9150485880549023481910) (lf 128106595147973) (lf 128106595147973)) (node (lf 1728691) (lf 82472499068936) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 1080966174479351866) (lf 15570567200) (lf 81000833945388945089052676)) (node (lf 1351106279510458380) (lf 9150485866255372320796) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388905489) (lf 1035930175722520634) (lf 44535388905489) (lf 44535388905489)) (node (lf 3293467) (lf 7453160222693544607756) (lf 3293467) (lf 3293467))) (node (node (lf 46730922074131) (lf 1035951066443415563) (lf 12349472816) (lf 46730922074131)) (node (lf 1466515) (lf 918844280247222312) (lf 1466515) (lf 1466515)) (node (lf 14698569931) (lf 954873078876897352) (lf 14698569931) (lf 14698569931)) (node (lf 3457357) (lf 127553415331860) (lf 3457357) (lf 3457357))) (node (node (lf 1286173) (lf 9150359763266782461976) (lf 1286173) (lf 1286173)) (node (lf 106115221553312) (lf 8043645201829859950636) (lf 106115221553312) (lf 106115221553312)) (node (lf 136905372803303) (lf 9150566962934502342742) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506553) (lf 7453205264187376533526) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630618117) (lf 128651921014824) (lf 7453376403172240179226) (lf 4630618117)) (node (lf 11611185285) (lf 85768618180636) (lf 11611185285) (lf 11611185285)) (node (lf 58829979607107) (lf 9150548930943806783542) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712007864) (lf 6493992579054663139336) (lf 16712007864) (lf 16712007864))) (node (node (lf 253969) (lf 1053947874981527616) (lf 882806693040783396) (lf 253969)) (node (lf 1062944631225090188) (lf 9150593952646429409308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898653896) (lf 9150485886046581620800) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 3260711) (lf 720652910354235404) (lf 3260711) (lf 3260711))) (node (node (lf 87421443301523) (lf 1080990363466727526) (lf 936856486981271620) (lf 87421443301523)) (node (lf 11437512780695877238806) (lf 1117004865827602472) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101288663) (lf 8855419050058031251528) (lf 15101288663) (lf 15101288663)) (node (lf 3440987) (lf 891800691847462932) (lf 3440987) (lf 3440987))) (node (node (lf 120957017759884) (lf 7896044216647034552344) (lf 120957017759884) (lf 120957017759884)) (node (lf 1613893) (lf 918828888695078956) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 9150639022727563657306) (lf 15906726059) (lf 15906726059)) (node (lf 702645113813434392) (lf 93468555034646) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1122439) (lf 1080958477629521964) (lf 7305658338692754096160) (lf 1122439)) (node (lf 26940786663461) (lf 7527091322972686172188) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920104460) (lf 9150639002936354357302) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3547567) (lf 1044931879700398088) (lf 3547567) (lf 3547567))) (node (node (lf 3288473613) (lf 1080973871060746312) (lf 96768163708966) (lf 3288473613)) (node (lf 26941189365801) (lf 94564711235624) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134467) (lf 9150548936441364922432) (lf 14430134467) (lf 14430134467)) (node (lf 3244337) (lf 7453250294686092181516) (lf 3244337) (lf 3244337))) (node (node (lf 1261025489527685140) (lf 7526974227183351070744) (lf 13288128574) (lf 1261025489527685140)) (node (lf 16711622809) (lf 1080983764853276712) (lf 16711622809) (lf 16711622809)) (node (lf 123709890896033) (lf 9150666034429723279432) (lf 123709890896033) (lf 123709890896033)) (node (lf 3539301) (lf 909823886718533652) (lf 3539301) (lf 3539301))) (node (node (lf 53328528777241) (lf 9150449835259330035736) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111478853765) (lf 8855473077860397006892) (lf 117111478853765) (lf 117111478853765)) (node (lf 1974447) (lf 9150666053121420951658) (lf 1974447) (lf 1974447)) (node (lf 83571944226840) (lf 108861718052886) (lf 83571944226840) (lf 83571944226840)))) (node (node (node (lf 684626317392527492) (lf 1035927978913873974) (lf 12349341728) (lf 684626317392527492)) (node (lf 129204361732267) (lf 8043645193033766928412) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886822541) (lf 8265060181606887161914) (lf 130305886822541) (lf 130305886822541)) (node (lf 3326223) (lf 675616911396077580) (lf 3326223) (lf 3326223))) (node (node (lf 14027071633) (lf 117656804687958) (lf 96768432144426) (lf 14027071633)) (node (lf 132504104607919) (lf 918836583665713192) (lf 132504104607919) (lf 132504104607919)) (node (lf 14765695172) (lf 9150620994035402981440) (lf 14765695172) (lf 14765695172)) (node (lf 3375425) (lf 107761535320076) (lf 3375425) (lf 3375425))) (node (node (lf 50031738707987) (lf 963853888912687128) (lf 15570960464) (lf 50031738707987)) (node (lf 34638576148511) (lf 7084369473998944649260) (lf 34638576148511) (lf 34638576148511)) (node (lf 13134604253569890156580) (lf 9150666036628746534988) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457393) (lf 13959299092) (lf 3457393) (lf 3457393))) (node (node (lf 106113677861009) (lf 9150503878454858579992) (lf 106113677861009) (lf 106113677861009)) (node (lf 118210990497987) (lf 7822284278442500816950) (lf 118210990497987) (lf 118210990497987)) (node (lf 132507057856721) (lf 5903588682303826657288) (lf 132507057856721) (lf 132507057856721)) (node (lf 900805696441352220) (lf 87971265249306) (lf 900805696441352220) (lf 900805696441352220)))))))
set_option maxRecDepth 524288 in
private def p39209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bea37bc2cf00b6072c946925d0d7a1e4c37b5315a23a098c731471d86723f3237ec6fd0e3947be02491eea6271e8c34b5311820e055c09d530f80560faa986c1d101ad4c2e10f8240a613100c286428d812a0a328dcc04b23714c1e02f804901054c1602391d2a60719ec06152a582d24a92980c04923a51a6e02d869aa5ff108c04152fd89a246ba97dc4cb2355195632a80a0a5f3052c00b92a8a5ef03d40df47118e22198a97ac7850e161c241ca52f385964972227c097089d4bc618280d688a3025c22852ef883212a2976c3390d814bae13d800d03014ba601980a0a5cf4a7c367467f8cfe030a972d29f0e4d19d633a80c28cfb19f412647898f561e2430c52e384420b02970c60506214b7e02b8261006e01ba946c36707011b7e94f86dea4df056c0718263058e1b0602b866b0e8a1b04125800d000a49ba335c0570cd61a3c94646f98eee1be234dc10b039202341b3833903024b2c941869aa4e7004406192730c9d4b763a286d28e1f1e4c38752db8bf6470a38bc6fd0e2d195632a80c2a5b319dc0614725818612a43928674a5af00d402b80e3034201c496ac68302494b4e95d8394a5a34a840f252cf80ae036c04e8071259b4a7c33852cb821604ea13ac36704e94b262688512a4b3018c92c52c7811a09d2962c2e507291bae3d586eaa5871ddc36852c1813a4afe36987450ce54af607982b106114a6604880f305624a6295dc7990e054ae61198332a56f0b4c12a46378c6e4ad632287970f561ea2363c7810d8d18e631184cd0c71197632e8730a4b30b4c92c473d8f561cf2959c2ed07191bfe94186ce8dd31ba43da86fe8f331e6c3cc472b8f561caa958c38d0cc3198437452af83fa0e72956c029002e4aae12083328d071a0c3d28664a55303dc0b2807ea54f03bc326525582d64952365c7a30d954a96077807ea5471e4c35e52a18d5e4a7e3c98666a537016c131929aa53b1ed4374529b806a01ba337c7a50cdd46ae30c864523561e1a931c61924c61d5294cc04d01654a5e3d286cca52b016c94752938386068c948c0c3013e195633a87a30cd90bd606f829b05e9193604880470165001e35c86c10c9a19543318715000d19e633c80c2800f001c03947138f261c4a947c21904994a3603780030275473e02491cea5170274944c2f3250f19bc942c7a50db94a0694080c2a5071e4c34552818cf6479c09d4007800e0ff293fc7a30d0d49f60aa807ea4b7030c92d8662a4f71ddc34e526ba4d61ae293cc1c9027549de3d186b8a4eb017c03f47118f461c42939c7a50ced06660498198a4e31a343bb86bea4df04ec037926d8d0e49ae3d18662a4d30794933c1250d5a49963d28682a4c71ed43c352618caa1b0292fc04700fd1dbe3d5876e8cfb1b0406186550cf90676049819ca4bb0864125419d8222067292dc7a30ce9496610f8254a4af017c042477f8bda196e32d877e884f012c213525581ee01fa929c09303391b9e1ed853709ed197e32f86e6845708a41158620a3fb14ec8fe52518272493e1228fb6a49b168c31e463989de1cc431c865d8cba1e7a925c1df0aa51bfe37f838ea493029c24552478c5218d2922c17b035119663cc86590e060e32921c62f07ee140a916c319065d15563228555245a1ea2920c3530c8148fe8ee802e8cc3198437f523d85da2f6a91dc221009a090291cc4d509f148de1c7833d246b1bfc370c7b50dc148ce18d923186be0cba917c72b245b1eac3a4522b89aa48a629c84f8a44f0d6c197522586360cba911c52d0c91488609c833c8f171e2c30c46a38d461cb63cd872c8e771cec3da86a0a43f04e40af521d81fe0e7a349c65d0d25486e0368e1ea4331d0c3a886f0a42f1ca490ac7b50e75484e39d87b50f2948462cf863ca41f169431e520d8a26482e30c873f0f361e2a904c7290e6b1ed439a520786ea0ddc193828aa40b480c31042ff860e0bfc06b5203805200ac2bc52018a76029c0fd81baa3ff08bc16c828aa3fb07e405381baa3f718cc09c8504a3f30b5c14551f78b9a14b42238480a3eb18d42a891f38f321e6c3a551f18c4e132c2764223844608841bc51ef80be03e403f51ed8766112a8f5c0c90a1a15328f4c50d23a9479e3bb868ca3cb10248f1c58d0c414786312858123bf19143ac879b0f59477611191db844a1882203c065080d476607b81d102ca081a8ebc533090d47560e9854ca3a703dc02f816b00fd4746299848a8423031c068820c84170844064820aa39f017c2158082a39b175432451cb8622472606a820ca38f017c07c8082a38b017c2148082a38703f41cb83108e4b1e8c392444b812e112a8e0c55f0c9146fe2ac8648a37b074c10491bb8ab619228dbc097075a46da213c05f01f6109c04151b980be03ec2138080a36f118c22551b58c8a0e343d487ab0e0146ce2ea91b18a7619228d7c43b235b1444322873b23571ed43d3428d85b20a328d4c2270511469e21d85b8a34b188c31b857d23471e5c3abc7ab0ead468614e919f8c8a1b5c3c087aea33b17548cdc5330c91466621d8516a32f12e406b51958c4618ac31c435986b219028c9c119032d464630d859d05b6095231dc6230c75463e311862d0c71463626c84db005d462e17485f0a3130c5c1be836aa30f089c16b825ca30b13442885183848a099a31ac6230c69460624e84a31add) (ReplayFast.packedGroup 6 0x86404582c700b604240ae81a1006a4a6c33187a30c961a5c35c8011251a060c947925d0ada134c1b482f78c6246aa061c061008e4aa203fc2f700fe3f14061902721ba43f4774808b03960b3c1b3821904f61b4c3a2869f0d1a447408e9073251a3d7a08ec06103a2059c0a540c38592030c08e90151c563acc8108ffb04c6022414b821904ee3ed493e411d839604748858e5720da0e2c8878f5a84f34b44037411d81160b2486a8e4f20c23b641b380e5034600cc14b868a8187445c0e882c900c202340618f2d202a38ac759803504320394131829704ee1b3c36987930e8a199c339903f013a055408e814b00561b6a061c08d03a20b2403081cb06ce09e410c827b0d9e1e4c061814b02aa059c85840c3859202341b3821904f61b343d286770d9e1e4c35e86670ca2016c0e5802b020a49547a980e504c6030c94785831eea069401a801100e60fec20884091e053dd62c18e8d0066004403983fb082210247ba4f539c2606947034279811a3b647a982970212069413c869d03013f167e29130a51b022c08481a10301446603081d102ce052c00b810501093f167e29116a22b15d4017510f81ca05740d092d12535440e07292d525351b5e3c086d69f8b01fc7e29102a217086404682c900c20d9c887827b0d9a1e9437a836703960b248855103a206411410c808d05920d9c13d86cd0f4a1bd488a838b213544560e59322a21f0b24046821906ce09ec36787930d7a199c328805b021249540d08e3701ca098c01a928f002201cc2c183a107e210442049090a2174ca47a051038592393c80a906101ca072c1b3838b1ea605740d0869903c93f1604682c900fe0bdc87982191f8a05540b390b10f261b3c13d8367205d42c63338e631eca40fe072929a9f8b08640e882c900c2052c00b8105010a411236dc21900b6023436787930ca2199c35e801100e64a3c1f884110b06102481f408581e2024492a819f016a02cc8ce820880ff0bdc03f902721ba43f404581cb06ce0b3c10c827b0da61d1434f80851dd21a3436d9073034649540848f5e8db701840e8816502951a360458105030206947af40859f8a447203fc2f705921a34946902101161b6c83680e907164bac76f81a3010a01fc881408580620124858825f05364a2a03fc16900c23b7c83680e92042022c02d8f5b007601fc042911901f6108c2149115221e442c247845b25254bae7e29102a51b016c1648061011a086436d928d25d63acc7fd80df052e071c13b86cd0f4a19dc36e80c324fa097c817900b208e05a4024807f010a03ec2119043091e40fa975c21905924bac778907d01be0a5c0d192c0a5d70b2410c92f900c205a4975825f0296032403f867b009249540848f4ca5f3041492a867b8cf6068c0d08e8ca5d70b24046821906ce09ec36687a50dea072c975829726523b12975c2c9011a0d9c13d86cd0f4a1b7493e8ec501be19ec960c08d06ce09ec36987450ce64954001809ca4fb0b2493e528da51a4a967e2902ea51b0864164928d24aa04247e28f64a51b3f14942d07d03423d9293ec0e907160bca92ac08d03960d9c98d81808d1b0b2486a9015011a072c1b386db20c203a492a8ed9052e068c13c86d30e8a19cc34f868ca4ab3f148714699811a1ac435687770f4a1b4434c92ea9f8b011c03092a49f6b4a1436646db80c207440b292f88d174b0413c42f7a6420bdc8b146878d0e3bdc34586aba18a01248e991368d170b1c0458219052e09dc36987450ce6037c01e809d034a3da2343c05f008e495489b42f785ee409c86e90fd1f8a022c0e58367059e086419c931e85ef07a417b91170592023410c86871f263a7c0e5836701be0a5c13d86cf0da61e4c3a286b70ce61a7c7e6868b1f3e068c346c09d00060602345c29704324c047d5825f007a08ea343c219011a0b240e6833909321a1c7598ffb052e0e2c13b93190d991a1e19c81cd043202341648367021609ec36686d30f4a1d1437a869f251a06041c5867b9d8a06947a0449986720864046805b05921264759829704ee1b3c3c986bd24ba097c326d3310092402a24cc339039a086404682c906ce4c7a17bc2c921aa40547da8ed9011a072c1b3810b052e09e436987450d3e06040d28f5283d3017c077804721e61a2c8108fbd24fa072c045805b008e03bc164805f25961a1c34687a30eee1aac36d867b265e41b4074838b018607940f4819f0c9a0a4c17b8499010644642159114a65f474c881468ba65e3e4c99a93330d1603a47fd5335808e03bc02f927c8d170ce40e6821905924ccc7fd838b266a1e4c3455335811a03bc35786cf03ca09dc0cf82930c991a2e02d868b26223cb2999c0472663017c92a902ea65f0864046805b0592072c1b3827b0d9e1b343c987a50d161af435686f5265e03a4998833924ba0bac9465331808e017c7e692551f3d4cbe02380ef00be49f40e592cb1f9a4c147cf838b03ca4cb60d08f1aa597072c02d833925954c868b1932121e54cae34786fb070d4c8699083391fc94ca61c58382a64f022c0cf818102123c6a990c2cf264238ac8138f9301ca098c0e686c1264b0564796532385920e0a207c065081d4c8616781cb0116445c1b38219263f09ec98ec6cd0f4a1bd41c3531b8d3a09ea98cc7a50dea0e12961c5cf05791a76961869ca62f03fc26146fb8e8a)) (q (ReplayFast.packedGroup 6 0xafa960c2b30b92187419752b78ba246c2954c4d50dcd1ab633786aca54b0ec41f442798066068c13c529b87521aca334c0dd0cd21ac48da81e49c870a647215255a4aa04923dac03301b61ed2949c1a5021200cc06d8666a51f48543a38550a51b14dc27c41e983d219c2945c5ff0c9149f615b8648a4f30db4938d29d0f1d49be1d583e4a4cf00b41f3525fa3ba090292ec1a11e99495693f8680a3ff1bcc30c51f9a4ce079a8f2c3ab081d473e8e7816b1ced473e3a28e768d3b060434e827aa3973dec0ac8fe4a38f4a7c03951a9875610228c9c04924e91a1e34386cea30f11ec05b51258e12191288ec4b70c0d443e05b853b0371442e2e686489caf3ba49388e56a1fb1ce438650dd8d020492858c09d0ce21a140925073a42a1442836c1c3034200d413c502787560f9a7e2c65f0c313ed607a8477016d3d7e1d583e89eb7125c0f34e43807a085c3dac09d257e09da3d9c2070f63083c29a81bc8deb03fc10446d38c8a1c241c746b78a6608321d8c3b1075e1882345c04d056e11fc05b4667a5aa01ba0f4c6b7047501fe03f833721e607a4333466b834a1a2a0f4c1e9222d0e1e3d3874f0aa10e16163825f01be00f414d87b083d30e1c87982c703d201fc19b82190cd61b4437c86d3070a40d2369d0f300fe0cdc10c82c703d219ac36886f9070e1b4c8b180df052e19ec3d946d39d8a3bdc1c58f5a8cd709dc33582971d650e1e1c391168d7f03fc26044998e421e9a1c3d0f3058e07a403f833704320e1c24c8eb3052e09dc36792a30496097c131900b205e4c04715449984320b1c33586cf0da24a8c37c824b04be098c24c8e69218a0124369449984c6097c10c8f5b07120b9417584991c0e3d4c3d94499a3b21b4c0cf80490f663b3a1c3d0f304320b1c0f4807f066e0e1c81a8eb31f260a5c24c82771c561b3c1318687a5463ba21c3c219058e19ac36786d125461be41258263070e1a1c7344387858e0d9c0e583868cd709ec13b8367052e3bda0f4d0f300fe07a419b8667a24a409c0e590fd06ce0b3410c87b483d3445c87981e900fe19ac35f8e691bee40d484186671ed11afe10c82c7066e1afc1318e371c560e2c1b38f5b04f64a5c37a46bf84320b1c19b8ee90d761afc94b86f904f60d9c1c2cffb0716071c1c2466ba2c6086416383370cd607447af825f04c6390c98a8e2b009a059c0428f758212384a7afc219058e3ba435d929704f6393e1b390448cd70864163866b04c638ac1b381cb0f6b4c7413d466b84320b1c77486bb24c24a5c13d83671c563e4c07281cd264a19aa0f4d0f30f6a07a48929073204e43f41668367043209ec368927b1c9e3d7a0f4c7b521e607a497592a504321d140b48f6520fa44dc0d0868b82121eb20f4d0f3058e1ed402380ef00b601fc19b81e91fa6442481a90830392042c04680e91eea097c3a28083218a45940aa868b084604ec8b0915b23ce123c9814f759dd21afc8f393351cad1ed6023807f23a61b4c1a547b3859a4b023d8c0892515195604486548cfb016c33e47af80ca4792003c05d000d1eb6166925484eb023413a47ab81ce4bba3d4c10925ad1e9604492ce8f4703f48e5479b838a4c423c9c06525fd1e4607c925e8f170714937478181124ba2039c05700e501be02b806e80eb015c03a407180ae01c203bc05700ed15fe312857e8303022c0c0424b80b6092a050c089014109de04682768307022c0c143fd80ba0ff204ec089013906160458184849f016c127425180b60942126c05b049904f602c813c8277016409d4441811e110204fc089013d028e04480a28eef128422e44f38c4e13ca278c62709e113be31384ee84f7023413d44ed8c4e13b22c0c6250b0115ee312857a8afb18942be47658f361e2a3acc79b0ec91cde3cd87368dcb1e6c37246c58f361b123a8c79b0eb11c2e3d587908ca31e4c32846b78f261ada342c7930d0919d63d186748c971e8c32547098e161c22379c70b0de51b6638586d88d931c2c36446a98e161aa234ac70b0d291d3e3a8874e8e871d443a147398ea21ce2398c7510e611c863a887208d4f1d4435343a98f020ea23b9c7810ee51d9e3c087668e3f1e0438f475b8f021d6a32bc7b50cad08763da821c8edb1ed43b647618f6a1d82358c7770d61193e3d2864e8d6b1e9435a46458f6619123d3c7b10c891e463d486448f1f1e9c322478d8f5e19123c3c7ad0c8918663c886188e1b1e3c30c46b38f1a186232bc7870c310ea638683a8843b1acc10e40118cae0042329c6530021194632880108c9f193c008464b8c96004213cc0e300ae09e27adc36703960b341c04ee980b64bca72bc10b00b249e2727c1c325191d16077804724e91b6e03192b68da7017c95446cd812a47fa35ec09523f102ee04880ba816f024405b425580c60952226c09708990976031825c84b3018c12c425780c6095a12dc06304b50a4604a829085130254144428b812a0a2a35cc09523510a3e04a828e88130194204414b80c2052a0a8c06102a1054e03081528103017c040408780be021a05ac091016902ce04880b28173024405c414f80c2053a0a6c0610299020e02f80828d3f024c8c941978126065a0cac0930329066e049819a88170194205440d80ca103234bc3b3080d1a3602491c68d1703ec8e7467780c6461a03fc07f22c5199e13180e90386) (q (ReplayFast.packedGroup 6 0x3f32334d32d1f3d15b619c8e5689a74c3470944cf872e059c0e887b287eb03cc1fa418186320cb2001c003222d05e608092e080ef107c204400d8aba083a001d045001a43cc03f807701e603f408092ff00063bdc841916104320b2c02d82dd22ca3da40d180331bee023408490dd0cea192c24783a10cd2456c038858f08221022001d2ff05960864046805b06ce09ec36786d1252e4a7c93d86b125b219ec0c08003021201c47a08f5b1ef101de03b81cb22c501de00690f300ee0984165821900fe05e42679165226e3bdc2b690831ed2068c019810909a60e24934456d872e3da4269c1a50f6a0a4c2fd8312899f01fc879800d00ee09840bc82cb04320d9c13d86cf0da24b7494f927b0d6219cc267867b0302000c08480711d1a3d04208809f03ce114c24d854f09823de2267d0f3059608641b3827b0d9e4a0c965807f001a01dc130817907f607441fc839702ce1ec40c1c1d103051256767866b1e990fee74f866b1e3505e60bc90c5226e0fd694c82b1009a02dc29d81b92532013415880b70a760e5c968831282f30b2c10c808d00b60d9c13d86cf0da24a5c94f928324f61ac496c92cb02f212541fa8181000604241fd8070892f07640a543fb9e823d347be81e503ce0ac41c48497062618147bc43f5833e4a6492e905483070e5c0b3820682f30d9c7d58165a64e4a6203bc00d21e601fc0b2812f00ee072c6fb82cb0432023402d8f69021200d403786630cca49dc365864b24ca3ba494a827b0ada18c41b48179024e133c30c865f067901de879800d05960864046805b07f601dc13d836706d237dc77b803300de198c33292770cea19bc9328ee9252a18c47b49313030501de165808d00b61b3c94b929f25464b640378077252a00e4019841107ea160c77e91a91e050fee03f90f3001a05941fd84952106134c7b446678b9a1722329d2350719134e08480350342199a24ac09100c2074498e43fb85960864046805b06ce4b5413d819f0d9e4a5c94c929f25464b6496f806f00ee4a5401c841107ea160c86391a921910f1624a9136830704240d2864b0306027c093856d07f6134c1e2929a892b08641fccef10cd63d921d4c98904f317348d84165859608640b28fd306ce4b5413d819f0d9e4a7c96f806f1f5600cc1d44165a6220b2c16e86c1067237dc0b2908304f23bdc01981a30cd201ba13cc16505964c443608339021609e4862929905620134887416585964c443608339021609e4862816507f23bdc9498f6887f34a64158804d036a0c4c96880b684f30b2c36083390432023402d803725be198c93f92770cea192c09e9295074214041fc8583081e456a0b2c389059608640b28fd306ce4b5437b827b033e1c743678397253e3e7c96f82791f560ea694c8e9e82cb0e2416586c1067244dc1cb908320da3da2087c0250481003687982cb0432023402d807f021e03e407980fd020238ac7348e371c0e4bfc73a836703461a6434e827b001a079c00192970cda4b6424a809e821f43cc165807f021e40d471581651ff61aac75983a91f26194c721900b23de05a48174653834e3cb21d4c6ab1d6605947fd81c71bce0b2c10c808d00b60ce4796803b034e1e6c08386890d1e479c329866f24ca4984981809f024e09441e284cf0ada0fec1d4878c8d570e0c0b28ffb030a1aac80580471bc30ac488746ab867206140cf8f2d0c9b016c3cd8041020e49520c2c2cb04324a9c14982770d9e4a0c0c283839f264c64817418580b60ce43cd8f2c82cb0b2c1c1819f26663acc0c28e431f26402c0b291ee87074ccc75981851f2647641cb902e830b0ce40e68f2d05960864083813b0d124a5c13b82990c99043e87982cb043201fc1c186ab25fe4c849928de11cd20d9c3d6827b021e1b4493d878f20e60612992d1630596390c10c866b0d363c6c7b28f4d02d247ba990c0990cf51aae10c931f0d5639a43358e128d570b2c72193210d554c8e16a85fb06194c8610c866b0d363c6c0b291ef1e994c7e04c819f034a3d4c986cf69059608641b3827b0d9e4a0c9658f1b23b20e5c7b24383a1e601fc1c1930d1cd2381c34d80911c3a01840ec931d85aa035a986d0f304324c34879807f2637458c10c87ad0d36042478d8f652633017c0b487909eeb39a47ba87aca61b3bdc3d681091d194bbe89b82191fcf1eb40848f64870701fc87992ef261a0e0c979479388f219221c1c67b25fe067c1658219011a016c953829304ee4a5c96c8383262a017c04880d704320b2c0cf92a7052609dc3679283008e02d43c98311095a020a3c9d2cb03b2011c7f1848f1fb61e4c7f3438384320b2c0cf92a7052609dc36886f925fe0e241c19315a10606847b4438385960d9c1c1530da5de067c87982cb04324c547348e0706ce024413d86cf25064b2c70e806126194c5687982cb0432017c98a8ef706ce09ec367928325963a7c0e8816501ae0ddc3e75315859608649538047052609dc3679283262a47648e9913725963f3298ac09100be1d140f880d6a623072c0e48fd2a5ff072c0e19082a5f34a0c96552f39c6e068470952ef85aa01fa975c6030c914ba62ae820c8f4703cc30287a30626157c15a8648a5af14dc32452d5801a198c0378003000a1eb2006c367059a4c4c3658181001a09ea968c5d10c9106061b381cb03014b3e18483110ba6) (ReplayFast.packedGroup 6 0x16e2359c08b011e023431386090c1623d42dd852b0eea24443a185168a371acc324445f8d661924045808f0bb6250438e89110a5a147428d88e91bce126422f471d8116023c28a87410e861c7c3d3845f0c4e23a429b88f48e2b1c7c3a0471185061b2e18d83728d671b2c4a086b30d0d1bfe312878e8df30c6c1b9833305b21bde110828a8d971acc365845f11d21734368c93d0d831b04496445f811e022422f46cb925a1c8c36c8089011a1b0449e85cf0d5b1ab442e46c1811e023433d46b38ee624b4312878c8d630c6c1b982d90bcd1ab615082371079117e250845e8d5707840d5469d8dda1a6e3cc86348d0f023c04685cb125a24f433dc5670b7519e626685168013016c38a871324c219e4004824c8cd7024407880d68cd314b4293464d8b0e1d9c359460383ca1ab404e4595809e02d22b6c44f08a20eb48e844cf81fe4ba224ac3fd0e2201ca1fdc1d301fe035a1fcc03b00b203741fc879b24fe19b21fcc1a701390fd629a81be87e344b41c1c415225109de02380b4830b0754088819483071754244410b8a421a7a061c11706360652060c0f90096471205fc1cd067204ea042c241063a0cba03fc0e1007e116c0504003a22e000c879808500fe01ac07180db2136453482291cb1e1a0b2c326916280ff0214001815500fe02fc0608e2b1ff6017c06e87911d65030605f808521e6000c03f821904ee055402f87910cf619a205fd14d010a02fc06c8e2b260a3acc0708383208502fe03f8397010a036487982190006055405f81d10306083c0cf85351eea4c140de40bf817e43cc10c800300fe030478d83f10cd63f4a060c1550216473c06087ad22c503060cf80c31ea502fe042800302aa01fc05f81db01d61a6c0608e74817f0214879800300fe05548a68185017e038473b93051e190fc670e93051d3d061671b869b0183017c3c84085810a03040c2800284f715dc88a41cb8b2a18820c2cf7b02ba426a042d04500fe03048798085000505962bc8620810b0fc410c913707f2086416583f1226e0d9c13d86d124f6072c1fa80fd02aa02141fd80d503a205940c243fb82aa0fc489b8085043203f4103819f1fcd021610c82cb06ce09ec36886f903960e241c083370e3a3d940e8814b0212005c04243f582b23d921f8c0fd04320fc41fa8f6902b2133c7e943f581fa0fd426783fa87eb05647bd43f1872e03f416a92bd22c60616165821902aa0d9c0e5827b0d9e1b44951927b030a074c048820701ae0184993418582b20ce47a682611dd1030687982190182061413b8e2a878b14e432443b7881e10c213bd2f31ee9061687982cb000601fc0c282cb02aa47bc02f87910cf63c3472190cc836b1d140db418582aa47bc7fd8f2d2016055c7c9902f26323acc0d38e42818703f41cb82070416021c06a8276818301fc87980030182398c03f800321e60304817807f000643cc0609335078903061658155018638ac8f793050182402c759819f1c85030e165821902aa39dc8f793050182067c0618ef71c864312061c7ad092a04247218e8c818303f498291ef072e081c06a92ce817f086473a90431ef2452c9828f0b0cd6458205ec3b7076a1882001c003222d01d623c81b50169000e82280030186036c07180c101b243cc03f80751d8a3a340848ef704320d9c3d6827b033e1b3c94192cb07f6060c1fc40758006030c07190f3043202f405f80c100b601fc0c290831e820d9c084803504f61a74367819f253e4a8c3289299074241541308075252a10441f88583081242420c2c0c321e6086400180bf0182036403f818504c20fd489b8f6521820d9c0849299033e1a721fac56d0212180c1fa90c48c0708641b3827b0d9e4a0c96587ad033e4a640c18faa8adb0fd47a641858006030c05e80c121e601fc0c28f65021200d489b821900b60d9c13d86cf253e4a8c3288075252a0e8420883f10b0610248a2418581b203040738185072e15b40e88167041e470415a86030625193610c8367223209ec19b86868adb036406080e7030a02f42b68109006a19341cb80d90d56459430287a301560c4a355c0d90d561a643d191648d3306d4324464d8432016c1b3827b0d9e4a7c94192a30ca201d49659295074210441f8858308123f6a2b6cf690ada3c6a0c2c21922c23de41b3810904f61eb4367819f25064b2c7f181832295030e00190f300fe030c715903501b2061475980e101ba410c7fd902f070705ac043842b208d061679680d926663fec0c2819f0d32402c1c183390c991aae15a91868d371a6c06e80eb1e151a6e76280e12131134e3b2873f0a21030e87982190006030406c807f01863dd4269931b0cd11a660238de1253119a633481090f5a3bdc06e90828cd33d0406e8e8c89a743cc03f800301b2030406192ef21e6086403f800301b203040618f75072e19a4982816b09a607443d8466981820364355930502d6021c33480e10d32458421591648d33086434d83fa8cd33bdc34d8e9e89a703640b58087072e086406084d30d32081c105866b01c203548b08277896e0c42061c219018619ec98a836704f61b3c94192cb0cd24bcc98c92848187067c98f869904ee3bc40618e6284ef086413b86aa8d3308640c186ab260a3bdc34c8e9e8d5708647348e1d0d330d9c96586ff04f509de77892a7052609dc367913725f2)))) (q (q (ReplayFast.packedGroup 6 0x3340118153019e031404880950126150c8c3830f041a40a48118eb71ffe0a5c1c588529d6b128404d8eb4a30f0334011814b22c7033c062830d228940963c689138eb615ea434c807111e03340118897067a47140a588691226451279dc2371d65244e066802302a6025404985470bb617ec489884d110a21d4138817b2049244e01280cf019a008c0a985dd04ba151c04a8f3b06ce05ec4189163122545161cc8167073922f6122901a916f024404a80931d4e3fc40d38f2490d3201c44780cd0046054c44b833d238a188c06285470a8617742ed9145041a22dc0bd886906fa230445e918710a524d63b985b690d30254049884d10d222140f082711fe1201e04888070c8e025415e89351d7e03340118153111e225c8e28547228a17ec0bd80932095252e15e80cf23a124d640386230f1a1d6c32d91cf0c8e025404882bf04660af416e85ed126a3c9c4a551d1818a0c428e7c8070c8e025404882bd019e03141888647012a024415f82bd004603340a5809706b64b028e2cfcd0fed46a67be8634a30f15ac88ac2710d5b1ab42db433d912e223c097833d2229458e12290d6a22b46a43fb4ebf8c8e024404a830305790cf6447833d1d7d24560bd8914867b008c066814b222a054c2a3812f0c461c2c32286e30de60db40bd833d10e944561ad9114a0731724120861d06650cf6316833c9e4f159c2be4ebf912e3afc3fb88690c461c2c380838f03b63a1a75fc623111e04bc18b862d067a3ab638586e29d0f02440498e871d59201e066802302a6393c44b888f1e4e201c75f8ef91e7747448b14ef9812202541b38ee1034a3d7275fc09120723dac0d28ef89d0f3a1c79d81a51d7d40e60499038a28b223c44b880710ea18b418b812f012222cc1be9145067a3a1c1b690318dd61b8a793c0cd0046054c44b888f20623c9c2a180cd018a08348e74f278c5a0c5c0978f270ffa0df48c34f27804605ec79391629d5b3ab47fa50318046223c8e2811d206147460118f27823a3c9a8e7c7f702f6458a8e2c0cd0046052c1ad839aa2c7024404991631e6146a618b862d230f0cf431a91858cbe1e828b2c68d073d458e7ff81a71d6d45860bd9278a26f131c2434e4f812e024c26e8526915700cc03892cd0f01225e4478023019a052c0979137112e393c455915b83ea0e6a727c0910126191c0de48ab812e024404a8093065e19240db861d0a7614bc0ed85c922b6451445588b31c9e23028adc097012a024c4378875110a393e21d91171c9e458a882c091012614d40fb81ba916f22dc1be8878a06302540499031220a0d9c89c51458c5a0c5c1be9236a26f02440498167036d225e01180cd0296054c915888f112e076c0fa811d0c82223447d88c70c4e44661be86d2912f024404981b691271974277488f8046223c3fd8091012606dc08e8091012606f4323853b0a5e224c44b832f012e025430e85c9113a10ec8a65115862a0cba86ec1a703423ad23bac7750f0d43366f084ec9deb40c477a81a320fd223e4478f278122024c86648998c4618da447c023019a052c0b3815306b6223c86e81e111313ab679381a71d593a1e0d081a31d0d437604890dd1e8a443e0d28ec8a1bb024c7ff48998a862262866cf672062069477a50c985ae089c12b50c7809e02da862cb4716660f2c590422f84e21e3c94e836a845b08b41178620a183461439e87490aa5426e10f8256a1330404262509180b608543254077875601da841c261042a08ea839c0fd03a6035a82ac2d1054a41161108288a06b03dc8c9502f80920202805c56723493f9e2c08fe3a34618d27edc5670afd3f4e02892a49d13115c22a8e889f9b188c7d5d2b5231d3e7e17491b49efb17b432d879c9eeb1cb43b84f698aca15ac6284f658dfa00427adc4191fb13d4e29781bc9e9b11ec6fb4f41822e494a796c64f0cc93c6e97392c69e1b01440174f0b8ae21882781c3010baa02a415e4efd83aa04440a94ef784de0dca189c2b501e602da185c31301960c2a774c2b706653b3e29d80b1037d3b16101839a9d6715942be4e9f899613ba73ac7610ea939a62b287570af9398e0ae8e6a9caf14c43244e438a6213da71bc353068d1b9e26b86e69c57172c3244e1d876610221f6c7510ee10f8e1f1801b07d9384e3c68e078cb617c26fbc0f5016d378639887a692830d7c320493d86b61902496c52b09ae13e248fc72b0eae15ec30984ec9223135c27e48f586b60cd2474c4d509f5217625b8560907b1e343b985ba8f6b0a0c1bc47b38e9215423d8d1f30c691eb6398879f0c691dd639684ee8e3b1e5c31a46c18e921d2c395879909de183c31a46ad8eda1e3a343c60d0c69117e22f871d0e821b5c044808d0d0e24f42e786ad12591a1e38e87410ee61b0222fc45f123e1a1c48886d18a521922343c7750e3a1d043b986870da11dd638e874308be247c29888f50c4e1e9a343c687128219243ba85cf10b91e8e299910a8eeb1c743a086d70112023414f82e710791a1e38e87410ee6117c48f877511d214cc343479185fa4bc23bac08d0bb6469c49e46878e3a1a1c3a047238bbe035a0fdd2bb071d07be0fd81ef01ad1c7e3cc918e8d0f1dcc34386488e3b117c48f871d0a82244238ec08b011e1452359c30306b60e7a2dcc3030739146e18d833288bf117c49e808f011a146c359878f0eda) (q (ReplayFast.packedGroup 6 0x204e31187fb8e160c3e3cb863a821f09741ae830f021e1fec4098fcd1099204e41a82dd1026188c429484f8ef617b2409c0cf004a09541cb88811112024404981b710260d8645b8e8706ce0d8241ac091012a0ae4119862311321834316887d103b477c2be47fb86ba0c3c432862d0e3a043c427825d06ba0c3c43288350ff618b40678091012a0094049875704aa207431a879d0d8e196c437823310f20af416e839704ce3a1c1b083391cfe06840d28e949103024404a83031df121e62e7889d1e4e226a437c091012a0ae416e83030bda227a41ac091012a024c0db81bd072e20c632382bc821f0d74187810f105b3f3443248298122024c405c53903791fde048809310f11fc604880931ea51bb6298923886d73ccc0d18e80821f20b4087825d06ba0c3c43787f10dda0a4c0128015048202541b58237215d0dae43e862d062e0daa376c293004a005412080cf04aa031404a80930fee08dc1ad880b10fa49d4414890f02f61bb48074829819a03142948209116d1fde067802504aa031400a80950126401478a90b50fee4c8c49191d311d51fc61498025002a09040678255019a031404a87f1103620e418b883506de05ec78a88310a5214b41ad8209105120d6311927086c3024404983611d0d20b61ae830f04e23a4c2f08899101f18b431488808d3b04e40908f1c821f09741ae830f05260054012810f072e474c34e880f019e009412a809501263e24807901d203e389419c888e8d3b00548e9839710de033c0128255012a1a7410188351c3223ac41689151c920994869482d812e024c3f8881b0f8a05ec418853f0a4e0cf441784c91f0a20b248ac26104be3952475c0cf004a095404a90a1215a3c5471e888f84c6206a41ac3970526024400a802506ce20d41208eca906b0a6414a8ee48d3b0334062835b0411043e12e835d061e21bc34e810f116e4712414c091012a0d6c11b87f1106a1f1441481df01363af2087c293019e03140878e2b061a0e72087c29304e2043c04b8093122a149c420c61f06651a761498015004a3b34138869d101f3aa4120888e8d3b0a4c06780c5012200540128093061a19242e885cb11d6203c42082410d3a24c2766c09501263e2404a80931fe20d6c45b8f2502ae1f02754c09101260a6414a8ea89d973b3414b90b89d273f344424e85846e3c9a45bc095116e3a140d181a51e6d3a1645b8091012a3a140d08ebc9247024404a8ecb0346413a45ec17b11791a7604d82371d450dae34e836a922b2454407486f8122024c43788798a6a07f40dd486f8122024c43c886f0a7606f243cc0cf004a095414986230122024c3fe86470a5e06dc0ed8f8310f224363d3874f0aa521e604b809510f2243474989229f07025c00a8095004a40e2437c6231f5621ba78ad0af1f4e0ce48504f138876144219ec097012614ac19e4eb59ed60ce47aa4e7f9e2639fc0d18f149c9f18cc910430f84ba033406288a3061e3e0c40b817b1232393c294852b125223ec1ad87ed041204840ef8f449c9f228c12e830f1f06205c0bd8919111a025c0498e4f0a4e242c26484d711f63ad47c2c63302720484282920909dd3a4e138843b1d2644227c1c7fd0a7214ec29788fb11de246431384cd1bc213b41e789389d7f13342774eb586b61fb2749cfbd06724352714c56704e210ec2dd488f812202540498ea3200a0a5c803433d89ae149a187c30f102e223406780c5004a024c12a833d10c61ff429d85351d7e23bc4948953098a128481b901706723e523fec091012606f219ec849111e386404987fd06793866149810f802a043a44bc43b20410cf61498015004a090444b430f802a0094187829304820cf418788979092024c804888f846e24e2187c88d062e218c187833d86b60cf23fed00306723e12376c3391c3209847c2433d819e009412a819f111a0244049833d072e0d861b083391e263e0c0d38e92867b2124062801524ea1fb40668093073a08242a1890b02723e1c70c82631f150c3e0628091002a0254049836d0dda1d441ad87ed061e0af415c85cf046624e4793894e861f0e5c7c792751fea056c714425d84ba0c3c44b888f004603340a581530ffa0cf41af881690eb162c31047fd8c82205c0498547123205ec816433d82ce3a1a12ec30f111e008c066814b04ba250419e43618122024c7f78f23034e3a9219ec88d06fa231a12ec88f019a008c0a9814b061e0d8419e88970ffa05ec04b8091127a223418b854310ea09744a9902310c63794138894f1d6a173449c84870c4a124c814c78d0cb617aa75ac95312520314048809311de131475a4de5812a024c1b78de524e1408e4a98929018a025c0498807129e19242ea88ef098a10ec2509042900f173c324425d911a0c5c0678091012a00942ee85db04ba251c4a7856b100e22cc4318ef98ba60af2459c27106de16dc377c7730ddd201e04a80930606201a43ac0cd00460c3c0a5893d111e22341b0833d112e1ff40bd80cf012a0094049914510ea22cc2ee825d128e201e4248807048a403a459c0cd0046052c49e916310eb008c066814b228a0b741878ebf12a624e4434c62510a71dfc3c64807819e0314431830d04e2176c4a747fd8fee205c1be893d0ff90d8601180cd0a8e054a19ec91910ea0df4320836111650c3e44b888f067a471440388691df2) (ReplayFast.packedGroup 6 0x8400983e68a07185c3088502a3b347648eb8e0f00ca018490681591fbd4836707920980ca3dda8f4c15b1e39479e03280611f3a056479f50878ba2421c4a889330ace3d4c31d51d9a3ae1064707841100ca008400991d923ce0fa48b551e780ca018402f84d502da24b48f44e238a5a388a8ecc4191c1e128c49f87eb0c761e5c3ce87570ece1f7c3f491d90bba1f8a8ecc6290aca16242bf82610f85475e70791d180be019473851a78baa02c42454e0fa34e24fc70784110b61469e20b916380be39f2707c413082e017c7078e6ca17f0e9c2204e2381a200748d881969c1f0084009841107d2104485680d11c1b434c6ffc54d1bfb14ac3244dfb9bfa383c6fd81a31c1937f66fe8dff034a388a6fec1a7034237f2856c021002617441f35077a0ee21da24acf2d00e1001600780050929421e2e885cd12914216181839ea0ef128c4434135826a04c4939504386ba18fa49fd109128203440638061041e436c49f87c3103245148568fa10672421249fd0db01a22504063820f127e42fc030863d20861f4c83b9162a087034c06380610b4a168c1889043228a098c7e3815b20e9410e06380d30622018c3e8904323a21fa249fd0bf1282034c06880c700c6017c72886410c7a0d741078e3920ee16942d183111cba0d4c8219087127e42b285fc941217e19041ae835301a2031c107806300c2017c8ec8e1f1ca238e48d391d6a3b30194031841723b243bc8ebd1d72422410a8ecc06500c2105c7ef815b2129475e3ee84a30fd1474617690dea1b70d4c80450a585da0e52726c06500c6017c72690a504ca436a49fc93f05da22ea85fc64106be42fa8e2c25f04c2397285fd1090c824714031835323a242fc87a90f90fba1f4406880c7041e018c83281e10f7e1f0c069817921be0b9417687c70fd2483c76784c0a17f1f0c06980c72086098c9088311226a42fc89951d18f92018c030805f1c3e473e72891c7867239aa8e2c0d12212461e063820f00c2017c8c38e1f1c72469e0ab8e14a30f0344063820f00c2461c0ad815d1e39461e03091639f4205647a2514580c6018402f8e511f6e056c832510986ba1902869c06500c2135428650bf818e48442d184c6a0871f0c82187c8a17314dc8854e1b82ae386a85bd0b71e33056c0ae8f18a16f3ce40ac8f9aa15f031c26385d10981421e8438245215b20cc0f1881ea143097c72f508790ee078c4334f1f82b6057478f5077919e1f4c0f188a4a09f0ce48435043848a1f8a81cc4730c9140de32485390a760f927cacf951c7540b62978648a047018c02f8e4b21b20994851501f84c6098485b501784c61f0a3d9ce950f65403e31790fd248524560638914a013018c030834a800f001c1265007a46a0e3a802c61b0c3e08c2801c2911feb0c841ba4ff18a5e06fa7dec4a9238e1c9a38dc04701de0202387d18d09f50f4e246845508820f4c387871a8b27164c84d4f95a0ee098c8334f8f875a112a7c5c52124a53e2611582549b57137c6d3c3bb0c41367607780828adb150c2b64c8d814a0fd22b6c62b0ada15046ce4ab18f1a1dcc2da46f18de2241e3a185128adb18ac306860f0c2218b43148da7120e241461e86230a8a17942f080d7156232341908dab0a1e241c482837306ea09bc0bb856d1aca46648d38bcb8ee61d022b6c0d709662f2c14580a90baa15b25e5c0d70052065c0f780a707e92ac66d591af1aca3e242ea8bcb156222ca7c4c4b31b56143c55888b3179602a42b6c56d23ad2ac60bb817b24022ac27c3c06100be080c0b64f8380c6095c01280d69ea71e5c3ab857a9e6f0c5c0bd920c9e4b159c2b58d708e771cec0d549478136251a78ac5f30c793be626a86209dcb103c2194ecd89b20f9a765c3cd1d7b159c2bd4eab86a248b2754c3cb0af53a561e6891e89d7184c275857e9d2715942bd845d0e431c843ae4777863e0cca24cc4990eed3a1e2b585b49cff175405882bc928f06b435184f0925f005c9874889846e0b94151487d809e02ea407c10f0c82203a41cc75f0d92099a407c80b110216a4067802504aa202c440810f101e22244228de51285203e4058881012e024404a8947101e21f42e785c910720af415f856305ba08cc2f68e250af921f606785e6901f203c4058881019e21f431a87970eae179c04b8091012a173c2e4892f057e158c119857c90fb033c0128255101622040878de50bce024404a85cf10fa0af415f82dd046639262f68eb31c4b1d443be4947819e009412a810f128e22344248de5848a439a44fc3bf09f5202e405882d913e20b445148b782423a7a405c813113e043c45b83171c4a379419e891910c602440498e491016205a724c8ef0122024c04d817b1d55379629b8de52216253a6f2c86304e214dc19e89190122024c6f2817b037a205a712c813113e218c45b831711f6189c7128e490f1a1dcc73f894f04e216dc2b389389d0318c42b591aa9cff025c04a85cd0b92158c2b791ab0c62251a724c097012613242668669123138960878813113e212447788fb10c6009c00a802512720fac12083cf046e42fa70cc2370b0124c62b286252355248e1d39272922b17e4263490f89420e1a475c61f065d22de409888d113f043c320489b84060e7a447c4ab0ac121e61e7857a90df0f3c386c70d10cb1cc4276484d8e621c3241ac3cf09d9))) (q (ReplayFast.packedGroup 6 0x104406880c70042004c3008e790ca208247358339206e19ce208806300c2191c70790ad09f241dc30f834c8ca310447bb83c300be055c71c80631ca203440308021003a004c00f929b0ca20e5c0fe8e5d1cd6192419c8e0f125a13e41f381970c3e467423f8375069a0904949884a8ca3104494d81c300be3ddc1e1815502ae38e43008e79091e458c0318e5101a6034406380550042004c103819f0c924ba470790ad1cba48e41f382c701da46cc229847f250a382409b808900764a42300d2c123824b0406383f1a0721302123c03b0112041c0e2809f01ba19c433692830ca219d4123813a8787017c1e18e6487cb4b04063847709824a6c32443c3a46e070c20a91410822008400992c120720f9a0e1c065228e070c8e88065078644b41f88f770c024742093c0c70042004c05a83e5033e049a231c0210026118c8db892d07c918063c9810702b200d42089279025340fc33292651c1e13a409443f180ca45ec0e191d100ca0fc430045ff85d20e521f8c3c300ca104406980c7003e0fc4339855f09fe1a3c97385ff098617542e6828b0d9e216c42b83cd22d51b3e03291131e0d1ade1ae92ca8d1f4704339c3c3082242bc032841101a2031c32491c1098214ec104815507e20394032806300c23f7c877915f04c60b1c95343c38786034c97490868c2345b420c9178878701941e1917b072e034c0bc841100ca008400983e70c0345ac20c917687870e5c1c0c2b10c910b2e0e691d885630344063853b0d6d070e8e88f7700ca018c0e1907b20be0f0c83882cb0c020ad41c082b120a609840638013016a01942088649104a14d426088330936424a1c0c601056a0194324847908fa0e02300c06501a6031c00980b3016e14ec84b83c18c92180418642cb80ca479c01a8ec301b60b2c1e08671013a0a4c03280611f3a018c82f80d3018e0c241ad834f0f920ce484043c180ca01847ce810700c6417c8f39283017e42021c0d0890832424a165c0651d86036c0308f9d020e018c82f91e7006a034c06880c7003a067c30b819506ca42040e682cf067202fc976868f04c21bec829838107120c2414982a520d6018c032905f04320b2c06d8089082201540108013258e1b3c96e86510ce61e0422983c107ce42221e1d1d103860194031905f04c6479c02f806102da1f0a093c4e9024d070e0e1861123a20f0c7bb815d01c600d43c98107038a47e2308c54f0c211e4e03280611fbd070e0e1806522ed1abe29c83e48787070c8e88f7702ba038c06880c700ca018c030801d0026067c0d381a1078643b47ee8f0520820714059819505260d943579299054e432c88892df042a0b2c78d46af80c201947ee806321da44ac357826325da45721e1cf77033e474420c83c3034e019478380c7002602d405985d501a2007491181968d5f019416382cf22450f0e0d0819f00ca031c0098617207602d423e847f0c91079e81f82c724b5070e0f381c500c201940e18f9123a23ddc0ae805f08220f0c8df855925f205b497381bf0f7d0f0e03080650822031c26090af098e3f84711928a83cf47447bb815d006a104406880c700ca00740f384c1098e114c93c86af0f2614dc29d852d08e6065c30b87b9100a37dc1e18efb0ce2027c78486051dce098c3f74efb82ba038c01a806500c2015494f806f207e3bec7f086051f853bee94181070f36090c3284df780ca018477d8fd7013e041c3389155250602fa3c9c45300ca4a2c975815d006a3c24897809f259a40fa357c0c7082242bc3c984c083cf47447bb81e70d5e4bfc94f806500c643bc979815d00be10440638061207e05b43df93030a6a37da981c0d3018e019476784b108ee0c341f852ffa3a23ddc0ae806100be0fd497c816d0f7d079e2a791d11eee057407181e725f33ddc8e892f3034e019478352f3833e057403280c7002602d423b916b018e004c05a84770a66018402f816d09fe1f5c1e687de813f069c04f464f811a0864327409f81ba027a94dc021002614c494d52f18a6e4bbe26a84fca5d318048e152e7818e11ec6fbcdf709854b868d88208a59717fc2d8525d8536028292ac79d0c754886910864884970854125520984e246227bbd2090822008400992550a6614c41f28f768cbb19742765255a4aa482420880c7098211cc7bbc06500be38547bb84151ee1444e14b9112a413017c70a92550822482420a92cb1ee14956032925524ba3dda91bc065246e451c20b914ea2c74b3c8b152d5882a45d2967c41722fd4af606980c722ea181495e84c2a5971924960c0c708ea42b426152bda39a0c3295dc4750c914a9e0e692eca53714cc1f246dd8d6a1b726fbc0131bee4a562e98648a527034c02f801f05260a249498e01052a380a949c297053638f2942c905115e0ba442c527f81a6031c188527b831e3fd247ec3f721a623f2930c415082e1044063806322ea45c487484c70c0a49841c1527980ca018c877526184c620ca92ec4171efd495602f8e14a487076c0b6523780be3992850c61b0a19394e8508e52a44318042d8520d8aca15ea8ecc2cf25d9245648a9170a3af1044063917f0bba131a843c06522f53fe685786489d6314dc91c4e0f8042004c1f446178c2e3fe40d28ec28c2f069c0d08eb08c23476406891d70a9a10442518e0f00ca10648b586110a5a24fc84386488c23) (q (ReplayFast.packedGroup 6 0x13ca8aec3bb0af13a4e24d8e92a2ab0f3c1534de19bc213ca8a3d16722be104c8ab512f885a012c21a512b89a246aa891c5671039444e2b38ab0a22307840ee8a149eef3ddc541510f83c225aa3d8c7b10aa5440e9098516a1db14dc1f084fca197000447048a58002229246dc00111b542be90c836ea15b18ac31b509785a20a42849c675072942263b9867aa10f12bc06b5083a5a618d2707c1eb01ad182e398875c8c13383c304860b0b762f2c28b4e0f8f1e20f490a8e0ea1030d1c83dc1d50222065a83bc0ff098d36ae6d58450a04b159481250718ede1dec2f5506d8ad620f2835c1010621417e0f08acaa0a700bc194904189c2188281fc4cd0cf2485c2764747a42a1d1a31cc1210c7140ee7598c96a06f007c0698290a02f44941c84ff9a3e618ea7f0d1f30aad3f762b591fe8f5b1eb474f4fd78eca1dc42dd4fc381d23d127dec3cd23e121362b2884c9f3b07842aa4f9185da384a7c5c3cd1fcd3e1616883109eef077c4eb4f5380021ffa782c6251e093c6e315869a9e1307846824f058ace20f21e9c0e71f790e961d283d29d270f2c74946118926184277dc03d24b9193e02d864e9dcf4b548bd4ec3806e420a3d4c4cb1f090b360ae906c84eb0b3413a47a582ba1ea21a0c0330f4908a61148340893f123424f412983ae04a275bc53b234d133e0e984ce80eb03c403a479b80b21e6a3c0c0db0f0119460eb86509b3b011c6ce410b83ae042a366c5c30d991ae616b86b89c47113c22684d7075a13f2707c6130a2d37de16c80d6922b12842a848fd843e0952169c2d304b5239611b82691d66216e3ab86c29097005c01583e91d620f9a1a0c34104b11eee10f82588f7318742ce400581ca00123dbd26d00e11e4e1cb83e48e0f0c6c1ba400781ea02e2002c005000d1bee1e78fda81d303a48878ffe8d9f14c427c46bd944627f41e78a068c23105c30846bb81f20c4235bce7d259e45ea35ace3b1c1638841fc8e168d5f0f3c1e68b1e8d13365c1e78d788d071604339ce250bd9194608c8f8a84ef03bc13b460384420902300c621076215662b9802e894b0eac203449f874a115422044638b1e10221f9c2270d7904b61f383eb082213a4038868302590fc618485d306210f9607e8207041e0c2418883c38a6a4a521c1c6b50d750e0692b83558036101a153c6290aca091e7a98634838713142174001818e018420881c30002091c20a84171fb23fa496083f10002070c7bb841100c2091c20a8fd900be105c7f483e51d420a9c0b68fa1034e05741fa87be854f10441238061082e3fa420a8fd925824702123c06100be387a0f3c53b037d04f618c83328277133427641298a46065a04fc1a701ba180a044c47925150156273862080033ddc08383c303861044031806100be000401a8415082e0564044805522c643d48b8929b013e05b425281292265027e20880890386000420b841500aa45c494d91631eee0f0c0698561013e127c899409f80c643d40ac901680ab02247bb800102b2018402f809f02da0154093c5430fb101560448f77000205640e1805f00c2027c0b685590f6e1054208806300aa0fcc09390e9257a42341c180e3038a079a093c08908224b048df40e9834e068475b409f8aba02260e180890822000420a8f7702b2105c01a810707860344063806300c2017c49f87eb02da027c8b190f522e2049c10680e9033e48848819132824f018c87a83972266098c42340e981a2031c0108013041a0ac4357409f927e104420a80c7098242bc3248063056211cc1aa90e922ae0ce444540898822070c00080c701121304263809f24c211cc94581c3013e00042089261082e008400991d7123a23f41f4409f8822031c04484c108a6070c0008f7702b2105c03180550c761e7c3a7809f25aa43e423183e522fa3c4424883a7048e155a04fc4110002070c20b8415122a10440638089098203442398e0f125a022e91c854c811300040e18417082a10448b8808921a6383a044c1c30002105c20a9171082203442a6892d1c1d00067bb810703861044030805f0c02000471c816d038a022424783f3092239e43ec813d1cee434c34484630fae19bc73683c900861f5404f84691c110226300805f1eee0184000816d1c72018c72881c3238e1edc0e2805f00c63944083841101a6031c02a879b0d12022494080eb01ba03a473c8e091cba0f9473683a30086193c73e8e590c0a0a9c186408980c6017c72882cf1cd5000630083c303863ddc208805f0ca2458c73c8413091e39b41c0808b253619cc35b8001039a39aa000c10700be015409d92810d120224047800124ca382473b846f024d1ade02f80d301da127c72e467380be018c8e744a581a6127e974864881170f0c0e186511eee041c300805f1cf2123c2098e6d011639aa1c0c06300be394406982c725b63972045c05f01a2031c35b820d0116018c7288055059e0ce40e686732502129424f838111c9022e044808b1c1206bc71646b780c6017c7288055072e397473582c701da0ce40e692810f6e0d543dd4651878610442ae86b706b6194235bc0c70aba104426082b11ff11a3e1ca85570ceb1d3c383460180be0f0c0e18f7708220344063815502ae38e43008e6d082639e473e800d0ca21adc8e0465181a2031c26090af25c1180602f8f7702ae38e40aa80631ca2) (ReplayFast.packedGroup 6 0x13940c6844d0a4d49e69fe92791b09436686c8f6aa8c70c9419750a38646188280fc03500e1392e1d583249c83392c720901f21453ed608a8620864b0c7418f802e86470c8c1924e5b809e3ed2725ce4b1cb50c96192802ea8c30004410545f85b6095aa2ec60f09d9516e0f19458a893512497c54598936155aa2bc33506660c641b154558eee0ccc18e802e9c97099412f8e4a83d706240f581b8a8a7399c890826321cd514627083250c41513e29c918d09f151360df81bd03d6494a86ccfd502b239aa72dd0d9203e396aa25c52f0312149a707c1f31c1d51260e981b8830714ec0c15447a4a606daa22c20f036d510e089850ca87f126ca1f4df39be6384a646c1ef191a035aa20c2d5062150fe1e49170a87b029415e543b8026008402f806507d610baa1cc0130042017c03283eb086550de1e6938aa86b3bf40b65433892e1432a18ccb117f604e44e6542f886a44bc93a4cdb980e276c09c8cdaa85b16c48a9542b80022152a13c26f284d50a60c78526a6fb4df48cc5427887216eaa12c1ef0ac1508e1d5840aa843159c2da541f896e10d2a0ec43b1acd506e9628b30a833132c5a7541782723f3aa02c3cf280950562fb839ca827175c324541183fa14d42b053bda77a04eaa07c23727711cfe26593b30e7d4e969d282a2a81b14d4324540b8ec61612a04d2631d65501e0c38374a80b0f3468b53ff879e4ffaa01ceb319fd5006265936ea7ff0f3468552fb8c664bea9fec4cd09a2360a9fdc28b06e54fe616c8372a7ef12cc06b4bcb979646629fac62321594fce17f839e8a2b16d45e58514a7e318842acc5710ab14fbe1738fc6a5b70efc96d53ed87b213f29f5c05107ce4fa60168240a46f159c91b53e7a4aa15f29f2c3bf09fd3e6e09c8f9aa7c708cc9bc5217a42e1d529f0c4df1e154f7e3168fe6a7bb1db42db53db8c1604ea49ac625126949563ad9254a7b31334483c9070f4d4f5e18d9356a7ab1894385878f22461dec3b685ed052a4ea29e7d3cf0c754f4e3b693a8a7a309bc2db53cfa3463c9a9e6c75725723c9a9e5c6251f554f2631287faa6fb4df47ed53c78bbe0bfc9e2d2dd01ad4f0e30586faa597134496553c1879e4f02965d2cb0a254f061e68d0ca77f1d7c3649182a77b182c7ed47158e2a117233cc43b0cf14eee31292b922454ee617686731e4d4ede05681e6a76b18cc3b253b382ee06e231fc3530c7d4bbe29c92eea76312842aa53af85da17b29d6c70b0e0217fa9d5c1591f8d4ea62b385b6a74f3c9c9d2c6d90ebd4bd697a85f0a6c31a543a9485b9e4e216c136518b85d2462c9b0838ca74738942f84b2fa69a2cba3d9c4a30f654aae016801b25554e862669282a73f03dc0df49358f1a159c49a4be385da2f8a9cec56b273718c41228586a733059c0dc539787b64b7a965d2cb0a094e566d384508cf319e49c9cbcb0b694e4601684e6a71f0b64365537fa6fe13c29c6c3cf2717477c75e5389846e4dd29c3c3b107cd4c561e79314a70b134431991aaa7070f3c92e538189a21cfa9bfc72f0eb63af239fc73f25914df690a8754a6f702f420753798c4a448a9bbc4a10bd54dd61e7813b26e7182c2c053718c4e477c37d536f879e4a429b6c2e726d7091486f53698c4e1dd29b3c2db1f114d960c78374a6c7063c383534b89424d2a9b0c65b0e091976265865ca6bf0fdc8bd535d8c464d0a9adc28b04420cca9acc4a11c254d5e1b1832ea6ab1e3c90a870702ee144a9a9c115029d381e0f182ed0aae381c3a6535181fe131234dc69b0efa17aa9a7c2e91c254a3e9478510a69b078c8f9d1f30c894d2e17385f0a693137c310534782ee1c1a9a2c31b06ba0cba9a1c2e910a54d060f1890ca67f1d3c3c1533d8942126c65e533ba6464ce602781bca3f713448fd53378876145299ac3bf02754cce17485eca66318c4266864c8ef31d843bc532d85d24cb2997c21f0b394cb61738b12a653482c8cc532783c60e52992c4cd0a254c8e0dc81bd01e202da304c43b0c114c8630790cc8cbb197431d4c318c5a18a4618531f85ce384a98ec2e705394c6e172838ca63336cc2668d8ea26f024404b80c5226d4c5626590cc8fa700043e95313a60a0dca924c0ff24914c462b585b6a61f0dd41bb809526094c36049809506ed4c161938329005d4c0e0f981bf01de05b297fc20f0375481e1bb8095240d4be60dc81bd01e2083a979c45109114bb624480f5098d481e90382d906ed4ba61b986cd8d9a1882973c78f242a4662970c43b1af14b7e29c84fea5bb07e41ce52db899213da96ac4070b394b4e1908372a59f1c2c38083949fc33f8431a473f8e7e1cdc8fd52cb8e6e1cfa2b9c5730c414b062e892d6a57b126c2a852a784de20f294fc09b0d554a6e29584d700a213f2949cd87178a3cec5a24fe39fc63af2948c8651d794a162659283879a3b2c432c8650eb94a0626692798996367a924c53b249140fe1e7903ea4db0f3c86652658ea21c0a930c05107d1497626690cca4b70f3c48f5237846e4692910c77124331d4475952178996195a8afd15f0eb9484e2b28629234947e63188656a3e71c2496245258a4a18828f3c0d5040d433631390cc8c7f167c31f41638e661a540b151d98c4a18da8ebc04d0175369e1dc8da6a3a3026c15051cf809a02d28d3c1e10da5459e16e82baa2c7097c1c6515f8e62))))) (q (q (q (ReplayFast.packedGroup 6 0x3b06313870a9d5f3abc0d281a11d813abe75781a71fed3a2e7958e8a9d073c8c7414f319d223cc40d18f449e6b3ca40d18f3c9e573cfc0d18f2a9e473c8c0d18f34a843069c0d29000a6cf098c76e4f1984c63eda732cf191cc94d7e01383e6a5b34d9c2ce52c9845a0a22038c1c502b601c2154c2a90619107620e84a4a58f04540a952a18ba617445de809b1a2d436e00b90da86db0c5c1b6529783ae0652922c1d902a148fe4ff91b99ace04e461650db80560f9a838c4270ac13e468dc85609efb173ca064a85957225a40f18a849e5b298451e82451571089e11382d704a919f647e8049019649d21d9d2f903a206e2088c11128f9020607b820e801f05440a780c9002e0202005c3b3081d002600483fd0016003c33e4a7d94fa078c0f0896294fb274c0ef8a7c9df7174c15d4eb5888e19a2726c2db04b538ee31288990c1a2072712c61b0a4e0eec226416382c613ca62bc5eb1c4a15ea27bd18d09ed3106270850c924f166c2194925869e48b2355c34f030108e62b3875b0ee608e42be46a1862e1aac1be86a1253a0db2490d0710b69247602894788cff077c2aa444180c24c3c088802e800b0b1c0024285850a09f437c40a3874e124402e808f039219fc96c86fd252e19bc22092c702f6028a48dc5d10baa0c2a115c22b04b1233e07b8560916b1cac38c489381ca01ca3dbc0e30f3600d43db48878622390243bc17b259120ce06985cf0ba6179a3eec887094221b20f2c317067501c607181e5254201c23dec7890dc60cfa393c3bf092610ba389c41522e518561198eb28ad305640ab8e3a895339d42c443a3862a195a11acf2d00e504d64198135046a249c000920f119d0d26449863485df0c5c1be833a85c71d5c3b78eb304734ea4119826f057508d648e85dd026b08e409a863d124d04d617188770002233c11c89251236019402f862d0c6a3df43ce865b0bda17ac1768493116a10c41ad83bf0fba3f9c09a823485c72494031806121b60c6449382e3069108e675a89250002233c2d189270472315c43b42e3869e310445a4239924a3ad400088cf0b46249c48d862d0c6a1e5c3ce87570cb617b417688b51efa0d6c3ee81351df608d616e823304be393209ac9250c5a18d43ce865b0bd617b417787970ede000475a85830f7a123c09a83a307fa1c4c39385e10952248422a9420826b0b8c177862d0c6a1e5437087970eae3f9c2bd82350472097c30a8569026a0cfa7bec9250c6a1e7432d85ed05ba1e5c3ab8eb500c6017c72082331df73c9c2f089209d6b247449f8926923b24746f0c629113131761df842e98af310445a8c51869e4022620c63b05da3df261dc59b28bd30ce1a8832e830702c40c1488f8a66223a614c52f28512fd606f8efa922314ac488412d806a04b209ac05902692996312890c890b056475a4483890a191c2414885883200e40384883809248fa31cc6271bc1140e312870a89670c0417d80d6835b314425986390a06221444185610a5214c429a85330a8615146208c3314ca30a461d80d709a2048427787290e66485435485130a2205dc0bd8bf518ae301c0ee909d08ae06b262bc39d0602481a628c4b30c72140c06a854118820b542b085350ed22fd41ce8c070a6214d46198a65171307743514af58a8a4fda259c639171230a42558c1b0a8630ec2598155110a220c2a280d70bca315c2068af5010e0fdc0368e709713150c61d8b89096e306c2fc85dd18ae10349af4b8998762e24229863902aa130c06480fb02a2140c8f486389713529c25b8c5d092619046288af50c4a3e445c446398c72204c62f46398c724912a56c2ed236949162a18641248a317aa55c15329530c7c19754a7a7ea317a281c50318be150c92245038c82140c5c4c35d180d1da616c93f906ee045c0cb45038ed2140c62e855b15ea1b3c27f82ed0c3e0efc339833318a226ce11985808ed3140c62e8541188230cc31391bb26862e242ea8c51270630a231cc35f1365140e2ad88851106140c61985410a8615146208c3b0bba177c3918c5703de08043178a65136618e462f87399e2a1922281c6ed1876150462084d1294e317c908920f18ae306c628862f1ed20fdc31285850ec61da43c487390a05529e3769245a7ea30ea351c4cd024213bc3519244a94b0e6c1cc94a385aa41caa50c2050739527e0f08552a93b3d9c73281591f9d526e0259256a5ff024c04892fea933024404b8488a92f024c04b85269dcf3b9c73e5495828e4282a49c323208142de982802f0316138485b41f381de02da0ddc0c903e606eaa48c1fd07e9523e26b84db24a552360e79252a91700bc0c5930ea913137c1de50b78282046a71ad0d11cfa098487c42fd857e0b0417e82909c37194427c429d84e20a72708d0b71c6a386c70852ff818a033497f41bba4a606eaa3cc09728f1521ea4390ff1dd60a6485d5487a90e0a5414d8ee0a90f3b4414b90b2a90b031c0698308a9071374310548185a20a22a3fc0c9098151f60ea814ca88f0c7ca23547b84420a3aa0ec1d50222052a898cd9f283a36b2879d0f31cee098c8985479875a00ba8f4d4731e8a47a470a5477968a09146c4547586060b02a39d4711c3e05747d0547182ae056471c546f8772112aa36ce65223e098c872546b835e05d2a34c41904d90d1618c8344a8cf09c415054658a5e) (q (ReplayFast.packedGroup 6 0x549e1ef84faa4cb3cec93292c49c9f0c5c72741158a6254941ac814d022a1b3aa92d2c709f142067fa83212101241e0bd8906a76713349d985129dc7189c771413782420d22099c137026649caa91c5652735458618b9160a9e718942b291df1d514a6e09087aca1e309148784947879e132c0908946a2ef53cc8bb519f89ae4a6c92f4e618ac2109c0b6415b82b63982151c09b233e0a8a7d3c52f031e4c8a74dc6250c4e347a747cfa71d1e3a6aa90c0fd041d547e1228139067d08c6143823083030d4c0c0551d88762f2c2da551b82f60db2a8cc56510f1545e1199212aa2b189c486433ba46a0ceaa89c3170f1154461768ad4aa1f1df43ac939aaa1b1c2c3b1550ba9ce186c75a550985fe0e722fbc5f70c9118662b2862f0c3143162a587229f7716447264e4b80ca392a357c6af218a2ce27d3c0991d1e3e9c14d8fbaaa0f02f420351e78196479aa82c02d07d1431686286af07922ca2357c6af218902e607880b8a8bb517431a448b891614b42288482aa070d6c196550186b64892a7fc04d0379248e0478922a9fb0314066820ca97f09c4988537f879e4dfa82cc1e5297e4e6a828c5d31bf9413605e840a8cc30c5495c439186fa462433083909c6700b4718c2d9051138be7178e311c66098482c4e3184ca097c7184e2fa0a238bc131904ca9f700a400b8240a9f3012492b53a5a74a15f2a7bc5cf05060afa89dc5d12335441e2e983030c0d40ce89d910706ce40ca85ac23f0a353b8e09087749da72f9c5eb84a117850a5685a8eed1da60a5477154f586060e62a79d4c9083239c2a78c1e30aa5315e2b28c568e2b10ec38a8524897b12f406b54e380c6538aa77c101098d53b61ed8f2293670efc4d94835899620d2a75c017264553a694d851aa9cf111c33353d9847e0cca924c02f231a0f64a144487818e492407f891d090d440631393d88dab15ac36a50bd80be513a85ad0b522020a6485e50b585360a5c85a5479809e51e2a72c0cb04a9538e10f8f0ca9c30fbc21754df86563c32a20c4c329ba473292cc22724b20afa935c5fb2881093e127803724d5533e1d594cea9bb130c29984c6a9b7173c16054d982d249d2a6bc5970c41224e13188929f6b08b414843fd874e0ff2089c1131f6949ae9358072a9ab017c07c80d69e1b0ec478654d383b20532a68c42b010d533e20f8462a99b02940df54c9a99239b420b9170a993104c20a8e78a98f09c449a53dd862e08ba7d4c26521a13de62b285889edf11ac3244e8f9d1e0a6414a8e9c9d1f3a5c14b8fa89d133a247b74e8d9d1a3de422c8e8e9d1b116c22a8e8c987730ec2cd802d081d1a263448dd4a6cf01441f548ab81b622aa09fc13f0235430e86190e704c2399a2afc55f0d7d382e77693671c15419e0eb851d03311ad67b18f950d6a419c13194c6a0cf4f7476e4a3d947a5322827cfa3209e419aa65c61d06560c7418f83bd00a600ba51eca3d03c6077c51a4a3d9626077451e54c9930625dc0f089549ec73d8c70b82631ead531e77683f91f914f761fc8fb8a727045c0ca509383c6424c2a94e6f882e104c7375313862e0df411750fb84e243ea889c4a10aad41e61388edf85d23cf2353c7a70d4e06a2753c4cd024213ba44ec271012e024404a809301363b7c753843b02f62272798c0e91e6115b62b6889892530d3c1a3433d8fda24a419e88fb019a0314463820f03c6024404981b71e8a048440b4fed819a0314048809328893f2e048809525853d2e21d93930a213cce14c82971e953c8631291129d7709c483646d5853a09c49ee86d49d734a748c4415ba0f2056c7e5436b86d63c82745ceb91fda06947994e558122024c0db80cd018a0d7c10785350ff9248e24889229c7f07849674e3da83e0832702c1a51d75380e986880e8c2f185c7454e019c0638f470082951c0938f614b82991c7d380e7018e3d05363952334c02b09c64a5c334530fa61e0a04989530f805e064c98754c5879e3af2a61c073259b4b343c0502f81ee40baa60c8811015093e10a8261049d118623087210b0152fe32f876aa78b12cc9e254bd9f56285aa5dd2630af503be219843501de11de23b8594910b039c44244bd897a52e2077c0f501de10d2a5cc2010ac1145621d8514a96f0a0c143824086e30dc408592e8a2cf0df48c4838d04de459aa5ac2ed27970df48da4fab942a3eac2ee8a1b13064f2c312835d13aa52ce1768852a74f140c3805255a74e0a727d5d255135a28543128faaa9630b7411c5443a88650ca7d5cfab143949569e5925504660d4c1a794568f5b18ac3d6525593064f2c1a9834f143a27542ee8a1b05da285492a857d0c1a46a29e5d3cb0c8228721dcc3b90a3e11429e5d3cb245a26b29e5d3cb14291c7648f871ca4cf006493354af8b6245caa53c23323c1524e4098a1ca7470c7419650ab883244a2729d493005d16662cc94949c8f4e8c2c046dd83ae0dd20f2c24503c90bce1798e531c8d0bce179826304c242f2179d0ab04ca438211dc0e5058a085c01b829504ca0bcc36e823aa8fb18ac8fa545f8c4a2b120f9c5290a6a065a023c04703e514962688f1286ef14941bc41298b9e0a0c1bb83730c3a045c09485c8a85314e427e4ea5834e068475252b188860ef27fbc2d905213cfe318824505dd3cf68c4837d25613cae861912104be439a791c53709fd) (ReplayFast.packedGroup 6 0x1c9c457862b0c6a1e5439a87970e561d5c45286e70a8222c41a488ad0d9e187c34883bf2a8a22e21a4c4d10c560194030805f069247c428283bf085e15740b694710fa11b9e96c872701a204d42a688c5115e18ac31a879f0e9e245445487970e562294030805f0dce4b2492187b08e4f4b6446288a500ca017c2a388b10a8604d486988ad0c761e5c3cf872b0e9e04ec3938550a5b324fc96c8543115d4b66452924d1176018c030835306be219c92887d0a59322bc068854f018e083c3e8806100be22b4a398e9ea57b018c030836306320d328c2c2651ca145e645284b700be1694aaf4fe78a6221727c4c18f1f121ed49828c289f13187c272828706f13b1e31290249cf7135c34f4e73a61a5292737c62b0c5a21ca389c64720a918463088e7b0e2645e2387c4d1187d108630e861f25b10306913861d0c3e0d6c91688f5244a48a427d84f90c8e14dc416870f012a0314067825d101639cc7c4880f02e203042ce8421260d20b602f95988e1f23d4913861f09f60d6c9129229063e24b40cd882d127a3b1c3878e6f1fcd42160288084a0ab1724819c2d925913f9e2d8839920aa40ca739c39f2a8e0af2737c05129ea0902416c35b1d8a489c30f882d09f518463088e6f1ce520b68c2835b244a48b44169227127a23d418f861f1d8e0144acb959b07ae4fb47f38c7d190a126c8a794f5097d3f9e1ad922511ea3b1c91692270c3e0c7c41680512b360f5c1df82331fce2fac9ef8c749fcf46141ad922511ea3b1c91692270c3e0c7c41680512b2e566c9f683d7077e08cc95e862d0c6a1e7c3a78fe71902126ca2c914f03b6421425f52bd97da4af45f9559b805e220caccc06102e1565e47a8ec700a209028c2d185077e23d4119835b244a48b464a893d193a16043ad879d231e2fc28c2d2271e87187c27d470faa4e518c1eb870e9d8f0c749134779a73a1de42f641e586fa07948c292469d17176c37c436b9d160daa751cea3034a068c7a14ea39d2206847634e8b9d16069c0d08ea2ab2b14a429884e6ab271b6414e555d836e1be49295475a2ea45ec209917ea22f0bb459043ad89a2241a041c049075a087c0418eab29f1147e28f946ea1470dcc929503f887640fa729c2e505da2f9a075c6250c4e364a070c0e101d63b223cdc2ed05d228ca38bc5d322391a4629884fe8cfb4d2472943ad8cfa1eec75583ac8cfb0eb4755821f0bca09522e2c62109cb1394271802e8b2f3184682837d1955109e06f803b02110eb62cb804924ea032c84d80fb075a109a2cdc61b2ab9165e02492750196164484d44278b3610b21d6c42907590ff6046808f222d0ee65be8ae505d22c721d6c3ad05b623f4916867d1fd50eb61d6909f2602454a1d6c4210822012402f84272b220cdca3a90c90b2e3e043cd86910e2e45ec2c1809507fa0eb42e283b9214551d6ac894751d5647baa3ad4752b22564caca43fd891e0ff2acad09b0092087c02f8eab063249d43a280c5057a0ec4a6b85d5231a0faaac9d5910092032c7559274ab23087c16d8254884f109c8bf43fd87fa45f233ec169068619f2ac7c1d30ac156362b58f4aa7a34f44969459588fa1652982c4492609562e1fb8616ab1332f454e81e11a914b0e14192c28237139408d4df7812a37da1e9c03704c20f4aac3cd111ac20f346b855858192131aa72c05900b63ee2041d4e50105560e02583eaab03169c8a94f339e663a42858c03b01be0a5c084c109034a42c29c9d393022e03442218324aaff0d3ca5253a585ca08dc9d2557d879e457c43c52f381621754979551d89a205eca8e4ea98aca3aa2807c4d1201d0cee19d838eaaf70f34386557983be1a8aabbc1e12aeb05ec374557382f65562ab8c37d0ca63cfaab7c37d200e3cfa818d55920623cfa0b3c167041555b6312938aa50f075c0cc4775899a1dd2374c37d0dd255625fac4a10be10bd65fa928705e91d1e9928747293d55ae07b9306891302642444323864600bc2bb8ef8a6bf00549af4f9d9446128c7ce556986fa1bc2ab3c2630d5d559652282ed1599558e30e861b028e046aab0c0fb24e91bc60bd84cd06db1bc41b6555f80ca10d4452465588ae123432a54d181f65342aaec11b0ab1556e18882b8aab30df41b655579e8e55562b48fa2aaa7078448655518962181a537c1e303ba29ba887d0db09f92aee8878ced1576077450c554f943627740f0896c9e1337447848accaa9b257453b81e31529552e30f8fb4aa6f187c85fc22d1fed149e94b8526822f045c0cd471589421c5272ac2792a6d19a61ae8e548887110c334400d83a60032248c491217d55262ea9222a4770aac91d547580924c2a9f6c53727d93bee1818efa83ab174ca3a419d83aa067223bc0f508ed220e02f88828e1b189c38642fd8ba60bf20f5c52f03d50ed61d583b509f9551e0788594a99314cc2b05177809e0eb423783e6a2d753248bb916aaa8b4ae42c0510fa21e077c0f18a86a21f443c4ed55438c4a38fa38ec3cf0e3955067fc924aa57b4af43a4874b0eae1e643438ea8a6434c8444c468f83c21a3aa9fc5372399182e2b288350c1621e2a9ec6251c2554ee2e983c4aa730df47275537a3661be27a2c1211e89162631983f70aca09142c455358c4a54ce17692ceaa63128c814552f8c620792a96d1df1e7554ae03e80a5020554a621b91e50869))) (q (ReplayFast.packedGroup 6 0x31c031805f026a083c0f18f948d33091c12782ed00c6017c06980c706221a62360c06300be093c06980c706220fc412385cf0baa3d8c360893305da19d2360c24f00c6017c06980c706220bcc1198001048e1b0417688dd12923c9c3ad879d0c7a25448ca890521a650e2360c05f01a6093c063831100c61a667b183f10ceb018402f8e5f02b23f221f8c24f0042091c06980c700c6017c009801f0fbe1a641f8867505e608cc12085d30b9e1fa49dc87e68ceb19d401087df0fa6093c12385a50b461fa43f182ed0d821f1c3398f3a8d8300843e986750b4620cc34cc675127e00843e98649237e14cc298943a8ceb008440987ea8cc749dc331889284cb187c27e424f824e0004132824f004220ec95e85a3104116862f0883e849f1684132802100020194031806100be19d42f0859d21421a6436084350fa6237446688db11a618ac8058feb21f239f48d4813901ca093a360c4930d811b9e09c8fa08d8319d42d086991086019403080630b3a42843dc834d1cde1a6a34cc06500c218f40108001018e017c47087eb086a00348f4467584ca20ea2d0c2650042000412380d1018e0194030805f0b42177431e88d90fc6251421a8211092604d410781e328e6155c3a586c10f3223cc8ca90d31201168641d85a128c109961328de1108e518441b85a510861894032805f0e161dec2f58493085e0efc81242659bc218f4423421180ca017ca0f420d80c6017c132825f1ca100860938351024e0004010821106be23820f2c2ed230500860f282330042049c1af821111f224dc3d8820d077e4782108cfcd0dcd083696f8691042107963d881e501a2031c10686590cea0084373824711ee049c0ed882b05da0e543818799231e0d7c47c4675848e07940108675100a1b9c3c588f90c5a018c02f882b0fde04d410881e11c5e0b74841467583ca0344063806100be05b4106865990821b3a0f2c021024e07941af833311f20ac630f922883cb079401086e7048e146c199861f245222548c7837d0cb107960f28021048e0ccc30f922910560b9442b41e585ba07942e982bb0a36176c81b41e58042091c199861f245220ac17688f680431b9c7e682b100420792213c4c528750e4e05883418baa0b020f2c127048e0d7c3e6895080431ec43c582b103ca13a43738155048e211c17288610ba600842d08945048a0d048d8943a868324dc43085d300c612b4945842511da1a640d883cf1dae404c2138f508043019402f8021002610d421984ad07d50ac61c9878b03ca1b9c030805f02da19d4423819f02aa000406980c700c6017c158948507e20a4c2ee89450d32091476d83411ca11fe638187f38d8a460a33ac4e90c5a1ec40ed81f7026a18d43cf874f0aae124c95b943a8727079437380d3018e0c44158c24700c6018402f816d03b607dc09a90df1f8e0ce42a98675072507963738fcd03ca1b9c09382b106be1fcc06980c700c6211c188936a8fe7254412387cd85da211a158c1e50dce049c158835f12890ac631382b10b4649fc4a88847048e0bb4031806121be3f1c19c94ac856313a4032805f086a2294255943883cb1e2c0f288870dce1f340f282b08fdf44ec43342b18c5a0194030805f0fde168449588e7095a10bc1df8fe302da24ec1588e2a8fdf0344063806500c2017c3f941e58f9a1b9c3f781e48fe738f40b647ef848e018c3f784b7095a04d4108882503c21efa3f7c4e901a2031c030805f287605b489d820c83cb1e2c40a806500be1f344018809095a1b9c3188247248e1e5c3ab842f077e1fbc7f18e1903ca20343f987110ff1229610887b0910f17744a24867896e50ea3e6c45309d2018402f943b096e08440b647bf848a4192373c6e710e61e2c9fa888a8f170d7c09346e78f161404373478b8f161ec602f806102d91e2e09a81db127e222c375cff90aa51b9e2a18872824f19043e88127105a1fac3eb862321a642b43ec434b8e5e07ee2b28912824f190409387d1105a1faa093c7d1048e018c03086e7105a049c1a5813501a2018c030805f003a150c3ec919503f61e5c3d086eb0e561c243d887bf244a1f340ca838d1d3e0684713955920221e2c7c647b1826a150c3ec91950f2e1cf429a854127661f6a093c7d1105a1b9c09a824703b61ec409381fb83f646523d8c06300c20d2e1a587c906fa48943e646e7a01220b437387d10f9218b43d846e78fa2076c37388519f9a1f2240fc547122d056e1be815a8fa3018402f949c8dcf018402f81728a0b23aca14434980c23f3c89c806306724392123c8a50a0a091c1a485a90dcd091e12386408a0b141437347278c5a46a2373c349048e034c063806300be207c18894528a0b141412385a3118a22e480488670c5a46942b385e1117d17ce031805f1c8114161a4824701a6031c031805f0466221c40f43498692177445d43498692219c12390088693176c45f856b048e031c0318013003e207c6f28245273649ac2f990230ec622e41718240848f22941a488c3048e483c4624247903e091c1a488c30bba22ec06892470f2e1d5c45c8f3b10a2174c2828e0d1159141645283491186177445d881f248e1e5c3ab88b91e762144395806500be496c45484ad2a9210bc99a88b0848f22941a488c30bba22ec02f84b7117215948bc88c50c52019421783bf048d0d2640f92d9118a) (q (ReplayFast.packedGroup 6 0x1784184827b0552169c1f18265079e40f41e08495079e0c340bd8426892b357c8aa8d56884f3b1c54c8535097e3514250917287e3178402f43c19a82455469d427b8bc2017c13d85e1061217841f185a704ca0aa41e7910d207a0c341b39158861b31f48aa8c768613345c6f08d108553349c6f08d2084f716fc32442758aca52ea132cd5304a337846a6421b879e409210bc00129d2135c0c78f891d6a3e9a108c2451659083691784ee82e7349ca028d52826b000413d41278942315a063c0c70bfd044e2e6922281a34cfc9bb40c78e0a196c99940398072038c24a4065831606da030d48d037d017e2d5863c807b00f414c8217013a4afc13a402181fa3e1200ec11302990006010800106ba1904000401386b63b12000c0130002211c03281350926018402f801d024e031c3e1817303b63f82063c13500c2017c7328fe0803b04d4010834f01a247d2009c001108e00840328493002612dc00e88430f861f441a780d10d35019600088370002004c063820d00420194108834f01a23f8c2d04211824e4762106c00110760a9c032c06500be3172093d00901a318b440c40c78002211a009d4610003004c8658001002608447e6886a803b3e1c0104013803a4fd400e850104220944009821b01a2222c2a687eb0a5614bc47c812710290076063890904a21fac10d813521a6151c47c8917041a205400e957911410836063890921a623e42a38917099a086c009853b11da0834394872b242a1d2413285110876176c4a6426591da04d448a8950841b031c476890921a623e410683cf126d031e108825110a2086c06882a9018e434c2a640c78026031c29d821b026a084413288711ff221b42a887dd0bba21fc314871d10f509968c7879f0e9e0c240ed8552818f086c12880d1018e0992154c2510026086c06880c70a5e0996104830884a30aa401040d384ca0cca031c3330c3e50a200fc3330c3e13e2009c013043624b491c80d10a99004e063821b01a20944186820900420d6c10d80c70026007c031864904824a541e040638436031c010806300be17cc86180d3060619241e0c5d5084d034e06980c707810c3610d830d026a0194030805f0f6247a43f587d70fb218ac32e83bf085e124c8fa430d80422494128821b00420fc41ad806100ca143430f80212a060c341cc43f1826a034406382090a8e00841ce82dd0bee0fc436095410d321fd2360c81511f2245c075869d82421dd234cc62d2a8246a440843f18fd61f2439387e8803b034400e8547032e1c1a128c3f1043604d447c862704a2076c48643f184a2076c10d86eb02690c3632480d3018e0acc2fb830c84a3008412882a986b620b2128c21105520c2412842a980c2017c44587c910e20aa443994730f590aa6010864901a60344063801d0a8e06e49299415073a0aa436543499c561be210dc21b06924a5425b85d31cae1e2a1a4c21b096e004c00f913b04821964a1d421b8042086c1a790090437086c409888a85d71334771421b80420d241ad821b0fd21fac2a087db231e1e743b387970e7a18b42a187d905d617843f3852523521f541738533239a1f1a175c7e3273615943ef42519f9a1faa10dc25100420554063806500be0c240fe855d237a10bc1df8543121223fc8c791a304350b868e38e1e84a30d24010806100be04e470f8699072e47a2127c2ad0a35091e0908f1684373af470c89030b9e2162108cc510041083647c91f10276207c48441f38a7a19220d7c61f0d9d049e030869c804308441f8802101a2031c030805f0026007c0f986c1041a47a41038241024e168c419940c824f007c0938021049e0844106805f0f72385403083f123d2034406382070f9a06bc704803b033e091c069801307ca1e4c17582e5013a19c495180631ca20bb43608241078624cc170823306c616a44a883370b06094410d93e68f9b0834093801f002600841f880d100c2017c8f4832b0d82031c10382410a6a06f477486488f730fc4010824f01a60344030805f23d20f943c980630d32098c0ac8f548f27018402f8e5d0ceb4eac7b0420d849e008409380d301a2017c33a8e45041a1e4c72e46758f9a093c010812701a6034413186750f271e4c3dc47cd87e2093c01080d301a2018c8a290a907ca083486f47b98d8207cc10880d324fe05e442e8fe70f1714cca1d46c187e2034401091868613018402f91e883e70fc401080d1018e018402f81f3041e47a20f9c2110042000406980d1018e007400983090d8249fc0bc83c307ca1ffc2b0853303e602d479846c1849e008402f86c106120fc4000824701a2031c72e82ed11ba0f0c10387ff03ba38e2360c3f1049e1a640ac8f61049e018c1318f548d33018c0308f191f8d19d612780632176098486f4309849e091ca1582e5018e034c18480010026007c12088d3046e42ea108c3f1049e034c063806300be1a641848f630cea031c069824f0d320c243c58001048e0bb417288550422217a34cc3f101a6008436080d107ca1a647a3806100be555234cc24707e2078c09a81dd0d32174ca0682111ea51b0634c85d307e2093c000824700c6017c3c5911d0c0e47047ca81dd281a1ffa34cc3f1049e000406980c700ca018c02f83110d821a6446e8f630f161ee47ca91c108691ee6030805f02ae0574710478b87e2093c010824701a2) (ReplayFast.packedGroup 6 0x1f42184c5650dd509463ec825104e605f474d83092482177421f8cb3152634dc69d8b2518260784ab7469d848a0cea21fc4cd087e1a7465c8bfb14ee1f8e2b286311e6d1a7634e87df9a8a3064abb8a988d3b13342b2869d02f61bac60a957912822692375c3170c621ace8ff95588d3b28dc52e83170c623f1479f430998e20c2453644b1aa5a2e42184c69d128226e2139c17d04e60c246368d1f175a176ca638d22837714ec05381ba861305f474d86b30fb23a6c0be830904e612c449286eb1aa62ef454f8c1f02f60c5c2ed8d5d0ace22ca375c6eb0e3f133448346eb90021a1c3c3871f14b912c64488c7d0d0e3f345f5427380be3a6c8d982731a3631b46938a8f0dd6241a139c05f02fa0c248d98e9b096209cc359cd410f0e1e6492385dd1a7509ce1398a9f0d6644ec4f895791a9509ce3ef8e9b099a220414986870bb6241c1398a9b062e18b42b391aa8fbf2a5c89d8d432af227a4359c35b29e912c602f817d06123a6c63884cd096231cc8d98a6d121a3b8c0ed86b3137112c625891070fbb17742d647d980be4adc0be425182fa44ec02f417d82fa44240be82511a4a32bc02f8c6d1a363a6c3ec8bad268632ba3ecd1b3151e1e3c0bd929d2ab21f469208c0e84a305f402f8e9b04a21f443ec8d3f19662ec49208c130fb70df47cf47d98fb21f6c65e8bbb248230741be93131ab617348d886f115391f6e26689070fb6292c9a18a768fb71f6c29d91b10b9a1f745cc93d519751f763c7929d062e13341be955902ee3e7c5dc856726f246ac1198633175e0cd42a1835f0a964be23edc4cd120e49045fd934304e51f666a88cb726862ed23e8c2930baa466c3e88cb3058a34dc92087d798261f561be91a68fa317548cd91b30fa22a746a49579128227ba3e8c4cd23661f4448387d394ee52d451b47d18baa466c149924117f609cc60a87cd83c2545221fca971a8655e44a089e884a331ec631870b0e02094421ed343172109462ea91b3233629b463981e1214a2bf20bec30902fa349c46586871f9a303a0bec05f02fa09443e18d411abe133474d843d177a4f546ae85cd2362241c54f443da3662a7c0bd9100858b2ec48d98a9284e72e048d98a5c84a34f2463e417d9d3634e463a8d531aa2133446a88d10f1a1e9c32d873104a2353c44c860d0c5634b42a18d43220246b481485ed0d5a3afc253843f087a0b14139925d008605f2128c5e104a11f267e68c1686130c2474d87758ff6349a184c3090f9234e46a08d3d1f9a304c3ba93788f933a6c02f830907821e4c3e18d5d26f208cc65f86450de61f2409e8c1e8f930c5c1be91892ab208bc137817b177a2a7c3e3c5d501620afa3e1ce9b0ff51ee632d94b10bd91e4e4098d528e0b0bb459443c19d360f02184ce9b06121fec6a043099d360c2438288130ec91c161e087050f1a1d6c7598775846604f23b8ceb729de0e4a393c2ed16611c1638287271f9a1d962f08d588e4f178460c4705899a159438282f7862e0bda382cde1183d0f063fd8c7c86130c241abc5e11a990c266f08d5280bf000474d805f06121dc42ed83c11a26342c4648c6b1a0e343c382835718191c1626687050eea3442382c7650ace18c439343c180be1dc42ed83c11a3631b43828d1e86af0d5ca5247758b3e410a3b8c30900be3a6c3b88d0b1a0e343c26685db1a261e4c3ba863f1a211ec679d823705ca1eb6ac9875e8f2731ac606878b242234423c5c3171d011dd63c387511d6608cc0c047718612017c74d83c11a36176c6918771242234823b8cc6d195e46bc2688d1908761dc41ac89e30a8634740f1878f20da1b4c90a8367266d1dc66368caf181e1e1c3728f3f16411d9e2ee8d2087830c2402f8e9b0782176c3b3938d1a791d9e1e78265204a48446aa43c18bba34e46a685db1a9e15ac21d8ab08613017c1e083088ecb232418b868718191c9e3b286570ee21d549d48f2704de09c41198efb17550c262ee83088e0b0004691856711963d2c2688d19218a032428a817b278e2a3a34cce4d0a23091487c43c1878234e468d8d4127fe4c821e0ce9b0d320f049c18d231a4e10ec3d387430a221bae307889886d3159c21d84cd079e40fc41a870d0e5e0da484443c180be3a6c3758d270782176469046eba7061a6602f8e9b1a3e13342ed85f3a35e353a1e0c6290c6d09eea37862080bf017c2f9827b18d6344c1e091091959144e266812102f63afc39492150a2517de00094a48783343c68a8e9b271619041e086ae85531a642f6427b80be3a6c154827b1a364ffc2fb46c189964a4213dc2a902fe017c2f9827b1d36356c3608641165a0bb48da835306fa306a360d10919750aa602f8e9b0552347a13dcc7918ea09ec63645f38be61a6e4098d168d330bb458f4687800255fa2f9c05f0be6346c6918d1f02ff10ec790417d82fa05fc93945f7a71634f22f9ce9b00be0aa474d878d0f0e1d6c3cc83cf1d7a21e43438d5c8b4f4dbc65d42a98552353a280d18f182d0aa669c84cd235d09ee6388265899a4dba02fc27b04ca017c2b7865103ae3d0431042658bc20c241548265079e140469d8d5927b621e4306871c8b434f6c9064501879e48343ad879d27b6491c6a0449586fa3062213c02927210c3e92d830e84f7178413d43c185da46d41be8353181909ee02f827a861b05ec09c8f8c84f7)))) (q (q (ReplayFast.packedGroup 6 0x49040a887c31a1a342460689e1163e04e40f182ed1f8e0f947d047c3879e10fc7ec8d2b13ce04e460a47ad800242d4986831b0b9e0a0c3da8f89031604d413d85c88c6f011472a8d511a86343c250923313d2078c889874d0cb62ca417685ee868f017c1a38637248200040229233271e4c3429a83310a863a6c3d387870e621d442a081ef0e0a0f3c9ff8d09181a1cfc4f04705a3e22ebc70c8b228df70f3c4f046eb97562ebc5c08995079e04e47ec46378002011418d9407271e4c3464645bb9a1234c41328d28868f150c6968045063648cc2dd8347182d16ee022923313d24e3c2dd434786a63fd408883468b77000446b85350a8234e40f7873e80bf3a6c02f82a18ff632fa02fc2a100be3a6c3e185539a96554c54f443983c20c6c2ff8bbd06e60a0c13789351ab90aa62d8820b2a9a427a0d9c001216a0c6c14187b525a606cc0c594f7244a04d411e9349216e0d8a150c0451caa1bac02fc5431d360aa402f86fb215a154a02fc05f1d3614cc14e84391a121eb41e782a08873017c299829d1d3642b421c81731d8e1d92154c05f0a7614d42dd405f8aa60aa431b805f0df732fc54f87cd1a951bae40985a68d3707849d84637855216ec72a80448b770a742d3805f061e34222d3c4bf07c61f42244c1e322250aa60228e9b055212242a9c8131a691226000831b261a47343c3870b0e023c6c6af8cbf177a17fc0ed93f915ea1582154c29d1d360aa43d684399d3642b43ff42a9853a10e468483cf055110e6265926d0d350f0600094248663473413c86f885533a6c150c5e1204a34ba14ece9b1aa609468568d2c80bf18ac74d8636808b1c1402f8caf1a3e094437580451d3617746908b210f0e1d443728eb31e7e08cc0c08c0e80bf017c2a3805f054214b415480451d36176c3d6805f008a1bac15482a10a5a48442ed84cb0b4e132c14e86eb04a23a6c3f38787219a1b941e795871e7e490460642a180be151c1548251053a011402f86eb1d36154c2a083c10df617741508cb11a622c8c69787b12a922eba150c4cb0ba20cc465d8b0b1972159c94883bf2a922e6413882371e761d543af876d0db216ec150843909110cc63c387510fce1fa419887cd15310cc62b3878709961d443178f3b23564de418a8233252a0cc41a987f48fd3355494a8f3b17711f9e2658b2d165628dc2b3862f1dc646ac4bc831506be4f8c19846fb9d36011437582a90aa6484437d87ad9a124e3469845a78b4e32b237dc4cb1d361e1c8668751079e1abcac38f3b252a2eaa1e0ccb51a8e1fa42ee8d45164e1ec43f342a9996e017c14e85411a861f3454b429d808a017c37582511d360aa468f91090a5e4a545d68caf0c8a1b647158d23164208dc172829c85531bac88480450dd6017c29782511d3615041e08553256e14bc94a85470f5a1e1c3c7872d253a0aa46588d091a621bec59142a9906a490465682a91a2520163c387510e5a140479d86af24191eb65d59315175d1bee11b82e50f5a1bea1e0d295196e350c5da8e2b1a9e09c43c7929d2312305c594934d0781200e6a993f51a5920062978e2a8fff3a6c0b9938b1ab91fae1e793c1293e2a322a9c5db0089140668888351a5d0e963a494f0855309c48c48c0d106a3042022c6eb2212154c6928d1f0552094402f850f1d3632bc28087870ea21fac6918ebd26f201141d2954917590e969a78271074a3c123f5c5e11a423b1c1df87ea8feb2ee45d78b810ace132c18b93b48fd71734223852d25da47da2a9c6eb22120aa4375805f1d3614042a98cbd1a9255243fa45538dd6190428087eb0dd6154c65b8a77196a140c3a4835f249627322a9c5011d36154c02f954905511fae28082a90dd63a6c8d987eb197a35243facbbb0c822cbc1af89ee8fd70aa4280825100be3a6c3f587f50c8a1b648d98b99236217345858cbb046e09c498e47f59d360aa428091b30aa51fbe2b2862f2811154e38587490ef61fbc9a185ed17660e2c2a947ef9f3e54448da47eba36632dc6a18bb505d24d3c32287a709261b6439887eb0a8e34b23f5d1b3176a47c4a8a83bf03b647dc0f38d4f013209c414f42a985521c1688486ea8553017c74d87050552349468a87870e5a20d42a38d328553017c74d85410e161dec3f58e9b00be1c142a387870e5a0aa4656883519610aa6382805f0a82151c74d87870e5a1c2c3a487ef055234223f7c835122a34aa3f5cd07195e347488b8bf48fd34f049c58d4685531e1c39688350e161dec154470580be3a6c65b8d0f1aa21c2c3bd85411a861c145fa46eb84a2017c74d87930dd614b43ec8d270a82151c6a58d3509961c2c8668749077e154424991f71aba4734a638bbc8fcf55245d947d9a7921e4a3e8cd171abe05cc6a584a1295d1bae74d87750f26017c74d87870e5a1f0c68b88350a8e34d2280c54100bd12c63c3879911ae1a1c28043c19d5627a2128c3c104a20004448835d2949094663a82511d36017c3758c6b0bba31dcaa484b115f91bae6368c630a8231cc92d87490a8e527c6378a6d099614bc9b78e2b18f109461e0910904a110fe1e7843d923e09ce3a4891484a331ec02f8e9b04a2318caa4843c84a331ec63a8c6d00be0f8c6358541097e31cc25083cf22e105f62e8922280bf09cc884827300be05f41288d1b18da32bc95b8a8f02f617746908b212062) (q (ReplayFast.packedGroup 6 0x19ae00090868c2700049f94601800218022a9c00120e514fe00087908a2b000433541ef800207ba1fdc00107f50bfe00082fe81af000406b44ef8002465a017c001005d0d1e000918c836700048c8406580ca01141288e551d36154c022805f04a2019472a8e9b0f0e1c2c3cc8749248e06cca4f829d8bba2a620d9c5dd1a890196128829d00be011474d806503661e1c385878f0f321cb43a4876d068e352ca4f8a9e868f463c2a387eb0a7a49742768e2b1a7a304c30993d083673a6c6a19553152d019614e854700ca05cc92e8d4080cb0d1c022829d00be3a2c000805f008a4c342ef831b280e035c2a383e30ba64a5485a8791014a06cc22782c1046608f42778e0f216e06dc03280bd2912137c0bb93f12426158c6888d3b0a2a3552277c00100be011418d9407261a1e442e985df01ae0294160823d04660af485a925709de19f42b193e689df0f8c1138363228251b4357434780be01147458001053a01142a38d39099a343c6a9805f261a177c18d940701ae4a5485a8791014a06cc2278d4f08760d1c7078eab036e305c0bb9103231d0d1e59489e924ae45348798e7706c60d0c8e5429d853a017c2e8825123623a6c2a9805f1d361f9a14ec29d00be3a6c1a387e71a690d1e265926d0fce345a162d27b0a99094602f82c5196e094489d853f0bb61a9c656425184a225041628cb1099632dc02f8045139a1dd453b812109de1cbc3ad83470a6647342ee8b9919723cec5854347858a2734022805f196e1dd453b81211962132c277872f0eb632b41e7920d0f050b16162804500be09443ff913b07c6150c1a3482582421f4240ccd3b04ca35523e8c5652af913c654687d115250d1e89d89410bba0d1c69789e5152234242b28121079e15ec3ae873109e213342a08d28868f177c2ee913b12820d1c2a0881910430d4c840481984b620644f087a9181920661e78819134a25e44f5881f848a43a240cc7a923e20d2c60c48158ec64e6a1a3ca8d0c162a62162c04500be09443ff8a97128227a409081dd058a0d1a408d39b0b6a20363b78762858b3a7c399869502be04bc09c82c5182d1ffe2ef85350c7a4a2c98683c08f07177465c42518f06094402f80451d3644ec1f187ff02e6489428d83510bba2cc460f8d590b5a1eec12290ea8fff44ec2a187871e3634241e794a70a351f9e38587870f2e3c6c92385dd1a5d1e0e02f804522761dd474d878313e21e1c78d854313c91e0e1288e9b0f4e1e1c39887990f0605cc54f812109e213343d0c5411a811e0ea2e8899079e183c7718a8c8eeb14d41e1834884a3354c74d854304a11dc66a98705a7ea0d1e2a18d2c80bf3a6c02f8d25195e0d1c3b8877512822a3c657870513c51dc669280450ee248cc68e8e551a0e278c0f18b210be3128417685f10f061dfe3a791128ee3011468f87711a3e349c0228eab181e146c31682332426469469085670bc2348a3b8cd251a4e34744f181e30c761e5c3cf87a10eae1d3c38491130bfe341c5d680b10ee2348c2f094f72a2e34823b8cebd1e4e0efc11987708e0b1c2c380863716410d1e02f80450a86346474d85411a3613449aa42c5863638da0d4d2250a360ab4969836280bf017c0d48cb7058a32d41a3894114ee27340ef8a64868f06a41628cbd196e0d1c02246a7997609946594347996a395421f8cac858b06a402f8cb7008a25044e6834714ee04843828b990d4e0f3c656919b0a8617346588cbb1d3e1cbc3ad82c51e4d1a9e353872f0eb6386458547058e0a467465647059282273465b83cf0d4e1cbc3ad87111d7a32ea353ca7702423a7c2788cb1099a14fc6594347808a32dc29a8543066232c465684cb079e20d49b7872f19761d6c7be858117320b1611b8b0a83530d1c0d48e9b058a3524ac4890c858b017c4a081a9008a3a6c162870b0e021a9c4f3897903c24292162c3470352082c38280451d36553416293ad14950b164ae82932a9228dc16282ed0efe1f9c75f477f8efe1cba3f3c31b0a3653e4a39907b06e91c1638283470352017c1f184bf12821f9c74d870b0ef61ffc4f089e712f220261768bf48fff3a6c02286a783ba04849a386a68fcf082caa68a8d152a0f3c250908a8f9b0c6c36e4705868e1f3402f43f1a4662a5c1058f4513d106a61a3805f008a1c1454e8d51128227bc0ee81210352466c2a185cd1a66356c74f85670e5e1ccc3b9869527a2487c60e41a9928227bc54e8d511a2a06a4699853f1a7e0fc41328d5a835304840ee8e9f0e661a5435481a902ee057c7fa813918391c1602f83471d361c1429991cd0a861c2c38089410fce26549a785ff0feb124c3f4c1db0ac11f9e38587010f4e1cc43f381dd024217fc74f8bae8fcf4d0c525470580be25041a38e9b0e0a2a343c389e102421cb474f85431a111c161a3805f0f9a3a6c1e787e70f4e1e1c39887510a861c123f3c05f068e1f341e780451d361e1c39687110a864e2c8f88d308fa3099454d47cd952e25044f48ec10e022ca431bc2ed07cb07741ca434780be011474d83471caa18dc1f28d49246627bc3e68b2f17751f36000831b1a2a237c85a87ad1ab6099469f818f0a5e38941bc82810b890f9602f8045068e395431b83e307ca0fc437c43e58636501c919938f1caa1eb41f285470f9a344c58f82ed279a213a3e6c43f0f87351c1328d3687cb) (ReplayFast.packedGroup 6 0x14e40fe81ed011521c629c892d09f2136c030445790e2220422b84551ddd220689e845b1de121fe2f185d690e33bcc8a58459227d1fae02288710fd521ee2a2925290e348a429c864909ae136c030847f25bd018603081bc8fd701142d3c539125a13e427f84db09b20f9c2d3804f00c10cc62a59252842f4d942a6407180e201141e283311caa1fac2eb8539247220a43e682170a990cc602280710a720cc440248558ffa035c0f792f700c9185630a851a904314e40fb81bf0ac2396c96f48198a7202c40de818b0ffa42d428d823d10a92046914823d068d201629c801f25be1b3c0288ecc8fd701c402288290a720c6c85a8333047a20dc1d880008fb718943ed477597662e045d787ad132901c603880450a7219243ba89411c3651223e1cc75196e350c60b8d2d13d21eb61be81e3200e393a3bac5390d9e007c96f84d900a20f9c23f86510379169e99c83e680e3011403885390b4e135c26a865123aa06e23b3c0b128991bae1388f3c81e703cc18843b382220eca2f9c32b2109169e91480448a0300741a643c18a721ff491481ef291e06e2038c04500be1bb429c85452452186c30f948f06660cbc1b1801d069a53fc038930a86af187c9ab4071905214e48d9823f047a4e1c000405f8a7248a40fb865103710116022805f268a01c2128c54505fe52843914071808a017c0388251008a017c1ab8071808a017c438835b008a0f0403885431a3a349c4f195410c762a3c3cf8e550e9e14021e0c05f008a540403883c11a31140668e8d25122a341a1e0c07113c6011402f930d0b621a1c3838c0f027250747f54071808a017c03883c104a309442ee831b2a0216b436e86cb06364c3417f839d0bb6082407f80cb220e4d6a1e0c04500be01c41abc54104a2177438385ad0a02174c2dc91c1220d094612883031d150946986839d25ba07b43914071808a017ca808071078201149868e5504a2152c2a3876901ae0c6c365870720f6065c085837123d600a401586210252072c2bc4251808a017c0388e55261a1a1c3658707283a16c41138feb22d243e419c8c1f14ba269494d8c1080e301c4022950100bd01c603883c1008a09442a3853d0d961c1c324824f06e101c602f8071058b0d6c8ad407187820f8c2d382510a96151c162819f008a017c98683890d0e1b2c3838873283a16c40fc92dd01f245d47f5909f1cfa0f4403842c59aa2350c6878d390942133494791f5087618a41ab8d4e84a30f042d38251008a017c98686870d961c1c08885b1044e45a41878feb058a43e2128c04500be4c343438707022209422ddc2050ac114062a284f78216065c19492e88783011402f930d0d0e004c3658707283a0f04299919b239a17341f985b121f245a47f583391026307a1e0c05f008a150c986868700261c1ca0e82510d960f8c2d8822722ea43e48b48feb079e0b1619c8c0c84a334b460b89e9027216c47f540658a6a0f0202fc065195e0b1468e82511a3e017c0228e9b09ee395428044f79a3a13dc280d553151d13de6838b210f9a177c465923313c64d345d685d30f5a17748168d231a42346c21d80d70a7e029415e82c104de08cc910867a858b09440328d1f00be0b1402244f18aca0fc2162c775151e32bc89d8b211a0e176c691856707e22eb494a85291a36208421d82c5181d0fc604d93a4858b17744088d2084a3017c0328d271d364ad4923876680cb019465b805f008a0c6c9dd85db1975084611b8f3b05ca4efa032c05f00ca094410880450f9a4b44296930d0bbe035c1f88e550bba0c6c74d84f10f0e1c2c3a8872d0e920b1427b949f15323cec52544f7946e2c94753923112f113c602287cd25a214b498685df01ae0fc472a8e9b1a862ca454b8bb503c247ca1f8c4b50ba24c3418d853f01520b049619395047e4a9424143a58f9a1532162cd4525723aca108c25100be01940228e9b04220b141d285db0a8e1c2c3a484f1293e0fc21d2c5471d1648cc3e6930d0bbe035c18d85d30f5a14fc05285dd05820af4119826f07e213dc4f08d13279a0e9227bc3cf103215942bf87550eba1db4398813b0b6e34f21f8c7c31a190b1674d8d431a1e0b142a3853d1a7238ac26685f2858b2ca40228e9b2466151c4f48d39058a4d345da42c59a1e01143e6930d0bbe035c74d85d30f5a14fc05285dd1a9e0af46a6843b0ad64a9a108c25100ca017c74d83f1042217743c3870b0ea21cb43a485010fd64832108c3e3008a1f3491982c502a2484410886eb1d362012108c5df2422096c3e6923302a2174c3d6902d0b76132c27b8211163e27849288d1084230f3c9b78819042243a227bcc0d26de306a1f8c25100ca017c0228d4309ee2a5c0f083f089ef2ca469680450f9a177c91982c513d2054460b81392422353412d924e8003000427b4873800237da2e2c0010b89139600084e48b3700042cd4871800239ca33ec0010cf90c8e000832290db0004a51455980021562435c00127e1219e0009508897b000425e48618002431242fc00128f121760008f0c90b30004a6f48578002247242ac0012491214600093c4908f000498748438002532a41fc00120a512ce00084b290770004a31472380021c8a41bc001291520ce00090b6905b0004707482b8002513a192c00106491ffe00093f68f230004a2a478380023232353c001278d))) (q (ReplayFast.packedGroup 6 0x17747598d58854f14c41a8405f80be0aa414e89f11aa601c40228cbf0c4a0a9c54f8c7d0f1e4a7424a8bbd153e18946a5870b0e0232fc0f0941a892b174c7558dfd183e55cc6a042a798fa14e4a9d8eab1c562ef460f888127ba357202fc29d008a1bb469a82a913e224b46a084d118fa01c402f8a9f02f614c46a9929509fe2cc45de87c3077e08dc6ae913b26fa345a14ec2a7053a0aa43b289cc878354ec1a443518a8a1252153c29d097a0a9c31182a900e201142b683490782489428d83510466484c39387710a6e191439d86a90bba1c1c5db8d1102ee4a7a3b8c51b261a01c402286490ba213fc27c92670e0b01441a3456da61a0c6c3118071008a4f6428d8233047a484c1a3878d06e61d6c14184fb077e17747ed8d548783188c1e08070897b0a7415489e9244a0d443e443498a720d22153c29d00e201142989295054e15044108545063612c627b8374854f0a9c0388045055214c471589ed0dda27943159295132a48dc4bc42a78c460aa415344958bbe12f2153c04500e214c494a8bb5227612c432c8d0f165208cc17282a2853b0a7402282a70a5614dc6568cb3196e01c42ed817f19750a9e022829d247215b214ec705053a0a9c75580710c461c2c3cb92470e76469c2ee849518ed1cee7e68c148e0b01c431182a907831c2c3cb92470bba27aa14ec62300e21c2c3cb92470fd60a72153c3c100e201142988623125a1b3c27f84c9077e1c1415385dd18ee241c69d43c180e2011429892950dda0aa425883c100be2a445258a370c5648dc2ed8a9a87830114154807107822572258c071008a14c494a8a97104227a2154c071008a0aa425887710e76354c65f831b0f261354310856325d218942e98dfd25ae350468b85db0f4235723c9cd4b03ba18943c98d351a96174c2ed8dfd25ae35746a08d170fa710ec86047a188763bdc41e477189621cec6a58cbf1aa618943b88793977a4d34598477185521cec6a9862518fa32fc0388045252a14ac6a0817b0f1e4a74aac8c1f0bb60c649dd8d5c8e7701c431182a909621e9c385874f0f2e491c2ee924b1a8912c63b880450dda14c41548071252a12c489d8e571c561e4c65f92a103ba15046ae8d171a6a3504268843b268e1cec28b47938dda1e4a258c7710f42150402282a918fa12c43768d35177a01c46a084d10f8635743cc913b1a2d1f0e2ed80708f43011437687710f2601c23cccbcb1c511e4e31287e68c6f01c431b8044855301c4022863705511c9e7e68a5c8c6f14e471592950c921be42e885a686af0d5c36743c18a8a177c1e0411582f64e02038c071221204520c2c245203606147dc44b182f61e8208ac7fb10260454312878d0eb612c45de8b31046e3cec9bc863689630454312878f00e2238c3438c1f0f1a196c59884391ab217942f085ed1aba0b749bc8935073a08cc13781d30a2a0ae221cc7612a45093e3658531049e1922154c813153d0a869e98754822b354c31184b100e3011403882a105521c9c31e8cbd196e189453b8b0b0b5604545cc82e7046e0a8c9bc8cad217232ea08ac64106be273492087cd0636011453b88a727b2178408a820b196a077c21c84d510d6212c4744439a86205447d04115997619041af92410a621bb42a091cd28620454659844f087232b2393c2a9197e0a843938765a44a0d447e68bfa8e4f0aa465f807114ee01144e68727041632d40ef88a88e4f1bb42b6d3f519610aa62b6864106be0aa2329d4b901ad15b6150851b0ada189411993790a061e1c3cb87511d6615f430686350c6f1d946ae456d85420aa491283510f92354a154c07105420aa431e85ab06361c1c0858874887310ec7f242a98ff60a84038856d0f2610e4154456d8ada011403882a10a621bb43248803115a18943c3878d0f321dcc3298fcd114a226431b85cf0c1a18ac9e88d308ca71c2c38089f103ba17fc0d48bbc8c6f307c8ca8c10854318dc4a082a08c6f18dc4e68cb70c4a01c453b8045054218f49208bfb161616ac3298cb503be1e342aa875b267a32b429b91cd17324f9470c46538c4a318c376892d196232cc26886331e6e159c2f08cba854318dc65b8625054118de393864106be194c3938071248218dc63d95891a9227bc54e8c1d0f5a1ba4699817b0a8e34fa31bc72724821f0c32980710fa622bc312850311161c041be89a50c6e2ba23e1c65300e21f0c2a388b0915f31d444a8c728fa729b454b8a5d0c4a1f4a329c727008a24b43768071248222c43298c7b13de2a7460e88af1a7d194e3128653117618943c385030dca1c0445f82ed295a0f941be89a4917f25e4591953915d122ee4dc8afd11730774a99465394da257451b8a5d15220bb41be86532a7122c663a8a9713d234e460b88af83ba55d2393c071115e1e4c31288131abe352c3938a9e915f011449686ed00e21dc44568625102631f469a83ad1a8122b63768a9f27ea2a42454c5b1213d15b62b68d5e914b1894385877b113218ac9998bae914305ec26892e68ff7204c6af44398c4a1fec3858d4b0e0210e244ac1e114c91c9e3938e3e91232a544ae87ad1521222e3858701071e46d4ac482ed1479221e27e80d309b6136411f823d005d220663e8cbf06fa307a189c0cb2391022e7da82bc80e31fac72a804500e2022c1ce85390c9214e427f81ed837e013c189408b925a) (q (ReplayFast.packedGroup 6 0x2f8c1c648ed91da0cd24cac1df174125760ee890892a3285c25089f88f8f0b9c88f440582722b6a1c9c405286500861c980210f8d25364be871d12f5252615f9097058125160908f66927f089c365493b8a524a5249bc24520b5141619a90850a090aee2e980cb060a552c15d43ff914e0ffc19249358a96035a499c139001f3fac0a8800f03a23e0473e815d213d242654481e31579237648491111eee33a2194c61f11b904fe194813e916320a4458492b8a72007a494c3191251003607f800c924700aca3240eb8c4603aa099c4d927d9016602c8132890f18c482c40a7814e121a421c61f10852476311945e846b015c11a405d80ba248a48bc04b21791da606a87688c33189430c491580325412220d30d088100161318004908f4c3442349138f8e509c0c149099506259c0f18ab6920b296c0ef8c00920752a40a743a38ace132c1d193cc849b3f547d68fc71f6e387c1648215049a3b0a1c1c1ef037109361c1824c92030f341e589f291ff4f649c348f988061354a1948f78d16390a479c0ad00a523b64d985048e77156439d48e7915e0cca471c1591fd5238605381e691bf187c9f688dda1da0c921b8c6cb06e21c1a345c3df0ae30d1c36744e3899a1c321eac57108020f5427192b086af14e41ab801f0d2207f4a4886130c92533434548db829e136c36748d995b20ba458748d78c5a2bba46ac10b0c41081610288d38bca035a101c203111d23461018174919b15142f284ee919718ac3168c3c91870c6c46148c987be13fa462c435086e10041f548c3854a0dca459c56b116522ee7418ea51c0a3fba307c60f113118a644588988c1f183c3168629186222ec61348bf84421e4a45dd26d189d222e314888a9163141419788af87be0f5c19248ad879e1c32454c02b09be50ca453c61f288522960f090168f270c7419941b3a65e06ca003c0070f250d4618b835091230784962488b8c5618b461c47a18f420aea440c1d709ed20f607a82bc832303d48e7413f832204fa410c54110f5184ea088e5b2921017e18b805e83ff07fc309480381021fee02381be8fd74b4c86484b08fcf01340df47df87564b523ecd09b06990b6e2f382db06991f5e06584c48f93426490e84c48f87076c7f847af950a07740f08a168f43473c15e416f82e255ac0b744b5896a035a190d2d307e60c823ccc96713ee026c4cc479390fa011c21b4775810610ca3b8d20328a11d96016801b04811cee1a386208e7307e40dc47278976035a354c82d01ae14fca9546a5a9f6139a329c1110e0d18de35b80448b77499c42e45a789de16ec06b456d817a10ca1bdc4cb1dc50c86190834d0a8a04440a6837b0052400a28bc54509de194a25ec0650a8a13ba258c3211fea04441a6411b831a046a1e0c17b0e8d0c2626f886a85ff39f471a8fa90db644d214ec5d12aa108b62d380b110e1017e138829c808b0114884805e80e308b4147404580be4904022807105fe0c24295929506360d268cf83328613017c4a0830905fe01c4022831b0f9a0f04258430985fe017c03880452422176c184863d09aa0c6c3109203286602f43d7430985fe1f340388045252a14c42a642ff80be4904022892d008a017c4a086a506920bfc03886a9097a177439383090a2e32cc31b8bfa897b011475884bc86131aa44a086250bba1c9c28b83090ada38fc17287748adb351469b856d182912f6038804505fe0d2435286a900be48ac25e47278a7251240eb854c8d5318946318beb15fa2e4411b82e50c8a1b248c185dd18ed1a9602f8071008a14c439c4309946e2c940bd83088cef4efc79d434985fe01c402f8cb718ea2ed459483492482305a1a4c2e506fa0e3479e870304e21b946a78f3f0bb2353217fc04500e2017c17f9051069118de0bd86370ada0c2228bca77112229721a4c08b2a764a5429b8349248212f631285dd097a176c28b8cb30fae34da28bc44f097a18940bd86370a2e190426a835f0456082c33b86a5206209146568cbb196a273421d81df20c11a9658587d5164d19de3128bfb182a30345748c1b1c7e07849bc843b04be418228bc17b0c4a0c242b685168c6f1f7c65c456d82f6189481887e309a232c228bc3ad18210c263128b0b15d22c8c59584d1061112f63128a77153228dc52e83599d5a3cfa1a4c62515fa177463b87870aca1d443ac857d04664e6c0c08bea85ff1f0c6a78cb7008a01c4a9d8a9705fe350c0f0805f0ba631d496092951bfa343c69c844f02f610ec3748c1706b2082c8338ffa85ff0114038808b8a624a5202fc08b00be12f4038804505fe176c90387d9177a4b0468b8349153e026c6a585dd1ab2030449286cb13e2507460f8677166216b40ef8245209e02e476e44bd80e2017c25e8044811701c402292c1011506ae2688f3681171f640458bbd0c6e2a7c68b809b0a2e352c63e8d5300be01c402280c113e224b40ef8d4102f606ac35285db0ee638a46ae408b8fb231f46a9862511c6017c038804520a2174c181953b1a822a7c2dc85db075a34d443084d5019603c404545178fb2238c02f825100e10bfe960930d0a62150471592070a8a0bfc957869f221e065a25ec5b9252a177496085ad0abe441a24ac27120410d461388fd6855305ec2688798853b10ec268817b215e145a02fc05f053a354c312807106360ccc119878d0eb6) (ReplayFast.packedGroup 6 0x11e634b91771dcd0d564b3896f12b225843168f8a849b19042d841f1a21216c20b8c245117501d60f8817100ea021c18381d181ee0e7203ac0750a361c1c0f880750d561e4c5da835505e62eac02281f103a20f8c2e8903883a32e4438381f102e201d4355879315aa2ed41aa82f3051e3b9c2fa840d0c922ec42c1847903a2521c1268405959e10144b8435583e201d4355879315aa0d545dac5dd04b12b567fb8efa927b521c49e8ad49757181c2e883e30d5e45d25c8c1f100ea1aac3c986db0b720e741aac0750e0e07c418380451c6a17f435b84a50d6e1a5c8ba86af09060d54059493d927a25c236dc6db07392e065c091c51c8a098c85d4b81a1be46148544ae3931a261c4ba897f131225cc4c086230ad60c5c80747078e0e0d745d585ac927b2b7c5718a33127a2b62383c075066911e65d891c108f101d60b894f90e0e01d45c08ba706562e445d9cee700892e46955840697031c1c8a940758e0e2e040b881f10606441c11e823f0ba601d494a470783e22ecc5c8832b176a2ee42e892ab07c6101c3834bb9a2122ee42d646759776098c33a4bbb9eaa05647db4bb9976a2e441958bb30b1e21d4a7d92ab09ce488c0228bb787c645aa5dac5f903e12e465c8839897672e445c0817103e208f411f85d3221216b432480750b1e0e6419592a50e0f45ac0224075a38201d45d88b291062073c38382909763470437a4b8197020e725d3c051166111e623c947e97032e9c5c0801b00a22ebe0228bad880e3b9a5c0c1f106062e9c5c08bab8bba07c25d3cb91073901be01a8b99058e01ba5ccd0ab22652e462fd81f097032cc4590cb2d008905c61ad81710dbf2c8419a42f99ca243a420c90f481cb3944877841721e901be072826305f21b7c0374b2786b62c9c19a489b801e3e020f8c89b0712204c0b1417186b624940ba81f1295605c2598d3e907d12cbe1c48162965b1034773400f82b2003a44dc81311352caea3e89629653032c06a8208964f0d6c5904b258c220112591c62727612c86ab59164806b00d40198e90963f10348b54b0b80a20cd257ec34f261a043a0d9c61b03652bd604d8e9c95df45447338419228526ce1ec89b295d30d3c3c8851b021d2ac6a7c8334953f53e454ed49b13e33d0c19949459dce1adc25f847525ad24ce7339151082e45221dec3bd0649226e44d9109126634d454f8d2713e204844a2834f248a307c09c8f1c928b349c4f88945153d2a6e09c8b58953336945128a9582723152549cd83027230da499d109150e0d3c92285b112662a4c54a8fea952f2cfc21d8b60952b2a54559893d1b492a56265813925063152549ca11250a2892499ca091b0624cc61b4a87a21250b24edc7610e5124f609083cd22be3b2a481d36102c123065088da103be2aca45aca1d0272313244dc8c106b6226c45a868d066923361388bc88de32b146518c550de236ea460c93d06b61fd48a788c11a96363c6d084cb25063722460c8c109460112460c9252a02357c6308daf1b3632ac2658633062e37642b3957a8feb53bc83b839e8ea715ac24347198c4a50da0b1c1630e321ac6884824f0aa6253c4748dd7077e22bca5383328aa7442412785530a86373a2a9d1090aa63662106c12108061434264820d2495154e3fa9109145e2b2c0ef8121049e154c097815f0d2a1d4c92545539596151c6df957919520c6c1ba86b102164c22102c8cd0ac2563c102424f8fea44245178dad129e1a1c62f813915961ea46cc855329da253c3438e5718be18cc2a085d71b7e093c965817b1951154e3fa9109145e2b2c6d6894f0d0e317c3d48d991182154a468c2d50bcd154e5178dad129e1a1c2a98c5e91831fd4884834f18be2b2c4608ca906361b2c36e83710a3615341568dfc918328bc6d68115125a36fa3fac93d06b6253c2fb471982c61fd438c48b586b623423fac93d06b650b238dc3cd26e63ef238cc163221228bc5658d5d16f601b42d88e7d0e3653e40438f811e220ccc06480f7018650822a9c903282d058e0b18d0289e7543c9bb441b897e453a0b1c94102c6340420d8ced1576082c279907f06a6301c58c94ed198e128484e87d7213e168c67d825b0f7d13ce20d820b1576276c5438f4519a5106e4ed8163150e493467d92410836331c67a882519a61bb467d8c071632091466d88db1f6e3eec7f5441b82c64904603924d19f634044608533111e479c2a991cd1632096c9b68ba682c725044ed8a93197634045438163198e127458c806d0836334c92086ed1632276c66d88db1fd6486ca688fe888370f24090841b116a13ca0b1ca93150e14cc4ed8cbb19ea2a546698e95079a048438c8b1900da058c3fa841a952b14cc6809241152a336c46d91cd174e0c2c9f78b18952b14cc91c4a9399ea32ec6808ced094625043128ced15761552548cac302f636e2547ccc1079e333215dc2bb016a0bf2546cbef17e60c3c5f6438d86fa0e3253bc2450a3608cc1334a6d812a252e048894a94bb0c6caa24a37848a3b724f9c579107d0bbe1be916305dd27b62668f128d531c9c354481983ee14d41fa881903710eee49184e5185217141dd802e9033011ca1a43dd86fa4aca116d4ed103208b2029c3dd00a527ae11e879093cb159c2bd92db0cad27362b394ba93731a44345823d0cb126ce194832e934b237c197438da636)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3c0d980bb05960e7435f8b2905f217a4883806e85f312fc14c40bb83660d6c1ce8b290d7e00b41cf832b15fa0d6c1ae834f000216b42d885e900de08f411f858b061101be1f188fd071253ec3b280b9023a113405d804505f201bc1318b98873f000426a832b06ba21d42d642f3848a25a2170d0db0b750a661f186968177394414c8e1505c2297c4d38121184101be05d82f9073e01bc242815905e62baa1cfc29905c22baa0d9c2cb005a0cac1a78001073e0f8c0d987bb21f239f489a956722e906ce2b786210a0e06ca1cfc35d073d0c268208309005d0e7e2d685d90b610bce7468e891ed90b2e016800103ab0cac0ea829591fe23a20ead3eb11d1037606e926881b713ec81386b6818715bc77c402d8002150c1a7800106660d6c1ae802d15fa229c18e8453071207545c080c31c96013c14a85b11e2239f489a90d121f2036c14d8781058e4a2214ac5d10c9211cca67860681870d741ad8333069e0c740ea8b81008a0e2414a85b105f63e0473e90772b0a427c06182cd20950a561ae835b005a2bf42e8839d16521f741fd8606843f120470e861083e300ac1f441758b621a5a073c0e70936128c59e40e796d2127459b402d86660c7418f835b069e00b41f181d5073a2e0408e86af0d7e39b47b8917122ae3f6487480e702b20b2a016c34f00020ccc1ad88a7063a187430f851b15fa0d7449684f909f647b43238e4b0756075402782c120aa0a3c20485dd0b620bcc14a8a3312e22b94aa08adc800305d40168001066a1a341cf81f5205d05d6016800106b6021c0fc80f9073900b6884802c81773fa47ad8e1e805b129405d80510002226c01681f107d20eac36d8175008907c641489b2805b226c2528001005a07f47678612805b02ec57e800111361b6c252802d23660144598804500a214ec1ec84f91056186c10f92d5284625120bac6b708ea46c205dc00102ea24ac25286db122a1aac17f80bb008a26144c6897d03e225fa44dc001094a1c162dc83e326be499c495870509f11c1e72e9133082e44b20bac35b03ea05d2252c0010e0e46c42528857a82211eca4844a58db61a5c42b86db00021c1c29d91cd0949215e01695850e0e000416291b108f61b6c29d91cd0d560544a7784048e0f000401687072822130c07a94908e0f00b425f86970db716c4016c02d00021b6c383892b10ae13e2383c02d25a20f8a36dc02d000216e629c853b07c5157e0d891e8894b1d945d7441d801e0112016c89b221216b402285f9001f163c8b54001801e030454f88bb00020144016800f083a13e426c87de883b000400788bb0e0e00b429b93eb220e157c2dc4001800219640074001801e210400084f883ab1b6c59482548003003c000802d11760d74060884125820d3c3bb814f0e0e191c29583330a3601140ea84a50d6d0756022861d08ee10748db947f03aa108482a8bb11c9a47a471a8ae28ad315a471048bb805a1c1c44dc5dd1641215e26c80510fbf4b041f3470780020d742d685dd0059101e4c68a9b15f100b6022800f0002101c016835d0e0e089410f85b10fbe499c29b92d528464aec35b47df80020d7420385b1005a2eb2383c001080e00b400c8ae8880b3c4489a90d11cfa3fac14d8fa90809197657581391669101e20380448beb27bc4f084a113cd101e00780010cba17d457e840700a20d1c36784f90a6e409c4a24407801e000432e85f515fa1ddc420840728461adc383802f0d9e0f8425f4707801e000432e85f5080e508c35b884107b21b3c25f4407800217d41a7870700360ccc20384208e0f000457e87770cba17d41a7802f07561084199436b86d6098445d465d80022bf4007865d049a005c00d84fb1e4613fcaca84bf0d2f0bec022465d800217d61ae85b08003003c0608ab1000113d620b8f06870b17d450d849d13e900060008334811716b459040018002003c04585cb1c560e1427a9225065e187418f831d10ae53d482a4643a61a202a000c001066918b64cf8bd1171a2e5c5e6811514b10bee8ba8e7d083245fa000c08b001e4b0400093eb0709022e320942c80030cd400782fb011600042d586432b010beea7a8001047e003c2d58b212846011435b84bf0baa14dc1ec9137107509361a384fa800353d4126823f047a003c00082fb0baa4d7c1a386cf049a000417d823f0baa0f9c1d584bf0c8216c431b45f58936128c4fe42fb847e19042d88925244a0cbca9b8421057a02447254001801e000432388eb09f900060078e57047e08f400086410b622bbc0224001801e12fc29b94990001093611e82fb049a0e14492832f04aa18743ef8420870b003c47584fa849b0c0c12642999cda382422d8e7880eb3e947d882991d31003e03a85db001e36741c485f529f22ac4a4d8381010e1aac3c9835d0666032c06480f701f203ec02285b104aa030c86883551e2244d479883848beb2c9c0074479a30235fc6cd943f1ba10d5687790e9082643d2007c00f0bb601d20f8c3cd0cb9003e1aa910903e2003c3c986ab05fe02ec4c693c913090d5600788f48177226c73e400f83e2410c543835b01760e5c1a782331cfa44d47c0800f06aa098cac890f886ab263471d8984817707c48218075150e0d3c1ad832b0466011473e909f1f02003c1aa81a71e22013491d84790bea172433385cf017517d62b792a51659) (ReplayFast.packedGroup 6 0x2acca9c8a7495ab377c6bf8c611b5e2f9c5668dc100be32aa558cdd71b2636ec6ea8ebf1eea4c423e9cd031996337c27a8cf10fa6339a54fc0eb0c8a1e344a686f30eb6078c3508dc91b9e53146c747f58fea341254dced30aaa2f5a3fac7f519f12a5e45d93ac950f377cab68dd89407189436949f5958a07744f7cdbb158a328caba8c5493d337246e78d8f26324dba4f3c9cb1462267c4db89df20f228ba439c87319f1278e64e837d189917d67cf85f50da52786250868e936736ec6d28a25270231524d2ccab146234146308daf0f5a37423e8ccf90fa2335a4a6c6450da61c242ff8b9706fa2e32439c8731b9125165e18a5917c220945e4471393960df44db45f58e26267a1c2c3850be924ce7998f4880ab0ec402a491588662eca466c1e31199161e2b2858684eb13341e7827490af556442b918891c7013c35548cd83ba293a45dc1e303ba2afa44dcb97133e1eb45e64873944a315465187ad1b49215e13781772a1513d64ef84f5151520ee06a93fa8feb340c9ea8ba88fbb1c2c32287010de6459a3e8ccff0436332a3c0ca251b2636941bd8ac48eeb36645e48c89186e482466b471383ba296237dc403114d034e45780d2803f191c00f40c38806229c06146f19926322439f8c8e8dbf3a3c0ac8e008db737647cf8cf88ad328946c98dbb19462b145c48cf88983130451843d987b215a470b4419a11a427420c8e3888f311e41e59170806700cc704458593c61bec4f441fb8f1a07ec2c246bfab1e081c2b046af994609c45ee46a18d423212355c061016e032492946a3935626a44d889a70c1626ba350cccb185a2f0c9048d7c8b0b55b46ed457d8aca161473a857c8c7336644668c888aeb03ec26244eb8f1a18e4866875b09d50be62ba8e3305f11a5e439837288c32e346168c4d18aa29a404d84a108c11a366c78d9b0942358a2ddc17b0d410f2e1e585bb1b251956aac8d8502f62ab2321cd991afa4c546d646139c62199a2ddc3c9079a35d21e5c3cb079a358a2cec7130a4d16563128627140513d60ef81dd19e1130e2b2849c8983318409c8dae894b06bc197449d8c4a207224dc7af13b112167938eb31bb51206517896f1422284c4e58a2513fe0aa44cf4445a5024da220ec5811d660f3c6bb43fb942228245128a2b0c1627fa1d5c40f085d036e31280da872f1bc46c940db8f1a243406d875b1d6637221b5d579179d0c066ef93791bb10bfe6cd8a31159a37043518caa85f7366c6e093bd1bb10be6222866685d710041d887750b390b3e5648a2b1b2e0bac6de42cd9afe37646ee87d11b350a661e78d9a83db131446241d1959a366c6e08cab146255e46e841c7959a36bc5188c61195604546e040db921a3732000c00101b505d615c82c10b9e3ed2000c35b0002021c07c81d081b71b7c00040bb817a1432016c335047e20ea000c0bb005a1904492802d0732071c06d800105320b34016832f03da05d214cc09501224c344058831053105d63fa817480030b3400080db005a53bc167832f03da05d2167c0150122025c7af8482859b0004166802d0bed0b3600a8027018a4c3440594c1288216c41f48b248003036c01680010a6e4b441668299065e07b49784299a61a0a6440542cd81b600b41668e0313490b3629b92d10b62108419742998baa44da11dc5b10841036e492802d0c82036c25f802d053216bc912832f101e011411d81ed15dd08ee016829901b616bc11d8044853300b406d832f0b62108419784bf008a2bbc585935f1c9508ee25f893281b7249406d41ed9616392a06dc0db038f0c1c00083030c86218206dc02d073100ce27a8f0e805b00cc01680db10ae466a06dc033005a14ec968835d0b62036c1cb8649008a53bc17d847f03cd036e06d835d006600b429d92d10b62000491591351cfa46cc5d3838921a2146c199823b0c3e40cc88d40db86ba00cc016853b25a216c48d8804505f611ec83b81e6806700cc1cb802d01b616e40f6864881b700b401980db072e14d4070c56102024bac26140db80660d74000802d25de0fec2d882f880df3e044718e7c806700b4382802d000248ac019829906ba00cc20e85ac806700042a1802d25ba1302016c02d01b60b341b582ff07560e5c1a7806f0526175418091cd0b2a49648bf909f22d239f478890f922fa03840e3805700660b3c32a406f859a036c000806f00a23ac4598406f805a0ccc28d806f063a5202037c0db00020d6c1668afd06660c7c1a7861f2866392c027802d0a360c7417f83ab072e0e24037844d8a8e0cc21fdcafd08990dae2368f6e85ff11d481c42cd87561a5c0168001059a4bac2a194ee859b00b40808afd00022184a6e40db875600b400082cd07f60f8c9f5805109aa1bb418184bf01b60112166c3ab005a0e5c1a7800107120ccc28d831d06d60f8c496811720960bfc84f8f81059a39f2226c30710c101be037904b05fe427c1668f8086d701141b582fa87f70eac34b802d00020dae080854309810a761b58dfa83472a5c5bd406f9c5a39ac73c8e091cb2391471c80e1034600f2016c29d073a0eac037802d0656000475880450a8641dc7e982fa853b0e741d5806f15fa0d6c14e85d10c0e2ca41fd43d99e3e555a1d5c35d0fba16c21cfc6b724de0bea165c56f061106ce4c2894d131901be03780bb8a860002037c02d06b6)) (q (ReplayFast.packedGroup 6 0x49d41b18e111dea1f02001c32f06660d8c11987bb0002000c39a862929f61d940a78cf5095a176c2308247022a22941df8ce50915045608a8a088917174424548a582764ef43948ca3242a229208acc89186e360c08a8aac848f091c509446188c228ba67ac2330bb613f2676cb61188a36f46498bd11b7e091413890d699cb1d141d54cdb8ad60d42558ccab1b822b3426088c182f63e62459cea702421cbc558875b090921fe0758c89186e365c6c18c1b1b251cd61978333000616a4a7d87650e6a0d8a166c12105991f3e5d38a248e6b139c00091dd10ba220c772445992de28ac4e589b7142622cc4cf42479b0a2d846228dbd1b3e2ad41228139048d000e19982330006116496084fc8b6705ec80a42a985522f5a27ec6290c5a1204607825108c213f43aa8f2689fb1b8427e8c451b7a324c6cf83170c62547a27ec76d0e6a13f47148c2d23f6359a27ecbf923f6323a230cca91b5a317c56581151b7d0aa66d08c9d1b66373c55f82a91add11661978363000253b4001832f06c60ccc119862900021ac49bc8c0e84a32d845ac8af9148a045458440038bb60ccc19783632172475c000825110fe1eec11994fb0eca16a40a7819b0006191c22c804900a23b9222cc1350f9d036e6d08db309a2336a001c5a90b6618a40e38461077e13f4264946f0006336c8ea80db118211646bc8c2d190a35d418b86331261116625084591bc640a206dc0db15323e8a66dcc4d1b9a32746e48cd38c6232de18b893088c3071c65b846123c22b145128dbb022a3692068c0d1222521fe16c904484a314c472b94ed0a8a169c128887e998f363c1e78d6e997f1ffc2414cbd887641f265dcdd917ba1abc67c8ca31dbe3152471c06111c64cea65cc77711f131de63b8faa87232b146ec8bdd0d5e372467c8ca318aa07841748390996f47846514cb598c236bc6ef8d9b18ba0c5c26586330ace47fa659c1ad159655cc6df4caf8f4e1cc46478b971f7a0ba40228caf259d195632a8c88996318946058cdf19ce340c31984d1139931de6268da1193a33c43198c768db72f7463586da995f12ac0ed94c895fb332c57e89fe995b366c14c83170e1b18cc26585670e1932366058ccb19be31a46738d0319ae0da6319836893eb32a45178d031b5a317c3d68dce8beb279c5778ad513ea18942fa4c7d95123394abc8cee98f7314c51181391b4522d645a8da08d5b365c6cc856b0d5931e65498a088d5b1ab46cc46d58f0e0c043a88485194637545ee8dd705d21b52558c6af156131dea9c84cb18270c5c7e24c0d991230dc66b8bc91b3618e476f422f99562f9c2cb822f1bbd1bbe67c8c0d0dde304a63ac65f0c312ebe66b8baf141131c60758c89186e335c31c8bee98df03ac67c8ca31baa364c62a8c0d1bae4a0431883171fb931b6312878d0c8a1d6c379920d183931ae60b8cf88cab195461b4c578f1a19143ad86f318ad318e5648da910ee36f2452cac51b7621dc6d2485781d61e343ad8c6301d61e343ad8c6b0c8a1bcc42b88a51d663772452ceb31592316c5f08dcd06fa0ba4452485798aa215c6084c6b994e3acc6514b999bba36bc6558d9b1bb2318462e84cb1731315e62b8c63a80633e262ecacd1956165c630951b1b81315e60e8c571d662b121cbccf9182e0e5a62bcc1d1d66328c62a95731b7522ce18b817b11650bfe6828acd1462077417f42cf81d615a41678ae3a4321e1a44dc89b1751277e6818acb195236fc6cc8b89145d1c4e2ed828c8beb1b4c2fa878f0e261b8457140e98126024406280cd102e081c07443cb9516277c0908cd683f718940fd4173879605ca628ccff1996339c6818cf108763a4a61ec3cf185930e63c78643253a1a849b887749863329c5648da91b7a316c6bc805f17c1309e6538c8f190a328c3058c88983f36a46cb88351af130766538ac91b7a55cc62d4299853235fa60dc3170fdd306667c8ca3158a31546dd9161182f328c1be8c54982b03ac3c7878d0eda1d6c609857f1d661a22609cdd71baa1abc98846099aea375c6518ac51b761abc0bd8608982333e46eb8ca318aa4c4c5ee46af8d5e375a606cc0d18a9303e6ba8dd719462b1462a8dbb17ba017c6d24c0d9bae328c9048bdc980f33e467f8ccb19be182c66b447987c6011425f84788b7735d46518ac518aa37246dd8bdd013616ea5fdc5c90bc6411244ec94f102e228c43188ef113a24625f7ceb90f1d1f3e22585c88f971f2c3e083610f9d2fb61e78ec697d735fc6cd93831b812f8e4e58ca7190a3224651882514e9138e67c8c0b19fe332c66b8c6919ce0f3c2b28631062e138a5e7c04508123b9a5e5c045097e1024a3a4bbd89c248124a6c3cf0c62159427146d38da625342cb47d181d61f425dcc627234d2ed67578f351d212e9e5d389b6975f30dc6c18c890f5a363a5d5cbf918aa2e346228e2918bd2e9e4e5831716612e4661b8d851b06365c6c98c8917224ff45ccc3170de618625c8cc371b322f249048c888aff15fc7ed85651bb52cc64db89ff145628445048631115b159426588ac965b27fc5158a11142628bc268958c921b22ec4868abe91372e3444d8bd6964f0f3c9be4b25985a359c9c08d6895fb35bc6428c2d0f5a359a577cba91516302c6658cdf18d2339c02f8d0295c707745714ae994b22b2c9ea8ac4952b2a546d24ae394d2) (q (ReplayFast.packedGroup 6 0x2c245ac8877148906be0fd913b00060c7c2a0819b05f2204c18e828f03f6187c115830b0b521bbc60d8ced0c4a32cc0d78b9117322ba41748caf02f640aa17cc1fb00060c7430e85db05f2184c04b8447065234820fdc0031a1e107440981fb0a2e1d3e4f180eb0e9e18da28bc31f0c3e14ac711852683f707ec687851683f7343c20e88130722229431281fb0f1e0efc94e86a1079e24443ba441d9a1e000c30f822b0bb60c2c2d48cfb10ae18a4496841d1e56222a42bc85706c533ee68785db0c5233ec06d4d0f8a82344c4098c0f15de017c6598d0905ca08dc92a8d0e9a27000c2a0861f0bb60c2c2d48d230c52306c65986cf1a262e620d7c1af0005348e2ed85a90a820d8c2678d2181d618a460d8b99268632ca68fcb6b167e291468dc4a10cfd2296409805f114a342268ccb7715f22c245ac8b4d148a2dec5b0856b09963cda68bc4cb1acd18e65e4863923a2358a1f6cbab07da3cea232c46b00161194216463781d633e458e863719ad1bae4098bc90c4e1f52347cc0d0dd6189c3474d099026317c6818d09159534562d491529a270ba489046b18d622ab2672cce5175101d611b8075216609c46894075994e2fe44e58075191d344e5658dad18be28bc6be809b02723a5a688cdd51b4a315451286af048a04e47d849b3936636ec651817b15890946128898c89fb18b4607805f046e13f2245c2d30916096a460c8c11449343e6538a75190a13c46344d0d9b922b140f08cf89a0f0f3c6b34ad5846e2b542bf4d01956a026c6b44c3987da38a2459cb8d17c22e5ca898763273911669fe8459046e0b9c43f88b324aa29d2203c40715ca2c241388fc098632dbc5bc8b4b07462d5a56acf3b0d1123065628dbb19462a5446048a595aa30c42b587b1171a2f5c2798bc28f630b9c2f6877b0efa1dbc3ac94bf273a2fe203ac139048a01d2001c003065d1d3e40986eb0e9e1f5231bc7b11751107607587bb0466475c3148c070f1a1d6c44586371b3610746ec488b969a2cfc5bb8b710c162d621e0c3c1188918de18582ed0c6e33d202fc05f15c90fc63cd8a3480070fc4452817d00051ec66058cff19be31a418b86310aca485c79d474f85ca38fc3d8463596f655b45b8400380060fc42a0835b125a03ac31a874f102630443ea823718711ec664e87b11b9d1f565c68b9714b22ea43ea8bd68e9f176c45246358c6a2dc45ac8b3f262a2d3231ac88b1a0218d43cb879f0e9e341ca4f8b0d162a1c745874d078a0628fa680cb63166e1c745a246eb94b20b943754c71989a37348188c9c97df0b9479e49e390262c745f78ae4914b000c1f8854110af278c1ad8629114a24b442b8cf919ae302c67f8cdf18d2132c669485781d61b6c36988571e1208dc1768a591c7e2f5a5dcc2e915a1278e1ad8629114a24b40758c07184e1c2c3c386db0dc61d443968c1f1e7e3cec5c648a596d62dc458e8a450772550a44ec2ed05ce2e3a448c813181633fc9ce8d028d1f204c3698f0903c2278ca5646378c6e366c2cb8bb91ba118de176863703c21a3c1ca868d1d821c0231bcbd7189a37344528d6e87e3000c1ad863707e2145c3f1c5db10262244a7680eb072e31c4940889d19ce2a2c6058cff0fc631a2637c5651e6d22764098cb31a0e0b9411b8cf526f23402448c813008a16b4726840d113a2c746058cff1122337a44eccb30b760b943758d01113a1ec471f81e10c4a27ba3d8cdcd0f62372244ecca717f2323c448c3f721e116ee5b58b71112a291228bc5db10262bbc2dd8cb30c4a0aa402f82e50c8a1bac384889087e318dc89d800306b618dc2ed881315de32cc02f851701d631bc66d8d010ace08dc172925507e2321228bc00306b618dc2ed8813113a14c426785ad0bbe145a375ca7514d21bac5654d0baaa63272680cd011951017e5b08b7b148a2d6457c8b0900be2cfa680cd0118bd121e1be84869a1334046544d0796c22d345228af92ad22c2266dcab5154a2acc53a8ac914d22b2c9fe843b0c5e336a680cdbf022a376a659cce515c92fbe5bd8b4d15f22c24138862717dd18de001835b0c5218dc06d8cfb1836340402294ed01d60e5c6598c57046e339260dcce719f22c745d48c0b19fe337c63484d10c4a306a680cd0116fa37745f38f0924ca3762680c4a31a0218943698e1303c25592680cc6b23162f7267dccfb19f22c745d48a8b1996189411b82a305ce341267dc5bb0c4a1914369865f0de6078460e8a4514ea3cfc5344c1b846e306a31bc00306b618a42d484cf01d64ae462b44cf8d9e14c426c84ff0a8a54942078e6102d6133ca94863699eb2ab453a8a690c4e4f2a672cb8d17c22e5c52c811517a132ce5b58b4d148a0ee43138e3e965332cc654427b84f62fea452c24501363b52358cd85186e365c5a68c89022b05ec81840dda0be373a01fcab5159614945594003865e04540018333007e05f4496836300021d949b380dd1dca012493a840f097610b206ec92d06c61d949b380010bf2103c2fd842f26020e7201fc11500060d8c199892d046600041c494fb0eca16a40a78feb1f0200fc089947b223618a435893790d5d00fe08391d726ce3c447729175007e4c0484f8157038a069c06e4575885a15d4219473593fe28c44c68a2b136e2874256c56b09e5122e594839c822b024c00a8091018a033412e880f040e) (ReplayFast.packedGroup 6 0x2dc45be898d0c4a347a242c3290c6a1b4426786d10c4a1ca4177c6250e161e1c37187010ec61d4444882ef09091ca66538ca92a1a4e72368c74f194518d6424863516122dc420383bf0a56221a252c003094a203c36844a5800646742d48813030a1ca43a1874f0c4a12943f184cf98c2302c1768868894b133c25247e386c649147e884c10f921d4c87347c984b21eec9d14753848a0ce4a568cfe8e9f375c6ea8c5518d61d4a3a1cca717f232a4651939d0c4a5432394cb7b16122d645228b71167e159ca8e892d16c10b8e2b382e310291b464dc80008d6313bc2b041858bb60612330cc550be730dc62d821b18590ede19480eb062e17cc19483170c26198434e8d6f154a35e46658245076d1a761e7926d204a132c6d446619b1e2ab48d38cd68c272ddc5ac8b4d115a2cfa2f9cb711baa343434e8cf8835f2bb41878aea830b17cc3148329000606bc0c280eb0c26315461b8c3f18b6132c2b2849d0cc246aa309c5cf0da255241c3404796e2011c6ea4387862e03ac1c386130f1a1e1c3ad872d183e159449888791a2d184e6e48dd9121e35d21c3c0eb1b1e1a341c345f3800606bc0c286292a92309a0d7c185035e204c2cec397075b03ac222927906520eb45648cb714d10eb62ce8c3f075a31122cec329062e16744988da88b3b0ca418b83ad126236f22bac32924f2365c5568c3718de36121cbc939072e093c4d9444594ea324c6518c9d1912111453281a12201145e26684cb155d06be0c287a30c5203ac0d7801317c6111c27ac4f5186e316c5348c2d104a26da224c449141113d618b832924f22e9c22484f51ad22a946bc884d1d4d13d618b83cf2976159456487a91b5111261948d971b062d345498619048a197c19f44478652364c5b88ac51baa369462a8a25048a0c5c45b8a950e521b8419f41af8c521e8c0c281af0bb61014293832924f203ac5cc844718b62fb46164447862e110c1e794bb0aca33fc9388c1c8887332ca5a8b3e880b1ac466b41af8c52061407587a3194e328c644821b1909061600185cf1cae06bc30f8315063e08ac20280c12a7e37f40a781170bb616a440983291182071c2218625030a13d422c8c3f0892316a202c92d035e0c5400185cf1cae204c194828f0a2e149c31281ab187e311462d8a6909a221dc2b2920a8357101c1948405088e0ca40d5440786522be42038b608a4f36ec5b88ac51baa315408a8cf88a2f0ca46538c93191e328c224c4d112610a3e1478c9c835f000c2e78dfd0006173c72b8813065206bc31281fb0182176ca9f848b0b52071c221818508b213d42248c3e89eb189422c8317080e13d45598ac912de13442b284fda1fa47ea27ac62508b21e9c3a1887718c6359c232c56509e5116655a8a131a3635a20c2cdb316d62afc6268dcd116a05ec0c244438c4a32744878c8483f718940fd8443187e3114224c3ad14d1110e1478329062e10142038443088f2a2c5598ac909a231d479f444386520a3c20281ab8c4a05ec2188cff0356337a218c1e10dd110760f084f4880f18945bb8b59148a06ae2b281aa880b0c5c6de8ab519ce2d84122837d076f078419d428f99e236cc5b58abf02f631c20fdcca70aca0ccc119849c835f36ec5b88ca3158a375462a89b302f6489c023d03119f1001e1b191528007000c30f831f035e00044058007008e07ec314824f051d0ca61948c3f0c5e316a194c6310c6636a217ccc4d0c62373202fd31900be3732147c31d051e187c115831f029e26cc23082510c5a08dc17c832b0eca220ca36949d05ba49544e542f9a15242cc1388ca7048a2fe20fdc0010a5a05f491185270b52034e236800b08ce10b202fd2631e75011e18e861d0bb6184c88585a908c9001e02f81af1016000c31481fb000e034c12780eb063a0a3c30f822b063e0c540a787cf05f2344405c804706561d94441949c81732f245e18b8d17c22f345f283cf0c6201d626589cc808f08dc03a8fad1e9e011c05c947085f32dac59f8ae516b22d345228b7103be251a069c00303f606bc40580d3000107ee31481af101607ec27e824f86b617da101c41d17a107ee314805f035e202c00080030c3e08ac2ed85a904060be40fd400780be06bc405800100060c7c18e861d0c3e176c2ce85a90016112401780d3000e0d6c03d87c9161610c2003c14f0aea001c89793672b06426420240d3a33e14ac06941fb8f9207ea101c003035e000440588af1e85017e0d7880b0002000c30f822b063a150447b805f04061e8c89d828f0b5218a467693fd063e066c0a785a91562230418e828f01d600041278567080e1164123cb8d17c218c4459405f835e202c2fb80030a8218a4194805f181e06bc4058001063a187c47b822b063e0d6c0a78481048e0edc20ecbc9178609945f243b7981e03ac56a8cdb046e1d743af87310db23a9c31c43298c5206bc405800100060c7430f88f70a8208ac2ed85f705f316a418f819b062a0cac1ad814f048e23042d48b3105f20ca411b894486534ff443f8faf26ea46e217ccb3f16ee2d344128a4483f70c7c30f83350be61d9444183b6835f000c30f81fb05f2204c0d7841d0a5a110ca4b83290e9d1076001861f045607ec17c81af0fc6204c18e828f0c3e1fd420e852d0886525c194868f13c5107640983910c4a1fd42d48ced1966315c3d382370e86)))) (q (q (ReplayFast.packedGroup 6 0x49e46df8d8526de35a20bfcaf90a2e291201fc813000606142f0801306d20db4312803f07120304a9f8163038e110c0bf8aa513fe05ec592417f8c4a071c0bf844388b236ca01fc36d0c4a19143c786f3242a3174a9f803e875b17d4681403f8c4a110c1d685f5007e182c0bd91992ab21c3a305cb61296a31122facb7b296a317a1b6c9b31b922b1462a8dbb018205ec2188cf886d3204c00181850bc232a46498ca302fe54fc64240138a82004a186caad040b099455241ad96f62be45ac8b4d16c20da459f4013800606142f0919d035a204c93c80eb040a0c341b68b2f00264dbc61b85bb862e0dea009d19d1ac635a455280130a2627fa1bdc7870c861d442b391ab0c66360c43c8d6686db32d422186430f0e19142b387510de6195443c83ac861b000c94381850bc2467422781ad01d6204c60c8dd7158a36ec6ba801302f610ec9228a25152a3e4a102d27919523224642936f194506b60018185102646742f085310a8216ec1bd8205035a37046308acd1b5e165c0bd84d106d906b62a081ac840b000c2a092870a6200040608205248a242c4468817021e246418687ec8887110c60545bba50e113c6eb8ca3158a36ec6ba893902f610ec6f39047183208142d84443862e18942218a8b19be340c67386330ace05ec2689328835b189400181850bc246742dd8c3f035a29a462288a1185916ee00185e10c4a1e1c3a8878f0a620c5c2dd8001040a253c485863313c916ee18b86250b7618cc5ac94b519bd16ee31286450de61e1c3a8878f0a6216744f28b288b3b18946818ce70ace46ac2688cde8a2f2c74ab98b6086f732a4649817f190906ae28b8aa709a22aa20d2c81b0f8a505c4174185800617740d281851016093a0c2c1850356204c0d2857507121e040b18399179229645e6837b133d15d60758b7b15f22c245ac8b4d16e214ae2b3831725f513d644c84a58c56235a230c5131ad1111e3118c3086df232c4fe8a070e3a288a14fd46d06562e020fdc289208a1e4a0d2c0030bba06140fd88130356278c0d2868f1a0906964f186eb181a1a3c17386271516302c6348cdf1a06191418b827109961b64379836f053e06949b4440784e243fa1d6c443185907ee0c280030a820c2c2f08813051a4a1c11c81fb04a32f9c6558acd1bbe34146e0827102f60b9480e41fb90263034313823903f62ea45c694b5172d07ee4098c0d0c4e08e418582e726862a2c6348d0303f6339a0c2c0030bba204c0d581850712030449689b304a218b40b183998ace0e4611b849c830b24b40c242a996d62be45848b590f5a2c720c2c1850356204c1cc83910c4a1e3c94e8c5d075a0114a7682a915de1a841e0c2ed26b10eb6312878d0d8e1d6c3ea82e7046e3864a348e12873316ec58e4185800614c40c2800303560a3429888130a824a1c11c83990a8a549427f8e610402179406b8953129e218c463940f12710e661468541250e08e41858363248a17d4a7685b1156244841cc82e7172d0e66558912105da0c565d48d0305ce43ea11cc30b15ca2dec5848a4507722d840fdc27102f640720d5c5e100050616000880b0409000e001818503f606ac18a85d306060e6431480eb09ea0eb422383c102fa11842ba8239094a1cbc20343c186520f0461b8c3f18be500461643c181d60c5c1e0823905c61cbc60f43c19b3236b46ed84cb078113d619480eb16e2346457c8b092a920c5c3094407987e29a445b89b6878309142b2864c875b101c651439986b60e621c3c5670ad62db218ac1fb0006204c18a8387186e30fc62d8c550c160eb4aa48c2c870f000c0fd8813062a0f041c385d5244616721c3c329070d0f06613954908890c564098185062a06ac0fd8003233a004c59783c101d6111c2a084f4890b3a1c406939c8783329c5fc8a75191e32244e5939d13b622da18ac1fb030a0c521dbc4cd283106ae0fd81850006204c242852b035630dc5fc8c4d14d2302c1db954907810ede4098c37187e132c616926d18a906ae001818503f612142958813076e5524202828f072e1ca418b81aa8e53189c53a8d0b18d10ede40986b3076e0df46358cd71996337ca008d028d67323c6548ca319125004642431590260c52295c8130652467449d840524f2189c2938d09099e14ac5fc8a69185a31140bd903e8a574dbc08acc85154a35e466581151ad1149e4098b7b16ee2be45848a45163a2d842b5831702f61aca242c18510260ca40fd831501d61b4438587630ef6224424293af18c1121640982ef090903766818d991afa373c6ef80dd1645121664486270e510c561948b7b16ee2be45848b59169a15ac18b84cb0c4e46aa0fdc1850006204c24292950ba64b0429581fb01820c0c4d98315080e129461f8c5b14d2317c6168c451ed25472252c40708c20b8c11c874118c5101e6538bf905c632a218ac407161107ee0018485252a14ac2e98e5710260ca40c2828f094a3424267862503f6159c18a8527035630fc8958c448a4f329c5fc8c8f1926134474044cf8a4e328a252cb09080e2dc2242c1851026000c2d484a5090a0e24060953f0916491426784ad0c4a1d0c6268a6918c226dc68d8c2c8e8718940b187350e862b246bc8dcd1a3637723a1c565048a3ee445a84c109e646e231acca7193a32ac2328c84895b375c6ec8dc91baa31542568d74899f) (q (ReplayFast.packedGroup 6 0x93e105836303a2107449b820482430d8c63489cb14ea07840908f3882c722fc7fb415f990a329c5848bf9192632a4122843b21c5056e2ed80128153004c00186ed02b6151c054415b802a031412e94c129fa49d44098363118e228c446815b0fd902a600985dd0026000c94384d5045602a400092a90bb6113c85f815f059a0fbc40980c302c629145648a6915962964562856b06d9058e0b1824f18b630b462a83ed1719093e0b1830706d22f0c5f28be1049e2f421b4c23706d2159c138836d1af236f40bd889686db18c412284a91e750da62618dda860f35d46ea8dbb1bae1abc122843b21a9058e0d18b6116f6058c57240c3990a329c5848bf914ea324c6548ca301862e5a166c8a7177a50ca127c245087616ca104ce751e75058e0bd849482bf21841839295059a20c2061c09b0876091411b8ed923ae429a054c0132582000c376820b06c6135400992870bb6204c227828f099e189406190bf015229145648a6906b22a2a061cc69190a29d46498ca903c232f2054c20b083a3fcc8348deb02f60d9c8d38ce68027000c009800106da02a41ad83690026093c054c0030026150c05480c5019a043c104839a8153000c009800106da150c06192a90a8e17941c4815f102614442f0854b126a058c054820d03a20e644cf8bc90a262f42106ca45073229620e8c1d11699057e001801300020db42a180c32552151c40989cb14ea32746448c9303be048475387330d2a057c097820c815317542598f0301524b8c7fb436d80260db41ad8d1486db000c2a385a90006004c00080c32552150c2459287102603ac221837b0a221594242836d156a29a417bc4cd05ed0db60e88205048a406c0bd836d142512165568c37169a22f46c24443994e2c245fc8a751912272c122836d82423d5a13acab5148a29a455684cd062e18c412286270c9908162218c4c83a32dac4c6957916c1030e009800304ea030c2a1836d090a151c10281d08a23145c56242058026000c94384850186000413a84030a860db428886fb115217842a9820508c34d9c199420588c22ad455682051589118607585170a561e1c3a88ebd0b76358c23089fe8b770f3c250867f141114ae28b8d8f1b662874663817b02423ca228bcdc91b76364cabc8a248a2329d464e8c89190a328c4e581df24b61d2488944858186116631d879701d61c2a1b6c00106b6093c1b4c25d11d64c22061c003002609d400084d501824c24061923911f232e42a5825d0c8e00a4a7d8ff709660af43d082cd81e20e7213ac013101e204c1b4824f04ea366c56682cd146109d60098003101e150c2d48369049e122c40983ad06da151c943837b04ea29a4222cc4d186e110e6229579136d0dee6de8a2b1b2e2b24abc8dcc84eb0c5c0758631048a406c1bd8ab5155a2b1413a8aa4875b03ac5bb8b71167e086c5a64369902616a400184d50a8e08ac94383691bba37046308cab159a22f45be43698026000c2a392871026135411580c10a8616a41b4836d075a316c5348c2d18aa3134622817b094218942b28e132036097c24e43ad875a35e46e68dd50942189481443ad8b5214421bdc17b1b66243c6b4436d97f218d46514369a50e2c245228b3f16d62d844c681df094205ec80090490a961bd21a8cd991afa2f9431381c789424c7a0bfc43b090900fe5bb8af916122dec5a68b6103462b94318856b0c4e13341a84013802600fc4098d04807f004c00188130b2e2b346ec8625234e150c6e84013807e204c2f0836900262c746818cf90c4a0e643c68ba90baa1ee2009c3691026000c00981c71d6203ac38586450ef61bcc9d7817e86d3000c01f85e110260da46818cf9199655b41df83cf11d2335a1b4c813000600fc2f08543038e0da407587870bea1d441b694b5185a3154a628c3686db1914379817f8a8e05fa1b4c003007e204c2a185e10a8e0da43128d0d13dd0da60e384d50f0e17d460c8751113e3af219dc2e7175106168da8627181900fe0018813007e165c6ee8c6119562df468282450c620c5c2a18f09067500fe4098003007e061467c8c6919fe302c31285650c620c5c8d585471d62339c2668cd6861b2dec5b8862506d10616001803f0a86204c2a3828f099e189432281c70de605fc1768eb11c7e33d201fc813007e33fc0018cf90fa23b1c26a889e822b1ddc1f79432807f204c001803f05da045462d8c2d18aa1894709821b094230dc3768c4c822b0bb42a18547051e133c08a84a12a7900fe409800315f229145848b710c4a1e3c94e85470a2d004e2a18003800617744098013061a00fc0c2800306da55242f086b3071e0dec6ec8c61195a36ba1bdc38f01d60eb4ab6844506f6132c1e785bb18590dee2228cc7186e0c5c221837a888b341c6c144438996243c6b143ad8f0224e4127438f8c86375a1b6c81300260c3400180eb0bc215d40e386450e120db468285971e120e3a1b6c0eb075a0db466b8cf9181614ac66f436d81d60bb467a8e3f06d90e5e66b8cf919964c5466f436d96d631346788d8f0c4e52d2154c2a913190c36496803e838f2c2453a8c9d1956328c63481e12a6900fe00181851026004c01f844524f203ac1cb85e1061a159c0e38dc118c22b346d786331e6d071e93c85e1061a071c2ea83698f721e32186cacb120e36fa0e3d279038e190c483830c838f) (ReplayFast.packedGroup 6 0x68c5bd80ab8c4a3aea04cc5db008d017e5f08f3f1719011e001805f1026011c04c853b0ffa02ac0588ecf045a1d9c0de81db002e00ac18f811902ee06743c886210ade4bcc1df9261261249e411580c3037633e466b92911a0506ee07595328187074458e40ab8132000c0238813015603ac0dd8c110e161e3c380929d0186087c0c28ba90732340a10fccab18c20c5c117418585da056c1028399171a0df40c24205871a317a0adcb97073232a2061caf916122c74572920916f502ae29d87fd1d624e5c09988df0b620ccca7d8061015a4c2c2ac92d48133000c02f80470186204c04c821f0bc202ac6828ce7199633e46788cd71a06128421d83cf08ba1c84a6240ab8156376414c8a8681570bb4075820501d61e3c90a815b047602ac642423b81d6056c8da8c1706fa30f210fc0eb16fa2cfc5a68b6b16e20f3c24c85e10345026604c88130006017c02380c3245620a429c85e1110e0efc06d822b043e31a46058cf9062e32c2115ccab18c237046ec8ddf1b5e0c5c31285672709087e10286251b9236ec6ba8da50e2a375a102c2ed040a31ac8da4205aada384c6be84a11b9d036e5be8b3f16d62d845ac871516f50266409809901d606ec60882051026011c04c80eb0f1a1dcc0dd878f253a1a845d58775242a1c2c38080db01560c5c1be92b3045d06ee2f0804681b72be45848ae5241217845bd40999026000c023922b013231a46058cf919be0c5c2f086330b39026600185391026011c06d85e1197618943c6878f0da61b5c3b9929d03b61a840df81b9175602640bb88892ab22e5a06dc1bb16f9030e29a81f707ea06e4410831f066649f4a7d40ab992627b465440479026000c02f80ab008e33fc6738c69181633e418b863101b6335c2668930808f030c02380eb195631845be8dc11bba366c6ec8f3f0c6213342b28c12808f030c075853b0ffa057c0588ecf0ece06f40ed8017005605dc3c8823303a20bb402384c3194e4f2c62d40479946011c62a41d195f21ba4584415f81d652cc0af40c38b5214ec3fe88df045a030c19986ef0466189436a40ab9026000c0558cff19ce31a46058ccb19f2159431883170c4a036c66b84cd10dd036e67c8625181631a418b8cff0c62159467388c7245614e466f8c1b09a2221c1df94ba8157204c00180ab01b60eb40e882099afe366c6ec83cf0411074617680eb02b646d460b85f306fa321410d8ca681b707442d4922b105214e444383bf01b608266ee8ec71bb1036e10482ed0456087c06d422b8c4a37d462a8dd505a609146f7421fa36a384c60b84a1204a35e2104cb771d8e2dc20e8c30b0b52058c0dd82ed226906ee57c8b0916e21f6c57240ab8006017c29a81f7220a150c0df81b9103202ac93e8791005621ea0d6c2091951058e6558c6116fa165c6ee8be7263648d4a97415f95f22c245a68ae506fa189c7cf40c38a761ff42e6939711be08b4022833329f606ec0309307015a48ec09a866708d211bc10f405f8186177402f80031026030c95b836302c61f24271844f02be06b4075870b0f0e1b8c39682030be63cfc0e88d970d1204ea104cc5f1e7e376a101cc551e7e37520d6c0eb16ee2be45a68b6116f60e1c17b4163aa761412061c05f0006204c1b180070152030c29d80eb02c63fb40d689e7182207fc10182059a062c741cc8ba88407078c36941ff9b9e2f5c1cc8b6a835b02c4016802b00c1058e001805f1026001c06180a906c650348ce828d1236058c1018d0482c7204c07583630da6076ca2b8085a76e0212061c003000e02a402f881306c603ac0618fed08f2058c0ff8335005a51ec18586db17d606b4101cc69062a2c720ffc403115106b654f89e682c72ebc4fa8afd10e649e49b740c38006001c054805f1026150c0618c8d19f1030e02f80031026001c0548543018603ac0b18953114652d4446416380be001c001940d0bae15142f2878282b732249e58c3681872c240d68b7081530d8c28288b1105214e49ab802d076a08ea02fc5db0bc2001a009c2a9134a0d8c18587c71135001e2d480068007000c009805f0186151c05440c3a98221841ad80c903fd02a600985dd0006056c40980a91d62101431380c31a12133c0b18ab514ea2b2453484cd0f15058e313816304061c7c6224203862e189c385878f0dc64a740e884cd02f63a04aac8cfe83a3339c79f8dbc82c7329c5fc8ec102431d8ca9140c38c4e204c5bb8af916c218c426685268153004c001854302b6204c05484050a7a189c94a89e319ca133c8ef8ad48153204c001854309aa08ac054825d29fa228c4468361102d02a600188e9077e13542a1815b1026133c05480452a4e22bc1eb8791177a476c01740a9902631b4628405f8006151c00985dd00260484a6081210152004c00188610a8603ac2ed816301863c0c22c820306f614442b2827503a2017c1028f3b0eaa1d84a918444840b267c5e4957917a1017e62682f917ae0c5c02f4203972e329c5848bf919460824a9140c38026048400185db015203ac2a1848b089e14f494a80c3049e00fc1bd85110aca080c56a82370eaa1d7c3b686d9051e08145528e291595081631c8205099a0c5c8fc428f9b7e3404a33424f8152183a061c0c31f9a2a32090c0a900060d8c40984050a86082c147812106f61f24267824f156a29a4166c4cd19a5))) (q (ReplayFast.packedGroup 6 0x3f7c163848f001200140e08e1f01ae1d1403c91d31fe101d64148074813b001c0238003007e01740358923029e14bc94a83630152204c07589f510e62bf44d28baf0ace3f3c63b936f24b6132cabe84a10e9228440ab8556800f011c001803f00ba01ac491814f0a5e4a542d480070002203c03a8feb0172222c04e80df098212b4549843f237102e6491814f1fd614bc94a8e4d0172030c4689134818743e4297825f04c6454c8688e7d24fa4c047f840b99c9a43e40d1833922d101d644383df07ae27ac017406b800601a601f805f8b9e40b202ec05d007e000c02f852f0c9217742eb405f8bc2017601f805f0186036c2a3892d0d661f3c02e8c2d186e315462f9401187d01760758329062e01746ed8dd50d1236a403a8d9680bb0c5c0758329048a04842b5817f017215ac122831701d609c456a88e5046e0db43aa806b00d2495410e86e10eda195c16f952f067e19ec086837f00b905fe0758d931b4a2a5426587bc824335f46eb8dad115a366206fcd8f1b92373c6d08cc70d81036e061805f000600fc29780471002151c2d481fd125a03ac1fd8feb2372071c34e8a928187017c01f8547125a222a04ec735145d0266496803e80bf00fc2a38628808f150401fc003008e0b144098047000600fc95b853b2366442c405805f03a2048493c80eb01320274061856701b60e645c68bd1133e2f3418b80de8243179449a81f911c1036e88a8ae481872dec5f28ddf05ce21a204eccab172e4f54654409996e22f746ec806385ce214a02fc8130006011c01f91b30a76442c95b81bb01d6017c0318099013a030c2b3839917a2133412340c395ca4f545be409d9bb6317c1668dbe81332d345e483991b31018e5848203172d017e5b88dd517ba375c3d88dd8807f018c2ee8003008e017c01f88130132018c04e819d01b623ec06188ee81b703ac00080db018630b46b48d7f1aea35f44ff8317099a159c06f8d670df64f343bd85e50bda0b7496e893481bf18cc27e40c381be030c13289e924b609cc6ef40c38186370206fc0eb1b92243c6ec40db9b0a364c3468d631b3636642b3843b12410276a9d81ac80c7000c023881300be00fc04c880f013a018c0ce80db0ba60c0c06f8121025735e46168d7505c635f2090c0eb045a133409083cf252213b41a58dda824331546ea8dd7062e18c42b5843b09a5037e18185d3186e364c6cb82e31b31036e031819d01d6036c6bc8c2d1ad2358c6be8f25048a0c5c99840db895a08b406d83cf04ca373c21e8dde81b730dc6cb817f1b3102761498001033e13a429c9239078a54ec4438b2d0b520efc45783df07ae036c19989eb095a08cc3dd82b324fa00bc48b85811ec6382c082875f00761b2409586850ce2027403580df04d902662f08003007e173c1e280eb00be204c2ed8063013207fc6bc8c2d1ad2358c6ba8565062e18c42668789024107fe409805f000600fc2e783c50bb6018c0ff821b045e0f3c2d08dcd24b609cc6ee422f8b52372462a8dd51bb2091425090f922fe1f5c12d421b9026017c001803f0b9e0f142ed8063186e364c6c78d9b08ca365a0ffcdc11b763614061c43f1b6502666558c85193a322421f8ca280c703ac57c8b09167e2d345b08b7101862dda01fc813008e000c0318099007e2f0c5e48bd117ca09945ee403f8132000c023805f00c6204c0ff85dd007e0674075821b045e35e46168d691ac635d47928f3b0c620c5c2669262845f086c13880eb045a10ec1178c551baa364c18b856b0c6213347eb422f98722b52116cdbb188a36f46c2822ba4b6048210dcd7d1b32375c9c48dbe83ff02ac0ff8ddf1bb20a6411b82fa83ff03ac0e381ff07320d42101ccab194e1ec465440998bb6000c023805f00c6204c2f080eb0cc202ac0758203062e02640e3821b17862f244a68be0843708dc10d9375098635e210dc68d263e366a0e3cdc91bb235d40e38bdc840732146448c9319464e245cb41fd9dfa53ac0a740ab967e2d345b0938316e1018e29c80ab00c2018c06492530e71018e05b90c700c502666e08d691b762f446d984a105ce54f202fc05f008e000ca0681fd0131017e4098203185a204c5c68c450006011c02f8c3715f24e2462a42038006011c2a287f703fa219c001940d0bae000c409804703fa14d42a1805f04560c5c10192790bc203ac10d84490f9e08b411b8bd10e7e2f32116d279045a4dd439f8d66845b367c3f78dbc84571bc44e5421b944a36ec6c9873f1b49080e5a6898d16c21cfc5ac41d18006011c0ddd397000106be5a2830f166d06b600088290a720f142f085d7110e239c1ef8810834706bc57940c1a6464cec031c04d00c502aea7d877681330fd415a92ae80bf03041ab40478006011c95b805f0ba654ec04c88130bba03ac0558cff19ce31a46058ccb19f2335c061c565099a18c418b886e815703ac055819d0186068c6bc83591859068e0d1821b18b6376c3ee823326e1068e61b83591b2d06766428c891926328c1328ca881873ab410140ab81d62ddc57c8b09169a2d845b8856505ed017e02385dd0006011c95b80991026017c67f8ce718d2332c67c8ba91a0610ec055405f8186017c3128ca318aa1abc5f78bdc80bf304438587870f1a1e3c37187510ee64a740d686a117560674904805e833b329c79d8b9681872ddc5848b7115ca) (q (ReplayFast.packedGroup 6 0x146c002831b0076011c1b988130b52175411982a500d601ec034ccff00d2340a03dd13500df0bb4180406b861a2df2034cc0b05c633e2023c0030e2200ea01fc04508162c84a3a80fb260d00ee001851b0d9616a43b2860300a201247728b20805b43e489a82c706ca11048b48feb0672073499580be800b00142ee8003000a00b42f088130a3608fc119922506c60a4c023806b00f601a40aa851b06364c3436e876901ae0364100803b09de01f4462403ba4f208cc02281732a0e423c7b9803f1e0200ec0d3810900dd01ae28d823d047e4c341a3831b0e7604fc2b8854c808f000c002802d0bc2204c18d851b047e08cc9128363261a16c4023806900d601ee06e937901d633e46ba8dd9158a1a6c6e4407585423c9a035c6dd0ed2035c277820100fa05b421792c723c501a618d930d125e11841d78600808f0c6c28d823f047a4c341a38874805b0014008c0030a36000c36582210bc20c6c01640058006001400890b5261a146c11e8047252a01a429e834700d613ec28d823d216a4c3494a853d068e174c03a83d7118600bc303813f09761c8a03ac31b11fd01ae001851b047a42d498692950a7a0d1c2ed831b0b5a13ec1eb804080d3000c00880470bb6204c28d8005261a0a9c034806b008a0f8c206817322da01d4227916e80eb44c41fb8dbd25c2376a035c8c30e2d01a6001930d000a011c15380110a3608f418d92250b5a01a49bd806a80df2b1455a8aa5155a2c9c565406b863612dc36e842f00fa1a5a034c92f10b1014e18887a0808f000c00887110d9609f42f3403f84ee0644308403199964dfc66b40218bb61b2c28d831b06ea0884010401180061b2c00180110a360c6c11085db005b0dd4010c83b09ed004e77b8008802316a4001851b23ae1eec119830b063618a400886cb04de002477e837480230c2c5728a45167e0ee404d8eec801300245458ccb19fe302c5d4809b146d00260048be718c23774172824521c100261768fc921c237d48d08753171900169eb8003807e151c0018005256e00fc008801303d61fc40188009005a3b3c0a98021047a08fc2ac802f01520f540b740318fe2000491381f507aa4edc19240098012000c01f8005256e204c018823328f6467c03580eb102632ec385937902b61c041028d02806300244098003000a4adc185803f00260044199861f00e200c42d8807500d500c63f883d5064a02b403d80528027001401f95490022000c002803f002600c44058047065617da023d4fb00020f542f280470a92477444180690cd6217421b40478bca011a034c3d50a92477444191e30cd621742174031800600fc00880131016000400283d50bca00c2023c5490a4247f406b403186660c942a493b703f2035a008c005007e55240028003002200c40fa835b010a23d2018c003007e002400292b7006208cc49688130dde189436a86368063204c001803f0fe2001495b833311be18dc0af8162802300240018005007e004c922801128f61eec95b85a929ca1d94000852f0c92114c2878f8101a6446c87c8feb22fa0ff410c8107081e45ec02380690062148492f4069a3fa06f423d942e808347740b24011800600fc0028009248a4adc2d4852f0c92114c287819f066a0ccc18e82291fee539487c911b21a2023410c801122fa11c429181bc80233e040208feb020e011c8bd840f23ca006c1d091752122004434086fd024a127c037956122fd011e1d38f650921004e0018005256e00fc4098541002500260028113007d00160028547007d00160018005007e14bc0f582c5008e00b40a99303013201a400487f111a5002640980090d6603ac19486d105de17ca016c7f10a5e00ac18f818d005a4e6408d4069800600141628069008f011c04c809d0bba204c00480eb182218dc35987a70f1e17cc39886e11e7e307a004c0091611027640980eb182215d41cb86450e12061410f4075902644d46fc821f05da0cea035c30b16f62b9458483b9080d011e001803f0a5e001471580990bc2011a02ed4ff2645011e2d4830b008e44d402e87bb21f2454c1318e7d02d61fea02ec333066a4344114825f21f1011e27a888a800f178c06b4005807e151c001803f00ba01ac491852f252a011c04e800100ea00140038015004e024404b80c511de043c1f584c508ad001e0028047000600fc297805d00d6248c04e800100ea053c94a80df000e3fac2608c79247e09cc92d8a98800f000c01f805d00d6027400385f70bca162c05483332a96152425980d7014a0ae2004caf9167e2dc45ac8b4d16f60c5c1e7870c800b000c01f852f00ba01ac491809d000e1794324814f000a009400a80c5292e043c12a92750c3e0694a3682b30659001602e806b008e000c01f852f12460274000807501d6001c2f2814f252a17dc31d87970f3a1e543cf865b0d2600147f580090172232c63d810d06dd02e600085ed0bd60b740618493044e30ec47e82b90e8a10d2004c4a5088e06cc00485ea800b14bc491800100ea03ac2c1814f0b163eec2c78005015202e4465836f01b631ec086c10d0e3a35ec1d18d64821b360409c8c3481b73edc7d682611c3e05843a287c2817317b416e8b810e8a21040ba40a9847a08fc19585c4800b0004491814f094a111c0d985eb23520014004c00909421972004c1af16c5001607684111f6e) (ReplayFast.packedGroup 6 0x186c2a2801d06320ccc11e823f245a0a4c49283370a620d1c72b84ff252a49f406280cf0566012c2d482071f060f6435a87c48063000c49280dd021e014c05685db0992204c06f811d19f2340c1e58030823b03ac3858749293e53c44b7410f81ba000c492805309ae136c08785db0212475c0cd820b1e6224744098481121a2a2a087c05309ae136c0cd8003124a0374105802d061616a408491d7021901f6024807c821b44d47c0911b2096427c7888f3121620a5c4668a48821304f4001410390260cf206ec00300a6037418c85df0c36151400e87d9000903762a0805301ba040600287650d49037600180530c36151400e802d0a3e0374077c5d71cad037618c85c9003e178c3ec40db81d6204c2b4912313bd027640982ce80d30c2c40980690c1212043e982510c4a2a5c04e4055925e0152069c143069902ee07591de80a7014c0028233251a02ec00140c38a8215142f2919d08a2090400a804d00a232fa03ad1e901223cc43e04053800600b403a800500a608cc05dc3190c42158c409849d0f0102e602285b11759014e18c8f0b0ae6249427d84f900a20f9c3238241013221d42f281cb0bba03bc21a805302020af204ecba911762a6a03ac003063218842b1802d124a0274002823323ba02ec03a823f017e174c04c937b0bb602e404584330bf210ba05fc20b0b52427c24e88dc8177000c00291dd013a0c64310802d124a13ec27c83b100a20f9c32385790482103c04c85db0b5203bc21a8085057902663a280988117495c04540b987620fac00c8578815b082c2d4830b213e44d451e88131ca6301a04ec003063218842b189250a821b3c0028233013901d63b2824126ce15e402485db0b523b9403a409d81d6204c40e8568813347bc15e408d87621182042c7d720d501f6a7c806fa4ea03ec037407b841628f484f406fa6f610b2025c04b23a641c2016c003005a3fd4329810b06320d34a6b87ea805b000c18c833304423fdc2f085db00060c640168333044209fc12b823f00de186c152923b0526249419b85a900f6082c84f90f91f023c4489a8a3d07f2098c7f58e7d003a032493a407b80060c640168333044209fc12b806f0c361514280406f80060c642e18620805b000c18c802d0fd63fd4088834d07e6011e2b788d4805b1ae400183190d9a186c002904501aa1402002c003124a515a001c00306360dcc002802d008e000c18d832f0666501c9868221050a01bc85a8283054a0aac419802b27c2137c05e83b1017604740b485e700261aa45d9406f805a000c002804706360a141998221261a01bc30d84df107e0124284882d02d901be18d86cc808f0014001802d0636501c98692250a360d8c000854306e60dd416c8e550442062c49a885d10a21a9c96e92e92132535401dc507085d00b6002854700060c6c1b98003007609f4140828300de001418d930d0a3608fc155807b005a152c94a8dab008e0ec442e84e102822ef4984807d07d1011e474853d096a120a016c03b0006055428d82a5047e0c6c1408227000a4c3402393e1061200bc30d810502824c242d8802c80fb3ac414a404780060c6c01d82832a02204c28d82a5047e08cc9128281044e01bc002930d177a00bc02384df2692158c03e8169017501f626f85a9093a34347ca8167017501ee01d8003244a0c6c141800506c600041ba854b283a065c34f9309177901d62d78bce80df150c002403f8f6a2ef2002c003063600fc9b294070a9a000c18d8005007e501c1b98001261a14d495782d10b4d00fe0018005007e0dc48ce831b06e6552428d82a523aa0e7201fc003000a00ec01f831b06e60ab4152839d0c920c6c1ba806f2376147429e406f83a6395c6ff403b86e2000a004c98b094225ea002c00306364c3400280090666063c2978379044653fc2e284e51852171c72a83ba8013001403e9549007617740468003007e08cc00486cb04de204c03d881300d60e3c03a8dd518aa4e747608762807700fc001930d00fa08fc002823d09ca0c6c01d886b0056211a01dc085007e0024046807d000608cc409807b180e01bc2d480eb127e0c6c1ba86cb1dfa09bc1528fc90d5a4384893803b0672132c61f408d925a001203ec009007e000c002831b26ae15042a494fb02a61b2c37b8603062601240b6407b96f62cfc5b88b4d16b24f0c41a40138bf2040c3914009800a000c18d80090f6a173c0c9851b047e01ea004c0050226000c0028549063600fc119893f29f6475c0a980090b9601f440985e1061616a4009888a810b1504002407d800a467c01f40098bb6000c18d8ef7000a000c01f8dfd29f6204c2a4815323ae24fc11985e1061616a4004888a80f7000c18d930d296e04d41bb85c880d32cfc5be8a45163a2dac1dc89e0807f146c00140119ca60cea002c00500060c6c00894070a9900ee2568233055a0a9401d83cf025500ee432857e804316a4772803e802300140088e550005004600180050a6a0c6c199801124fa503429a81a903ee06fa008c003000a489440c8362800b00840018005002217548cd83a48043000c18d83730006146c01082a504de001401d85db10261744119804700d24b0489d831b0bb60dd40bb806b00f601d46e48ac50e8e36ea03dcacb1b7e1d1c6e7406b9b3201d46c9404796f60e1c24e8b708043000c010803b8006))))) (q (q (q (ReplayFast.packedGroup 6 0x1f45e7403b8b5a1c9c01d40ab8e8a0204aae403b807616b204ec003000a0424010802d06324a5402e80750eca1484020407d8e4e10da02fca09142627fc33c8a2e80ab0c641e1876529f6010429a805d0a4201d2016c5a90042042400180051d56249402f823f047a0154323852f0a723fdc04c894b005a480c084823d047e000c18c802f10ba02f448a40558212017c11e823f0006249402a85a90042001475592ff00fa248c90180ab005901f600280031d56015449292ff0212017c11e823f0b520c64017885d017a02742a3807d1229027600280031d56015449292ff00be042411e831910ba08fc01780bd0b5201843a2891480f7494c97c405f800a0084084823300be14e44098c1480bf0084a094055804204240018005063214d4a0685d724fa14d40de854110f600ac08c804080a70244062820f2ab900860018eab0632008496987eb0506432403d92e88043176c0028279000a008402f80050006249401080b3021208f411f80530b5208cc75580ab01d600b42b1881304121c2c24e8749013900b608480031d560c6433e8055011600b403e856c8157042411e823f000a20a4415409d9b9235d4512848919f1008600280030212014c49285a91d560c643b294fb013a14bc3f8919f00ba11840c488030042520c09a8bcb0fce083c07f8436813b000c002810929f6014c119831900ea191c29c80eb04f6158c40980ab093a071a03ac05d00c201343554053a81a1e8c2e794fb0a6a208402e4047a9f614d48cf806110f6030200ecee70bf245aa008c3010ef617b400883b8800b000c18c8c3300060014986801d1fea4b4c18c851b0442014c1a690c905ae4f84023828b047e20fc2cc802e80a73fd42a3907a800b00142ee805280df0c64494850929ad014e001800500de007418c892500a648b4a2b8343047e01d42a3809c80eb01bc001801d124a515c91685430416020c1a1809300e90276129867d0b36152c0cc406f800a177400e800501b6100c001892500de042411e823f0186150c18c93e1013a025404880c5019e0c4493a82bd0baa11840e140db8006249400e800500de042411e823f0bc2150c105823306324f842d8909f1f02237455d809d279e03a2061c003003a0c64002810900de08fc11e93e1124a027404a8091018a033c1888831247101be00285dd00a7042400e80050bc251eca7d806f000624942a385e10336014a037c4d500de497a029c0eb0f1a1d6c40985690472014c74289de817f1d14a68848280a7014c5d440bba9f22eca04ec0bf005d01ee284834c80a72f445cb8bc900a6267a002c07b000a08cc001801d0a8e249404e407b803a000c18c84d500f60ccc05d88e90762176c02040bb800602ec00e40bf828e0d3205dc31906664f6426a85471df2249447483b100824a1cab183230167031406783111f9501ee00e800306323be40028225048201be02888e880d31644493405397122962009c5fb0025012ea69834c8063025404880c5019e556a016c06f1dc90076001802d25a6000c18c80530c360ccc00e80690bba177c3ec401d805a014c0188003124a0c6402583330baa02648cd8233047e08f403d80b30bc200744098a25145e02ec793401d80060c64025802d00a6186c0188925245a0ccc2ea8099233608cc11f823d00f602cc2f0820b23d2007406680a901b502ce10585a9017e427c7c08e7d11ba05742b2849a80f714dca769137068d012e02585dd00a6012c018807b000a1d94a7d817d09cd01ee001892500a6012c018913b04160c6426b8f2329da4a1ca4d85ad209a011484f8f81209639f48bd81a102ba105c4b28b2b12dd01a60ec801c8097014c0258003124a082c034810f000a000c029861b06320134059930b01921402034c04b00062494029803100d2178403d88130f020834565407b8616186c26c8f2329da0f84a4d85b125aa01ec89a8e7d26163ea2034c003124a012c105830b0062014c30d802d00d216a484f9135147a237406194e715764f8c00240c39026004417f406980062494025820b061600c4029802d0632135c26d8f2329da066ca4d85ad209a01140868e5b0d6d012e018805300060c642a080690bc2012c21383330eca030a025c0530062000c2a085450c3601a42f2801d250e0c6479194ed293601142d895070d6e11dc2ae804b0ffd02b6011802709cd01a62a080530202000c2a2803106324dec029861b003a15040168f2329da0f842d6804524ae1adc8db866705b500c6001831900d20ccc119922d00a600c42f0861b124a037405680db020602a2056c003124a0374105831900d2014c0188333047a08fc30d84d709b61cec0cd809101590376001831900d20ccc11980530062178430d89250a821514943801d01b60ccc11e823f09b61cec2988091018a13fc1038f91009501a601885dd00a600c42f08003124a01a406e820b000a475c077810f8ca23cc2077c8130f0208341c740dfa9f202e206ec06900a6150408040698006249401680530062178426b84db033601a401885e101dd02b606280cd24ea0074025cf3123d21f02018c0530992000c492831900620ccc119804b015a037494a85190a79037610585a9017e427c30688dd0aca1ebc5428c0713b204dc66840ad847a08fc26b8347019a1532025c003063200c41998233124a150404e800300a6) (q (ReplayFast.packedGroup 6 0x22495b80cf02050226022851b01de02243a280870702495ca4d80cb019203e407d80f70032005c12d8289032a029ca438355148e28cc1228a5281130114000836301ba03f4000820b0a361e4c1998259063e18f40a791e902064b44206852d022e022423e84731e6202e407282f312b10226054916b053e022405c40fd808a037489d810281df146c022800106c6037494a80ef0f2618f4081840d01fa45ac23e85db05f903f62e980fc82070f8c080c40d003903f60448605058103be2e98745010e0c1416040eb810e534446740d3aa42035406940cf8e8a021c067851b0666032407b852f288d03a600b81f081bf18943138b4681bb16ac06dc0010c7a0d8a069c0fd0621033e3a2939f010d030e4b88977018e262a060cad306fa2b42002c20b23d20e1473c90f5219e001484e40bb970202e64bc897f130e562c4aa40b792e625dc4ba89550862260a052cdfb014a105c30b40b38a6a3df488580b68163259c4eb8f9d142902b605682e5247902b656f82e916dd02ae4c5897105d225da054c605163d029e5da8617082602967518ffd1d464374797409d8a621ac204dc04505da128ca9e40958a061dea049c99313a20b9c1e68e46811718941e684ea81073a44799829b1eb101f64bd83cf12f901ee94683e709f501d62518551267e17aa02fc4bf07c6017c1c2917080df0fbc2be4057864e015a035c09b111101a625092f480bf24042c2405d8aca0db202bc5770461015600c89ea80a70c64453402186360082025d2410005011e4a08002807714d442a403980ae00e2016c5350705009e1c487ae8043024c9c9401396ca2dd49bb8b3a80230bb45dc400584c228f2001c00306320014755801300224c347fa92d30316008485a8281106e156418480bd076212c401380830279009e2c889148043178437c40118042000c0028eab002214ec013892525fd009e0088005004e02c42ea80030d0e14ec0108eab28ae3b3c0de823d039e083c06580a701fa046473f82791f69009e013802d00060c643438005002214ec0108eab28ae151c030807b009a0524023402780061a1c00880051d56515c0138745206a079a013c003000a3aac00892b70632009c1a480210d0e515c009853b0766046c3b2803b0096538c034404b80060014755801106320084343853b07660d3201dd26101bd009e0018687000a004429d80211d560c64a2b83b329f6018402680468023008400180051d560044013852f252a00ec01180cd0a8e012c0a689288077009c00880030d0e004c0028eab245a515c054823f0ab215bc49140278026177401380110042004c00180051d5600ec025834f00de0d12025c09525fe191c4a5403b80060c6400280130022009c915868727c200847559457047e08f4017830909c2051ca4a930923c653e402284bf073d009e00985dd0042004c00180051d560c6401d8015004e031441480ad08c249d42628621017223142c6842e8077000c002801300420044084804b1d56014c497802b01be48b411e823f0d0e3aac18c85e50bc23fdc02a803b019249d40f6403b925e08fc06b80a50076191c4188099010a231201dd2f9299a0464980803a80ab179443a85910232034c97c80d7014a06dc8e1883080a700140018011047a08fc343802100263aac18c8559005e217405e80550bca17847fb805280ab02f417580ba80a716c40298647013210bc0bc883d0989014e03d806101921d140e1404b8022042411e823f10560012008c0130022151c2ee8003000a3aac18c80110692008408489250a5e1d949b380df00ba04440c4880300961f9c10780ff019610dc21785930699012e00180051d560424008852f00ba044418c8047a6160d32008c0130bba0042016c003124a3aac00b84e124be515a008c013000624940028eab28ae0c642f08233005a03ac3858813002100ee43a81cb086500b629c833329f601d2010c01300060014755940d0bca008498685430d0e17840d48320804300840028535002617942a287fd0f05008600980030bca15140028021021253ec016854124a500b629a94ff2402090401280d6804314d409e876529f6011c2a1854109ce21eca7f925e8027000c0028eab063204241198021005a4c347fa940724f64b4c3f5868702ee062c13790c90442150c1a6885d0df20a1491d812f25de42d40d482a50cfa00bc2b1915d017a060c2f392950362004c30387270175004e00980670076017c035804b00a633e467393751995014ea7881e31205012e4f48d6e807718ec9f387970e7a1dbc2db8d91264a36da016c005005a14ec010810900063aac492803b009608f40588ecf037a073c10780cb01fa0a4473f404b8076000c4928005005a4adc29d802102123aac18c876529f60104025805309ba152c03d405389ce1524273853b0a424be2025c04b01aa179a025d48f25f100ee2a1810900060c64010802d233a53ec0028545256e3aac0a682da805b000c0028109004200b42ef909b1d560c6401d80290046005c015877129f6034c7fb953b0ba60264497808b0e4e0eaa01dc003124a00140848021005a01542ef909b1d560c6404e86470a5e00ec11e8ff70096152c19880530a7e50f406b405381220314a22403b800a027429c852f000624940848021005a01542ef8eab06321d94020846109ce152c02980ab0076) (ReplayFast.packedGroup 6 0x3ac50082cb00da216c6c541438c7a000a09fc117009604f600180ef06be33346178b450f7651dc6c4812b178a08fc6c3813d027e36341768141a77e3aca09fd20f000504f65a28a011a3a495c0368e50826f1f24872412b826e363c0958fcd185d04ae0958ccd11e21a1a09bc12b2212333209ad20f000104ae00181351b1a18f45a282e5025630bc149859f1b0e3624a3b823710724a4a09acb4500c618946c3412b8256363409a935d1b1d04d60958d8d05d20e241498353061637c4429412b80062d1431f8d871b1215941c84125999a2d1428d8c870dfe1b8479f804b185d04861768778823b1774726411b92e225dc7cf898a814b221497280a4811f023c24684550e49046650081e112c1045e884800282230b9c11b8676821f20e479d410d81aa553a084c539110d040e2aa838b0bdd040687a913304c639e207ec9ad134e12844da40838dbe020c49940fba12a38e420b909c81f303bc07ac35301d503be320800281d70d7c00740ad815a33dc58a82e7174503a6163825f0495039658a81e316c5033ea7c80ce81c3191c15f82c105a21aea06ec4292935036e0aa8a85004e077c675409ba2d203940aa835301b6038404d80dd24ea005c24b40dd82aa038406e8423115210a4474805301b603240a5802909c218842bc85470b8216f405f81f281cb0d4c8b485a301ba03867318f6a81bb055404392570192005c0a580db9faa055c7b540d59212077c4ae8cee819b26bc4eb89c31332482451040c392da38fc4ee40c1800618f4001833506660d7c06085a3001e118c02940b7930225d405b817b12a9030618f861f00060d7c0608393001d03062d18401084102c629c892d24524b7c26d88e2814f1894ab693790f1a0efc119877312250136026927d0481029624684550f55028e21391dc8137053c0a8801701925362044c0890136264a00ac0d50029026e17682e51339024e04982ed05ce2e72049cbc705ca3352044c2e705ca277203dcb4916664bf45a14071966a2d045a88b5504ca2d3a02fd37b085d00ce53e8a0a802b0324188400f800a003c29c8649125648a496f892d09b2136c02883e708fe3954030400f80020d8c007832b1fa618f40008363002a003c002859f29f20004022858f22d600cc25f853b236211ec00681be8067503429a800d07ea1f9c15b8f4c803f0acc185400f81b60014199831f063a187c067851b0002003c2dc87050c9246cc885891b08da11fc0388061037e512c2a0820f290e032c12a8b8101c1003e00a858f00020d8c00a859f000a0ccc30e861f019e19a4007804522d612fc47991b108ce0ef2007c001000a0ccc18f80cf0a3614d4022916b104200340dc400580020d8c31e8005065653e40008363002a007c1058033008a003c8f4814f26a6005c015807a801f24b4000820b29f24844007805107620f9c03d953f25ae42e426d860308fe11d4365819b0b1e02944b3895b12da25ac4aa940f12ad003e9088f23097e003a019c001003e082c1b18015000a0caca7c9211008a00cc8f4814f02a24d4c074958523c645aa019c001041653e4119921100661d949308fab0b1e45ac0548493147a2374aa7809b012500ce00094f9242208fc95280332a92163c8b595850a9900ce10584bf00be237420c401f80020d8c00a8005065653e4908801f0d9e1a4446d84d90a620144324808907ce11fc23a846d08a654fca6486bf26160904301810b008a076c06c82130d96541c05180c300661c1c07282631c2a38b48588e58814743640198707059201d414b80c121e601b47388e2d0146387a03acf5d1cb205647df401f80020d8c00a8005065649142a0801f250e1f3434f8874803f150400f94fb0eca139c43a401faa0e0114a7c8233242208fc8ce92a5003e45ac8f481911e62259c4b0871b12c5007e98b80cc800b00041b1863d0a3600041b1801524220ccc30f831f014e082c0028745010e526c06580c901f227c40ba819503f63cc4a438a4b149a295c52887b3149d001600080a706660c7c0a7831d06c6005403a801f25ae484425f80010bca09540024075808a0004105921123d23eac2ca85e1016201d45038a0f250a28b2053c333063e187c00a851b0cb203743a280870702526ca6880eb0196032407c80f70a5205d40ca85e103f6011405381ab290e2934528928314a903767dd83330cb200041b180150a36484406e80ef00020c2c32c851b0bca17840fd858f0a8a03d42eb87ff299214545c0893c81eb01148cd91bf176d03be2a08045233a17841f1844f0bca163c2a2916b108603d406b40c181822b3a070c0b912e10336a83916a81772c3c58a8b0d1632099458840898002246c07091e7238500560008363011219a404480cd261a0004011814f002a495c0128259018a081c05d40dd818a03341038023029e02ee8f487ca8083139c020401d803a0112054d08d212a105471c408981120cac06e80a91fa64b0417040a9811253e406e810100890226044892b015102e656e8adb159e2b4c3d68ad08153022454e80a900020d8c06e85f90c7902a60548089008a037428d89f128461adc05c853707c2473494683471f761c4c80240b993e2508c35b892d003e146c000820b21b6499c0a7819b04b247a405c887d0bf602ea05cc51b066602e402785db057502e62ed894881531964044c04501ba))) (q (ReplayFast.packedGroup 6 0x44240008813131a012c0c0897300122614312897700fa26242b380a70c8a25c437c86f3241225d203ec00104f20022025c009130a000411993790751002605b8005000226144bd8003022e039c4c480091306012c06b863d100a168c4c3404b930a18943c3875112fa01f47658ec7008a49344c3400992f6045c05b80030002261431280090f4e1cc408180e9022a25fc07a8835009625f208ac97b022e26140738989000248ac2a3897d04ca2602081c9850c4a25ec08b80e713121e1c3a88001020625fc91594c512f9040e4c2862512f61e1c3a887a70e62000441a88ed12f9039e4c280b7000a0004312897701ce02ac0818535028d040e05b80e713060024074c00512ee2614312850301d2046a073c001130a17842e78987078a01f476340b78006000495b80b70bba261a05bc98512f653cc90780448003000c0738045016e00044be8985079a55b42ed898881cf483c05bc003221202dc4bb898312aa22544c240b78006039c0028001130a18943c387510712204c4c6897d016e011492689872a3225ec8ce85330156051a05bc985079a1c6476389890bc2261a000c813131a19040818045130a03d40009211130e48e4a79853712f5000608180f509aa0d4c000863d0dda16ac2a380b7063615cc75888e9022a146a081c985102626349078005249a261c06b94ed12f503ae3ab8a5c80972614a9d924d0096261a073d10912ed035e2f4804b8052114c00286251306002481440299d8e0efc348400580522da406b8b1b020601140928a4303c203ac4c5820b000a039c7a28b4a800b035c58d804b15ee03ac4c581250052082c5b48a4303c2040c5ab8005248a3e6a073c4d5251a039c25f909c824b040c4098b7d024a48ac07a82b1065d049606b8b1b00962bdc4098b7d024a262c1af9225160e040c02280291696189c09d814903b644620a4c53b0372079c6ce946a8277039c20d4125820601140148b691696189c06b8b1b00962bdc0f19119160e395459e945b07921d2439591f102762d5c2a38b5e8207035c58d804b15ee204c5be8125020649345b7854725522dd45af8b4b0c6213340a48e55196e2c1a0a4c0eb131604944098b7d00962bdc06b8b1b02064aa45a5854716be13347718a42824b00a44098b7d01ae03ac58d8b691316078c0258af7248a2d5c09c87ad160e04943e6831b1f4218f4105820f0102168c72a937b01fe0234217412581ae2c6c0258af701d6262c0148b6916ae1eb458387cd029903ae409894116f9035e409910916f9012e409924116f900a6001804b005218945b7404b808e012c2a180eb0292211408b804b15ee011c4c5854316ae03ac521924d111e12ac2a282070f5203dc5a588df07b6017a014c54116be21140258af70a862d5c268863301d6290c59e814b249a2dd45b78565024a2d2c29885451e6e2c1c18d938f0d6213bc06b80f700be0efc345857b00521d540cb921506f214941438b788297011c025854301d605260028640817f05643db405581ba02fa012c02500a904de440928682530c641ff40eb81de045c422812915ee15045af80030a862d5c268814903ee03ac09b924d0cbe00345ba8b6f0c32019418b938f160d05260a4873d108a150c5ab854116be052c44784bd167a14942f18b78829704a4001854301d505263718137908a045c09480030a862d5c57b853516360d7c075898b2a721514583831b27f207bc358412986a6000a092c3cf10f21d7439891f10a862d5a081d20f0206150c5b44103a41e151c5af8b6f249a2dd42b28b3d0c4a040c5a5922b09aa290c8d3837d160e4e3c18d92e90252179a081c879079e4f6a074c77b020500de01b866301d102ae04480aa822b4c3486d885880db000c036910918c901b61c4804b192a204c64e8b01024a483c64a8b010002000c9208115025604940368c7f24b60542092c14f029504565808001022a48440a74115822a2fc464b8b01029609141ae8136822b052464b8c9502aa18f40368c7f17e216945808c731d521d5400087610b120454645406d8bba2fc45808813193a01b463985a50d32325a036cb01102632740928b93046e484403641259602049464c9549192254fc9d0812a824b2fc42ec8c970c62091409287630b0d04964098c9d0bb2483c09241518ec62fc40a89523192d054640992111939053e64a8003029e25043208115249a03aa0a7cc6519360bb4339814f025615ec1e6924d18e5053e2b385e11931052e64d8c6505da2fc43128c9701de0d7c4e08111029e2e4c0a591b314de4b3a0a7c155022a326c63282ed17e2322c09c8155192e091472692451f6600540a6c92d0a9904564e08c6517e22c0426a922b14de053c64b8631048a32540a6920f18e604940368763046604547bc414fa42232540a6cc65193654d4580414b98fe04ac5f88c9704563252092cc9518e601b411b8b93192e1d5c7548c7f241a0f34a9f812480db2fc464b806d0eae40ea036c2450d861e5c134924700da32740a4c9411381020e56c808312f9051e3228e130e12124c3f48394827f548c73a920c827b1f7c930412b80064904092c117025636342ee8d891b0e0494119813c8257361c6668c2f168a0bb431293cb190e146c6668c2f168a0bb431293cb190e000c119813f0286168c912812b178a08fc11e8d1d168a000c478835f0656) (q (ReplayFast.packedGroup 6 0x6410591e9000200cc01f8025008b26d43df8a28807f287c3df89ae804b00cc0128233000618f406e924100264914320835d041647a4000803d084a0efc2d180190b021d743af87310d92427401f94ed008a47c450289a903ca2742022ca0d135607944e9403380061904012832b07620144119863d01ba4904009924506ba082c8f48001007a10941df85a31c9a006408688dd006616043ae8731008a53b401f81011cf23dfc94c80e3025a069c7874045800619041ae91f101ad00fe4a8813f01f90096001863d01ba490400992450c820d7410591e9000200f42d18e4d1702000c31e80dd2482004c922864106ba082c8f4851b00020efc01e85a31c9a006419982d5063e4a5c079829d00c23b1c4b44013807a000c31e841f00a60ccc001803d0c7a107c0298547008a49041df85a31c9a19041ae8019046600fc01284d529da3be42868563025e01dc0098005013603345fb813f1941033600c91e11586314c6e38cf7152210c204dd1e11ba5004e04d80cd019e160476387570ef6004a067ca3f15e62c545b1957716b903360368b03160a049c57f409b813601b406680cf027e1a0c1768be8819f2fcc2798c80819b478464f409b8136036c06680cf0b022b0467995751b69033e3af87570e121dec8528cc526ee33aa066cc05189e0bb4341409b8136478446e8c03188e17c4612409b84160c5c1228631067e1b8c3ab8eb311ba37a4385407784660004014809b00ee478450f89af09e627da04dc9b513ba121c514403f800619042a3805324821f34986803f1882065c1118858807f125ca0e803f29f5009600186410c7a00f420f8053011a08cc1ae8547008a082c1df92410b46393400c9287004a53ec8e6847d013603340678004819b082c06691e11e6228fa067c0d501f63cc40678a8881f72fdc652817114e5033e7988a672ade2b1a066c20b23c23cc45318a83158229c4054c2ed2ae1026e105800123c2018650f896702e226ba012c0030c8218f401e841f00a60234119835d0a8e01141059241115203741df8019092e47a4850859501361924235806114da009442c406184662fec030409b8b9a1754030d1e10f1e4a740664045a4560ccc04691b1236614ec72a847f29f6018201ec0030c7a00642d5800324821904007803d2456033c31e8019008a03041958fd30b1e45ac25f907711c2131a045c0530665021e00c85e680fb000c92091e906660c7c24b403d800618f400c803d0b5501de03e94bc807b00f4001864106ba490400c804500ee0304105800f065653e40458fd3010e1064a7784c7019623f471c907504c64192045ceb103a9021e46e82330116035a03bc0030c7a19041ae820b2482003c060832b29f247a424b84e110e900f6001864106ba082c9208001147a011400e80c1000618f49208641001e0caca7c91e9092e138442591e301510076001863d0b56006600185e9026a03bc1af8353003a040c0a185a50b3e003c0228e4d0a86082c00c8a3d022a00f484e905720ea419416380771b3a526c764908d08b60bd203bc0fb00ee106201ec5f9028500660a185fb000603bc1a981430b3e393400e835f026a040c10580191702000c077835306be050c2d2800f020600746ce851b0a8e4a1c7984019800603bc1af81350206082c1a981430b4a003c2cf8e4d008a007404d81151c5e53446ce9257010e526c2ed851b0032006c06c8547250e3fdc20491471d92415c7ff803d20dd04562fd81428137000c077835306be050c2cf8103026a2374542809b12b2256c12280a7021e174c2ed8abb0bf60b8a04dc00301de0d7c08183530286167c72685a5001e007408a81570a36151c2fd92871702367492b80870bb6006400b80d91fee125c04d8fbf1d423eb401e8f96822b000c07783530286167c726801d022a3d3c12f8f54822b050c2fd8f60821f043c4ab899303c2265a087c8cd132a2922084c0db048a24140ee90931e59040e0818f150005040e95b801d000603bc1a9835f026a5034324902d023a14e419985db028616942fd80cf053e000406f80bb268203e659b812b16b62d8c1328b66814b029450b401d81de000c00e832b0762483c028813c81d307740ef8cc0803b000c907801c81af04644e8401d81de0cac001835f29f2007400180bd2422102205bc829021100a605b8029008a03a44de87870e5a035c0368543137e3ef44e140e98052035c03680030dda03e2014c0d700da000c92689c3138a03a401489bc81d3000c06b806d000249344e289c30aca2fb41c889bb233a264206bc0030c7a270c00180d70002168c4e280e78c4a000c37f8ae30ec208cc0c095231341035e06b89c90c4a54c402240d78006035c4dd920f242201144e294f31385035e00185dd138a176c4e3856b0002270c31283910f0e18f44c887510b4a4a5402285371d9626f205bc625138502c6298868b09fd02964ea89ad048a286450a80a7132e02940908a1a814b09142c18e4d0ad6174c09f939b05c61d8c3b582dd0bf617f43b786c904d643dc05285b4814f0b9411b810e80fb524c4d6910913aa01f41769571256601b438186c514ed01f64ea82ed0bd209142c1837d00da0c6c9fc86cb0bce0a0c4cb830b1bda018a025ce791fd205647bf40098a6224ac41488b1125a0cac46489b9264602c430194fb030e428a000c813131a) (ReplayFast.packedGroup 6 0xd601a8bc113362e9401cc4a11c0d00d6759875f0eae1b243bd8039048a099c01a80aa80732e0c4048b7e806b2eec1344021802e000c9208641007a0054a7d84970466001c00c80130c7a168c1ae800500422f7c5c58bdb1d6610e43aa4021804233dc6048cfd13ba091402e88e507de019c217802fa6a247a2010c2e50042288c6e98c530ff24c9a010c2e5004228a4015d3a7264d00860539265048a078c4da4017802a08cc001803d003218f42d1864106ba490401080171b8e2f546e58c4b042233ba00bc0030c7a19041ae803d0b460054119802100560b9c00b402b800618f4320835d007a168c0038019002a08cc01092410616004c726802f00562f4c0a08b84805719cc015402f988e4dac6e1402b8c4a3acc2c08d6b079e04ac15192df1571008600c800500422d8c7248b64802b004c4f8802b002a000c320835d00320c2c0038013248218f401e85a31c9a2e04894802f16c604ac1e78b36805f000c920863d007a168c72680150c820d7400c830b170200040028007005e00d459c8b0d03c64e9c2ff4035800619041ae8019248218f401e85a31c9a00541858b81000a00040158007094244cc9a8807c805f2b7c56c843f15ad00ae00a80030c820d7400c830b000e490431e803d0b4639340568b81000a0084012843f11b1009656b82e91619008e2859244802f0bb45d04015800619041ae8023007a18f43a2842b000e004c2d19241003227c428d8027004a00549228016804b146c001864106ba1d140118027002627c400a80030c820d7400c80ab00461d1431e803d0b464904922802f000a0434012802b05ca05dc5ef8b8b20622e52017c0030c820d7400c80ad0616001c01a801901260b9c1768ba1087e2e6a015c0ab000a043401282e51f86295a013c51b037e06dc199852f03ae3d02011c1d30101005e185820b00a6165401486a300c637cc3c693cb12a21d6c4eb89cf2a32274200ac03d000618f4211808a800f004c001803d2482005424b831f255a000c31e85a32482491424b831f177a138431081450056005c01187910a16009c21784af000d009e2e680550b8e026200ac03d000619041ae863d003200543a2842300aa025c03080270baa0af41a08221065601240228da7188200ba013c0030c820d7401c800100320224009863d002a0154013859500c200fc02180638186286a021c59500c6021a01cc003003219041ae801500c200fc3a2820b007201141a08053008600d2030c745061647348f780e080a741d47e381571ec1010e01c80030c8200f431e80150e8a0d7401f820b2482168c726801905ba01141a0804320ca097c82b4045800600f4009863d00aa009c2d1804924ea032c06480452a921532022c0190482028c08985e68073000c31e8641248200fc00a803d0846015404b8013004e1d141ae820b0b46393400c854700a622a42868c4102160ccc02491ef005e08f411180350072024c02280fb00c20b9463e406197aa0dac52b404585ce0bb45248ba1173e55e45c74043821a0b9c0874039a0ea042486f4035841628f483a8005015a29940104027922204cc29b910b08a10056001864106ba00fc105801523d20002010d32d15b90056001864106ba00fc10592410c7a00f42d18e4d003200548f48021000619041ae94ed0b2a18f42d1924105da275c4ec89a30aca1c2c40a4015800619041ae803f0416490431e803d0b46393400c91e9002a00860868044802b000c01e94ed0c820d7401f820b23d201842298013248218f42d18e4d08220064052829314da00e405c88dd01ae00541498453004e22ac01a8edb1dfe3a441e38020804f39447368e151c3e38240218026802b000c320835d00320054aa4803d253202bc19981290a99009e0e283f9013e091401340218526114c07188ab0f4a098480f866500423a847688107054a193c7704021a53202bc1998021201902e671c906511560984764929920ad00e61059075041647a446e80d71f8e3d8486f8e5d225202fc08383c7048a090c22f8038814b000c320835d04160064185907510d22372043c20b021e41d2030c0030c820d7401f820b248218f401e85a30b9a01848f480a480c3000c320835d007e082c01e801929da47a42ca8853018500fe0098003007a19041ae91b10a763954a24803f03ce1d148f48061000100fe001863d007a168c320835d03a6083c065803e80c3000c320835d123646cc920863d0b4639340f3847b085e2e0419594fb089a4dea019cb810001009666e86e71811004e00192410c820d7431e803d0b46004c01280dd248a00cc8f481d3041e032c0788087007e00640698e4d00c21534438902d011a173c2df832b290e0a7c05c40618006490431e8013004a0374922803323d2074c18d8216807f09e40434033804a000c920803d0c7a10942d18e4d0c820d740008033007e285450f89af13ae09140908a2104f227dc25090f4807f00cc01283bf007e189400080030c7a00f42d1864106ba49044d889d905da01844a88e470466026e9e580778a3600a2030c0030c7a00f42d191b10b9a55b4513403f806600041df80030c820d74920920d007e268c1768672807f0efc90687550ec215949cd800080670004001863d077e490401e85a3003226d4511813f1451009600192410026491431e803d01ba168c726864106ba)))) (q (q (ReplayFast.packedGroup 6 0x8c6298c09136a316461a86250aca078c05b8911005e082c533928718862fdc24e8e3f02f6097c7f740238042005c00a8013000619041ae80190046281c4ee8a23016e00bc312810d223200a2011c021002e005400980030c7a00f42d1864106ba006401f80231ba633f46ca8625005e446465240238032000c320835d0026005400b8021007e00141228022807f04340f180b719a9008600c8017000a001c0098003248218f401e85a31c9a19041ae802119ee30246648cfd006b0f3c40f4021802e001c00c84e9000a004c00192410c7a00f42d18e4d0042078c35e8a29103e26d2010c017000e0064001863d007a168c920802118a630ac5f68c588043005c00380190c4e13a400280130006490431e803d0b463934320835d004200d435e8a2922324834122863100521d5482e87cd0ec202049a894e11ef100d60108017000e006431380050026000c31e803d0b46008c1228d7712860f3c88c908d007e3292011c0070026000c920863d007a168c726864106ba006483281d301a602049a88e51085e008c33a40218032005c00280070026000c920863d007a168c726864106ba35cc6e9824520ca43a40e980d30102083c9a8810101e2116c76d4017800619041ae80170002008401a843f01ca034201ac017002a004c001864106ba010c3128035000228f40f180b7161d010e00a8013000619041ae9241168e02dc488802f019e2c0a01cc5cf100e146c14187b5013250742af4035a7620082017c01500260c6c98693d9005e08f4126402f802627c2010c013000e005c001803d0c7a168c59c8b3b0c4a00845998ae3046627c2010c0170002001c001864106ba2c340f1803d1672189431e85a31676490457588271046004c00a829308220084124802f211a0f441e3803505e200e411a864b1c7219b43a280a11d9100e60828131092e3e8201ac00324822bac320835d161a00649e5907515fe02149c7909d0d7603cc2538e3929863b22017c0032482001c575863d007a168c59d86311672209c009801500320a4c208864106ba074c0698081041e4d4406c80f1085e0fbc01a83d1005e3974a618eea805f0f4412486310002000c920802f1c1202840f4857c806b159448f940a805f0f441e38893046a199408281310cde125c7f4807f1d41008600380030c820d74586803d167200541498013248218f42d18e4d08220064832803521d2074c040820f05e20f4472880f100e64b3476d4017800e000c31e803d0b46490400b8021005e078c4fb8625007100bea8a802e807f4e3c3e6831b002a001c0098003248218f401e85a31c9a19041ae801901a602049a88515170242d421792c3047a4dec05e89f280730bb44fc89a713ee4f2c014851b04660502017c021002e00540038003248218f401e85a3005e27e44d389f7024218944fd94b50e22039a017c02105da005c00a80070026000c920802f184a308431280b70056297a017c02105da005c00a80070026000c920863d007a168c726864106ba00640178245006b419406990de805f0bb46b88d610c4a02dc550802ba24a0f92010c017000e000c920863d007a168c320835d198633145fe82450c62008400380130006490431e803d0b463934320835d003241940e980d301024d445c0842f046601ba010c0030c7a00f42d1864106ba005c0038cc524822ff412289cf1c9a03a453c81db1eaa055c0ae8fb71ca250740da4017800e000c920863d007a168c726864106ba0064250801700720084015843f1806091487a935129a24194728815d1ea900ae0158017000600e401092410c820d745ff8465199d00ae00b80030c7a00e401080150026490401e85a31c9a19041ae80b7041600ac60188dd0f7d00ae001864106ba004c00a80b70416005c31e80390042490401e85a31c9a159401581df09e6296a015c63d222612843a4874d0eae196c7598bf50466097c16e8e2f0856418a010c0150026000c31e803d0b4619041ae924119e6301421f8cd1016e244406d8ce322261d2c39b91fb11d2336200bc0030c7a00f42d1864106ba490400b82330042287c4ec89b10c4a0bb404d4021800619041ae924126ee1df43728021135e275c79f80768043000c920864106ba4ddc3be87590c4a15941e0939b1345005e001863d0b4619041ae8017143e276404a8808802f000c320835d2482010c4d789d705da00fa00ac0070006490431e803d0b463934320835d00320c2c00a823329f6125c00b8021006a0114173802b009212849a5877b0efa1d5c3628eb304ce09b4122802f135d012602489cf134e08444fb404985ce0124661811117f901260f1932724ca1c0c3f98c248057008400c80030c7a4904320835d007a168c7268007002a08cca7d8497002e00d402282e7061601244fc8cc5005635c2024c2e709424d2c3bd877d0d8a09b40178503143d00be033802f2265011600c80030c7a4904320835d007a168c7268007002a08cca7d8497002e008401a8001008a2c5c59d82e903c601a2022c001000619041ae8007002a08cc00b8021008a01247598b151672039403440498ebe1d5c384877b264e2fd45864045802e008400a8233000e000c320835d003202b401280439d661d5c1394035806a000456b8adf15a62b840f18eb30efe1d7201ac035177e02b45ec8b87007f460c5fa86c90f09) (q (ReplayFast.packedGroup 6 0x10bc1df801b0d9e02c44dc8e7b044643640158afb018e2b42015d1e115e60df458a4027947e3b1c520401b8146006a012c5310a661182011c0ef00160cac0018007008e18f41a985410046191c29a8531004a03d492280a30b46006c9bd919323d210bc0e98bb0804b150c0034023800e150c00a800b0006001c02380ef0c7a0cac1a9854101ea491405185a300360084a68855d23d100862b0930100bd006e02883b108c24674120401581de000c00380470c7a0d74376869101ea0f6c21280090d7d002e00580ef0006001c37680f5008e18f41ae892b0a62005435f842513e10056001800700161bb407780470c7a03d42d194ed06a6236c495801706ba150400c80c50196032425c80b1013a0c748e180f101ee017c1df8b8100020054012801b00422bcc56f8a3f167204e457a402180060064003854101de0d4c1ae863d002e002c49586ed01ea168ca7680c5016214c425c80c90196027407b831d00be0efc8e18b81000a0054012801b0c4a051c0108a3480370014056801b004628d2012c00700161bb400180ef01ea03144dc4023803600863128b1716222c34573862f0aca134479b958d15f6015c58c401b8a620ba4ab68ec715c2201c5b9401596a63b1c5a8400b8006001c02380ef0c7a0d741a9801906660c7418f831b0182125c410854301ea002c215874501ba0054011802b1c62006c06280cb01ee01940128033004200a2012c0050002014c46c80ad004a0f3c5da83f0803703bc0018007008e18f4199831b06a6030418f88210c3e125c2a180f5001610ac3a2802b06ba0054011861d0a82006493a801b006215840138647089641540168005000202ec0298f310f3500b60778003000e011c005874506660c6c18f88210062009c18e8353092e0d7400a80231c620064016803380a6521c7988a570f362922018c00301de0d74003804703a6081c2ad81bc805b000c0778353000e011c199831f00160d743a28019063600a40608821004e0086798802e8017000c0778007008e18f42a180f5002e002c2ae84b900fa00045c0800301de18f41ae926a8017001c001804701de18f4199831f063620841a980c1002e0d7400c800b061600c443682d500fa0194079800100520a74017400b81de000c00380470c7a0ccc1a9831f092e150c07a841106362084060831d002e0d742a780190042002c0168453233a466c3d18e3108fe179c21782c3081e2e041d08005000200cc0258f551e9e3dec70a848d07a500ce03a83fd009600e407688d9023e048c01e8e511c3e39b473b8e2d00b600d2016c0030c7a005c5c0800301de001c023833306a60c7c24b8543005a008402783bf0a82000406f91e901e2551c059807100f60edc866402d81de000c00380470c7a0ccc18e831f06a6030424b854301ea0084005809108220c6c410801706ba150400c842f081e006c1d080330a6a50340169323055e0b0c7be8b81000a000406f8071017601ec03a83fd009600fc7aa8f4f1ec23c7470a8139006d00fe08f812300720bc401e8e511c3e391473b8215091a016201ecbbb043208d201ccfc702b2397201ac1c9011d00ce00180470c7a005c05a80f100fa00ca017c95b12b225b405489688017002c42f842e804303bc001800706660d4c18f854301ea0c6c41080c10a8200ac010800b1f1e10ba015c0ef0006001c023835d003214cca6487a3037a479c2f340218006001c02380ef0c7a0ccc18e831b0c3e0d4c18f84970a86008c71888210c3a005c01590550c8e2e040de80208057000c003804701de18f4199831d06360d4c18f84970a86008c71880170032175ca068b810041008e18d831d0572536c7fb40218002020ca438acf15b61ea45194017800603bc1a98fba800f000c4a08006802b006416a86ba80274e3c18d801906ea179c3888136800f0064001863d0c820d7401e85a30026005400b8021000e02dc488802f00da008c1be803500562d8c51e8a02806b285c6e180db140500ae1be90312a5e1b9438183dd157a05ec6d84023802e001c017806d0006004c4888015016e4a1c320835d0042490431e803d0b4639345898ceb15023384122817b2031001e0108003007a001c00b8013248218f42d18e4d0c820d740118ce9162633ac547881e8047005c0958021000e000c31e803d0b460064011806d005604ac31393cb06b20bb46e54023802e04ac3138003007a001c00c863d0b46008c0158035142a371c45c8ab6806b000c31e864106ba00f42d18007002e00640958023005600d438087630072285c6e580db214900e6001863d007a168c0038017025600aca91802080572d8c59b8bed16c9008e18d8017002a001c001924126c6008c000803901f1008e00b812b0042000c01e8007003218f42d1802b006a1d8c01182ed2a46372a01ac12b0eae03ac1e786151ad500ae18d8021002e0054001863d007a168c9208019142a371c6e1812100723712011c019002e1dec01185ed1b8d008e0108017000e004c00192410c7a00f42d18e4d0032213c6b680351b950086001803d000e006400b863d0b4619041ae924115e231246258c471802308c1768021025619cca8c40218006490400c8017189619041ae8c0115e20bb46238625135a005400980b70056298200bc0150026000c920863d007a168c726864106ba006400b80050042) (ReplayFast.packedGroup 4 0x56217874526023cc2008c0070046000c077835d018a000400d800b065608cc023863d002e00641df80dd07624d9c86c802b1cae26e405685bf005a16043af86d9113a2e54633806b19050016000801b01de002c1958003000e011c31e801706ba0d4c00c800501ba01441d883e726ce00942d184251cae1b3c00a958f003e136c73d80c510ba26e4110822300524364015802d14e60044535402d80ea19d41b38e2c805719d472e4029805e00a2002c00b0466001c0238691000a25844af8967079e4782002c01b0006011c31e8023000a009ea6880ff23d1001600380ef0016000c023863d0d22000400d832b04660d741a985410032150c07a85a326f60084217855b23de014c002802705da2a8c5638aab0456299a013ca7914f64dd453f400595860bb45414001803603bc005832b0006001c023863d0a82000401180cb019200ec00291e929a21d1406e94f929921a442d1802b0c421a7c7988a3b1472009c1e78a3e8057001c00180470c7a006c0028001001647a4a6885610e8a47bc2a1854129f2037434880a3004601e412088310032168c06585c30bcd006e0778003000e011c1a98543248900160038543000e011c000802301fe002c077930103b6032c001863d019200ec0628019000a0cac119835d06a6150407a85a326f6))) (q (ReplayFast.packedGroup 3 0x8cc1ae801900220014055801b0986275c1768a22800b00640078011000e011c00180ef0c7a004c0028001001608cc00b835d06a6005400d801d1d6626bc3f0918313721b0c2ca870a803b000400582330006011c077835300321d7c3648267048a19cc4da401b943e1f944fc89b923c20f3c502401584660c2c8eb8015143e27e44cd86250545005600a824504ce3b543618e690f3100564d389af134613c44c74013803a003e0778003000e011c1a9924d0a86003a008c0070a82004c00c8003000e011c077863d004603142d5854100160cac00d8027019600141ae92870bce150c9bd801507624d9c00889b90615) (q (ReplayFast.packedGroup 1 0x150c0204001800603bc00380470026003c005832b06ba150400085430a6a002404680a30042013400683f48003000c0778007008e004c00780010016) (ReplayFast.packedGroup 0 0xe1504077800b0656003c0098001233a53b43d194fb0eca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39209 : (runProg 6 (evenMask 217) (s39209,get4 s39209 0) p39209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h52 h54 h61 h64 h74 h84 h90 h94 h95 h108 h114 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s39209 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4076,(R Z7305 u52 52),(R u1 Z4 1)⟩,⟨Z802,Z4861,Z802,Z802⟩,⟨Z1794,Z5436,Z1794,Z1794⟩,⟨Z2917,Z6717,Z2917,Z2917⟩⟩,⟨⟨Z189,Z4352,(R Z7454 u95 95),Z189⟩,⟨Z1054,Z4984,Z1054,Z1054⟩,⟨Z1971,(R Z5536 u114 114),Z1971,Z1971⟩,⟨Z3412,(R Z6887 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z370 71),Z4602,(R Z7641 u52 52),(R u71 Z370 71)⟩,⟨Z1222,(R Z5108 u84 84),Z1222,Z1222⟩,⟨Z2189,Z5647,Z2189,Z2189⟩,⟨Z3615,(R Z7014 u52 52),Z3615,Z3615⟩⟩,⟨⟨Z620,(R Z4760 u84 84),Z620,Z620⟩,⟨Z1574,Z5210,Z1574,Z1574⟩,⟨(R (R Z2586 u52 52) u54 54),Z5758,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3830,(R (R (R (R Z7168 u44 44) u52 52) u74 74) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4142 u84 84),Z7337,(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z4890 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,Z5454,Z1848,Z1848⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z6762 u52 52),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z270,Z4414,Z7489,Z270⟩,⟨(R (R Z1101 u30 30) u54 54),Z5007,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2044,(R Z5574 u114 114),Z2044,Z2044⟩,⟨Z3451,(R (R Z6913 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z453,Z4658,(R (R Z7695 u28 28) u52 52),Z453⟩,⟨(R u121 Z1274 121),(R Z5128 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 Z2334 111),Z5667,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3677,(R Z7054 u74 74),Z3677,Z3677⟩⟩,⟨⟨Z653,Z4799,Z653,Z653⟩,⟨Z1659,Z5240,Z1659,Z1659⟩,⟨Z2698,Z5800,Z2698,Z2698⟩,⟨Z3864,(R (R Z7198 u44 44) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4176 u84 84),Z7378,(R u1 Z43 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4916 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1893,Z5484,Z1893,Z1893⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R Z6796 u28 28),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4456,(R Z7525 u28 28),(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),(R Z5042 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2078 u103 103),Z5601,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3505,Z6938,Z3505,Z3505⟩⟩,⟨⟨Z523,Z4699,(R (R (R Z7744 u28 28) u44 44) u108 108),Z523⟩,⟨Z1369,(R Z5148 u84 84),Z1369,Z1369⟩,⟨(R u127 (R u111 Z2430 111) 127),Z5685,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3738,(R Z7076 u74 74),Z3738,Z3738⟩⟩,⟨⟨Z705,Z4819,Z705,Z705⟩,⟨Z1713,Z5263,Z1713,Z1713⟩,⟨(R u119 Z2757 119),Z5835,(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨Z3976,(R Z7236 u52 52),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4246,Z7417,(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z4959,Z973,Z973⟩,⟨(R (R Z1950 u46 46) u54 54),Z5506,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3341,(R (R Z6839 u28 28) u95 95),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z338 7),Z4506,(R Z7586 u52 52),(R u7 Z338 7)⟩,⟨Z1187,(R Z5068 u84 84),Z1187,Z1187⟩,⟨(R u121 Z2125 121),Z5625,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3572,(R (R Z6978 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4741,(R Z7782 u95 95),(R (R Z571 u28 28) u44 44)⟩,⟨Z1439,(R Z5170 u84 84),Z1439,Z1439⟩,⟨(R (R Z2506 u108 108) u128 128),Z5712,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3784,(R (R (R Z7124 u44 44) u74 74) u108 108),Z3784,Z3784⟩⟩,⟨⟨Z774,Z4838,Z774,Z774⟩,⟨Z1756,Z5305,Z1756,Z1756⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6005,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩,⟨(R Z4028 u114 114),(R Z7276 u52 52),(R Z4028 u114 114),(R Z4028 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4098 u114 114),(R Z7311 u95 95),(R u1 Z13 1)⟩,⟨Z806,Z4866,Z806,Z806⟩,⟨(R Z1814 u103 103),Z5440,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2935 57),(R (R Z6727 u44 44) u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4360,Z7461,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,Z4988,Z1070,Z1070⟩,⟨Z1975,Z5549,Z1975,Z1975⟩,⟨Z3424,(R Z6893 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z392 1),Z4614,(R Z7654 u95 95),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),(R Z5113 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u111 Z2228 111),Z5654,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3619,(R Z7020 u52 52),Z3619,Z3619⟩⟩,⟨⟨Z629,(R Z4764 u84 84),Z629,Z629⟩,⟨Z1606,Z5218,Z1606,Z1606⟩,⟨(R Z2637 u52 52),Z5769,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3835,Z7176,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4148 u84 84),(R (R Z7349 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4895,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1860,Z5460,Z1860,Z1860⟩,⟨(R u57 Z3020 57),(R Z6770 u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z289,Z4426,(R (R Z7497 u44 44) u108 108),Z289⟩,⟨Z1106,Z5013,Z1106,Z1106⟩,⟨Z2052,Z5582,Z2052,Z2052⟩,⟨Z3458,Z6921,Z3458,Z3458⟩⟩,⟨⟨(R Z464 u26 26),Z4668,(R (R Z7708 u44 44) u108 108),(R Z464 u26 26)⟩,⟨(R u121 Z1280 121),(R (R Z5132 u84 84) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2377 126),Z5672,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3707,(R Z7060 u74 74),Z3707,Z3707⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4803,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1680,Z5245,Z1680,Z1680⟩,⟨(R (R Z2714 u84 84) u114 114),Z5809,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3874,Z7204,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4184 u84 84),(R Z7390 u52 52),(R u65 Z64 65)⟩,⟨Z932,Z4924,Z932,Z932⟩,⟨Z1914,Z5489,Z1914,Z1914⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6806,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4472,Z7546,(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z5049,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z5605,Z2083,Z2083⟩,⟨Z3515,(R (R Z6942 u44 44) u108 108),Z3515,Z3515⟩⟩,⟨⟨Z538,Z4710,(R (R Z7752 u28 28) u52 52),Z538⟩,⟨(R Z1391 u123 123),(R Z5153 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z5690,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3759,(R Z7083 u74 74),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z716 7),Z4823,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,Z5275,Z1723,Z1723⟩,⟨(R Z2770 u125 125),(R Z5841 u114 114),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3990,(R Z7246 u52 52),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z155,Z4320,(R Z7424 u28 28),Z155⟩,⟨(R (R Z994 u28 28) u52 52),Z4964,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1954,Z5519,Z1954,Z1954⟩,⟨Z3355,(R Z6850 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z342 7),Z4535,(R (R Z7608 u44 44) u108 108),(R u7 Z342 7)⟩,⟨Z1197,(R Z5090 u84 84),Z1197,Z1197⟩,⟨Z2136,(R Z5632 u114 114),Z2136,Z2136⟩,⟨Z3589,Z6986,Z3589,Z3589⟩⟩,⟨⟨Z580,Z4746,(R (R (R (R Z7792 u44 44) u52 52) u95 95) u108 108),Z580⟩,⟨Z1464,(R Z5175 u84 84),Z1464,Z1464⟩,⟨(R u57 Z2515 57),Z5730,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3791,(R (R Z7139 u74 74) u95 95),Z3791,Z3791⟩⟩,⟨⟨Z783,(R Z4843 u114 114),Z783,Z783⟩,⟨(R Z1762 u114 114),Z5418,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2878,Z6297,Z2878,Z2878⟩,⟨Z4038,(R (R Z7283 u44 44) u108 108),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4110,(R Z7322 u28 28),(R u1 Z18 1)⟩,⟨Z810,Z4874,Z810,Z810⟩,⟨Z1818,Z5445,Z1818,Z1818⟩,⟨(R u57 Z2941 57),(R (R Z6738 u28 28) u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4376,Z7468,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,Z4993,Z1075,Z1075⟩,⟨(R u7 Z1990 7),Z5559,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3430,(R (R (R Z6897 u44 44) u74 74) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z424 65),Z4631,Z7668,(R u65 Z424 65)⟩,⟨(R Z1233 u84 84),(R Z5119 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5658,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3642,(R (R (R Z7032 u44 44) u52 52) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z637,Z4770,Z637,Z637⟩,⟨(R (R Z1630 u30 30) u64 64),Z5223,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u119 Z2646 119),(R Z5775 u114 114),(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z3841,Z7181,Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z35,(R Z4160 u84 84),(R (R (R Z7358 u28 28) u44 44) u108 108),Z35⟩,⟨Z859,Z4901,Z859,Z859⟩,⟨Z1867,Z5468,Z1867,Z1867⟩,⟨(R u57 Z3033 57),Z6780,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z293,Z4438,Z7506,Z293⟩,⟨Z1114,Z5026,Z1114,Z1114⟩,⟨Z2070,Z5589,Z2070,Z2070⟩,⟨Z3472,Z6925,Z3472,Z3472⟩⟩,⟨⟨Z496,(R Z4680 u114 114),(R (R Z7719 u44 44) u108 108),Z496⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R Z5136 u84 84),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨(R u126 Z2386 126),Z5676,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3713,(R (R (R Z7064 u44 44) u74 74) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z682,Z4808,Z682,Z682⟩,⟨(R u65 Z1695 65),Z5250,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2718 u84 84) u114 114),Z5820,(R (R Z2718 u84 84) u114 114),(R (R Z2718 u84 84) u114 114)⟩,⟨Z3878,Z7215,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4202,Z7400,(R u65 Z71 65)⟩,⟨Z943,(R Z4931 u114 114),Z943,Z943⟩,⟨(R Z1923 u103 103),(R Z5495 u114 114),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3321,(R (R Z6814 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z327 71),(R Z4489 u114 114),(R (R (R Z7562 u44 44) u52 52) u108 108),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z5059 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z5612,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3522,(R (R Z6955 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z544,Z4722,(R (R Z7761 u28 28) u52 52),Z544⟩,⟨(R u90 Z1423 90),(R (R Z5159 u84 84) u114 114),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R Z5695 u114 114),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3763,(R Z7099 u74 74),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z736 71),Z4828,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1732,Z5290,Z1732,Z1732⟩,⟨(R u126 Z2812 126),Z5850,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3998,(R (R Z7255 u28 28) u52 52),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z163,Z4330,Z7437,Z163⟩,⟨Z1032,(R Z4973 u114 114),Z1032,Z1032⟩,⟨Z1960,Z5524,Z1960,Z1960⟩,⟨Z3375,(R (R Z6865 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z362 71),Z4564,(R Z7616 u52 52),(R u71 Z362 71)⟩,⟨Z1202,(R Z5095 u84 84),Z1202,Z1202⟩,⟨(R Z2161 u46 46),Z5636,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3595,(R Z6995 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z4751 u84 84),(R (R Z7808 u44 44) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1490,(R (R Z5181 u84 84) u114 114),Z1490,Z1490⟩,⟨(R u121 Z2547 121),(R Z5738 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3805,(R (R (R Z7148 u44 44) u74 74) u108 108),Z3805,Z3805⟩⟩,⟨⟨Z790,Z4847,Z790,Z790⟩,⟨Z1768,Z5424,Z1768,Z1768⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6493 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4052 u84 84),Z7295,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4130 u84 84),(R (R Z7328 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4885,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z5449,Z1831,Z1831⟩,⟨(R (R u57 Z2948 57) u61 61),Z6748,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z247,Z4396,Z7474,Z247⟩,⟨Z1082,Z4997,Z1082,Z1082⟩,⟨Z2038,Z5568,Z2038,Z2038⟩,⟨Z3443,Z6904,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z431 65),Z4644,(R Z7676 u52 52),(R u65 Z431 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5123 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u111 Z2322 111),Z5663,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3653,(R (R Z7043 u28 28) u74 74),Z3653,Z3653⟩⟩,⟨⟨Z649,(R Z4778 u114 114),Z649,Z649⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5235,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2655,Z5784,Z2655,Z2655⟩,⟨Z3860,(R Z7186 u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4168 u84 84) u114 114),(R (R (R Z7366 u44 44) u95 95) u108 108),(R u1 Z39 1)⟩,⟨Z880,(R Z4910 u84 84),Z880,Z880⟩,⟨Z1871,Z5476,Z1871,Z1871⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6789 u44 44) u108 108),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z297,(R Z4446 u114 114),(R Z7513 u95 95),Z297⟩,⟨(R Z1123 u94 94),Z5037,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2074,Z5593,Z2074,Z2074⟩,⟨Z3498,Z6932,Z3498,Z3498⟩⟩,⟨⟨Z503,(R Z4688 u114 114),(R (R (R (R Z7737 u28 28) u44 44) u95 95) u108 108),Z503⟩,⟨Z1358,(R (R Z5142 u84 84) u114 114),Z1358,Z1358⟩,⟨(R u126 Z2393 126),(R Z5681 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3722,(R (R Z7072 u28 28) u74 74),Z3722,Z3722⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4814,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u65 Z1703 65),Z5254,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z5825 u114 114),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨Z3899,(R Z7225 u52 52),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4218,Z7412,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),Z4935,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,Z5500,Z1931,Z1931⟩,⟨Z3333,(R (R Z6825 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z334,Z4494,(R Z7578 u28 28),Z334⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5063 u84 84),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u121 Z2117 121),Z5620,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3534,Z6965,Z3534,Z3534⟩⟩,⟨⟨Z548,Z4736,(R (R Z7774 u52 52) u95 95),Z548⟩,⟨Z1430,(R Z5163 u84 84),Z1430,Z1430⟩,⟨(R u111 Z2482 111),Z5700,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3778,(R Z7107 u74 74),Z3778,Z3778⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4833,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1743,(R Z5298 u114 114),Z1743,Z1743⟩,⟨(R u119 Z2852 119),(R Z5860 u114 114),(R u119 Z2852 119),(R u119 Z2852 119)⟩,⟨Z4014,(R (R Z7268 u44 44) u108 108),Z4014,Z4014⟩⟩⟩,⟨⟨⟨Z180,Z4344,(R (R Z7444 u28 28) u95 95),Z180⟩,⟨Z1047,Z4980,Z1047,Z1047⟩,⟨Z1965,Z5528,Z1965,Z1965⟩,⟨Z3385,(R (R Z6874 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z366 71),Z4582,(R (R (R Z7628 u44 44) u52 52) u108 108),(R u71 Z366 71)⟩,⟨Z1207,(R Z5100 u84 84),Z1207,Z1207⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R Z5641 u114 114),(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,⟨Z3610,(R (R (R Z7005 u44 44) u95 95) u108 108),Z3610,Z3610⟩⟩,⟨⟨Z602,(R Z4756 u84 84),(R Z7825 u52 52),Z602⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5187 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2556 u114 114),Z5745,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3826,(R Z7158 u74 74),Z3826,Z3826⟩⟩,⟨⟨Z798,Z4854,Z798,Z798⟩,⟨Z1776,Z5429,Z1776,Z1776⟩,⟨(R u119 Z2910 119),(R (R (R Z6693 u44 44) u52 52) u108 108),(R u119 Z2910 119),(R u119 Z2910 119)⟩,⟨Z4066,Z7300,Z4066,Z4066⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4078,Z7307,(R u1 Z5 1)⟩,⟨Z803,(R Z4862 u114 114),Z803,Z803⟩,⟨Z1799,(R Z5437 u114 114),Z1799,Z1799⟩,⟨Z2920,Z6719,Z2920,Z2920⟩⟩,⟨⟨(R Z190 u84 84),Z4354,(R Z7455 u95 95),(R Z190 u84 84)⟩,⟨Z1058,(R Z4985 u114 114),Z1058,Z1058⟩,⟨Z1972,Z5539,Z1972,Z1972⟩,⟨Z3413,(R Z6888 u74 74),Z3413,Z3413⟩⟩,⟨⟨Z386,Z4606,(R Z7646 u28 28),Z386⟩,⟨Z1223,(R (R Z5109 u84 84) u114 114),Z1223,Z1223⟩,⟨(R (R Z2210 u44 44) u47 47),Z5648,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3616,Z7016,Z3616,Z3616⟩⟩,⟨⟨Z621,(R Z4761 u84 84),Z621,Z621⟩,⟨(R Z1577 u63 63),Z5211,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2613,Z5759,Z2613,Z2613⟩,⟨Z3831,Z7173,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4145 u84 84),(R (R Z7339 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z4891 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1854,Z5457,Z1854,Z1854⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6764,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z271,Z4416,(R Z7491 u28 28),Z271⟩,⟨(R (R Z1102 u30 30) u54 54),Z5009,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2047,(R Z5575 u114 114),Z2047,Z2047⟩,⟨Z3454,Z6918,Z3454,Z3454⟩⟩,⟨⟨Z455,Z4660,(R Z7698 u95 95),Z455⟩,⟨(R u121 Z1276 121),(R Z5129 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2336 111),Z5668,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3679,(R Z7055 u74 74),Z3679,Z3679⟩⟩,⟨⟨Z654,Z4800,Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5241 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2700,(R Z5804 u114 114),Z2700,Z2700⟩,⟨Z3866,(R Z7200 u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4178 u84 84),Z7383,(R u1 Z44 1)⟩,⟨Z919,(R Z4918 u84 84),Z919,Z919⟩,⟨Z1902,Z5485,Z1902,Z1902⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z6800,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4458,(R (R Z7529 u28 28) u52 52),(R u7 Z317 7)⟩,⟨Z1129,(R Z5044 u114 114),Z1129,Z1129⟩,⟨(R Z2079 u103 103),(R Z5602 u114 114),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3509,Z6939,Z3509,Z3509⟩⟩,⟨⟨Z531,Z4700,(R (R Z7746 u28 28) u52 52),Z531⟩,⟨Z1375,(R Z5149 u84 84),Z1375,Z1375⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z5687 u114 114),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3739,(R Z7077 u74 74),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z707 7),(R Z4820 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1714,Z5266,Z1714,Z1714⟩,⟨(R u119 Z2758 119),(R Z5838 u114 114),(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨(R Z3978 u84 84),Z7241,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4248,Z7418,(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z4960 u114 114),Z976,Z976⟩,⟨Z1951,Z5509,Z1951,Z1951⟩,⟨Z3351,(R Z6842 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z339 7),Z4508,(R Z7591 u28 28),(R u7 Z339 7)⟩,⟨Z1189,(R Z5069 u84 84),Z1189,Z1189⟩,⟨(R u121 Z2126 121),Z5627,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3574,(R Z6980 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4742,(R (R (R Z7783 u44 44) u95 95) u108 108),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1445 u84 84),(R (R Z5172 u84 84) u114 114),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2507,Z5715,Z2507,Z2507⟩,⟨Z3786,(R (R Z7126 u52 52) u74 74),Z3786,Z3786⟩⟩,⟨⟨Z777,Z4839,Z777,Z777⟩,⟨(R Z1759 u114 114),Z5307,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u127 (R u119 Z2866 119) 127),(R Z6093 u52 52),(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩,⟨Z4030,Z7278,Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4100 u114 114),Z7314,(R u1 Z14 1)⟩,⟨Z807,Z4869,Z807,Z807⟩,⟨Z1815,Z5441,Z1815,Z1815⟩,⟨(R u57 Z2936 57),(R Z6729 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4362,Z7463,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,Z4989,Z1072,Z1072⟩,⟨Z1976,Z5552,Z1976,Z1976⟩,⟨Z3425,(R Z6894 u74 74),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z398 1),Z4616,Z7661,(R u1 Z398 1)⟩,⟨(R Z1230 u84 84),(R Z5115 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u111 Z2233 111),Z5655,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3620,Z7022,Z3620,Z3620⟩⟩,⟨⟨Z631,(R Z4765 u84 84),Z631,Z631⟩,⟨Z1614,Z5219,Z1614,Z1614⟩,⟨(R u119 Z2640 119),Z5770,(R u119 Z2640 119),(R u119 Z2640 119)⟩,⟨Z3837,Z7177,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4150 u84 84),(R Z7351 u52 52),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z4896,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1863,Z5461,Z1863,Z1863⟩,⟨(R u57 Z3021 57),Z6773,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z290,Z4428,(R Z7499 u52 52),Z290⟩,⟨Z1108,Z5018,Z1108,Z1108⟩,⟨Z2067,Z5584,Z2067,Z2067⟩,⟨Z3469,(R Z6922 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z465 u26 26),(R Z4674 u114 114),Z7713,(R Z465 u26 26)⟩,⟨(R u90 Z1316 90),(R Z5133 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u126 Z2380 126),Z5673,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3708,(R Z7061 u74 74),Z3708,Z3708⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4804,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5247,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2715 u84 84) u114 114),Z5811,(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩,⟨Z3875,Z7209,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4194,(R (R (R Z7393 u44 44) u52 52) u108 108),(R u65 Z65 65)⟩,⟨Z938,Z4925,Z938,Z938⟩,⟨(R Z1919 u103 103),Z5491,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z3317,(R Z6808 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z321 71),Z4476,Z7547,(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5052,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z5606,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3517,Z6947,Z3517,Z3517⟩⟩,⟨⟨Z540,Z4712,(R Z7754 u28 28),Z540⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5154 u84 84),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z5691,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3760,(R Z7084 u74 74),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z719 7),Z4824,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,Z5282,Z1724,Z1724⟩,⟨(R u126 Z2800 126),Z5844,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3992,(R (R Z7248 u28 28) u95 95),Z3992,Z3992⟩⟩⟩,⟨⟨⟨Z158,Z4322,Z7427,Z158⟩,⟨(R (R Z995 u28 28) u52 52),Z4966,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1955,Z5521,Z1955,Z1955⟩,⟨Z3357,(R (R (R Z6852 u44 44) u95 95) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z343 7),Z4540,(R Z7610 u52 52),(R u7 Z343 7)⟩,⟨Z1199,(R Z5091 u84 84),Z1199,Z1199⟩,⟨Z2145,Z5633,Z2145,Z2145⟩,⟨Z3591,(R (R Z6988 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z589,Z4747,(R (R Z7799 u44 44) u108 108),Z589⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5176 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z5733,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3792,(R (R (R (R Z7141 u44 44) u74 74) u95 95) u108 108),Z3792,Z3792⟩⟩,⟨⟨Z785,Z4844,Z785,Z785⟩,⟨(R Z1763 u114 114),Z5419,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z6309 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,⟨Z4042,(R (R (R Z7288 u44 44) u52 52) u108 108),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4112,Z7324,(R u65 Z19 65)⟩,⟨Z811,Z4881,Z811,Z811⟩,⟨Z1819,Z5446,Z1819,Z1819⟩,⟨(R u57 Z2945 57),(R Z6742 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4380,Z7469,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z4994,Z1076,Z1076⟩,⟨Z2030,Z5564,Z2030,Z2030⟩,⟨Z3437,Z6901,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z427 65),Z4632,(R (R Z7669 u44 44) u108 108),(R u65 Z427 65)⟩,⟨(R Z1234 u84 84),(R Z5120 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5659,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3645,(R Z7037 u74 74),Z3645,Z3645⟩⟩,⟨⟨Z644,Z4771,Z644,Z644⟩,⟨(R (R Z1631 u28 28) u64 64),Z5228,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2649,(R Z5777 u114 114),Z2649,Z2649⟩,⟨Z3854,Z7182,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4162 u84 84),(R (R Z7360 u28 28) u52 52),(R u1 Z36 1)⟩,⟨Z864,(R Z4904 u84 84),Z864,Z864⟩,⟨(R Z1868 u108 108),Z5469,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z3034 57),Z6782,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z294,Z4440,(R (R Z7508 u44 44) u108 108),Z294⟩,⟨Z1115,Z5027,Z1115,Z1115⟩,⟨Z2071,Z5590,Z2071,Z2071⟩,⟨Z3477,Z6926,Z3477,Z3477⟩⟩,⟨⟨Z497,(R Z4682 u114 114),(R (R Z7723 u44 44) u108 108),Z497⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5138 u84 84),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u126 Z2388 126),Z5677,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3715,(R Z7068 u74 74),Z3715,Z3715⟩⟩,⟨⟨Z687,Z4809,Z687,Z687⟩,⟨(R u65 Z1698 65),Z5251,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2719,Z5821,Z2719,Z2719⟩,⟨Z3879,Z7216,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4204,Z7404,(R Z87 u74 74)⟩,⟨Z958,Z4932,Z958,Z958⟩,⟨Z1924,(R Z5496 u114 114),Z1924,Z1924⟩,⟨Z3323,(R Z6816 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z328 71),(R Z4490 u114 114),Z7567,(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z5060 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),Z5613,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3524,(R Z6957 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z545,Z4724,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z545⟩,⟨(R u90 Z1424 90),(R Z5160 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R Z5696 u114 114),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3764,(R Z7101 u74 74),Z3764,Z3764⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4829,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1734,Z5293,Z1734,Z1734⟩,⟨(R u126 Z2813 126),(R Z5854 u114 114),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4002,(R Z7259 u95 95),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z164,Z4334,Z7438,Z164⟩,⟨Z1041,Z4976,Z1041,Z1041⟩,⟨Z1961,Z5525,Z1961,Z1961⟩,⟨Z3378,(R Z6867 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z363 71),Z4570,(R (R Z7619 u44 44) u108 108),(R u71 Z363 71)⟩,⟨Z1203,(R (R Z5096 u84 84) u114 114),Z1203,Z1203⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5638 u114 114),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3596,(R Z6996 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z597 u108 108),(R Z4753 u84 84),(R Z7810 u52 52),(R Z597 u108 108)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5183 u84 84),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u121 Z2548 121),(R Z5740 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3806,(R (R Z7150 u52 52) u74 74),Z3806,Z3806⟩⟩,⟨⟨Z795,Z4849,Z795,Z795⟩,⟨Z1770,(R Z5425 u114 114),Z1770,Z1770⟩,⟨(R u119 Z2905 119),Z6513,(R u119 Z2905 119),(R u119 Z2905 119)⟩,⟨Z4054,(R Z7297 u28 28),Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4132 u84 84),(R Z7330 u52 52),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),Z4886,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5450,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2961 121),(R Z6754 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z267,(R Z4400 u114 114),(R (R Z7475 u44 44) u108 108),Z267⟩,⟨Z1088,Z4998,Z1088,Z1088⟩,⟨Z2041,Z5569,Z2041,Z2041⟩,⟨Z3445,Z6905,Z3445,Z3445⟩⟩,⟨⟨(R Z436 u74 74),(R Z4650 u114 114),(R (R (R Z7683 u44 44) u52 52) u108 108),(R Z436 u74 74)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5124 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u111 Z2323 111),Z5664,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3665,(R Z7047 u74 74),Z3665,Z3665⟩⟩,⟨⟨Z650,Z4779,Z650,Z650⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5236,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u119 Z2658 119),Z5786,(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3861,(R Z7192 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4170 u84 84),Z7370,(R u1 Z40 1)⟩,⟨(R Z885 u26 26),(R Z4911 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1879,Z5477,Z1879,Z1879⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6791 u52 52),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z298,Z4450,(R (R Z7518 u44 44) u108 108),Z298⟩,⟨(R Z1124 u94 94),Z5038,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2075,Z5594,Z2075,Z2075⟩,⟨Z3500,Z6933,Z3500,Z3500⟩⟩,⟨⟨Z514,Z4694,(R (R (R Z7739 u28 28) u52 52) u95 95),Z514⟩,⟨(R Z1363 u28 28),(R Z5143 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2394 126),Z5682,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3733,(R (R Z7073 u74 74) u95 95),Z3733,Z3733⟩⟩,⟨⟨(R Z702 u94 94),Z4815,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1704 65),Z5255,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5826 u114 114),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3915,Z7227,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4230 u114 114),(R Z7413 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),Z4953,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,Z5501,Z1937,Z1937⟩,⟨Z3335,(R Z6829 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z335 7),Z4498,Z7581,(R u7 Z335 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5064 u84 84),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u121 Z2119 121),Z5621,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3545,(R (R Z6967 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z551,Z4738,(R Z7776 u95 95),Z551⟩,⟨(R u90 Z1432 90),(R Z5165 u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u111 Z2484 111),Z5702,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3780,(R Z7112 u74 74),Z3780,Z3780⟩⟩,⟨⟨Z758,Z4834,Z758,Z758⟩,⟨Z1749,(R Z5300 u114 114),Z1749,Z1749⟩,⟨(R u127 (R u119 Z2853 119) 127),Z5864,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩,⟨Z4018,Z7272,Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z182,(R Z4346 u114 114),(R Z7446 u28 28),Z182⟩,⟨Z1049,Z4981,Z1049,Z1049⟩,⟨Z1966,Z5529,Z1966,Z1966⟩,⟨Z3386,(R Z6876 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z367 71),Z4584,(R Z7633 u28 28),(R u71 Z367 71)⟩,⟨Z1210,(R Z5102 u84 84),Z1210,Z1210⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),Z5643,(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,⟨Z3611,Z7009,Z3611,Z3611⟩⟩,⟨⟨Z609,(R Z4757 u84 84),(R (R (R Z7828 u44 44) u52 52) u108 108),Z609⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5188 u84 84),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z2581 u52 52) u54 54),Z5747,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3827,(R (R (R Z7159 u44 44) u74 74) u108 108),Z3827,Z3827⟩⟩,⟨⟨Z799,Z4855,Z799,Z799⟩,⟨Z1777,Z5431,Z1777,Z1777⟩,⟨(R u119 Z2911 119),(R Z6713 u74 74),(R u119 Z2911 119),(R u119 Z2911 119)⟩,⟨Z4068,Z7301,Z4068,Z4068⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4082,Z7308,(R u1 Z6 1)⟩,⟨Z804,Z4863,Z804,Z804⟩,⟨Z1805,Z5438,Z1805,Z1805⟩,⟨Z2923,Z6720,Z2923,Z2923⟩⟩,⟨⟨(R Z191 u84 84),Z4356,(R (R (R Z7457 u44 44) u95 95) u108 108),(R Z191 u84 84)⟩,⟨Z1064,Z4986,Z1064,Z1064⟩,⟨Z1973,Z5540,Z1973,Z1973⟩,⟨Z3415,(R Z6889 u74 74),Z3415,Z3415⟩⟩,⟨⟨Z387,Z4610,(R (R (R Z7648 u28 28) u44 44) u108 108),Z387⟩,⟨Z1224,(R Z5110 u84 84),Z1224,Z1224⟩,⟨(R (R Z2212 u44 44) u47 47),Z5650,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3617,Z7017,Z3617,Z3617⟩⟩,⟨⟨Z623,(R (R Z4762 u84 84) u114 114),Z623,Z623⟩,⟨(R Z1578 u63 63),Z5215,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2634 u52 52) u55 55),Z5766,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3832,Z7174,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4146 u84 84),(R Z7341 u52 52),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z4892 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1856,(R Z5458 u114 114),Z1856,Z1856⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6767,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z287,Z4422,Z7494,Z287⟩,⟨Z1103,Z5010,Z1103,Z1103⟩,⟨Z2048,Z5578,Z2048,Z2048⟩,⟨Z3455,Z6919,Z3455,Z3455⟩⟩,⟨⟨(R Z461 u26 26),Z4662,(R Z7699 u95 95),(R Z461 u26 26)⟩,⟨(R u121 Z1277 121),(R Z5130 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,Z5669,Z2339,Z2339⟩,⟨Z3689,(R Z7056 u74 74),Z3689,Z3689⟩⟩,⟨⟨Z657,Z4801,Z657,Z657⟩,⟨(R u1 Z1666 1),Z5242,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2709,(R Z5805 u114 114),Z2709,Z2709⟩,⟨Z3868,Z7202,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4180 u84 84),(R (R Z7384 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z926,(R Z4919 u84 84),Z926,Z926⟩,⟨Z1903,Z5486,Z1903,Z1903⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z6802 u44 44) u108 108),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4462,(R Z7533 u95 95),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5045 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u103 103),Z5603,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3510,Z6940,Z3510,Z3510⟩⟩,⟨⟨Z532,Z4702,(R Z7748 u28 28),Z532⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z5150 u84 84),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u127 (R u111 Z2437 111) 127),Z5688,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3756,(R (R (R Z7078 u44 44) u74 74) u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z710 7),Z4821,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1717,Z5270,Z1717,Z1717⟩,⟨(R u119 Z2761 119),(R Z5839 u114 114),(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨(R Z3980 u84 84),Z7242,(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4316,(R (R Z7419 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z4962,Z982,Z982⟩,⟨Z1952,Z5514,Z1952,Z1952⟩,⟨Z3352,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z340 7),Z4526,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u7 Z340 7)⟩,⟨Z1193,(R Z5071 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2128 121),Z5629,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3575,(R Z6983 u95 95),Z3575,Z3575⟩⟩,⟨⟨Z577,Z4744,(R (R Z7785 u52 52) u95 95),Z577⟩,⟨Z1447,(R Z5173 u84 84),Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z5722,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3787,(R (R Z7131 u28 28) u74 74),Z3787,Z3787⟩⟩,⟨⟨Z779,Z4840,Z779,Z779⟩,⟨Z1760,Z5308,Z1760,Z1760⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6245,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩,⟨Z4032,(R (R Z7279 u44 44) u108 108),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4106,(R (R Z7316 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z808,Z4871,Z808,Z808⟩,⟨(R Z1816 u103 103),Z5443,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u57 Z2939 57),(R Z6732 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4364,(R (R Z7464 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,Z4991,Z1073,Z1073⟩,⟨(R u7 Z1981 7),Z5556,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3427,(R Z6895 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z402 1),Z4624,(R Z7665 u52 52),(R u1 Z402 1)⟩,⟨(R Z1231 u84 84),(R Z5116 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5656,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3627,(R (R Z7023 u44 44) u108 108),Z3627,Z3627⟩⟩,⟨⟨Z632,(R Z4766 u84 84),Z632,Z632⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5220,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z5771,Z2642,Z2642⟩,⟨Z3839,(R Z7178 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4152 u84 84),(R (R Z7353 u28 28) u95 95),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z4898,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1865 u108 108),Z5462,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z3022 57),(R (R Z6775 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z291,Z4430,Z7501,Z291⟩,⟨Z1109,Z5019,Z1109,Z1109⟩,⟨Z2068,Z5587,Z2068,Z2068⟩,⟨Z3470,(R Z6923 u95 95),Z3470,Z3470⟩⟩,⟨⟨(R Z466 u26 26),(R Z4675 u114 114),(R (R Z7714 u44 44) u108 108),(R Z466 u26 26)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5134 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2382 126),(R Z5674 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3710,(R Z7062 u74 74),Z3710,Z3710⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4806,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5248,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2716 u84 84) u114 114),Z5812,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3876,(R (R Z7211 u44 44) u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4196,Z7398,(R u65 Z67 65)⟩,⟨Z940,Z4927,Z940,Z940⟩,⟨(R Z1920 u103 103),Z5492,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3318,Z6811,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z324 71),Z4478,(R (R Z7553 u44 44) u108 108),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z5054,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z5610,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3519,(R Z6950 u95 95),Z3519,Z3519⟩⟩,⟨⟨Z541,Z4714,(R (R (R Z7755 u28 28) u44 44) u108 108),Z541⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5155 u84 84),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u111 (R Z2449 u103 103) 111),(R Z5693 u114 114),(R u111 (R Z2449 u103 103) 111),(R u111 (R Z2449 u103 103) 111)⟩,⟨Z3761,(R Z7089 u74 74),Z3761,Z3761⟩⟩,⟨⟨(R u7 Z722 7),Z4826,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,Z5283,Z1726,Z1726⟩,⟨(R u126 Z2806 126),Z5845,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3994,(R Z7251 u28 28),Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z161,Z4326,Z7428,Z161⟩,⟨(R (R Z996 u28 28) u52 52),Z4967,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1956,Z5522,Z1956,Z1956⟩,⟨Z3372,(R (R Z6859 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z344 7),Z4546,Z7613,(R u7 Z344 7)⟩,⟨Z1200,(R Z5092 u84 84),Z1200,Z1200⟩,⟨(R (R Z2157 u44 44) u46 46),Z5634,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3593,(R Z6990 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4748,(R Z7801 u52 52),(R (R Z594 u74 74) u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5178 u84 84) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),Z5735,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3801,(R Z7146 u74 74),Z3801,Z3801⟩⟩,⟨⟨Z787,Z4845,Z787,Z787⟩,⟨(R Z1764 u114 114),Z5420,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z6405,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,⟨Z4044,Z7293,Z4044,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4114,Z7326,(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z4883 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z5447,Z1822,Z1822⟩,⟨(R u57 Z2946 57),(R (R (R Z6744 u44 44) u74 74) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4382,(R (R Z7470 u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z4995,Z1077,Z1077⟩,⟨Z2032,(R Z5566 u114 114),Z2032,Z2032⟩,⟨Z3439,Z6902,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z428 65),Z4636,Z7673,(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5121 u84 84) u114 114),Z1235,Z1235⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z5660,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3649,(R Z7038 u74 74),Z3649,Z3649⟩⟩,⟨⟨Z646,Z4772,Z646,Z646⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5232,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2651 119),Z5780,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3858,Z7183,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4164 u84 84),(R Z7364 u95 95),(R u1 Z37 1)⟩,⟨Z868,(R Z4908 u84 84),Z868,Z868⟩,⟨(R Z1869 u108 108),Z5470,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6783 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z295,Z4442,(R Z7510 u52 52),Z295⟩,⟨Z1118,Z5034,Z1118,Z1118⟩,⟨Z2072,Z5591,Z2072,Z2072⟩,⟨Z3489,Z6927,Z3489,Z3489⟩⟩,⟨⟨Z499,(R Z4684 u114 114),(R (R (R Z7728 u44 44) u52 52) u108 108),Z499⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5139 u84 84),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),Z5678,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3716,(R Z7069 u74 74),Z3716,Z3716⟩⟩,⟨⟨Z693,Z4810,Z693,Z693⟩,⟨(R u65 Z1700 65),(R Z5252 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z5823 u114 114),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z3881,Z7221,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z88,Z4206,Z7405,Z88⟩,⟨(R Z964 u84 84),Z4933,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1925,(R Z5497 u114 114),Z1925,Z1925⟩,⟨Z3326,Z6818,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z330 71),(R Z4491 u114 114),Z7572,(R u71 Z330 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5061 u84 84),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u121 Z2112 121),Z5614,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3527,Z6960,Z3527,Z3527⟩⟩,⟨⟨Z546,(R Z4733 u84 84),(R Z7769 u95 95),Z546⟩,⟨Z1426,(R Z5161 u84 84),Z1426,Z1426⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5698,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3775,(R (R (R Z7103 u44 44) u74 74) u108 108),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z742 71),Z4831,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1739,Z5295,Z1739,Z1739⟩,⟨(R u126 Z2818 126),(R Z5855 u114 114),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4006,(R (R (R Z7261 u44 44) u95 95) u108 108),Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z165,Z4340,(R (R Z7440 u44 44) u108 108),Z165⟩,⟨Z1044,Z4977,Z1044,Z1044⟩,⟨Z1962,(R Z5526 u114 114),Z1962,Z1962⟩,⟨Z3382,Z6869,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z364 71),Z4571,(R (R Z7623 u44 44) u108 108),(R u71 Z364 71)⟩,⟨Z1205,(R Z5098 u84 84),Z1205,Z1205⟩,⟨Z2167,(R Z5639 u114 114),Z2167,Z2167⟩,⟨Z3608,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3608,Z3608⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R Z4754 u84 84),(R (R (R Z7813 u44 44) u52 52) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5184 u84 84),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u121 Z2550 121),(R Z5741 u114 114),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3808,(R Z7152 u74 74),Z3808,Z3808⟩⟩,⟨⟨Z796,Z4852,Z796,Z796⟩,⟨Z1771,Z5427,Z1771,Z1771⟩,⟨(R u119 Z2907 119),(R Z6525 u52 52),(R u119 Z2907 119),(R u119 Z2907 119)⟩,⟨Z4062,(R Z7298 u95 95),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4136 u84 84),Z7332,(R u65 Z25 65)⟩,⟨Z833,Z4887,Z833,Z833⟩,⟨Z1845,Z5451,Z1845,Z1845⟩,⟨(R u121 Z2962 121),Z6758,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,Z4408,(R (R Z7479 u44 44) u108 108),Z268⟩,⟨(R (R Z1098 u30 30) u54 54),Z4999,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2042,Z5570,Z2042,Z2042⟩,⟨Z3446,Z6906,Z3446,Z3446⟩⟩,⟨⟨Z441,Z4654,(R Z7691 u28 28),Z441⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5125 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u111 Z2325 111),Z5665,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3670,(R (R (R Z7049 u44 44) u74 74) u108 108),Z3670,Z3670⟩⟩,⟨⟨Z651,Z4781,Z651,Z651⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5237,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R Z2663 u123 123),Z5793,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3862,Z7195,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4171 u84 84),(R Z7375 u52 52),(R u1 Z41 1)⟩,⟨(R u90 Z895 90),(R Z4914 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1885,Z5478,Z1885,Z1885⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z6794,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),Z4452,(R Z7520 u52 52),(R u7 Z302 7)⟩,⟨(R Z1126 u94 94),Z5039,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2076,Z5595,Z2076,Z2076⟩,⟨Z3501,Z6934,Z3501,Z3501⟩⟩,⟨⟨Z515,Z4695,(R Z7742 u28 28),Z515⟩,⟨(R Z1364 u28 28),(R Z5145 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2396,Z5683,Z2396,Z2396⟩,⟨Z3735,(R Z7074 u74 74),Z3735,Z3735⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4816,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1706,Z5256,Z1706,Z1706⟩,⟨(R u119 Z2746 119),Z5830,(R u119 Z2746 119),(R u119 Z2746 119)⟩,⟨Z3947,Z7232,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4235,Z7415,(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z4954,Z969,Z969⟩,⟨(R (R Z1945 u46 46) u54 54),Z5503,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3337,(R (R Z6835 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z336 7),Z4502,Z7582,(R u7 Z336 7)⟩,⟨Z1182,(R Z5066 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z5622,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3546,(R Z6969 u52 52),Z3546,Z3546⟩⟩,⟨⟨Z557,Z4739,(R Z7777 u95 95),Z557⟩,⟨(R u90 Z1433 90),(R (R Z5166 u84 84) u114 114),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u111 Z2489 111),Z5703,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3782,(R (R (R Z7114 u44 44) u74 74) u108 108),Z3782,Z3782⟩⟩,⟨⟨Z770,Z4835,Z770,Z770⟩,⟨Z1751,(R Z5301 u114 114),Z1751,Z1751⟩,⟨(R u127 (R u119 Z2856 119) 127),Z5866,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩,⟨Z4022,Z7273,Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z185,(R Z4348 u114 114),(R Z7447 u28 28),Z185⟩,⟨Z1051,Z4982,Z1051,Z1051⟩,⟨Z1968,Z5530,Z1968,Z1968⟩,⟨Z3388,(R (R (R Z6879 u44 44) u52 52) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z368 71),Z4594,Z7637,(R u71 Z368 71)⟩,⟨Z1212,(R Z5103 u84 84),Z1212,Z1212⟩,⟨(R (R Z2187 u74 74) u122 122),Z5644,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3613,Z7010,Z3613,Z3613⟩⟩,⟨⟨Z615,(R Z4758 u84 84),(R (R (R Z7838 u44 44) u52 52) u108 108),Z615⟩,⟨Z1554,(R Z5190 u84 84),Z1554,Z1554⟩,⟨(R (R Z2582 u52 52) u54 54),Z5748,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3828,(R (R Z7161 u52 52) u74 74),Z3828,Z3828⟩⟩,⟨⟨Z800,Z4856,Z800,Z800⟩,⟨Z1788,Z5432,Z1788,Z1788⟩,⟨(R u119 Z2914 119),Z6715,(R u119 Z2914 119),(R u119 Z2914 119)⟩,⟨Z4072,Z7302,Z4072,Z4072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4092,Z7309,(R u1 Z7 1)⟩,⟨Z805,Z4865,Z805,Z805⟩,⟨(R Z1813 u103 103),Z5439,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2930 u128 128),Z6725,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R Z192 u84 84),Z4358,(R (R Z7459 u52 52) u95 95),(R Z192 u84 84)⟩,⟨Z1067,Z4987,Z1067,Z1067⟩,⟨Z1974,Z5544,Z1974,Z1974⟩,⟨Z3422,(R (R Z6892 u74 74) u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z389 1),Z4612,(R (R Z7650 u28 28) u52 52),(R u1 Z389 1)⟩,⟨Z1228,(R Z5112 u84 84),Z1228,Z1228⟩,⟨(R u111 Z2226 111),Z5653,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3618,(R (R Z7018 u44 44) u108 108),Z3618,Z3618⟩⟩,⟨⟨Z628,(R Z4763 u84 84),Z628,Z628⟩,⟨(R Z1579 u63 63),(R Z5216 u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z5768 u114 114),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3833,Z7175,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4147 u84 84),Z7347,(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z4894,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,Z5459,Z1857,Z1857⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6769 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z288,Z4424,Z7495,Z288⟩,⟨Z1105,Z5012,Z1105,Z1105⟩,⟨Z2050,Z5579,Z2050,Z2050⟩,⟨Z3456,Z6920,Z3456,Z3456⟩⟩,⟨⟨Z462,Z4666,(R (R Z7703 u52 52) u95 95),Z462⟩,⟨(R u121 Z1279 121),(R Z5131 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2346 u125 125),Z5670,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3691,(R (R Z7059 u74 74) u95 95),Z3691,Z3691⟩⟩,⟨⟨Z663,Z4802,Z663,Z663⟩,⟨(R u1 Z1672 1),Z5243,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2713 u114 114),Z5808,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3873,Z7203,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4182 u84 84),(R Z7386 u52 52),(R u65 Z62 65)⟩,⟨Z928,Z4922,Z928,Z928⟩,⟨Z1905,(R Z5488 u114 114),Z1905,Z1905⟩,⟨(R u126 Z3207 126),(R Z6804 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4464,Z7540,(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z5048,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u103 103),Z5604,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z3512,Z6941,Z3512,Z3512⟩⟩,⟨⟨Z535,Z4704,(R (R (R Z7750 u28 28) u44 44) u108 108),Z535⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z5151 u84 84) u114 114),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z5689,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3758,(R (R Z7080 u52 52) u74 74),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z713 7),Z4822,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1720,Z5274,Z1720,Z1720⟩,⟨Z2764,(R Z5840 u114 114),Z2764,Z2764⟩,⟨Z3982,(R (R Z7244 u44 44) u108 108),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z141,Z4318,(R Z7421 u52 52),Z141⟩,⟨(R (R Z992 u28 28) u52 52),Z4963,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1953,Z5518,Z1953,Z1953⟩,⟨Z3353,(R (R Z6846 u28 28) u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z341 7),Z4534,(R (R Z7595 u28 28) u52 52),(R u7 Z341 7)⟩,⟨Z1195,(R Z5089 u84 84),Z1195,Z1195⟩,⟨Z2131,Z5630,Z2131,Z2131⟩,⟨Z3579,Z6985,Z3579,Z3579⟩⟩,⟨⟨Z578,(R Z4745 u114 114),(R (R (R Z7787 u44 44) u95 95) u108 108),Z578⟩,⟨Z1461,(R Z5174 u84 84),Z1461,Z1461⟩,⟨(R u57 Z2512 57),Z5723,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3789,(R (R (R (R Z7133 u28 28) u44 44) u74 74) u108 108),Z3789,Z3789⟩⟩,⟨⟨Z780,Z4842,Z780,Z780⟩,⟨(R Z1761 u114 114),Z5310,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u119 (R Z2874 u103 103) 119),Z6269,(R u119 (R Z2874 u103 103) 119),(R u119 (R Z2874 u103 103) 119)⟩,⟨Z4034,(R Z7281 u52 52),Z4034,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4108,Z7320,(R u1 Z17 1)⟩,⟨Z809,Z4873,Z809,Z809⟩,⟨(R Z1817 u103 103),Z5444,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2940 57),(R Z6733 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4372,(R Z7466 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,Z4992,Z1074,Z1074⟩,⟨(R u7 Z1984 7),Z5557,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3428,(R Z6896 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z405 1),(R Z4628 u114 114),Z7667,(R u1 Z405 1)⟩,⟨Z1232,(R Z5117 u84 84),Z1232,Z1232⟩,⟨Z2295,(R Z5657 u114 114),Z2295,Z2295⟩,⟨Z3635,(R (R Z7027 u44 44) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z635,Z4769,Z635,Z635⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5222,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2645 119),Z5772,(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3840,(R Z7179 u95 95),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4156 u84 84),(R Z7356 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),Z4899,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1866 u108 108),Z5466,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z3032 57),Z6779,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z292,Z4434,(R Z7503 u95 95),Z292⟩,⟨Z1112,Z5021,Z1112,Z1112⟩,⟨Z2069,Z5588,Z2069,Z2069⟩,⟨Z3471,Z6924,Z3471,Z3471⟩⟩,⟨⟨Z493,(R Z4676 u114 114),(R Z7716 u52 52),Z493⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5135 u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u126 Z2384 126),Z5675,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3712,(R Z7063 u74 74),Z3712,Z3712⟩⟩,⟨⟨Z680,(R Z4807 u114 114),Z680,Z680⟩,⟨(R u65 Z1694 65),Z5249,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2717 u84 84),Z5814,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3877,(R Z7213 u52 52),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4200,Z7399,(R u65 Z68 65)⟩,⟨Z941,Z4930,Z941,Z941⟩,⟨(R Z1921 u103 103),(R Z5494 u114 114),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z3319,Z6812,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z325 71),Z4486,(R (R Z7557 u44 44) u108 108),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5058 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),(R Z5611 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3521,Z6953,Z3521,Z3521⟩⟩,⟨⟨Z543,Z4716,(R (R (R Z7759 u28 28) u44 44) u108 108),Z543⟩,⟨(R u90 Z1421 90),(R Z5157 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2454,(R Z5694 u114 114),Z2454,Z2454⟩,⟨Z3762,(R (R (R Z7091 u44 44) u74 74) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z733 71),Z4827,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,Z5289,Z1729,Z1729⟩,⟨(R u126 Z2807 126),Z5848,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3996,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3996,Z3996⟩⟩⟩,⟨⟨⟨Z162,Z4328,(R (R Z7430 u44 44) u108 108),Z162⟩,⟨Z1023,Z4972,Z1023,Z1023⟩,⟨Z1957,Z5523,Z1957,Z1957⟩,⟨Z3373,(R Z6861 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z361 71),Z4548,(R (R Z7614 u44 44) u108 108),(R u71 Z361 71)⟩,⟨Z1201,(R Z5093 u84 84),Z1201,Z1201⟩,⟨(R (R Z2159 u44 44) u46 46),Z5635,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3594,(R Z6993 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4749,(R Z7806 u52 52),(R (R Z595 u74 74) u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5180 u84 84) u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),Z5736,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3803,(R Z7147 u74 74),Z3803,Z3803⟩⟩,⟨⟨Z788,Z4846,Z788,Z788⟩,⟨Z1765,Z5421,Z1765,Z1765⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),(R Z6441 u52 52),(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,⟨(R Z4050 u84 84),Z7294,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,Z7327,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4884,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,(R Z5448 u114 114),Z1825,Z1825⟩,⟨(R u57 Z2947 57),(R (R Z6746 u52 52) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4392,(R Z7472 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z4996 u114 114),Z1079,Z1079⟩,⟨Z2035,Z5567,Z2035,Z2035⟩,⟨Z3441,Z6903,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z430 65),Z4642,(R (R Z7674 u44 44) u108 108),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R Z5122 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5661,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3651,(R Z7040 u74 74),Z3651,Z3651⟩⟩,⟨⟨Z647,Z4777,Z647,Z647⟩,⟨Z1649,Z5233,Z1649,Z1649⟩,⟨(R u119 Z2652 119),Z5781,(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3859,(R (R Z7184 u44 44) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4166 u84 84) u114 114),(R Z7365 u95 95),(R u1 Z38 1)⟩,⟨Z877,(R Z4909 u84 84),Z877,Z877⟩,⟨(R Z1870 u108 108),Z5471,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6787,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z296,Z4444,(R Z7512 u28 28),Z296⟩,⟨Z1121,(R Z5036 u114 114),Z1121,Z1121⟩,⟨Z2073,(R Z5592 u114 114),Z2073,Z2073⟩,⟨Z3491,(R (R Z6928 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z500,(R Z4686 u114 114),(R (R Z7735 u28 28) u95 95),Z500⟩,⟨Z1341,(R Z5141 u84 84),Z1341,Z1341⟩,⟨(R u126 Z2391 126),Z5680,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3719,(R Z7070 u74 74),Z3719,Z3719⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4811,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z1701 65),Z5253,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z5824 u114 114),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨Z3895,(R (R Z7223 u44 44) u108 108),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4214,(R (R Z7407 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),Z4934,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,Z5499,Z1928,Z1928⟩,⟨Z3327,Z6823,Z3327,Z3327⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4492 u114 114),(R Z7576 u52 52),(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1167 71),(R Z5062 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5615,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3531,Z6963,Z3531,Z3531⟩⟩,⟨⟨Z547,Z4734,(R (R (R Z7772 u44 44) u95 95) u108 108),Z547⟩,⟨Z1427,(R Z5162 u84 84),Z1427,Z1427⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5699,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3776,(R (R Z7105 u52 52) u74 74),Z3776,Z3776⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4832 u114 114),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1740,Z5296,Z1740,Z1740⟩,⟨(R Z2821 u114 114),(R Z5858 u114 114),(R Z2821 u114 114),(R Z2821 u114 114)⟩,⟨Z4010,Z7265,Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z166,Z4342,(R Z7442 u52 52),Z166⟩,⟨Z1046,Z4979,Z1046,Z1046⟩,⟨Z1963,Z5527,Z1963,Z1963⟩,⟨Z3384,(R (R Z6870 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z365 71),Z4578,(R Z7625 u52 52),(R u71 Z365 71)⟩,⟨Z1206,(R Z5099 u84 84),Z1206,Z1206⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5640 u114 114),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3609,(R Z7003 u95 95),Z3609,Z3609⟩⟩,⟨⟨Z599,(R Z4755 u84 84),(R (R Z7823 u44 44) u108 108),Z599⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5185 u84 84),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u121 Z2551 121),Z5744,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3823,(R (R (R Z7154 u44 44) u74 74) u108 108),Z3823,Z3823⟩⟩,⟨⟨Z797,(R Z4853 u114 114),Z797,Z797⟩,⟨Z1773,Z5428,Z1773,Z1773⟩,⟨(R u119 Z2908 119),(R Z6577 u95 95),(R u119 Z2908 119),(R u119 Z2908 119)⟩,⟨Z4064,Z7299,Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4138 u84 84),(R Z7334 u95 95),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R Z4889 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,Z5452,Z1847,Z1847⟩,⟨(R u121 Z2963 121),(R (R Z6760 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z269,Z4412,(R (R (R Z7484 u44 44) u52 52) u108 108),Z269⟩,⟨(R (R Z1100 u30 30) u54 54),Z5000,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2043,(R Z5572 u114 114),Z2043,Z2043⟩,⟨Z3447,Z6911,Z3447,Z3447⟩⟩,⟨⟨Z444,Z4655,(R (R (R Z7693 u28 28) u44 44) u108 108),Z444⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5127 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u111 Z2332 111),(R Z5666 u114 114),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3675,(R (R Z7051 u52 52) u74 74),Z3675,Z3675⟩⟩,⟨⟨Z652,Z4782,Z652,Z652⟩,⟨(R (R Z1658 u94 94) u128 128),Z5239,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2697,Z5794,Z2697,Z2697⟩,⟨Z3863,Z7196,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4174 u84 84),Z7377,(R u1 Z42 1)⟩,⟨(R u90 Z907 90),(R (R Z4915 u84 84) u114 114),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1888,Z5479,Z1888,Z1888⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z6795,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4454,(R Z7523 u28 28),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),Z5040,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2077 u103 103),Z5596,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z3503,(R Z6937 u95 95),Z3503,Z3503⟩⟩,⟨⟨Z520,Z4698,(R Z7743 u28 28),Z520⟩,⟨(R Z1365 u28 28),(R Z5146 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u111 Z2428 111),Z5684,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3737,(R Z7075 u74 74),Z3737,Z3737⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4817,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1712,(R Z5262 u114 114),Z1712,Z1712⟩,⟨(R u119 Z2749 119),Z5833,(R u119 Z2749 119),(R u119 Z2749 119)⟩,⟨Z3974,(R (R Z7234 u44 44) u108 108),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4242,Z7416,(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,Z4955,Z971,Z971⟩,⟨(R (R Z1948 u46 46) u54 54),Z5504,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3339,(R Z6837 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z337 7),Z4504,(R (R Z7584 u44 44) u108 108),(R u7 Z337 7)⟩,⟨Z1183,(R (R Z5067 u84 84) u114 114),Z1183,Z1183⟩,⟨(R u121 Z2123 121),Z5623,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3547,Z6976,Z3547,Z3547⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4740,(R (R (R Z7778 u44 44) u95 95) u108 108),(R (R Z569 u28 28) u44 44)⟩,⟨(R u90 Z1436 90),(R Z5169 u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2495,Z5705,Z2495,Z2495⟩,⟨Z3783,(R Z7122 u74 74),Z3783,Z3783⟩⟩,⟨⟨Z771,Z4836,Z771,Z771⟩,⟨Z1753,Z5304,Z1753,Z1753⟩,⟨(R u127 (R u119 Z2860 119) 127),Z5869,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩,⟨(R Z4026 u114 114),(R (R Z7274 u44 44) u108 108),(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4350,(R (R (R Z7449 u28 28) u44 44) u108 108),(R Z188 u84 84)⟩,⟨Z1053,Z4983,Z1053,Z1053⟩,⟨Z1969,Z5535,Z1969,Z1969⟩,⟨Z3390,(R Z6884 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z369 71),(R Z4598 u114 114),(R (R Z7639 u44 44) u108 108),(R u71 Z369 71)⟩,⟨Z1217,(R Z5104 u84 84),Z1217,Z1217⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),Z5645,(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,⟨Z3614,(R (R Z7012 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z618,(R Z4759 u84 84),(R (R (R Z7844 u44 44) u52 52) u108 108),Z618⟩,⟨Z1565,Z5209,Z1565,Z1565⟩,⟨(R Z2585 u54 54),Z5750,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3829,(R (R (R Z7163 u44 44) u74 74) u108 108),Z3829,Z3829⟩⟩,⟨⟨Z801,Z4857,Z801,Z801⟩,⟨Z1793,Z5433,Z1793,Z1793⟩,⟨Z2916,Z6716,Z2916,Z2916⟩,⟨Z4074,(R (R Z7303 u44 44) u108 108),Z4074,Z4074⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39209 ok39209)
