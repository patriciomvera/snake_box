import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s26462 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117656804573256) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 8043699256020504772672) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206375243971) (lf 7969759136447480545306) (lf 129206375243971) (lf 129206375243971)) (lf 2023647)) (node (node (lf 1663115) (lf 94569274638376) (lf 1663115) (lf 1663115)) (node (lf 96768634470540) (lf 8634058127770183745620) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430134467) (lf 7674755353052736733222) (lf 14430134467) (lf 14430134467)) (lf 3309863)) (node (node (lf 10256777044239291965446) (lf 12885491776) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107989974220062870) (lf 7453205256490795139080) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1843357) (lf 3391845)) (node (node (lf 4228112407) (lf 8043618185729653817398) (lf 4228112407) (lf 4228112407)) (node (lf 106115624206496) (lf 7453376395475658784780) (lf 106115624206496) (lf 106115624206496)) (lf 1630370142498865226) (lf 92368305684520))) (node (node (node (lf 1597603) (lf 119855827943514) (lf 1597603) (lf 1597603)) (node (lf 2751766537) (lf 963886874261880904) (lf 2751766537) (lf 2751766537)) (node (lf 13758980237) (lf 7453223284083444187168) (lf 13758980237) (lf 13758980237)) (lf 3514795)) (node (node (lf 253969) (lf 8633895973994342301736) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 1080987063925211232) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 1044949474168406058) (lf 52232641372183) (lf 52232641372183)) (lf 3359035)) (node (node (lf 14563844233) (lf 819272) (lf 14563844233) (lf 14563844233)) (node (lf 94905178124558541550665770) (lf 1044931879700398088) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15101321375) (lf 3441009)) (node (node (lf 10625612834976808796176) (lf 8265096208204882935862) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 7453250299084138692628) (lf 14161633475) (lf 14161633475)) (lf 1974385) (lf 12483387450))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 1053962166686400584) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695947) (lf 7453232293481722200100) (lf 1695947) (lf 1695947)) (lf 3293455)) (node (node (lf 2214731789) (lf 11543543852) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766697) (lf 909817292937314340) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332287348821) (lf 1044942878440718398) (lf 53332287348821) (lf 53332287348821)) (lf 3342663)) (node (node (lf 85232590957989897477251082) (lf 123159530176596) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094009373) (lf 1044946173351772168) (lf 4094009373) (lf 4094009373)) (lf 123710025113761) (lf 3506553)) (node (node (lf 6644129827) (lf 954865381221662778) (lf 6644129827) (lf 6644129827)) (node (lf 116561454579844) (lf 1044925283570057238) (lf 116561454579844) (lf 116561454579844)) (lf 111830139851395718072385586) (lf 14630871130))) (node (node (node (lf 1630343) (lf 837755299309240348) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 131949449314376) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329751244) (lf 1044953871812329508) (lf 123159329751244) (lf 123159329751244)) (lf 3293467)) (node (node (lf 14161191059) (lf 12214632502) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 7231754255613330292744) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 1044957172494745668) (lf 52232909840411) (lf 52232909840411)) (lf 3342681)) (node (node (lf 10478020867438799962132) (lf 14630715482) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12819325111) (lf 7453205258689818394636) (lf 12819325111) (lf 12819325111)) (lf 1603345245797105700) (lf 819740903416971292)) (node (node (lf 95119098552483) (lf 8634058113476532584506) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486466157489704943750) (lf 7674755344256643710998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7986798647) (lf 963870385144250422)))) (node (node (node (node (lf 1106053) (lf 9329115208) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 8265096213702441074752) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634058124478226456714) (lf 7453340374375221149722) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16510599358)) (node (node (lf 42334217805837) (lf 11274879016) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 1080980466855444564) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623812) (lf 7969930279830390702118) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260715)) (node (node (lf 14429708439) (lf 119859653066816) (lf 14429708439) (lf 14429708439)) (node (lf 8120623145) (lf 1044925282630533128) (lf 8120623145) (lf 8120623145)) (lf 1008926177527169180) (lf 3539301)) (node (node (lf 12819112095) (lf 954863182198407222) (lf 12819112095) (lf 12819112095)) (node (lf 12953452704) (lf 1044946173620207628) (lf 12953452704) (lf 12953452704)) (lf 129207784521898) (lf 819749699509993516))) (node (node (node (lf 1409359877) (lf 123154631262304) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402149) (lf 1035944469373550664) (lf 128104447402149) (lf 128104447402149)) (node (lf 936861435992506508) (lf 7453250305681208459296) (lf 936861435992506508) (lf 936861435992506508)) (lf 3227913)) (node (node (lf 647215) (lf 8264979106917989695528) (lf 647215) (lf 647215)) (node (lf 62126769446959) (lf 792710508485935116) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610110882003) (lf 7453367408067613327408) (lf 122610110882003) (lf 122610110882003)) (lf 3506491)) (node (node (lf 118757994446996) (lf 983112) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015911276699) (lf 7305793433487435923464) (lf 105015911276699) (lf 105015911276699)) (lf 14967038159) (lf 3359091)) (node (node (lf 12953329823) (lf 963870382527004726) (lf 12953329823) (lf 12953329823)) (node (lf 46734412128323) (lf 7453367392674450538516) (lf 46734412128323) (lf 46734412128323)) (lf 16175145137) (lf 1138760))) (node (node (node (lf 11074183301) (lf 112160655638556) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 1035951066443415624) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 7453277329477995986980) (lf 1712209) (lf 1712209)) (lf 3277077)) (node (node (lf 3288473609) (lf 11543707692) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544936) (lf 127554489851942) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 66526963769431) (lf 8191264200311683235902) (lf 66526963769431) (lf 66526963769431)) (lf 3457357)) (node (node (lf 120409073868947) (lf 131955623329876) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148511) (lf 7453151215494289850380) (lf 34638576148511) (lf 34638576148511)) (lf 1859683) (lf 3391869)) (node (node (lf 15235063971) (lf 102261292859450) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 7453250300183650320406) (lf 56630151028807) (lf 56630151028807)) (lf 1859795) (lf 1138788))) (node (node (node (lf 9740205152082650513412) (lf 918820090991411228) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 24741897609229) (lf 8855419052257054507084) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429430988) (lf 1044931881713664038) (lf 131956429430988) (lf 131956429430988)) (lf 3211553)) (node (node (lf 7748434236364146507923) (lf 12214796342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405351) (lf 1044912088490803208) (lf 3691405351) (lf 3691405351)) (node (lf 12765696389844702937114) (lf 1044949476315889738) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3473755)) (node (node (lf 88521223348365) (lf 131956428636256) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292319) (lf 7969732107153134878732) (lf 12819292319) (lf 12819292319)) (lf 1612353544697692198) (lf 954848892238331932)) (node (node (lf 774711505958748292) (lf 1080966172667314234) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 48933703852103) (lf 1044953870872805398) (lf 48933703852103) (lf 48933703852103)) (lf 2023607) (lf 1053942377691824182)))) (node (node (node (node (lf 1597573) (lf 963886877818667092) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 1008911876358930496) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 7453376403172240179226) (lf 44535388921869) (lf 44535388921869)) (lf 3219847)) (node (node (lf 81000834017453136196747268) (lf 123156577386536) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228243495) (lf 1035945570093285462) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 1044931881982099498) (lf 117112149942421) (lf 117112149942421)) (lf 3522861)) (node (node (lf 7896026205551422750854) (lf 128655746220096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1405189058732671016) (lf 7674593206973476683784) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 53332690001999) (lf 3457383)) (node (node (lf 14966579355) (lf 100062269603894) (lf 14966579355) (lf 14966579355)) (node (lf 97322144410151951708749891) (lf 7453178241490100633620) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1974479) (lf 918828891312324652))) (node (node (node (lf 2483134469) (lf 1080992562758418538) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289417) (lf 1008923970718318664) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302214727) (lf 7453376406470775062560) (lf 5302214727) (lf 5302214727)) (lf 3195149)) (node (node (lf 1695883) (lf 102266124582956) (lf 1695883) (lf 1695883)) (node (lf 62126769446953) (lf 972859991139221526) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 7674755358550294872112) (lf 122609976533143) (lf 122609976533143)) (lf 3244351)) (node (node (lf 1269787) (lf 123158993305676) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 1044942874816839688) (lf 104466155454618) (lf 104466155454618)) (lf 53332690018385) (lf 3506547)) (node (node (lf 123708011454621) (lf 1008906380142968886) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042054213) (lf 8191264177221939052564) (lf 55531042054213) (lf 55531042054213)) (lf 1007735) (lf 13691347020))) (node (node (node (lf 1105927) (lf 10469802012) (lf 1105927) (lf 1105927)) (node (lf 102815948431523) (lf 126450683117640) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750395977) (lf 7453367401470543560740) (lf 53331750395977) (lf 53331750395977)) (lf 3227927)) (node (node (lf 5436219409) (lf 102266795671606) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564863656) (lf 909831586185822270) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 66526426865737) (lf 7674737355146901635140) (lf 66526426865737) (lf 66526426865737)) (lf 3342673)) (node (node (lf 8043618171440365453450) (lf 126458199326806) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732412989545260630046) (lf 7453160222693544607756) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 6913024067) (lf 3506557)) (node (node (lf 12013887651) (lf 102262635036730) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 8191210135125922136086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 991349) (lf 15704612970))) (node (node (node (lf 1138699) (lf 1035913683047874588) (lf 1138699) (lf 1138699)) (node (lf 11068316686594672508964) (lf 1035940071327170636) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5704933443) (lf 7305793449980110340134) (lf 5704933443) (lf 5704933443)) (lf 3178789)) (node (node (lf 1243039678052057092) (lf 116560715481146) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 3691307031) (lf 7305586267904576503816) (lf 3691307031) (lf 3691307031)) (lf 120410684874907) (lf 3318163)) (node (node (lf 1302559) (lf 16107044964) (lf 1302559) (lf 1302559)) (node (lf 4362592289) (lf 7453250294686092181516) (lf 4362592289) (lf 4362592289)) (lf 15503777959) (lf 1053928084040663068)) (node (node (lf 1368103) (lf 954868679756546112) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 7453223280784909303834) (lf 44535120437257) (lf 44535120437257)) (lf 8121147481) (lf 918839886428602432)))) (node (node (node (node (lf 1335435) (lf 116557561659476) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 112156897542216) (lf 3288670247) (lf 3288670247)) (node (lf 1495237412451287052) (lf 8191264180520473935898) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3293443)) (node (node (lf 918820095354028164) (lf 131952670539816) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1450159) (lf 1053962167626055770) (lf 1450159) (lf 1450159)) (node (lf 1761367) (lf 7674755355251759988778) (lf 1761367) (lf 1761367)) (lf 3309873)) (node (node (lf 10805764233) (lf 14227767368) (lf 10805764233) (lf 10805764233)) (node (lf 33539064422427) (lf 7231916385199915925512) (lf 33539064422427) (lf 33539064422427)) (lf 123710025195735) (lf 3457387)) (node (node (lf 8191210140627843104918) (lf 100063611781174) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 7453223277486374420500) (lf 15235326147) (lf 15235326147)) (lf 1925295) (lf 1080958477897957420))) (node (node (node (lf 4630814725) (lf 7084306414808068325404) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881915957384) (lf 117655797940296) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966989007) (lf 1044946174962384928) (lf 14966989007) (lf 14966989007)) (lf 3162383)) (node (node (lf 1695903) (lf 116559775957036) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 909815093511405600) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076770979996205891734) (lf 7969930285327948841008) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522881)) (node (node (lf 32437673615379) (lf 131955086458956) (lf 32437673615379) (lf 32437673615379)) (node (lf 4094124077) (lf 1044943974328483848) (lf 4094124077) (lf 4094124077)) (lf 1585320401457315920) (lf 3408249)) (node (node (lf 2617548835) (lf 864793387868880954) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 6125012669280108625942) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1007699) (lf 14228217940))) (node (node (node (lf 581639) (lf 10469965852) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 1053968763756265544) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553310987325458780586000) (lf 7969903257133114802212) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162395)) (node (node (lf 1812127763) (lf 116560447045686) (lf 1812127763) (lf 1812127763)) (node (lf 11289668611578869858322) (lf 972891876976427088) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15101272279) (lf 1044946177378304068) (lf 15101272279) (lf 15101272279)) (lf 3473749)) (node (node (lf 18143888236557) (lf 123159932829786) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575607) (lf 7010456379322219577356) (lf 12953575607) (lf 12953575607)) (lf 15772442819) (lf 756690508633669660)) (node (node (lf 55528357404707) (lf 954865383637680186) (lf 55528357404707) (lf 55528357404707)) (node (lf 963883583311200390) (lf 7674728322658879438870) (lf 963883583311200390) (lf 963883583311200390)) (lf 8121147495) (lf 100064886849590))) (node (node (node (lf 614411) (lf 918820093944234012) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 8043744303011894837332) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 1044942876830105638) (lf 14430150867) (lf 14430150867)) (lf 3162407)) (node (node (lf 954848892909928580) (lf 126456320278586) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855784546461073558) (lf 6272586614173472079880) (lf 855784546461073558) (lf 855784546461073558)) (lf 1794253) (lf 3473761)) (node (node (lf 6375612447) (lf 15436021862) (lf 6375612447) (lf 6375612447)) (node (lf 35738221944865) (lf 1044931879968833548) (lf 35738221944865) (lf 35738221944865)) (lf 15638249640) (lf 819747500218302504)) (node (node (lf 88859811120682653817520134) (lf 105559827742784) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101460473106039078920) (lf 7969741122048971030554) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1007675) (lf 1035933476740448320))))) (node (node (node (node (node (lf 286725) (lf 119856096297032) (lf 286725) (lf 286725)) (node (lf 127005875314855) (lf 8265060184905422045248) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314768067) (lf 1044928582373425178) (lf 129207314768067) (lf 129207314768067)) (lf 2023615)) (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (node (lf 95119165653132) (lf 1008922871475208276) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134419) (lf 7969903258232626429990) (lf 14430134419) (lf 14430134419)) (lf 3162411)) (node (node (lf 12282159251) (lf 112163071557696) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1044923083607244808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1745101) (lf 3424613)) (node (node (lf 6375596055) (lf 864791188845625398) (lf 6375596055) (lf 6375596055)) (node (lf 12953567408) (lf 7674755338759085572108) (lf 12953567408) (lf 12953567408)) (lf 1630370142498865194) (lf 1053934681110429736))) (node (node (node (lf 7158066364012550996100) (lf 119856096378970) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670217) (lf 981901273039798344) (lf 3288670217) (lf 3288670217)) (node (lf 114912724033677) (lf 1044925284241145888) (lf 114912724033677) (lf 114912724033677)) (lf 3383707)) (node (node (lf 385041) (lf 7527109343968265453608) (lf 385041) (lf 385041)) (node (lf 1433767) (lf 1080990361923141732) (lf 1433767) (lf 1433767)) (node (lf 103367511432038939215151174) (lf 1044953872214982698) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391803)) (node (node (lf 14563942537) (lf 15435874376) (lf 14563942537) (lf 14563942537)) (node (lf 94905178124558541550665754) (lf 7453340364479616499720) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14967070935) (lf 3457393)) (node (node (lf 10625756950164884652048) (lf 8486457137089800208438) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 7969759133148945661972) (lf 15235375299) (lf 15235375299)) (lf 24696987728) (lf 12886007872))) (node (node (node (lf 10000375941) (lf 102265050841116) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 1080983764853276744) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972615) (lf 1044926384021225508) (lf 14966972615) (lf 14966972615)) (lf 3178773)) (node (node (lf 3288473613) (lf 126455380754476) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 909818392046288934) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106603593) (lf 7453376422963449479230) (lf 48934106603593) (lf 48934106603593)) (lf 3408201)) (node (node (lf 102815008792731) (lf 14227898452) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 7969930263337716285448) (lf 1564735) (lf 1564735)) (lf 15101206689) (lf 3187075)) (node (node (lf 11208532131) (lf 963872580610621498) (lf 11208532131) (lf 11208532131)) (node (lf 116561924366468) (lf 7305658333195195957270) (lf 116561924366468) (lf 116561924366468)) (lf 2023651) (lf 15033491552))) (node (node (node (lf 1122313) (lf 864776895194464284) (lf 1122313) (lf 1122313)) (node (lf 33538393350187) (lf 954875279242330188) (lf 33538393350187) (lf 33538393350187)) (node (lf 131955422773452) (lf 7453250308979743342630) (lf 131955422773452) (lf 131955422773452)) (lf 3440925)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 7453115184498247565320) (lf 12550824083) (lf 12550824083)) (node (lf 50033349713947) (lf 7969930297422576746566) (lf 50033349713947) (lf 50033349713947)) (lf 3359067)) (node (node (lf 88521223397517) (lf 15033204832) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325103) (lf 7674566187574735667212) (lf 12819325103) (lf 12819325103)) (lf 1603345245796859940) (lf 864776899690758172)) (node (node (lf 95119098552453) (lf 981886981401952314) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453701) (lf 7969903249436533407766) (lf 44535120453701) (lf 44535120453701)) (lf 7986667575) (lf 981884783653765174)))) (node (node (node (node (lf 1138821) (lf 954875280517398604) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 954868680830386240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 7453367395972985421850) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3162371)) (node (node (lf 80999653353768227677749252) (lf 112161460944936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1008923970986836054) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623764) (lf 1044953871946547238) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3309867)) (node (node (lf 14429905047) (lf 123158187999296) (lf 14429905047) (lf 14429905047)) (node (lf 8120705065) (lf 7231871349203642138632) (lf 8120705065) (lf 8120705065)) (lf 1826911) (lf 3359079)) (node (node (lf 14966595743) (lf 963870381587365942) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 7969930265536739541004) (lf 1597507) (lf 1597507)) (lf 16175161575) (lf 864785695783780396))) (node (node (node (lf 2483101701) (lf 1080987065200279648) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 1053958868151468104) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 7453277327278972731424) (lf 1695823) (lf 1695823)) (lf 3260681)) (node (node (lf 81605370723245044590002182) (lf 837761896379007016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 909804098395127820) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881991) (lf 7674728336952530599984) (lf 122610110881991) (lf 122610110881991)) (lf 3522875)) (node (node (lf 118757323341960) (lf 116561923440716) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015911211163) (lf 7453367386077380771848) (lf 105015911211163) (lf 105015911211163)) (lf 14967038111) (lf 3391859)) (node (node (lf 123708011454623) (lf 8486466144289054965814) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042021443) (lf 7453376399873705295892) (lf 55531042021443) (lf 55531042021443)) (lf 16174948529) (lf 13690830855))) (node (node (node (lf 13221666949) (lf 116558702215196) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 1053965465221333064) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523156041) (lf 1044931881579446308) (lf 44535523156041) (lf 44535523156041)) (lf 3293461)) (node (node (lf 5435957257) (lf 819749695013699628) (lf 5435957257) (lf 5435957257)) (node (lf 1080961229026328744) (lf 127554489901094) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526426882121) (lf 1044946176975650878) (lf 66526426882121) (lf 66526426882121)) (lf 3490125)) (node (node (lf 6862900449933387776138) (lf 14228062292) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 7969660049559096819724) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 6913040483) (lf 3416479)) (node (node (lf 11476983971) (lf 1035930175722291258) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 7453277321781414592534) (lf 56630687899719) (lf 56630687899719)) (lf 1859763) (lf 15436144742))) (node (node (node (lf 9740205152083120300038) (lf 963856087936204828) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 33538124898317) (lf 981896877006602316) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 7305766428382346068006) (lf 1728595) (lf 1728595)) (lf 3244321)) (node (node (lf 1220629) (lf 105565599039546) (lf 1220629) (lf 1220629)) (node (lf 3691405335) (lf 7453151213295266594824) (lf 3691405335) (lf 3691405335)) (node (lf 12765696388194831515674) (lf 1044953874765119568) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3490139)) (node (node (lf 10805813389) (lf 15033368672) (lf 10805813389) (lf 10805813389)) (node (lf 7084410014100092207262) (lf 1044925282898968588) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 13208400238163494748198) (lf 981870490002604060)) (node (node (lf 92370051022980) (lf 1035930176930496570) (lf 92370051022980) (lf 92370051022980)) (node (lf 44535120453641) (lf 6272613645666841002010) (lf 44535120453641) (lf 44535120453641)) (lf 16577781975) (lf 1080963975187660854)))) (node (node (node (node (lf 1204359) (lf 981901276328181844) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 1008911877701107776) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 7969885237237047148570) (lf 42336231399437) (lf 42336231399437)) (lf 3227907)) (node (node (lf 95118293049477) (lf 11275108392) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 8634085152666482901082) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 7453340383171314171946) (lf 119311307415701) (lf 119311307415701)) (lf 3178801)) (node (node (lf 10805764245) (lf 131954281152576) (lf 10805764245) (lf 10805764245)) (node (lf 1531963) (lf 7969741112153366380552) (lf 1531963) (lf 1531963)) (lf 105784551419033653416149022) (lf 3359083)) (node (node (lf 12819095703) (lf 1035927976699035702) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 7969687075554907602964) (lf 13356277955) (lf 13356277955)) (lf 1974447) (lf 954857688331354156))) (node (node (node (lf 4630618117) (lf 131950724448368) (lf 4630618117) (lf 4630618117)) (node (lf 792726454291169416) (lf 117654455763016) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989319) (lf 7674755349754201849888) (lf 6375989319) (lf 6375989319)) (lf 3244301)) (node (node (lf 1433735) (lf 105564659515436) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 765696606900404250) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571270) (lf 7969903263730184568880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277119)) (node (node (lf 32437673631771) (lf 13691027532) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466155389082) (lf 7453376393276635529224) (lf 104466155389082) (lf 104466155389082)) (lf 53332690018337) (lf 3539315)) (node (node (lf 15101075617) (lf 1035927976699265078) (lf 15101075617) (lf 15101075617)) (node (lf 46734143692805) (lf 1044949472692011028) (lf 46734143692805) (lf 46734143692805)) (lf 974947) (lf 14227767303))) (node (node (node (lf 73735) (lf 126454307012636) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 128649974808648) (lf 129204227498147) (lf 129204227498147)) (node (lf 62127843418185) (lf 7674728330355460833316) (lf 62127843418185) (lf 62127843418185)) (lf 3277079)) (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 909831586588475454) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 7969885260326791331908) (lf 66526963769417) (lf 66526963769417)) (lf 3375445)) (node (node (lf 8043618172539877081226) (lf 128657222615126) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405495) (lf 7674521151578461880332) (lf 106115691405495) (lf 106115691405495)) (lf 15772475619) (lf 3539325)) (node (node (lf 15235113123) (lf 918836585276473402) (lf 15235113123) (lf 15235113123)) (node (lf 127007486173379) (lf 1044939577221431318) (lf 127007486173379) (lf 127007486173379)) (lf 958565) (lf 1106040))) (node (node (node (lf 106507) (lf 1053928081825792028) (lf 106507) (lf 106507)) (node (lf 11068316686594672508940) (lf 112158239916108) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6107619411) (lf 7453367402570055188518) (lf 6107619411) (lf 6107619411)) (lf 3195173)) (node (node (lf 14295408787) (lf 119859250413626) (lf 14295408787) (lf 14295408787)) (node (lf 7986405415) (lf 7453160220494521352200) (lf 7986405415) (lf 7986405415)) (lf 999919527894007962) (lf 3342687)) (node (node (lf 2214846491) (lf 983140) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 7969759128750899150860) (lf 35738356162593) (lf 35738356162593)) (lf 9076843046387410583718) (lf 1080949681804935196)) (node (node (lf 56628540153895) (lf 963875879145504832) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166948361) (lf 1044925283838492698) (lf 48933166948361) (lf 48933166948361)) (lf 1693419988264583256) (lf 954868683447631936)))) (node (node (node (node (lf 1597579) (lf 981902375839809622) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 1035940071326974024) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920055308) (lf 1044946174559731738) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3318163)) (node (node (lf 918828891447050372) (lf 11275272232) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745452199) (lf 1035951066443448416) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587159) (lf 7969903260431649685546) (lf 48934106587159) (lf 48934106587159)) (lf 3277107)) (node (node (lf 14563942551) (lf 14362001480) (lf 14563942551) (lf 14563942551)) (node (lf 34638576115739) (lf 7453277314084833198088) (lf 34638576115739) (lf 34638576115739)) (lf 15101321435) (lf 3285391)) (node (node (lf 1318945) (lf 918834386253217846) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1044925283435839508) (lf 13624729795) (lf 13624729795)) (lf 1892559) (lf 12214919222))) (node (node (node (lf 9463472261) (lf 8633832917002489233436) (lf 9463472261) (lf 9463472261)) (node (lf 1044931881915941000) (lf 1008926169741606984) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1712335) (lf 1044949473497317408) (lf 1712335) (lf 1712335)) (lf 3211535)) (node (node (lf 1695919) (lf 117659287601196) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 909815093914058784) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061472918) (lf 1044949474571059248) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567)) (node (node (lf 50031738707987) (lf 13691191372) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094124061) (lf 7674755336560062316552) (lf 4094124061) (lf 4094124061)) (lf 1585320401457315872) (lf 3424633)) (node (node (lf 2885984291) (lf 7527136375461634375738) (lf 2885984291) (lf 2885984291)) (node (lf 116561924366530) (lf 7453178242589612261398) (lf 116561924366530) (lf 116561924366530)) (lf 811091) (lf 14362402902))) (node (node (node (lf 1122439) (lf 819740898920677404) (lf 1122439) (lf 1122439)) (node (lf 8633859947400709554314) (lf 1080990361923141704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 101553901350691461298487312) (lf 8191264186018032074788) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3195163)) (node (node (lf 5570256915) (lf 117659958689846) (lf 5570256915) (lf 5570256915)) (node (lf 12550856883) (lf 127557308473424) (lf 12550856883) (lf 12550856883)) (node (lf 15101272277) (lf 7969930296323065118788) (lf 15101272277) (lf 15101272277)) (lf 3490133)) (node (node (lf 15944730714125) (lf 14630551642) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 7453178237092054122508) (lf 12953575599) (lf 12953575599)) (lf 15772442787) (lf 774704907143184412)) (node (node (lf 55528357437477) (lf 963872581550260282) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035941177349128326) (lf 1044942875756363798) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147479) (lf 918834388870463542))) (node (node (node (lf 1155211) (lf 1008892085149630492) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 8265105231896812109908) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 7453376409769309945894) (lf 14295916739) (lf 14295916739)) (lf 3211559)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 7453178234893030866952) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1794205) (lf 3490145)) (node (node (lf 2080595991) (lf 131957099724906) (lf 2080595991) (lf 2080595991)) (node (lf 4362477601) (lf 7453340366678639755276) (lf 4362477601) (lf 4362477601)) (lf 131957033582760) (lf 918826692289069096)) (node (node (lf 88859811120685952419553286) (lf 1035933474257174592) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1044926383350136858) (lf 1663051) (lf 1663051)) (lf 1007677) (lf 1053947875249963072))))) (node (node (node (node (node (lf 286739) (lf 123154631229512) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 8486421113790339317824) (lf 100617059360931) (lf 100617059360931)) (node (lf 8043708269824413548682) (lf 7453277323980437848090) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577716415)) (node (node (lf 24740957921293) (lf 102265856147496) (lf 24740957921293) (lf 24740957921293)) (node (lf 96768634421388) (lf 1008922872817385556) (lf 96768634421388) (lf 96768634421388)) (node (lf 1744981) (lf 8191264187117543702566) (lf 1744981) (lf 1744981)) (lf 3195179)) (node (node (lf 14429642899) (lf 116561118134336) (lf 14429642899) (lf 14429642899)) (node (lf 4362526761) (lf 7231862342004387381256) (lf 4362526761) (lf 4362526761)) (lf 1745053) (lf 3457381)) (node (node (lf 10805829787) (lf 8633941017687197483062) (lf 10805829787) (lf 10805829787)) (node (lf 12953567392) (lf 7969903243938975268876) (lf 12953567392) (lf 12953567392)) (lf 13355992207350703931434) (lf 1080956278874701864))) (node (node (node (lf 1089541) (lf 1035947770391609434) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 1008922871206674504) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432077) (lf 7453232291282698944544) (lf 14027432077) (lf 14027432077)) (lf 3178761)) (node (node (lf 647185) (lf 7822257249148155150376) (lf 647185) (lf 647185)) (node (lf 1564847) (lf 909801899371872264) (lf 1564847) (lf 1564847)) (node (lf 103367511432038939215151126) (lf 7453340386469849055280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440955)) (node (node (lf 87970997764232) (lf 15704342600) (lf 87970997764232) (lf 87970997764232)) (node (lf 94905178115550791936065562) (lf 7969849198544423469064) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14967070927) (lf 3482023)) (node (node (lf 10625756967207516225552) (lf 954863184614424630) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 7453277320681902964756) (lf 1613893) (lf 1613893)) (lf 24696987696) (lf 12886040640))) (node (node (node (lf 11074117765) (lf 105563585773596) (lf 11074117765) (lf 11074117765)) (node (lf 58827831861283) (lf 119854821228616) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695943) (lf 7453250307880231714852) (lf 1695943) (lf 1695943)) (lf 3195157)) (node (node (lf 5435957261) (lf 128654404042796) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607917) (lf 909818392448942118) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882133) (lf 7674755366246876266558) (lf 66526426882133) (lf 66526426882133)) (lf 3490121)) (node (node (lf 120409073885339) (lf 126458065109076) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244535) (lf 1044949471886704648) (lf 35738356244535) (lf 35738356244535)) (lf 123709622460577) (lf 3219847)) (node (node (lf 11476967587) (lf 981886979388538938) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 7453232285785140805654) (lf 1630279) (lf 1630279)) (lf 2023635) (lf 15033524320))) (node (node (node (lf 9740061023700435124228) (lf 7527136358968959959068) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131661) (lf 963882477154910284) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670284) (lf 1044928583178731558) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3522845)) (node (node (lf 12013756563) (lf 128655075131446) (lf 12013756563) (lf 12013756563)) (node (lf 837769598262853778) (lf 7674476113383164837896) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765696389844703002698) (lf 1044949476047454278) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391835)) (node (node (lf 10805813403) (lf 126458870415456) (lf 10805813403) (lf 10805813403)) (node (lf 12819325087) (lf 7969714092754625363980) (lf 12819325087) (lf 12819325087)) (lf 1892455) (lf 85771235688476)) (node (node (lf 774711505958748292) (lf 1008908577824047162) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 48933166964805) (lf 8191264178321450680342) (lf 48933166964805) (lf 48933166964805)) (lf 2023655) (lf 1008906381418037302)))) (node (node (node (node (lf 1204357) (lf 981896878281670732) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447494) (lf 954868682172563520) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1679437) (lf 7969876230037792391194) (lf 1679437) (lf 1679437)) (lf 3187075)) (node (node (lf 81000833945388945089052676) (lf 116559507521576) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 1008923972329013334) (lf 3154468903) (lf 3154468903)) (node (lf 12544308434414017740820) (lf 1044957170481479718) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3375405)) (node (node (lf 118209782145171) (lf 12885721152) (lf 118209782145171) (lf 118209782145171)) (node (lf 171528109342760) (lf 7305658325498614562824) (lf 171528109342760) (lf 171528109342760)) (lf 53332690034775) (lf 3408231)) (node (node (lf 10671579287) (lf 981884780365283382) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 1044949472155140108) (lf 4765294659) (lf 4765294659)) (lf 1974507) (lf 94562832187399))) (node (node (node (lf 4630585349) (lf 131950724382820) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289445) (lf 116556286296136) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465223) (lf 7453340377673756033056) (lf 5436465223) (lf 5436465223)) (lf 3293449)) (node (node (lf 1302667) (lf 1008898683561574440) (lf 1302667) (lf 1302667)) (node (lf 62125695672361) (lf 909804098797781004) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881943) (lf 7969876242132420296752) (lf 122610110881943) (lf 122610110881943)) (lf 3162431)) (node (node (lf 118757994446984) (lf 117661435084876) (lf 118757994446984) (lf 118757994446984)) (node (lf 102816351084699) (lf 7674728314962298044424) (lf 102816351084699) (lf 102816351084699)) (lf 8265145767599913156766) (lf 3424627)) (node (node (lf 12953329821) (lf 963870383869182006) (lf 12953329821) (lf 12953329821)) (node (lf 46734412161093) (lf 7674755343157132083220) (lf 46734412161093) (lf 46734412161093)) (lf 132506789224625) (lf 13691314252))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 1080987063388209224) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412365) (lf 7453340379872779288612) (lf 53331750412365) (lf 53331750412365)) (lf 3162391)) (node (node (lf 3288604689) (lf 1035922479140896812) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564880044) (lf 909820591069544490) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332287332425) (lf 7969930293024530235454) (lf 53332287332425) (lf 53332287332425)) (lf 3408207)) (node (node (lf 8043492070650799079562) (lf 123159664394326) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893935505438) (lf 5682272791614206427148) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 7181475939) (lf 3441021)) (node (node (lf 12013854883) (lf 1053944574500208698) (lf 12013854883) (lf 12013854883)) (node (lf 56630151012419) (lf 1044931880639922198) (lf 56630151012419) (lf 56630151012419)) (lf 1728691) (lf 15436177510))) (node (node (node (lf 11342520453) (lf 981870486714122268) (lf 11342520453) (lf 11342520453)) (node (lf 33538393350181) (lf 1008918473428697164) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 7453340380972290916390) (lf 5839167571) (lf 5839167571)) (lf 3277089)) (node (node (lf 1243008891726479364) (lf 12482838586) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4228309031) (lf 1044916486537379848) (lf 4228309031) (lf 4228309031)) (node (lf 14698504347) (lf 1044957173300052048) (lf 14698504347) (lf 14698504347)) (lf 3539291)) (node (node (lf 10537312397) (lf 15435874404) (lf 10537312397) (lf 10537312397)) (node (lf 1581121) (lf 7453232280287582666764) (lf 1581121) (lf 1581121)) (lf 1612353544697462822) (lf 1008892087766876188)) (node (node (lf 94569074278532) (lf 1053944575440011322) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964745) (lf 7453205266386399789082) (lf 48933166964745) (lf 48933166964745)) (lf 16577781943) (lf 1080963975456096310)))) (node (node (node (node (lf 1597575) (lf 1053958870366240852) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 105561170149440) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 7674755346455666966554) (lf 44535388872717) (lf 44535388872717)) (lf 3252619)) (node (node (lf 112711552835717) (lf 126455112319016) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 1053962166686482522) (lf 11879702695) (lf 11879702695)) (node (lf 14295802005) (lf 7453367404769078444074) (lf 14295802005) (lf 14295802005)) (lf 3211569)) (node (node (lf 10134659209) (lf 12885884992) (lf 10134659209) (lf 10134659209)) (node (lf 34638710399003) (lf 1044926382142177288) (lf 34638710399003) (lf 34638710399003)) (lf 12913153249393756454942) (lf 3391851)) (node (node (lf 14966579351) (lf 1053942375476953142) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 7453205263087864905748) (lf 13624713411) (lf 13624713411)) (lf 1925351) (lf 981879286095626284))) (node (node (node (lf 2483200005) (lf 92369446043676) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915957412) (lf 1035945568885194824) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12322848423588720623686) (lf 7969903254934091546656) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 3260685)) (node (node (lf 1695879) (lf 11543314476) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645491159056) (lf 909811794976522266) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8191327264458147414166) (lf 8191264192615101841456) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3309887)) (node (node (lf 32437539397651) (lf 126457528238156) (lf 32437539397651) (lf 32437539397651)) (node (lf 102816283967642) (lf 7674737322161552801800) (lf 102816283967642) (lf 102816283967642)) (lf 53332689952801) (lf 3252619)) (node (node (lf 1008911880453079196) (lf 1080963973644058678) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55531042086981) (lf 1044953870738587668) (lf 55531042086981) (lf 55531042086981)) (lf 974931) (lf 14228185172))) (node (node (node (lf 188423) (lf 128653330300956) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 131948912345160) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192781) (lf 7453376408669798318116) (lf 62128917192781) (lf 62128917192781)) (lf 3293463)) (node (node (lf 1812111379) (lf 12214403126) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 972881981371777086) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438565960) (lf 1044943978355015748) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3391829)) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 6125012663782550487052) (lf 12953575611) (lf 12953575611)) (lf 15504007363) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 918836586618650682) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 7305793441184017317910) (lf 127008023044291) (lf 127008023044291)) (lf 958549) (lf 1138808))) (node (node (node (lf 221195) (lf 1080949679992668188) (lf 221195) (lf 221195)) (node (lf 11068316686594672459788) (lf 1035940072535146572) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107586627) (lf 7674728331454972461094) (lf 6107586627) (lf 6107586627)) (lf 3227941)) (node (node (lf 10537312389) (lf 123157785346106) (lf 10537312389) (lf 10537312389)) (node (lf 7986405399) (lf 7674521149379438624776) (lf 7986405399) (lf 7986405399)) (lf 1843419) (lf 3408225)) (node (node (lf 2214846487) (lf 128658296356966) (lf 2214846487) (lf 2214846487)) (node (lf 4362575921) (lf 1044928581433901068) (lf 4362575921) (lf 4362575921)) (lf 132506789404841) (lf 85771236081692)) (node (node (lf 88858040197222780681601030) (lf 981890277923422272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 6272640667264605274138) (lf 48933703852041) (lf 48933703852041)) (lf 1007723) (lf 981890281211904064)))) (node (node (node (node (lf 1335443) (lf 1053959969877868630) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 1080976068271767624) (lf 2751782921) (lf 2751782921)) (node (lf 14027432139) (lf 1044949473094664218) (lf 14027432139) (lf 14027432139)) (lf 3416479)) (node (node (lf 918828892453707914) (lf 6863008542915004121128) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12819226795) (lf 123153356193888) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 8191264189316566958122) (lf 52232775721031) (lf 52232775721031)) (lf 3178809)) (node (node (lf 10805747849) (lf 14630469704) (lf 10805747849) (lf 10805747849)) (node (lf 34638576050203) (lf 7674638242969750470664) (lf 34638576050203) (lf 34638576050203)) (lf 15101321431) (lf 3375473)) (node (node (lf 35736342732817) (lf 8486421108292781178934) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161600707) (lf 7453232284685629177876) (lf 14161600707) (lf 14161600707)) (lf 1892527) (lf 12214951990))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 119853479051336) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1044953871543894048) (lf 13893198023) (lf 13893198023)) (lf 3244303)) (node (node (lf 927837191354269830) (lf 119858310889516) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 106114751783081) (lf 972865488697360416) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798001593970114710) (lf 7453367415764194721854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457347)) (node (node (lf 85231410240267290920763402) (lf 117661971955796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575917) (lf 7969903241739952013320) (lf 4362575917) (lf 4362575917)) (lf 1585320401457250336) (lf 3449251)) (node (node (lf 3422855203) (lf 8043645209526441345082) (lf 3422855203) (lf 3422855203)) (node (lf 954875284410613892) (lf 7453205264187376533526) (lf 954875284410613892) (lf 954875284410613892)) (lf 811059) (lf 14362435670))) (node (node (node (lf 1237127) (lf 7527091322972686172188) (lf 1237127) (lf 1237127)) (node (lf 8633913991695749628042) (lf 126451891093576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085573325) (lf 1044946175230820388) (lf 123709085573325) (lf 123709085573325)) (lf 3244315)) (node (node (lf 10134659219) (lf 119858981978166) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 999917872787210328) (lf 12282388643) (lf 12282388643)) (node (lf 123159866687700) (lf 1044949475913236548) (lf 123159866687700) (lf 123159866687700)) (lf 3359063)) (node (node (lf 18143888187405) (lf 128657491050586) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 7674539165976971395084) (lf 12953575583) (lf 12953575583)) (lf 55531981545509) (lf 10470088732)) (node (node (lf 10773096719422698307588) (lf 963872582892437562) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035945575395639430) (lf 7453376400973216923670) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121147447) (lf 954863185889493046))) (node (node (node (lf 1269899) (lf 1008892086491807772) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 963886875201421396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 7674737338654227218470) (lf 14295916691) (lf 14295916691)) (lf 3227943)) (node (node (lf 10256632915856606773254) (lf 131953878499386) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220161174) (lf 7969687068957837836296) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1843413) (lf 3514795)) (node (node (lf 4228112411) (lf 15704457322) (lf 4228112411) (lf 4228112411)) (node (lf 11806208975238779502624) (lf 7453367388276404027404) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 16108036264) (lf 981877087072370728)) (node (node (lf 88859811120685952352403462) (lf 1053947873035092032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081294923) (lf 7305676349792728727578) (lf 50033081294923) (lf 50033081294923)) (lf 958525) (lf 1080969473014235200))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9328951368) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 7896161332227578953792) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634004080183119200394) (lf 7969786158045244817434) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1827007)) (node (node (lf 24740957888517) (lf 105564391079976) (lf 24740957888517) (lf 24740957888517)) (node (lf 3288719403) (lf 116556286427220) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 1044946175365038118) (lf 48933972254741) (lf 48933972254741)) (lf 3244331)) (node (node (lf 12282224791) (lf 117660629778496) (lf 12282224791) (lf 12282224791)) (node (lf 8120705079) (lf 7453223270889304653832) (lf 8120705079) (lf 8120705079)) (lf 1679517) (lf 3506533)) (node (node (lf 10805829783) (lf 918834384642572342) (lf 10805829783) (lf 10805829783)) (node (lf 106115624206496) (lf 8191264172823892541452) (lf 106115624206496) (lf 106115624206496)) (lf 15772246187) (lf 11543863340))) (node (node (node (lf 872488965) (lf 1053962168901124186) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 116554944118856) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758931085) (lf 1044926383752790048) (lf 13758931085) (lf 13758931085)) (lf 3211529)) (node (node (lf 385055) (lf 8043618178033072422952) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 909801899774525448) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 1044939578966261808) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3473723)) (node (node (lf 972865490509791368) (lf 16107044936) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911276715) (lf 1044939576281907208) (lf 105015911276715) (lf 105015911276715)) (lf 14967070879) (lf 3506545)) (node (node (lf 106113677910173) (lf 8265105215404137693238) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530236715075) (lf 7453340371076686266388) (lf 55530236715075) (lf 55530236715075)) (lf 202317723467824) (lf 1105992))) (node (node (node (lf 13221601413) (lf 10469572636) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 123152013983816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827023) (lf 1044928583044513828) (lf 1827023) (lf 1827023)) (lf 3227925)) (node (node (lf 2214731785) (lf 131952938975276) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607913) (lf 972868787232243750) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287348809) (lf 7969903271426765963326) (lf 53332287348809) (lf 53332287348809)) (lf 3440973)) (node (node (lf 120409073901723) (lf 128657088397396) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576148527) (lf 1044953869933281288) (lf 34638576148527) (lf 34638576148527)) (lf 1013431976446263456) (lf 3375485)) (node (node (lf 12013838499) (lf 1008908577555415098) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 1044926383081701398) (lf 56629748359235) (lf 56629748359235)) (lf 2023603) (lf 1106020))) (node (node (node (lf 9740205138888510980100) (lf 864776897073512476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538124898341) (lf 963882478497087564) (lf 33538124898341) (lf 33538124898341)) (node (lf 131956429430990) (lf 7453277330577507614758) (lf 131956429430990) (lf 131956429430990)) (lf 3178785)) (node (node (lf 14161240211) (lf 131953610063926) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 7969624018563054534664) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002650) (lf 1044953874094030918) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3440987)) (node (node (lf 86322065875085) (lf 128657893703776) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292335) (lf 7453223273088327909388) (lf 12819292335) (lf 12819292335)) (lf 1612353544697692230) (lf 918820095219302428)) (node (node (lf 94569275629730) (lf 1053944574500438074) (lf 94569275629730) (lf 94569275629730)) (node (lf 40136939708425) (lf 1044946174291296278) (lf 40136939708425) (lf 40136939708425)) (lf 2023639) (lf 100064887078966)))) (node (node (node (node (lf 1335429) (lf 1053954472319729740) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 8634058116775067467840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 1044942876024799258) (lf 44535388921925) (lf 44535388921925)) (lf 3195139)) (node (node (lf 81000834017446539126980612) (lf 117659019165736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1080981565830103126) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486509076) (lf 7453277332776530870314) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3457325)) (node (node (lf 118209782210711) (lf 126456722931776) (lf 118209782210711) (lf 118209782210711)) (node (lf 171531867439144) (lf 7453232278088559411208) (lf 171531867439144) (lf 171531867439144)) (lf 53332690034767) (lf 3424615)) (node (node (lf 12819095707) (lf 1008906378532159542) (lf 12819095707) (lf 12819095707)) (node (lf 6644342851) (lf 7453160227091591118868) (lf 6644342851) (lf 6644342851)) (lf 1974503) (lf 94567328710700))) (node (node (node (lf 1409392645) (lf 1053968765970890854) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 981902372551442504) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 7453367399271520305184) (lf 6376005711) (lf 6376005711)) (lf 3178765)) (node (node (lf 1433739) (lf 100067101294636) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 936825696159399948) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 7453376415266868084784) (lf 119311441649815) (lf 119311441649815)) (lf 3211583)) (node (node (lf 118757994430600) (lf 119860458373196) (lf 118757994430600) (lf 118757994430600)) (node (lf 104466155454634) (lf 7969876220142187741192) (lf 104466155454634) (lf 104466155454634)) (lf 1843297) (lf 3473779)) (node (node (lf 15100813469) (lf 1008906378800791606) (lf 15100813469) (lf 15100813469)) (node (lf 55530505183301) (lf 7969903248337021779988) (lf 55530505183301) (lf 55530505183301)) (lf 132506722107568) (lf 13690830859))) (node (node (node (lf 7231862348606289805445) (lf 123155772080156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102816082665643) (lf 123153356161096) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843434573) (lf 1044939578160955428) (lf 62127843434573) (lf 62127843434573)) (lf 3211543)) (node (node (lf 5436088337) (lf 1053936877918814252) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564880040) (lf 909820591472197674) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 66526963769429) (lf 1044953873557159998) (lf 66526963769429) (lf 66526963769429)) (lf 3178833)) (node (node (lf 8043618172539944263818) (lf 14362116182) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732417495893667069982) (lf 7231799293808627335180) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 7181492323) (lf 3473789)) (node (node (lf 15235080355) (lf 1080966172667084858) (lf 15235080355) (lf 15235080355)) (node (lf 56630687948871) (lf 7453340372176197894166) (lf 56630687948871) (lf 56630687948871)) (lf 135255098540210) (lf 15704580202))) (node (node (node (lf 92368171745412) (lf 85768618442780) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941055082509) (lf 1008918474770874444) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1044939578295173158) (lf 6107603027) (lf 6107603027)) (lf 3293473)) (node (node (lf 10182981046450943836164) (lf 112162668904506) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4228309015) (lf 7231799291609604079624) (lf 4228309015) (lf 4228309015)) (node (lf 122610245001371) (lf 1044957173836922968) (lf 122610245001371) (lf 122610245001371)) (lf 3162463)) (node (node (lf 720662262378037388) (lf 15704342628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592305) (lf 1044926382410612748) (lf 4362592305) (lf 4362592305)) (lf 135805324288199) (lf 1035913685531148316)) (node (node (lf 94569275629700) (lf 918839882200711232) (lf 94569275629700) (lf 94569275629700)) (node (lf 48933703852101) (lf 7969714100451206758426) (lf 48933703852101) (lf 48933703852101)) (lf 16577650871) (lf 105562444988480)))) (node (node (node (node (lf 1204363) (lf 1080980468130512980) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 981896874993221704) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920104516) (lf 7969903251635556663322) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3260675)) (node (node (lf 774704907278172292) (lf 128654135607336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819243183) (lf 1035947769116541018) (lf 12819243183) (lf 12819243183)) (node (lf 972894631594852500) (lf 1044942877098541098) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244337)) (node (node (lf 14563860629) (lf 13690830920) (lf 14563860629) (lf 14563860629)) (node (lf 33539064487963) (lf 7453250292487068925960) (lf 33539064487963) (lf 33539064487963)) (lf 12913153249393488019486) (lf 3441003)) (node (node (lf 14966841503) (lf 1080963973643829302) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 7969714097152671875092) (lf 14161584323) (lf 14161584323)) (lf 1925327) (lf 1008900883859898412))) (node (node (node (lf 4630683653) (lf 6715371533333206204444) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 1053959967663112264) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027448519) (lf 8191264183819008819232) (lf 14027448519) (lf 14027448519)) (lf 3293453)) (node (node (lf 1433759) (lf 112161729380396) (lf 1433759) (lf 1433759)) (node (lf 97318524526761) (lf 909811795379175450) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798002144061571222) (lf 1044946176036126768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3350935)) (node (node (lf 50031738724379) (lf 128656551526476) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575931) (lf 7969885227341442498568) (lf 4362575931) (lf 4362575931)) (lf 53332287299617) (lf 3375481)) (node (node (lf 1335331) (lf 1035927977907241014) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 6051225692985136201750) (lf 55531042021381) (lf 55531042021381)) (lf 1007715) (lf 14227767307))) (node (node (node (lf 319495) (lf 131951865233436) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 8053882952) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192777) (lf 7674755351953225105444) (lf 62128917192777) (lf 62128917192777)) (lf 3326231)) (node (node (lf 3422724115) (lf 112162400469046) (lf 3422724115) (lf 3422724115)) (node (lf 3959840803) (lf 972886379418288198) (lf 3959840803) (lf 3959840803)) (node (lf 14564384981) (lf 7674755369545411149892) (lf 14564384981) (lf 14564384981)) (lf 3424597)) (node (node (lf 18143888236565) (lf 14362280022) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 6272586616372495335436) (lf 106115691372703) (lf 106115691372703)) (lf 15504007331) (lf 1105931)) (node (node (lf 1351717) (lf 8043735281518988918842) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 7453367393773962166294) (lf 127008023109831) (lf 127008023109831)) (lf 2023543) (lf 864791193341919286))) (node (node (node (lf 352267) (lf 85769960620060) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1080976068808933452) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586579) (lf 7969876236634862157862) (lf 6107586579) (lf 6107586579)) (lf 3309861)) (node (node (lf 14295408773) (lf 12483067962) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 1044917586049024008) (lf 34638307581975) (lf 34638307581975)) (lf 1794261) (lf 3440993)) (node (node (lf 4228128799) (lf 131956831289446) (lf 4228128799) (lf 4228128799)) (node (lf 4362575905) (lf 7453277316283856453644) (lf 4362575905) (lf 4362575905)) (lf 16108036326) (lf 11275427880)) (node (node (lf 88859811084653856798556166) (lf 1008911876090298432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101460473106039095364) (lf 7453232287984164061210) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1007707) (lf 1008911878976176192)))) (node (node (node (node (lf 1597587) (lf 1008926172627337306) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 112158239719496) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 1044953871141240858) (lf 112713566560397) (lf 112713566560397)) (lf 3482023)) (node (node (lf 139275) (lf 7084369471799921393704) (lf 139275) (lf 139275)) (node (lf 1433771) (lf 1035951067651424352) (lf 1433771) (lf 1433771)) (node (lf 52232775720983) (lf 1044946175633473578) (lf 52232775720983) (lf 52232775720983)) (lf 3277113)) (node (node (lf 14563942549) (lf 15033172040) (lf 14563942549) (lf 14563942549)) (node (lf 32439015923739) (lf 7969786148149640167432) (lf 32439015923739) (lf 32439015923739)) (lf 15101321423) (lf 3408241)) (node (node (lf 53330676293661) (lf 918834387595395126) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 1044926382947483668) (lf 15235342531) (lf 15235342531)) (lf 1080992568866095278) (lf 12483354682))) (node (node (node (lf 11074084997) (lf 774704902646890524) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 1035947767908483144) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972619) (lf 1044957170078826528) (lf 14966972619) (lf 14966972619)) (lf 3260687)) (node (node (lf 1140957193) (lf 123156845821996) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 909817292534661156) (lf 132504104607919) (lf 132504104607919)) (node (lf 1777753) (lf 7969876249829001691198) (lf 1777753) (lf 1777753)) (lf 3178821)) (node (node (lf 85232590831888008332066826) (lf 119860995244116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362575901) (lf 8191264170624869285896) (lf 4362575901) (lf 4362575901)) (lf 1585320401054597152) (lf 3473785)) (node (node (lf 2886000675) (lf 864793389747929146) (lf 2886000675) (lf 2886000675)) (node (lf 112163408068740) (lf 7453223278585886048278) (lf 112163408068740) (lf 112163408068740)) (lf 679987) (lf 14630838362))) (node (node (node (lf 1368199) (lf 837755297430192156) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 128650914381896) (lf 1417261) (lf 1417261)) (node (lf 132505178595533) (lf 1044949473765752868) (lf 132505178595533) (lf 132505178595533)) (lf 3277083)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 127557845344344) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 1044953873959813188) (lf 1794139) (lf 1794139)) (lf 3490135)) (node (node (lf 33537050976269) (lf 131956025983066) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911309471) (lf 7969687071156861091852) (lf 105015911309471) (lf 105015911309471)) (lf 1603345245797105732) (lf 10470121500)) (node (node (lf 10773348921001831055364) (lf 981886980059775034) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035945575865442438) (lf 7674737329858134196246) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7986798679) (lf 963870384875814966))) (node (node (node (lf 1400971) (lf 85769960849436) (lf 1400971) (lf 1400971)) (node (lf 96768634470564) (lf 963886876543598676) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698602707) (lf 8191246172719034187814) (lf 14698602707) (lf 14698602707)) (lf 3260711)) (node (node (lf 10256777031044682629126) (lf 12483231802) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986125593821334) (lf 1044919785072312328) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1843405) (lf 3375461)) (node (node (lf 6375596059) (lf 16107110512) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 7969876222341210996748) (lf 106115691323553) (lf 106115691323553)) (lf 1925227) (lf 1008898684836642856)) (node (node (lf 100616656707747) (lf 105561169920064) (lf 100616656707747) (lf 100616656707747)) (node (lf 58829979623499) (lf 7453250302382673575962) (lf 58829979623499) (lf 58829979623499)) (lf 208915397509180) (lf 116557561364552))))))
set_option maxRecDepth 524288 in
private def p26462 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x387c6eb4cc99be638ac604445b819201940168cbd00d601ec12f809b081a108c662845b07d60fd46648cc3198e018422184ab0d9d37ae01081ec8d9f01940168deb1979116e708842f0a6a18e43a186670d9e0694157845a9be737cc6338c63161e2fdc5e28e1f0c99364e03b807b049a09240dd825f1b463102326c17d0192014c18e80770516375c32686530ca21d0c38d87350c4a364c34486b104920aac6f64d9380a601dc6c986f10d1638141264df39c3e0a446f98afb180a2eec064821b1c3937ce148805700ea05f46f9831d037e093434386850e6a1d1433e86af1aba38946f64df39be6323a1f0c06107c137ce148817d17922c5c10d8df29ba3093432fcdd10cbd1ad637886b49c4708647114e2b98da32945918bcf0512032410d8e2982f635ae1788d6a9c4f0dbc6474e2586de388e10e8b1a9c430dbc1b88c2a9c3f0bb41778bc49c3b06046b54e1b8e86196270cc0d301f9385e00f800d078101be01f806e9c2b061c05e4e13838607a2708c0d1085e02aa31fc63f0155378e02b8de29b3710dc05e4439887202f2047cd9b011d192638d86489c1f014c0354e0d851a3572705c07f052602f2204c0810811102e040840a9c1306cc1c34daf80d636bc0d24e0785da3572702c00300c9380e12f81e89c030934002813c9bff009c0474dfd802a02f26dfc053005606ec6df824c8a2b14d428a4dfb80a603fa6fcc10705f937de1b8834c9beb0c7c680474b8c7202aa395c74b0e5617026f9c0c91ad537c62d682ce9bdf014c10b802b00c937b618e834a9bd70e4c1ec4de9818e086c1448d6a9bcf0db41674d6b80a6364c378868103ea00140018d6a9b27014c31686551b251a6634c8d5c8d671c6c3594de584f616b41654611815618440d24de381b205ec03b831d05ee04f46eb8de19b1619726efc6f10d1537760be80751bb91b0635b86c09bbb0d2c09e86b50de219826cdcd9b015518ee31d80aa9a2b02ac22c8d150c71376e6d781a09bb336b43194dd781b203f26eac4730a1a139a351c74b0d45374e6c5866a9ba31c6c3444dcf848e37360458dcb8d161bc431b4dc984f60b226e3c07b04f6368a6e2c4d11249370e26c89529b83066c1c24dbf8d16001c37886189b7b044c1c246218c421b6a6ddcd370a751b963a586e49b73362c343473b8e7a1cea320c64101551b563a586d49a631a0c69882b29b6f080417d46a18646188e31186a09b6b10ec05e4d59815a35626bbc247015635dc3424db38e861a0a6d8c7350cf936be3358dad8e6a18a26bec057043635f26d5c7550d4136a63a286309a0317042ff8d010e51369e2b08d638b82358c37f4da59a4615823a6c74d0bfd368e02280969b4301dc02b81bf1b2a091c33d8d9f8e8a1a126cec0571b29366e31c87430c5d366608c83889b2f01ec01d80968c7b18f40554d95837e07da34cc6990cfd364e032800101f9364601f8d169b1f022c15986311b1b1d1434a4d8b8e6a194234ccd2901f9186e30d86989b1301ec0b48d589b0f1d0c326460d80aa18326adc0ab1ab618926c2c71b0cbd360e0d683889b030db40d04d679ace19e26bfc17b01f935f601480649af71d0c33c4d798e8a196a6bbc7450c7535d633381a29ae701dc143837b019a18526b8c05704320dec0fa81a10cf21d0c3334d6f885618560d080ab0c23356c333414f80fa053a306c0d9015618e431d863d0c1a184430a86670cb619440d1813f0a1a03fa6b6c6530e3619fa6b5c0fd00ca35a63268d678e8618926b2c7450c89358e3aa87289ac3015407e4d5f806a077238ac61b0d0107be3a5871483cf079c00781ee82a701f40a94d5d837e07d20a9c0e302a5356e3a186389ab3010c04b4d5780be0a840e1820a8e47169430fc61f0e4535560208d0a9aa708642b44d5183660e226a7c5ef02160b7417e41cf89a6115c69c41cd839a073c2e746218c421d02683c10b05fd1d262ec85f282c304dc0b0461d8c3a1d246834d4d8be617446a5cd450e7134f669e86a08c47188c3a3c7470bfd35066a385388947177c1e584a28a7b17fc29e8d410e91352629d8d478dea351630e87490bfd350e0e380229a831d2c37a472d8e5a170236bc73d0dad1b8e3aa86e29a7f1b8c69ec7550e6d34ee27385c10dce1cf439646dd8eaa1b7235fc33106660b8412d42bf857e02f223bc29b04b50ee623784770772001c35f87430c1534e62f985391a6f1cec39e86f69a6b1754261846d091134ce1aa833089770e6c25d4d318e861a4a697c443032a12c42964d2d8e861ab2695c3e9167134a638d86529a4f02c405a80229a4b174c2b18d238bfe1c0c39e874c838f071c0e485ce9a43018421e83d89a3f111c05e4d1d8b86172425b4d1b831614b2377c7430ddd346605b81b480df016c115806e9a2f016c117806e9a2b1d0c3674d138bca15da25dc081087a101225ac4bb0b8a12d2688c4371a1f01841c983da9a1b10dc2334d0b80b601ba684c05b086e0f6a683c5d10bfd34162728d038bfe1b8c680c7550e8d33fe39c87018e961c0267ec5f704e309c42ff868f0e4a1d3a67dc5cd0b8a080c17f4cf98bee0ffc275447d81ce053223dc47b08fa008a67bc2af0b4d33d60e5829b041d33ce2fb850d08e613921fbc4c708a20fda4d3ccf31316134c4d34cf38992132c4c745f38ba217ca678c45308ae29ba1fbc3cb07ed) (q (ReplayFast.packedGroup 6 0x27223ec07d08f9053603e814c829701f40a5415180fa05421eec06107b90f7e03083de87b301841ec46838736348233cc05f19e919661898653854a0daa322cc411a2e321a318c2a51b6918a6215845b854a02f2035c65100d631b46528c0919260a2403a81bf0c6230b4066845b16f6099410c837b06f1116e6528631185a03346048173192606fc03a828900ae2b4c568807b0c8a2c8c10d80ab174e010c1bd837904be116c04b862902aa1cd433581a086f334c412340ab843603340b981bf00ea0a2402b80d502ae1a3c0148d7d06f218943a1860b0cb219e40038685027e36546ae855108ea0c7c055464580f632943188c2d019a30240b98c93037e01d4144803b022a2e9c1bd8157034219b438d8689048e097c6cb8507013518c664981bf181201d4652828902262e9c3188b7b01860994017815b1b9d18c66048113174e035464981bf00ea3294144805715a62b4403d81191646032410d80291afa189431387430e8a182c33c86830c8a001c6ca8d5d048e15442f082e904be09841318c4d008a025c227c155051703bc2388d0081571784680406b8ca21a5403586ad051602ac2278bf715f62d6c5ff8bed043601cc13281bf048e1a64702444f82fa113c02b8631162e2dc461480c90436009c1b981590c73376c032463180ea0a2c18e81bf049a18c410d8e068c630a2c5808e3b15c5113e03a828b18c62c3c6128b6d063a03240ac802704ca194a055c89f17fe2dc40898ba102b6318c58b821b0192015c0be807500520a2c6be86250c4e18a43a187450e6a18e43188697015602342278e270569113e206842b0b42113c2318c98913f044c1458077113e2e445fb8afb16b606fc13282471bdb1a1c39a86291c01227e03b8113051605f418e889f037e093434387351c7d2616575815b15c5227e03b8b6d173a099406a815b0492197c09e406b8d2a01ac356cc0518ce19f66478075063a0a440df867c8d0b01d406a8157027901ae34a865100ba0a2c0358bff18c62c5c0be80c904361a1461483730d1e2e8402180dd07020bb444f8985046637b43564daf8a6e0fd46d746ad80f6025c0aa8d710b1206dc3564ded80f607842c486ad8ab2008a34ec42308c51a3e06481571bb635f2342cc63019205f414581131c4e2e841768d7d0d0318943a186ad069d0d36392868e80d70a2c34a86511bda0d3402b868515f62fb4064821b02ee0dcc6d18b91022e305c1768e2f0d0219e437887430c5a19bc34e806b034a390e26983108d0b06fc03b828b063a19f612686870e6a19f21a6cb0f17ee3094111828b019205f418e837300a601dc342824d0006019431287430d5a0d32342c37305161a143a28e429b470dcc0bb80c9037e01dc145807b1afa189431487430e6a1a0c33582470342097c13081551b462fc2721c6af069939060ab8dcc9bdb01dc14586950ca237b40df81131c7e1cd4343824d063a2bec5c88e011ace38ba71fc28b0cfb19f4717c05705da388c6ae4e01819235f26f6c07705161a543288b0f17ee014c064817d063a044c5ce82230052035403286250e861964341813d02aa364a34ac6510d2a30146338c8f052201d40df831d049a1a143a286af02fa04641768e211bd91a563288e010d2a04647174e3d822a05ba717cc2906e603345ff817d05160e041768219113e04545d081571ae206e46228df3845e327a34ac28b00ee06fc08c8e2f1be62d6c5f68265048e1a143a286950432381271dc0c304ca05643454e399c7205640ab8b489c732d840ad8b948d1701dc18e824d0d161bc431b8dd10002022a702c28b1c0938be0df8057051637cc5f68177019a0dcc1768e2e9c2319f439a8e2a9be706fc03b805705160c7412686870e6a19f41768df29c0f1a1c39a867d00ae0a2c7034e05819a0dcc1594dd180ee05f418e8dd1027938061458c6317ee01dc0be831d023230940668cc916da09940ac82490d161bc431b86611c7533261b980cd063a05f41458cc904be365c0aa8dcd8cb606826c6c5351909196e03b866d0cd21c6c3a286890cb63802664c28b063a03341b9817d00ee092434287450cd204540d0815717391a666c686848ca737341244651999219446368ca519262f3c60480d902f60a2402b82f104321a62328c653180a319c6478bcb00ea0c7414881bf049a1a1c39a86511bad194e7088e391c0a194a716c17d1bae374c0d04e05851601dc0df8e2d1c0a2eea71dc08b000204f2716c1bf00ee015c14582f71c760bdc0df807700ae0a2c18e8e2d049938ee5ad8265048e38b671686869c730a2c6318bf7178a2db403b817d063a036413282490d161bc4330813d02b2056c6128e37823a2e72708c65d1c22194e5ff8bc905ee375c329871b0cfe015c145821903ea38d60dc8e33988a364464f4e318566097c64f822f03c938461458e111776060417b80fd1c6203345f64e3185ee06040df8057051603f45f683731c5f38ac716c7350cfa37ca715c0770cd61a1c0d082471c4b055412f8d9681fb06fc03b805704323574340867d0de21cd432a868701fa091c069825f1c3b36245c84e11837e01dc1458e05863a093434387350cfa015c1458e1f1be708646ae4dd782fa015c17b8dd68cbb2fdc5e2805502fa318c18e828b0cba05546c98df30d0d19765e280d900aa05f418e8077027a19746f9c7350ca2) (ReplayFast.packedGroup 6 0x99417a8b6d173a00bc061815b011618cc392c6470937035407642f596da030c1328ac515860a1c08e8b0f004e044c08f8065178a320c312817b01b21c946c38db305d60bd407f8249048e126c18c81c11a01331e3038c848c9b087c62082230c9932961118b0e8c9b193458747558a8606d21ccc399072e173a3a9c36d035a0acc12f80968e9f0d9c05e472580ca35a434c465d8cba2c3c111865d161e032403586cf188201143a78b9d02d20264392811f00ca383c641802d07ea31cc2118c808e9f310406480d5005201943138d650e4a055407647258c5a186c0228189050e025c04c825f05660db427f81b48d9f0324143802b04c206ec349c2470d0e1a066d680648cbb1a0410f865c8d0304745ce83510cbb3104326cd91190d0d461438261069700d4109c1bb048e077433a868680d701ac173864d042632946028c8f051e0c740be81bf049a1a2435983508603056c358421386021934035865d06962ffc6498b71185205f41b9815905f20e0410c8213162e009c31c421384322dc4614837317fe05641098c45022a05bc6f9883884270a2410980c3006209bc39e465d8c9a0864035864d06962ffc18082f90232324c5b88b171c4e0b9c32e467d8d961ca232ec02701860a240be868100c90d2e3268289060201ac17381bf06962d6c132865d048d0d2e0df8289069619763438db1043207d2328cdb10d590d2e1268247063a09945bd43018c9a0c041a58ca50cfa30121a5c3010c9a01ac173834b17fe324c58b817d043603243288c2906e633d45d080430cba000c31c806502aa18b436780968cbb0a240fa874b1af60554349865d012d1b3e30d865d84be3812328cc9302fa0a2417382f90226389c5d086811c010d2e32682890602015c03582e700ee0d2c3288b2315a22b4c6048c2d04360324392817301561ab45e78ba70e2a017431686410856042c08b8e0f0d9e331c1f68cc28ca306fc14482e70ca2086c5808afb06e60c7468b824d1b3e1aba328c1bf05120b9c356867b0cfe1c546cf866d0d3e18b4126831d15f62fb40648da306e61c940bb8b911776045c70781a51c86305a1a5c1bf05120b9c1a58b2304361ab433d87151b3e18b4123825f1b1238045d3434b85ce388c0df82890d5a19ec38a8d9f0c5a0934123831d04be2bec6c48e0117210c06326806b05ce0c043288ca5180a323c147831d02fa06fc12686890d6638841a546518602193403582e70ca219746148c93043203345ff817306e60a2401d81151742055c3a581a1036e06e43378c450c3638c232ec289037e19746048bed06e605dc06682191c221ab232ec2190cb91ac606a87328cbb06fc14486ad0cf6367c1268247063a097c6168d9702e605543a5430180d6046417cc2f90b8e0c02326c06b05ce2fdc6368c6318ce0c74147864d16da099412486890d660dbc68b464d97ee31b40be8c63051e0c74633806b05ce01ec32e8b0f019219345e2805d0d6230941b9834b0e9e1abc5ce8d9f008603741268249036e06ec12f80230e863102358cbf70c9a2f14064817d051e0c740898b9d06de088c014834b00ca36b435847518d121acc1a5465d97ee31b46318c670cba332408c8c248e9f05cc720474b819a35c2306c17f0c191d160298dae86f30a1c1bc468b851e1a2a3a1c0111bd51cf60398d8e811f01cc04743b988ea0ee239ac0771b7d1cce1478dd08e6305d470c472f80c2366a396c1751bf51c960ba8de88e3701cc6ff4719851a36822c2c3f51a550196029806480d3014c034406780a6019a2c1c5f50b0916062fa858289d317d42c044e58bee13a21e8c5f709c904f603a813c83eb015c0fa409180e60242125c0770495091e03b8246827f01d409f408b80e6022a02cc05907a1050603a814083f3015c0fc41fd80ae07f20fbc05703ed07ee02b81fa81ff015407f410180aa0402046c07301191c4e22a8416891f1754247448d8baa1232245c5d50915093603b824c864317e419044eb8bee13aa273c5f709cd0c962fc8324864717e419144898baa1222124c0770491158e2e985628abf174c2af45618ba61582387c73d0e591c0e39e870e8dfb1cf438146138e6a184a33ac7350ce9191e39a86468d771d0c3a5460b8e86182a35cc6bb0d711aae35d86aa8d231aec34846658d76199237dc6fd0df51bae37e86ea8dbf1bf436f46db8dfa1b6a365c6fd0d951b1637e86c487231c941c847118e4a1c62385c7250e211b2639286c88e0b1c9438246198eaa1862379c7550e251bc63aa870a8d6f1adc37946e18d6e1b82368c6b70da119de378867685b31c6c16c469f8e361a7a336c71b0cd9183e3a2860e8ce71d1433945ff8ea617fa394c7510bfd1b363a785fe8b831ccc2e046bd8e62170234dc72f0b81186639485c0886b1b3421a43918d7a0e4216cc69b05b1001e30c80068c2f185c00346138c26001a307c60f000d182e30580068c73031c02986389a2f0c740be828f069533d602981730192086c01481570c71227e14e858d06aa0972356c0571c191a6606c80551afd1a160b986848d2b17dc6ea447780fe11da347c04d1a2d10160408404813701ec04d420980be0822203c081080d083e02f820e8417017c105420d80be083212ec07f04b9096603f825884b701fc12d43db80c20f6a088c05d0221026603d8098812f01ec04b409d80f6))) (q (q (ReplayFast.packedGroup 6 0x1140df807706f2097c0b98dd115e601740c98da11c09381e18686ac9c0b01ec02b86291ae537b66c58d6985e21a625d7c2b504322eba1f0c2691ad10f3e0df805700ca18946c38d7b0d76182c3968d9d08560e2c24c83cf07c10ad65fb82b518c5366e14681bf00ae00940168ca90846026c12f82470e321a1c6cf85651b5a18ec6888e0f079232ba6cac537034502ce014817300ea36541b680b2885b366c2168061195d02ce065828d00ae01943128c350d7602cc6cd4b3382da2cca6bec25f1af9378601083be9ba714cc24f81a31ba603fa6cdc42f0c52065c65a45c18d5617025d7c007056a06fc01d8d9b04be2eba6cdc0cd00ee0dec1bc4bb18a22143c07f8de1027d19662158bad085e2ec40cb845a8c8b0b9c32246498c92185a003c2b50432001a227cb671b222e22145c25f0135001e15a81bf050e001c064844f051619645b04c59822637ca61ac1bf1af636cc560c1f5049a2ae6173831306d51a4e0648e0100ca009c5a4428b889e001c06482b5037e0a1c14581131be6196613280270d250a2e227800701920ad40df8057050e01dc6e8865904c609945558aad169203540148e010c4a189c6d68d7b1b66182c6b281f51b3a09342a882f305d20a2c2b2838b08560f341ed8b80851718f4099828a8cb306fc1438719048e15943438dad15810f862b283e11701113e32c8007056a01ac2278dd1177a03743678c21008a01ec08b8c351572097c55dc16d012d2ae60c9805d019206fc02b828700ee091c3438ddf0c5236b46d886411c1e07d40bf83ed05ce30dc61884b10221197e09e865f0499113e32c80070d9e30840228abb15720ad40df8057050e01dc5ca80d51c0200a431286271af636cc3058d6503ea3674123824d0aa2178412f8263063e113a5d7cca5012d2eae2178abf8c0e30da32cc007056a19640354755838e07b23a9c4451a1d19660c480c9037e0a1c32c8d8902d2044c08f825f1b36091c1b686871b5a383c6e88be30eaa0fd401b4659957e011406481bf050e196433d87151b3e18b41238e011c1e381c12f809b1ba2108c5c78bad0236381232ccabf008a062406481bf050e07d46ce82e70aca374456086250c5a36cc30d824d0ea61962560ce011582046c5c74ac1819238047078e07175e0fd41f68bad1a222eaa55fc6cf037e015c14380771ba22efc08d811318b237b45cc825f04c6035470080290c4a189c3058d7b1aca07d46ce85e105d2154455f804718a2121c0784abf95822afc227c44f012d381e0648e0100ca00b45d44e0587ea2eba6f6c0c9037e0a1c6b882471bda2e62068c6510d0d001e15a8007018603445b08ae31bd704646f9435182262d22068c007056a03445808351185f30846c88c3886a337441a88bbd022a2e52068c2b5185e37ac02280d11bff097c0b5809681a301ac15a8c2f1bd606fc14382470d0e1a246d88d8503ea0b9c6e88af302262bac06a80d1167606240508dff02aa06b432c813c9bff01145994deb9bd6109c5754deb86a22c1a617c0d1056a05ac08c803700762cce2128098806f37445f04007856a06fc1438037000e2d845808265048e377c31b8c2f16c238e43478b94800f06fc02b828700ee37ac57182650e32091c2b286871bbe362c31b8dfb02262bcc0bd80d901fe190424c83cf08562ccc1f0838b0726001c0198b2a9bf72b8c4c2868f15d51ae635c85fe9bd704746f5430d8cfe1a7c1864deb823237cc1328dea9be737445a84deb837e0a1c1238ddf0c6e37445c78b511bd300bc0ad808a9a2b01dc32e837904ca2d9a347c02f011500de15a80370d1e2c04617c1151b7d1a3e08e8427822637445794037856a01ac68a8b01007634c45ca8351184206fc06a803b00ae0a1c03b825f048e1a1c6ef86471bd2109c04c815501da30e401b868f185d109e06a805b00f618a4320817f02f630dc5de84ff09f2109c6978c2f186200dc1c686129bd3064c6dfcdd11779345615a806b1b7e2bac1a88b07008a37445798de904be026c206805d031201ec02b811b167a34543188b3a9a2b0a1c03b82a5017a10ac2238445167e2ccc0bf853107d234526f4c351160e06fc03b837906da05ac02281890c9936fe15a8dbf04c204646e88ddb977e36445f34dd5971e37461788dcf8d5a35b434c4dbf80d60ad40df8287048e1a1c3238db103ea36fc1788dcb01aa0d4407680371b9e04645df868f17ad373e08c8be69b9704645c74dbf837e01dc1bc836d007606240aa864d836a13fc04c42b58c9a0ad235ec6df0d7936be37183d08e7b00fc685469d8116000c123464586da0daa17ac6e30a1e0f4215ac2f5184a03343228b0f0e7a03340b9837b0cba31040228d95173a366c12f8da3005a31cc6d0837b00a603341438d73034210ac335866f0c360ad42d0869d1b5a383a34ec0451b1e1a726d1c6391b43055404b4d9b850e01dc15983790d2e000c3404d9582e6055c01486389b1f0fd41f58c8318f6124e2498d7f87260f0234ec69d190135f66ef82469ae306ec01586928c8b0bd461280cd0c8a1cf65b6815906f6099414380770e7a000c1bc4d69806206ec0458dcb048d191661280cd00760dec32e86449abb097c698cd97194b141c04d465d80ee09840dd837885eb19745b6826501860bd4652811d173a34ae0ad80d5005e34860458cc98c66191c07642f596da) (ReplayFast.packedGroup 6 0x1660038c6317ee0ad41bf805916da046408e8bc5173a12bc051842d019b00bc06644af82b6036414b84af188208ac26ac2cf0b52321a257c02f04d23482216c06f188101661bf8297023a2e7402c80a3085a310422cc22b1b9110b601a821304be05ac6cb405997ee04645e280d902f6048c641805b031201ec05e842b00761b3c21d8445190a320463d849f0a620fa407f86570d821b44370805908b213541c5838d081a12141de8c72856b318c5fb800718da0c7415a8b6d085a3104115811905f2387c199889c885b06ec1808e36856b2fdc636817d18c60c740038119023a2f1470f8b9d01b23584064864f188235e46e38155027903260dd828f01aa00d43998e25042502ce0cb8c8480d709ec0f24007800e301403a8c8f18ce0a3402b806b01922c6c7118dd117960ad46158173018e02cc5bb802702b2019431286270c561aec6d4866d085602340d1840d0a5e11342308cb0816701ec06381730326017403a828d00ae02cc65786290d7618940328e0f1b360fac65840b380f602cc1458cb08167031c0b9819300ea0a3402b80b3085a2e9432086bb01ba1c5431286ad1c1e0b9c1fa8111095e32ca32ec0dd02210ad66478dd117960ad406580bf19622ddc03d828a856b06fc03a828d00ae0ad45bb802700ca18943138db31b5235941238269022631245d280d502b6182c077808d0716121420683a9195218c602683bc856b064c02e81bf051a015c03d82b50d9e32d215ac07b00ea05fc314863b0d76367c312824700ca097c0148d8917490a2e0c9805d0c6103260038c67056a001c1458c2b18ce323c0df8c0500ea0a3402b806b1ba22f2c06480c1019e2ddc658803b022a2e9406a81570cba32bc34080350426030c12f86430136182c211838d195119766028c2b174a055c06a8c8f00ea10dc32e86819892364465b465d837e0a3402b80350186190c6bd860b1b3a0e2c2b283da8193319c6028dd1179630ac0b981bf00ea0a3408a8ba501aa055c32f83130cba2ddc1f08c490192342c1178cb68cbb064c02d807b051a015c31486410d761c5433386ad03420b9c1b686528c3736a4334428b800e319c14582b58422085439e8c488517001c6478c67180a374408c8bca819b09a410940c9807a00fc5d28c4902b60f82061c03501d9001e15a800704322ffc03580c3185205cc1bd80c9162e03345b880fd804e056431c40cd85120864066817306f638a45e48cf517420a2c64c869301f90a2e3a28117193503f606680fd02aa068431c866f005a186c64a82b308460a2a07ec0970132097c21182b3192a1a5c0168680819330a45ff80fd17fe30a4066828904320dec0648d69179205cc0ac81a10cd6191c0ac8115174200bc24d44358c460c8207ecb7100f60a2410c837b019235a45e4819300b605cc066807500ae04545d08157034210d433340c982e6033432a8d870c36199c15981a104be05540ac8d9716e1030e15a800704322ffc14480fd0192030c58b40fd856a001c5ff80fd0cba2dc410c8b17004e01943138d65051238a45e48113174203540ad80ec8cbb001c15a828917fe086407e8b171c522f2402e806b031201ec32e817f0d9e32723a5c3910d351b3e1528d1e8d2701d402b80250086011402380651742311464a862701aa06e46b286730c1e03c41d581de8cbb01ec14482191c522f2402e818900ea015c0898ba11c02189421ac6290d750de612f81b703c903f615a800704322ffc14480c3818603f40bd80aa81fb04745d080d501fa38d40fa40fd8cfe34a46b080aa81870bc4055c1191791001e15a81bf051202ac13282470d0e36c46d680c3010601dc003821906f21ab41bd82f117da2eec089869302322bea003c2b5037e0a240558265048e1a2433680c3000e05cc0ac837b034102ae15a80ab16b601ac07e865d02f210d232ec0cd04320dec32e8bf1008a06fc03b837904be1b3c57d874b15762e423a5c0291b451b3e10c81bf019a01dc1bd837904be01ec144805700b6365c0aa8d730e9610ac1788bbb0326116a07ec2b5015608645ad81bf05122fb407e8d8904be044c1238bbb0cb31a1c178865081fb02ac5ad8bed056a086403580fd15f61b3c5f88045037e0a245c88e010c4a36cc6ff824681fb03f410d8491830610d63038c1881fb086414480fd023a2bec08980c91ad62eea07ec435019203f457d44359722062410c807b00ee0a2402b80fd15f638043128d7b0d761ab421582f11776017422d40fd81fa086e08c8bba81fb0a2417880fc81570ad40358007043608640df80cd00ee0dec1bc825f1a2a2ab455581731be6064c5f18ae301562d2432c8117170a1d145c18435005a2df42488e0f0c5619b40d2856f8a66181c5c3449180920fb45c48b811a2235fc2b784910ea910d606681730e8a06fc03b837904c60a2402b80650c4a189c3158d7b1b661aec3368d9d049a069409a85330c1e35141e6843497c708646f9819302e6066c32c8baf822a38e232cc219019a0dec0cd82890342199c15283891869086e00382b500d62ebc6d0821b019a06fc03b865906f60de412f8aba89272f5c5ee849317c52aee0218aba9753110c1ec465984361b3c0b980cd037e01dc02b837b1ba233d41bc8b8f1732097c02e804506f601ec04b809b02aa35cc31c8659005a108c5d44da1819a08641bd865d160e)) (q (ReplayFast.packedGroup 6 0x2dec71c831d049a1a1c6c58dd7022a2d420ddc17d02e630b2054c1551b2e025c580804302ae2baa052c299000d019e18e817d05da1d441264055800e2fdc6318055161e02945b680a9052e06ec0338c2504920a3c0b980bf004e2b1456181c90c4a189c3158e1b1b5219b404581a304be09ac11f82cd027a05043a385ab01b61b8c640853507a10a3e0038bf700aa2c3c0528b6d015206ec05f8067184a05cc013805300ea0a3c31286270c561aec6d4866d085602340d1840d0a5e11342308c80851f092414b80bf004e0722124c17303760a5c05f802706da18e40d082110cd236a464381e58116029e12f85a90595019e0038bf718c6015458780a516da02a40dd8297017e009c1bf81e500ce029c0e486250c4e386c6d4808b047e04f406c824880cf001c6318055014a2db403380a88493044c5e241e586fe2fdc58781bb052e02fc0138b9d01aa019c05381e50393019410884d480cf2fdc587837f03760a5c05f802707c231040e481bb017e06241bf8297004e019410882c904be022c319862f1b1636cc124831306d60b9c34c8bc500ce046c64141e58c4a189c70d8da9027a08fc04541c98c4e36a4045825f074d06ee14b80bf004e05640ad8c25173a0dfc08f811319062f140bd80d90c6a019e032806704220fd436882ce8153015458780a516da02fc0138c6317ee001c636828f063a05f40dd83e10392000432d8c410c5e1894108808b011a019c12f840d03ca2e741bc8c810152309415a81a306da14bc16480bb08c102a602a8b0f18c631b414780a516da02fc0dd83e11882009c5fb81c90c4a019c00082110c5e0234045825f03ca2e741bc8c81081a05f40298075000e12bc05d842b059218fc35980a886f301241f88d8f18e507960e4864301aa0c0407781b7075a07940268c7283772fdc636817d18c60c741478055161e02945b680bf004e014c03a800702b230940dd806500ce08441108c4105320de4164825f0492367c6ef863b0c6e10ac38d840d08963204257c54308c10de65fb8b6d02b62e74024821102b230946318c6d063a0a3c05486af1b3e09341bc824883770564612815b173a31b418e828f0c4a36cc696824d049206ec12f8c41053202a41d3c6610591092e2a081b481530db468b81131c3d029602a8b0f000e02941108c411b8e011425740a5800e01ec02a8b0f17ee318c0528c25018e02a40008c6d052e092c015802918822e740b68dc68497031c0b9863900ca0db4312862b1b0e386c33681a304962f1406c872d0d3204f409f850d05ce0c4c642819706d5092e02e819305161b3c6c68c808003072431280650002000c39941c9863a0a3c70d8db30a26001412640a9818e05cc0aa81571b8e2e746208043037600ac04b809900ca097c3128d711b661bbc054828f049631b409b8607084a321428a8c80814b001c02a8b0f18c62fdc05283a718da0a5c1bf849b188200ac0e480a301963204109825f05920b342d68236893705ac6e341c980ca189c6b281c902d2126c5ce43a7874e05a45ce80d50e6606dc0dd8c41008a09ec0f28661845a321a289c31d02fa04f2052c00700f601545878c6317ee05546e38c4100560e9c636829706fe06240da852f0392028c05080a50196320439785410a8a31ec6428c8307da127403486251b661bbc2898d92839300ac0dd805300ca07245ce811f0226320c3308bc48393189c3398d650c4a01d406a860b03ba077c078825f07560722330c0d902f6019431ac6251b0e03fc24f8cc6874f2c3c6e38c4100560a3c18e8d930d0e36b40328069019632041d38b9d085b010c59943a79b261a1c33a802b03760354109873503be097c1d381c9812e011c6394055800e318c02a81c916da2fdc3308c2502e6056406086e118da0a5c21680c1042200c4134808b190e18d433687258b52379c0d046e1851e0c741b882b48cc32db41088c63023a2e74017815b0cc231b414b837f05920b3c12f87250c66022c06286d18b563202330c15b01aa0a3c18e817d060204f40db81bb0cc231046ef803f1c0609220e4c0550422032601d8d0a80b316240e481ea80ab2fdc6318059184a01545b68007019210b2360c01903d503260608159037600c4134808b0c6619d40ee4055800e2fdc6318059184a0324636803b00aa028c0678c8116661a04620803b173a191601a8d5d042502ce14b8197087101563408c4100f605cc02d805501661b045ce811502422f1464180d91ba61912360c1bb01aa00d406186430c96386c33b8685047e0772340c03b0c53371c257c27b194902ce02a807b052e05cc02d81bb0c522e7408a8121178a320c06c84af1ba610ac0594629837605cc06a80350186084c323825f1c560db41648231190d015603d829702e6016c03a815502ae365c6e38b9d04be310408a812103762f1464180d900aa02a43148645990a065c367462981b205cc24f853301fe193c32b8d9f0d6e092c289c1370a25015602a82470d0e367c6c5863b01fe10ac24f80b3816602f2257c17300ea015406c860d0d7618fc32f8c850cce34a418981970342191434c40c9851e0c741b880c916da056406082b481930dc418e828f095e03245ce8115178a387c06c8ddc819300ec06a80c90e6631040db822b00d512be1b8831d051e05540ab8d93173a1a2408a86b31c3e345a15ac1731b99) (ReplayFast.packedGroup 6 0xa342198af30326017414b837f09aa18bc10882c904be091c6ef86370c1918be0f2828d08662bcc243805d0326135457183e1160e0dfc14b8c350c5e2d0411682c904be18360898dfa89ab0dfc14b807b093602f4583842b042a18d40bf86cf167d121e1bf8193052e0a340aa811302362bac4c28b3d01aa371c5838215006a30d4109864304be03c404b8487008e2caa219c297051a06fc6b48dd10c9e08445a080a79b3e029c12342f585ea0b220f2c297051a10cc041866f09aa18341f0863d022a0a341f0806f04222e6406a802f18ba33240f2463d8d3230840b9863c8d3308ac01f811502de016441d463d8326016c14b8c210c2a04540b7875904623172306c083175d1356337828d0cb613541f0863d032e376c03780d9051a01dc6108c5b1ad218345d88d871ae918f6337828d09aa0f8434c821100b618f40058d0a8c7b196c14b828d037e01dc02b80bd08561aec31d86671b3e091c12f863d059236045de469980de1a3e6e88bbe89ab020c0ac8e39177a00f426a466f82320dfc14b828d037e19bc108811d0592097c12386871bbe362c31b8de90d1735a45c7466f83120dfc14b828d186a18bc2a083e107222efc115811d05922e3c12f868e8a83056c08e8dd488671504219868b0cde15043458b6102e6064c02d8297175e185408a816f0eb208c45c4468b80b6064c03d868b02e605fc3678c368d17016c0c9829700f602f4215803b051a06fc03b8057051e19046ef824704be3292219c4331be619be10a806f16cd10ce32d84330cde1a2c340863e8d171a2c03d805b052e0a3403b863d032e1a6430680d91762068c6f6866a8d3308543408c5a8d171a0433ac215184118f6146807700ae02f42158ded0c7919be14681bf02aa02a46e3825f048e1a1c6c58d690c7f08545df443380f6196c02d8297051a06fc03b80570cde37445de8615032e2f9421986410c7e377c33682470342068c12f836d0a6a0b342d580368867065c5f280b9086610bc5ee80370b56343427f84628c2b0a3403b8057017a10ac31a836d0c2919be01d865b052e0a340df807700ae05540548099051e097c0cb82471b3e18ec6e88be5085e198621280368cb705cc0bd8bbc8a8304642a04635851a06fc03b80570c7a19046d88ddf158115060c4837f052e0a342a0815507222d440b4849b171e2efc06a8215018630d4321439183120dfc14b828d037e05ec06c865f06260dac1738dcf07221a622a0c18906fe0a5c146811d0a822d445c78dc71b2e2efc12f82150695150614681bf00ae05ec1478df31ad20e46108864f0592367c17ac25f048d0a3e02d807700f6365c05e81fd84be10ac6bb40a580aa0a3400380a518122bec1478bed02ee15045ad81fd17760bd40ae826b822a2e420fec54116b60a3c5f68177156e2ad414681bf00ee015c17b8635172200bc0ae873101a6193c32a8d290c2e36a46b28d9f0e2a18fc34e808d01de07f413583a908e215441e683910d9918d617b854116b600f4307830086231ab433f8d290cda1a7c08081a509920c42307c28d037e09a412386871b6212bc3564541851e2fb40bb828d01b6055417ac37105da068433786b5069d0a3e17a828f0303086c1768169172205540c080d31ac2193c6b280c306032fc46c88c1a85eb036c147cb5b04360bdc0c081418282072608e8b9082830a340df807700ae00bc0698d610c9e1954694860f0e2a18fc1c581fd08560f342b283db1821036e14681bf1b8e365c5f8825f042a091c17680d0814b015414681bf00ee015c00380a5039206ec124828f154a2a9c5918b01063a1ccc345865b049a036c13581a30d12367c6c2863b0e8e0bd40a0428f851a0f84147806f18990a3e0df83011bc60a3a124c083051a06fc0ac8e39160230b418e824d0d0e362c6eb8115177907260df850f03922c8c1808de30491072614683e10392313401f8540839306fc1808de30391143e041828d037e056c1d38b23130a0c7412686871b16375c0898af2874f0e9c08e8ba6874f0a340df831d049a1a1c6c58dd70393046408e8b8e832b387c35640a580aa0a340df807700ae001c0e480a503760e9c5918ae316020c746f1807b0cb6093457981a30d12367c02e8d850c760504215850f167e0654289c29901790e9e1d38b7b0dc22d821d3c055000e0e9c01d85131a150e9e0df87331bc60354147c28f022a1b845ca428f8dc22ef2052c1c900aa06fc0528b230e66378c06a824995e6044c57540a5839201540528b7b1bc60a3a052c1c900aa0a340df8007014a09240b482b5074e1a1c123825f0a2a01ec02d828d00ee015c0bd8dd10c7a084421582c9035202f22a0c4d50a2b04645e745138462332a26acdd1095f084468543a79b16046411f42b5837e1ccc6f180d51b95072602a828d037e0ad40dd81c916462c0418e824d0d121acc6fb41c9851a06fc0e48155051a06fc6cb825f048e1a1c6c583a7185a055c5d3844b822a08fa1d3c1551b2e097c01d8d0b037e0a3412386871b6208441bcc2ed0d590ad6052815500aa0a340df807700ae09245918ae3063a05f403d824d0d0e367c6c5863b1bae10ac579805d1c29092602a828d037e001c1248b7b063a09343438d8b1bae0a3e08c8b5084930a340df8dc71b2e097c12386871b1636c408c823f1bae387c5df82150d5908fe6b48bce8393)))) (q (q (ReplayFast.packedGroup 6 0x1ec14b802d0c4a199c6f78bf10936371c5f6815503420db46e4822d183500b6146807700ae35ec35d86ad08560bc40dd8bba804b0874053817f02e62afc17a80a702f605fc0b88297051a01ec099813506fe30d431280651c1e00940168029028201740d180b302ee04e20d1c49b18b505de03d829707d60fd40bb81bb0936316c2218c5482ef124c5c741398936315a09ac07b02fe05cc0b8865b186e0174367413380f605fc0b98171052e0a340df8def0c4a189c6bd8db3186a3594356824d06fe0b9c09981390cb630dc06181bb0a5219745ca40a7843a029c18881bf051a09ac123825f052e05dc312862b0cda068c0c98c3506da04d4013802916c22d240d281170ade2e1209ac297037e0a34135824704be05dc3128d7b0d5a0b9c12681a30326015c03b86bb085606ec00b8111186a0db4315866d026a03f41348bab186607f42d582ca83fb30841168c38826b0a346bd8d9d00ae01dc35d81bf16c20a3c0d081a5169204d408b860b170a0f342998b8109622e1a0d1c28d04be37cc0fe81a301fa1a3c1b682c9045a0d466e88be682ef01940bb8025005a009c0148b7d16922e2411681e9004212541e04311814e0bd614b828d06fe062461a862500ca009c01483511be5068e1468077005609a45a88b6101b20f3a0bbcdef00ca009c5b340a7814e087414b807b051a015c03b81770c4a1aec21581bb037e36cc123825f049a0c4c315866d1af6361c35682e703fa068c147868a83470a5c021809702aa06841b681a306d507f67148bbc837701740c980bc834705b46ac4177843a37bc14b8065004a05dc0d1827b03cd068e03d828d037e01dc02b868f184201740c980bd0c2a10ac0aa86411afa025a0bbc62900f60a5c3478c2100ba064c05e86150856055431a82c1012d029e14b828d06fe06240bb8625186a085c053417783120dfc03d82971bde029c31a842b017a01740a0c49b0d1d029e1088dc9059e16a462e4001814a00040038055014e302410e8b5b004e01943128d7b06f1029e60480a7043a05dc5f681410c4a37bc0328bf10052371c0b48b9082830a340df8d7b1b661ab41a4824c814f30240538bed043a0a340df837105da1ab433d867f0e2a367c336862d048e0684032825f02aa009404b40a798120a340df821d05da1ab433d87151b3e18b4123806504be00a470e408d8bce14743044001814a015410e80a500aa0a340df807700ae001c0a0800102fa06ec0538b7b004e019431286271b6636a46b2824d048e04cc09c8269022602343058c4d174e10341c580ef090a0ea43188cbc814f05f45698ad103760a340df807700ae0a9c04180a71b122e9c06a802900ca18943138d7b1b66182c6b286ad1b3a093412385510bc20c7c18c813301de11c430c868d018609d2000c00700aa02940a0828d037e01dc02b800104d609342fc831d063e2b445bd802700ca1894313862b1af61aec6d48d650cda1ab46ce842b0bc207f45d38113185a056404681a3081a14bc2268cc508ca16b466541fd9c3607f2135c28d00ee015c3438d9f1b5a36c431d80651c1e3674215802d004e0f242b28b7d1a1e2e02000c00700aa02940a0828d0002029c1358c2d051e2aec5d3428f81aa00a40ab80650c4e3594076426b80f60174146807700ae061c6c48ba70052019431286bb0856144a000c28d037e01dc02b831d000209340aa86871b3e371c6d68db10c7637bc0328e0f1b3a10ac01683c90aca31446878c5483fb03540ad860b027e02340778551079a11d41d4874a83cb06b46e34141851a06fc0f28bcf063a000412681550d0e36b46f78065177e009c0a041e5851a38a20a0cdc716a1029e12f827b1ae23132052c055000e02940538afb03ca05045dd819300b60a5c14681bf04d60bd4147811505920b3c12f82470d0e36c435682e7023216440fe42f58326016c1bf8bed02f23064147811506221b3a147c231183509ae0c9805b052e0a341478635085602f403d8b5b04d62fc41158119022a0c42147c19300b60a5c14681bf00ae0dfc5f682f5022a2e44188861502aa05741478b5a86232e445f6807b16b605bc0ae875885eb0dfc5f6819300b60a5c14681bf00ee015c1158bf105ea02f430a842b02aa18ec1478d9f16b609a412342f580f62d6c135c0cd04d505060f2814083fb2e445f680bd06d601ec19a8b5b02de172c0ae85890ee1079610a806f17e10506248805b052e0a340df807700ae07940fe814117da0bc4356867b0cfe1c546cf8d290cda190412381010346097c28882c9183208ac0cb8bf10c2a09a403d8b5a828307f402d8297031218d421580bd00f62d6c178814083fb0db41bf8bed03420bc4328866a83cb0a5c14681bf02aa07945ad81fd062206245f6815d172200f417a431183fa05540f28b5b00b60a5c14681bf0c6a10ac05e800b05eb0bc4356860f0cf62fc46cf822b05e907f60aa81e516b60db41bf8bed02ba0bc45c883110242305a0f2c28d037e365c12f8659048d029e14b828d037e01dc02b81e508662bcc02e819309aa2c040b981fd042208545838b4107c22b8c0ac8725014e19a21f0c07b1b92371c05e836d02aa35ba0fec1e509aa2c040b9828d08662bcc0c9805d052e07f4571815907c21854583800b0d8208b45a041fd82e60a340df807700ae01ec30a80bd03fa02a226ac1e5037e) (q (ReplayFast.packedGroup 6 0x3361088df11681019e0df809f0142028c02b80671c7204cc06a865f0bf20c7c18c80d901a21a6406680c115562d9c01a80a70c86386c6bd860b027e1ab46ce84750bc2154468040cd96c2033461040d981b2030410a844e81b3085461740d19be603046df406782320dfc14b81bf013e028c02b806704220b2412f82470d0e377c3238d8b0c6e1a2c06a80d102b600bc1c880ef0c2602441d48d5517ad03466b48b5080cf028c6f9854107222e3c066806f177d009614b80a300f6009457580671602033c59d80a91ba20a2c57940a9842208545838de5168102960518687048e097c2d582cc80cf0a5c1bf818909362c1c10a8c351ba2190c5798487014d009601d84af0146009403d8067014a033c14580a8816700ec69840a98076028c5d686810c8a315a052c03b172a1a043228c2080cf00ec685823106a1009614b837f000a05541c88025042204646e4863e804b00140aa839106fe062414b8c350c8604640a080a7171d00160c4837f00761932001c00100aa000c0028025014a05b40338ae301822c02052c025000a000c02a81bf0002028c0528b2316020c74126817d0d1102960218067095e374408a8bce80cf06fc051831d1bc6093434486b3022a2ef470f83711a2d009600180550002028c08e81130049001600180eb00aa06fc00080a3000e02cc124800516c22dec0ce8066800b001c02a80010146000c0aa8dc7000a2c1c10a80a4800b06fc05180eb016602a412f82470d0e362c22581bf048e1a1c6d880eb016609240aa8115000a0652059c1550a1e0e9c571802501660292001c055037e000404f80a3000e000c06880d902f605fc5d38c2d01aa033c662806f189a085401d81bf00ae00d410980c304be190c04d8d7b0c16108c6ce838b197a1594684838d198505fe0df831d0e66093406a8689172a05f6359837105da345a0bdc13301aa1ccc0b6cb7b018230b2099cb9501822d2206cc055037e001c00080a30006036406840fd837e01d206cc2b501b2374428a40d9842a332c6c88c4c81a32c8c3588aea8007055400180d11c72371c06c81570ce9036610a8b9881a3000c0aa850f000a02cc08c8ae28167371c08c8215160d00160df8025000a06fc6e38d9704be091c3438d8b047e375c31f400596f600145a84025837e2c8c5798005863a375c6dc824c8007055405280050a1e000c6e38dea800b06fc03a8024800702940aa850f0006046400240a5837e2c8c03ac31d05da034412640058d1e00146f980351b2e01ae12f8212804b2e9c0ab8c2c800b2c8c57982f71b9d000e1d38aea8003015400382a700022b3c5668bff004a08740028ba100ea01ac5b8802700ca18943138d871b5235a40458bc90006075c0898c2902e603f41bb8270800700040038055004a000c0028ba117fe08740358b71004e01943128d871ad22f2403a86271b52022c12f8063022630a40b980fd06da0a5c16682c90b5208da035c005174205b40354075800a2e8410e8bff02aa01ac5b8802702b2019461486251b0e044c0d1406b800a2e8410e8bff0d26371c04c8c451bde18946c38d691792037428180f8800b08745ff80d5005201943138d65000a03b2016c46f07a1001610e802900ca189c339815502b62dc43498dc7012e311412f81b903b9000e012800117fe2b3402a8007054e324c148817d043a0bb4714802d1792311464f822d00060a4410e82ed005a31140be8acd054e035401480650c4a189c70d8d7b1b5207d40db800516e2056c0524005843a1a4c03540039742000c5b8802700ca18943138e1b1af636a40fa800500ea0296045813d027e0c5467e407582b2044c614400385220874176802d188a09ec6e38d8902aa30a41b886390342000c3358db103e900b60dc8def1ace07d2012c00100aa001c58b802d00ea0a5c58b805b17fe04cc5b880a502f60b240bf8283007e069408e811502421b04614865b1792326c06c8d691ba6361c64e8667016600920d2c03f17fe2dc40bf825f17420164017883b011605bc31981191b16068e6b48bc882ff056c0ac8ba1023a30a20bdcbff16e20db41bf8c2902e605640d0866b0c8e362c6b48bc9022a1a645d080a7188905de22283da826704cc0648b1682672c5c052c231193d00b60038001162e01540168075842a04d2016c0011926001c58b8bff00aa0bb403a8b71005a311411580a5026605c601f822b02320be402c88a0814b001c000805517fe324c0168c4504562dc4176836d014a30a40ac8e2d0d322f22016c2ed052206e40fa867f1a52375c5e4802d06e204646144133985205641b88e2d107238f45e440a5835a046408e82f91742056c41b4075962e324c5ff80a5026601d422c8c4480eb01ec176817d0522016c03a8057037200b40fa83710cfe1c546148d290c82375c2158e15179104ce58b8133026b01bc6224133962e00ec1768291037207d433d867f1aca34a46eb8bc91a16046408a82b7174202a4053c0d501850296649836d005a31140f28384805b0bb414881b9061a07d2012cd951931000602a8007014a0004012802d16b608740138ab7156a0d0c14681bf00ca18946bd8db30d5a0934123833900ef0b54350402d843a009401680770c4a37bc0328bf10052371c0b68b9080ef05c403d8297051a35ec61a86ad06fe0bc45f68bbb02f206ec2238c18805b) (ReplayFast.packedGroup 6 0xc8a187c33b061b04dc35043018e7217ca179c7e3060e1fd208bc7d505e61f5405681170a0a1e84057807b00fa0dac0d685070a0205bc07584fb0f3a17442fc808100fe0b542ee87b90f621f143e0846f099e122c36986db0c320c042a485890fa10c062fc808100fe01f41ff8c9b182e0c6439442f59026133c40f42f3853a0b260d68384856b1f7426787e4853b1e7418387a48537046c26787f3068a1f7208dc7f7068a1f9208bc07b00fa045c08d816e851f133c23780db81b61d320b8c17109110a362e885f30e721c046a285b70ac10a2e0ad8b6484e30a6c0e5820a844b089470941d3848210d20e8c1d103a6173a135ccf30992143437286f50a7509662988516813709e404d424d831202f2124c18b0179091e22283de847f0a4c13b81c504b108ae1158b21043a31a2115c21904462c5210dc5dd0be5085e30f873e842715c4107408b9bb2022a0fec07f053a02f20fbc18d01c604420f2c4ab03bf110c1ef419d887a06720e4c35305b60cba0dfc54b0ac1069623684c10915068e2fe85fb0343152c6d3419d87360f6a0cac55f03031bf438b417f877600441e1417d88ae05ee366861f0b4d05c636d872882db1b54380855f0b7612220b5c10b02d317bc25e41418bde0bf209fc479092d04f636681398e22160a09ac5ef02160bf2099c255066903f60d8838481e31bd429c40ef8bde042c26b84b681b71b5c24540d9858e0e2206ac6f30e8d034615d80bc819f164c066c5910179032e2c980bc818b0a942cf40c3858a0e22059c2c5070d02ae6a585f28153095419740a78d921ba2052c1c504b5028e39d8716813f0b041c140758a1a1a54035c6e50dea370429d40698a9a160a033c46f09d5015e03d80bc80ab1c2c34d403b8342186c0454037808e026201ac4ff081100a60c58438800f00ec04c4005853216ac21d859e80070e7c1ce85ce8003001c02a8001014602840018005162e031c06580bf185232645b8842d17fe00dc5d0821700520a5c1bf818900ea150c0aa81b48053085c0dc8ba100520354649803517920bb40fa867b0cfe1c546b2869f0c5a03c4187806909a2046c64d403585ee375c6b681f4800b000c000809f0142028c02a8007000a30a401a80cf193203045b8803b166500d66148bff159a2b3c02b8ba100de03540ab8c45037200d405386430c96386c6bd860b0cee1a1409f8475042a06e40fa81f70aa2077416a833905da0bcc2e08320800b047402a8001000600145b8806b17fe028405180071742056c033829706fe062409a807581aa06e405386431c3635ec09e8ab903e901ae10a8e3280cf000c5ff80010146015400380ab19260bdc6eb86550e2a07d40dc81711889001608e800700aa000c0338bff17421a046228035000a055405386431b0e35a40554005837204646cb8bc904be00146b44067842a00de24d8c44800b077433b86548007000405080a300aa001c00180c7019602fc0028bed182a2d6c01b842d172100de10e807b005200dc14b837f03121cbc61a8c110c4a01a41f383ed1836302c60b85ad084615142344037981200a40df803717760bb4356867b0e2a367c316824700d2097c0b580970236011c60b83f3181500de17b80d30d5a35b46b040058002000c05f80cb018e028c02a8007000a2d845c18037043a316201bc03716f60a5c1bf8067042237c45c44067969200dc5bd818906fe0a5c0148c350c4a01a46f9837f052e046c5c28b8907e60fb42d68b7d17020b34688825f0aca1c6201bc21d01f9001600080030196031c02a80050086087401b8b33186500de02181690226198404c40058002000c02a8007000a087403d80cb018e00dc619828b1b7d00de14b807b019606fc051837f031230d431286430ce200dc014806900ce01ac145814080d70a5c0c480a306fe30d401480d50c86018c0358155018501ae0c4837f052e01ec05181b50a8a04ac0dd845d00d60272033c0d50272029c109815501e2077c12f83b1012e011c66b403780f62eb46e8828b171d001600080030196031c02a81bf013e02840518057000e00146168b9518660c7406a8029049a197c34381551b5a36c43098dc70716308410b80691b3a0f1c2b28025186100160018055043a000400180cb014601540038005006e00a407e8075008a3134109825f02d6019a03ac0a302d6371c04b806b1899019e212809c806f06fc03a8ba6804b10dc1ed4005837e01d466240038002028402a800700062bec0028c09052e00dc5ad80c5018230545f6837f00ce00940e44067842237c460d4025804a0bc410d4037807600dc08e8bed019e2ccc60a4037807612bc3408bf1172200d4051821304be02ca002c037000a2d6c060811d17d900de0508b91000a2d6c0608bed05da009410a8300804b1ab433f8d2902322eec0698d60800b00145f6806f17e20bb41b882151c0d00160c080da8007000402a800700060a5c0128005006e2b8c06280c116762c041bf80cd004a001401b8ae30182109c5804037806e047406c4037823a04540684005804a0a5c00280370152085459d8b07019e126c58040378086374457981131602033c5998b3a800b010c2578115000a010c6df80cf166600da002c1690009009614b81bf0142028c012806715d6261457180d5018a030432f8b3b16020c4c1bf818906d60b9c0528db10d5a))) (q (q (ReplayFast.packedGroup 6 0x17e40e985ff022e0d0c348827306e100063c380ab005e0a3c3e284ff09ea0b542ee83390ba217e4000808100fe1da43b5877108de0bd2000c2d5067217442fc807b00fa0004407834901122d342ff82ef062100062ee85d1015e020403d807f003201f42c485490aa6083c000831901121d34680830f0dfa138c4098823063f0ed42af431990163404237880c861f2d341788b5485eb16242a48d00856b0bbc0e9428f8a02141414742138db61222055c787042602ac282878704260ad42ee83390ba217e46a287390be6134c3b240ab815614bc14740ab856a1da426785dd01550a3e03d807d035a05bc27d80eb051d0ad629783390ba217e403d807d0ec2141415a87dd0e521b6c0d6816f09f603ac18f42138f0e0ce42e885f90716084c3ee874709ee1b8c3f181370d2a1f8418c807b00fa135c5af80890a061f6a109c38b02aa14bc3c383390ba217e401782d50f92351439c83910426086c264881106f20bd409b839d061d084e3c385d1067217e46a287390bfe1aac16a84f704260c8c09b821b09a6200a109c4f7005e1e1c1c583910ba20ce42fc87c91a8a1ce43a386f10bba084c09b83a908f2179c26b84b9078a1654412854b0acd084e1a184f7005e1e1c1c583910ba20ce42fc87c91a8a1ce43a686fd05aa1774057807b003201f408b83a7075211e42f384d70972084c2ca8373104a09a40df43a9903613242f943a7868613dc017878707160e443e4852f016202b4040807f073a14b430485c30b110e761a1878706720b5408b85d10bf21d3437e87470dc600bc057807b003201f42f386090b2a142c10784e706e616ec13485608723174419c85f90f921d1c37185ff0d560b540aa80af003201f41c884f7073a209c1a486950646207423c84d70bce12e410982ed05de2ee21cec3390bf21d1c3798241073715342c04391867217e42ff8691102a09040e98117068604dc40984f9101609ce1c18089054e09ca1c5c787099e0e2c36d83910b6a177424487e707621f621c8c4cf01570ce42e885f901550e2e19c85d10bf21ca21b9cb4d16aa0bdc5ac43718ece04dc40643518eee076c3e4434987161dc2147c3390bf217443e287b9051e1f021a3c46f09150c7e245846f0fc50bce2858608805f00bc3ea429b8892046e366861f0b45045e2fc807f00fa0c945598622810f01ec005807f00320a0414182c103d5021612083250b02016638886a6805f045c3d085f9002e02b408885d106e20d0c1cd833b00b20e44017831d026e02142f38379011a182417984ad1b7a0e0c1a882a70d9a0bd41a6850304e60224406408586f21e52017c0ad002e04441cd83430ba202bc03d807f00fa179c0468609095a00bc16681b5010a140c14d8c0718022d7c5f7826506e61e2a042c11b067617e4058807b00fa11941d48085068a1ff43c5845501122d72042c7ed0f121f5c157807188aa05ea017c0ad002e044419d85e70686182425684b1011a17442fc80af1b7a0e0c15382cb070a046401783c30fd900be108833b0bf2020403d807100fe01f41a38349005e0e9c1ce8bff16ae2be45fe8087010a014c18f8064873b0cec2e885f9010201fc1ce83c7105620c42678589102e20b42a4813f074a0f2636687050abd0f1e2e883c38e461b321d3c5d10f321e5c26787930a0605ec22a8790873b09041d3439180b21e8405680170222045c1b8839b06860e446de839d07050eee0ed81be873b0b1c0568017022201fc03e83790b1a16ac2d4839d0f121fa43f18241026e300a1cec019015e02b400b81110b1e083c1bc807f07760c7409b877d073a20921ddc019015e163c107858d077620bc03e85af058e1e0c0f98bfa87770d241a38019015e02b400b81110bce0d0c2c7820f0c1212b4046807f00fa0e1408c802f074e09041768bf4874f1e5c269878e872301643d080ad002e044408b837107360cec1a185d10bf20de4046858f0b1a0bcc0da811b026e0e9c1a287fb0ff20e443c543a780fe01f43c487d70fd2067c1208bea80b301ec03f828100b20e34056801702221e8408b837107360d0c2f38379011a18242c682f3036a12b42d585a9026e0e9c3f483450ff50e9e08d83a700fa0ffc1d485030536307a1d4c7f1068a1f6a1d3c08100fa305c5f68537182901663d080ad002e044408b837107360cec2e885f90d9a1c1430f805900fe01ec14181d705020a9c2d2882d10620a762a6856080b30a7403f807b05060a04040800b058201621cdc34300f601fc3b083450ec6179c04686090eda142c1cd85dd0ba20e9c3b981cf0ec90e9e19c85f90b1e16343b787710723153c12080d581aa16021b8c1170f42005c0568111053a0dc41c8439d83e631921c8c7610bba174403d807f07220e6e3ad828105820c243ac43918ec20b542fc80af010201fc00c807d0672074c2ff87710d5616242a983230a92083c680800106f2138c3b5438d80f601fc162828083a717e419c81d280ef17e403b437186e21e821c5c137104d0dc600b80ad06e204441bc833b0ba217e42ff86ab064604dc3e04379810201f423f852309e50dc616a879c86a301ec03f831d16e6056c5d1431f8862356a017c0af010201ec038801900fa2e4c60b8b5f15fa0c24176802f00a602fc0328bf90c4a083c35d84310ae2304a18cc4d30fb10c3e2e885f9099e0c3c3b443118d56) (ReplayFast.packedGroup 6 0x15342fa85d507911cbe37e855e880f0b6c1a98330857717b417d4045808a0262034c4f900d213ec15d85fd06ca02042c88dfd080d0aee05d82bb080e0a0400880988e370c24443464592060c1c46b46438476001c14244ed8616222a034c18100d10f3622883cc83030d5430484ed0bf501a611e84f909f60fec2c787310c8a1c6c321863f0c9601a438b81810dfa0cfc21383b51205190e2ea872f0c861ad2398c3610bd21822397c96f027a25b206dc46d01b51cb61da84868303212442883b503011c962fa8d448e3725cc33b864312f9116e44d830511d100d601a84f9002a02042fe83650b22116a2fec5fd0c111c660c2818906651c56197818f02991c4e2fa854d1b491bbe2fa854d08791b9626585f28dc3179c2e746d18676211a367c53b0d9334dc2f946c191da0cdc48046bd8ba2174c4b946bb860e264235cc54b0cd91ad631b89108d6317443e9425d85260972357c30b111902d600881ea806b141c01a4015802a02d2356c2c105091aa64a586a1920a0c1c46c469f8cbe2432340c68112151a764b0869b92120c1c46e468f8b6617ca05ac0b5081500d627c80350d1d1a6610a85688d271b6c383468f88820a7c12e802108151a36429833f121d1a2e26784d114991a2617e8687831a038c0a64685860e238a340c30711bd19f618388e68b0b0d8431b41fd86aa161201ac03509f207f233bc859067e24520fec58506ca1104205801503f919d609883308ce3152c1e446338e3e168a09ec54f0279188e22b85a28843115c492435f86be0bf201ac4410069107626484d314410e8e24185ce865b0c2446f41818a9a06042af4251890604340b441bb8376049201ac4f9006a102c00a824f010202f41b286090b8e0cc209cc19f1a9100d627c840b0ce208f4098832d04a20b0c01a813884d734fc2f9413987460e841fd85cf0cba17a42f38623027209ac42c883506122102128c4f90842102c20e825084d70cfc319895b12c625cc135894e84a30a1412886750b5d09ae0cf826a8ceb007c0a68185031a004407c81eb045e0492322c6470c8904e64828909121a019c2a681390dd119c6128889f0c751896488862512f919be4428583861223421bec6b906f906060c085828cdb0f2c2b3466b8e1e1c5c2c14669876234d2333c7410be5198642b833f1225197e18388e08cbb17442ea894a8cb70134142413d8bea04f232cc19f0a85195642b833b11f919462d88d4486330c6438b464f899a133c52b464d8c4e23ac19d88448c97243419f88508c8f212c19f89048c8b250c4a386438ba618ca320c4570b4d18fe42a833f122118f614f825c8c770b141c145858c1217942c246398e7617ca31bc30711c918d648988e7060e25fa319c5f50a9a04f2317c8f706762142316c5f90bea23ea315c4cf0982255a314c7a30fa60c1c3cd4627867e0cdc42146258616225a311c97d112e0c244724621899a133c494461b91f60cec42a44d591aa0c1c49443cd875e0f32042c33901090966217825889471124251416186760582257c4af09a9185614b824c8a8306442a0424b8316092a309c04d077d183e223860d853e02f2305c4550a7117f62e3832e8bf7171c69942fb85b60bea2e4c01d001a07aa2e0c5cb0ae5161e2e682fe8b0b110414f85870b3d07d60dc821503e9144e2f3847f0a4612ca288c04901f112b61a088c88517144c1458bee89470fac288447788ee2d142c28b4688ef12b42514065804e01920e5c5570045022e0e5847680cb02fc04580648b5b179c25945a98386083a2b7c25504fd1546339867a8a8b11bc24445439a8e14fa2a0c4ef029900ee060803a8a2b1eec1e587ca8a2705740ab8b5e8a2333541f88ce4860717bc181450f87c62bd210bc2170b4513ae31085f289c7195c35b851689ab33541f98ce6895f0f9c1f68cde895b0fb41f58cea89572ce41f28b3088272cec2098ae4889f051422744718bd211c2251cce507ea339a24dc5c90b8612e2242c5e70909124e2a5855e8923115c3d3448788da1222242c06100ba11e425c447586aa0e1a238c05f00ba0d8416d830281e30f84078445d8bbe1af4251445980be01741ac82f8889f0b6c198444d9a4e0f6a20fc41f072a10120e6c1cd0411112e2cb80bc887b1b3438884e888731aa437584e6886b1c4437444338e721c042af44318bee0b5409b8d3a885b0ec4213c54d0abd10962f483590c11108e1d7855e881b06240fe43e1899a0f3e1d8816c879b152c2af83a9882e0e9e3658706832b15340ca84e8873b19f438943918a9e13a21c5c383054e16921a4c001071a0d24000838d010201ec03f87d507160e442c4878105020a0c2a482a703ae16941b98560872302c4057859e87170c243ce43738dfa1c821b8cd23037d0d2641987ed06121e1218cc6fd0ac10c463a48cff037d0c3e36e84a480031e8400087d485eb076c2b142b58a96174c680428f851e2d4c2078b4e851f10442098bd8844b115c08d411788aa3502000c0010f3902ae0d9812880031e1c017828f00021d7c27b85d10f820b5419c85f900f6002c03e81370bfe045c35580ab064609a41a182ed05de0e0c5dc8225176d09ce1638d5083a706cc1c240ab85aa2d34177832280030b54017878701560a3c2e8808100fe1f1427a84ff000209040e9876b0ece0ffc15a8bc883a70b542e882410672)) (q (ReplayFast.packedGroup 6 0xb6430b42f58762287a14ec3b105e909ae1da83b1142d06c60d887f483030d8c0c042678c3e1fca131c4e9086a13920ecc5f50fc1073e2f585cf039715540e541c982161cd20a2c94d0996247a045c505128d01ae282806a80eb17bc683406b8116258c0e4808b039e1f9c098814503b2133c03a85e70fc6142c267835500d6256a03ac35512b601d44a741d98116250a0e7c1c9011624343eb865e8393022c4b940cb81d60692045c74b0bce13ec04581c90fce1f8c03e81430a5222fc41b896703b225a43e180ca8393022c45f808b039213ec41b890b12ce15342e981cf0d0107be2a685d301a9073e3ed823d067a03520e4c96b01171d2c27d85e7039e07bc131826703921f9c3f1808b0262142c26788bd115e20ec2ee826a8393179c4598307039222ba133c35506c21d42131c1cf03de1d2c131829d04ce13ec2f388110392133c19e85d31a8a1ce43a4830711ca1a142c781d90c910a7613181cf03de1d2c27d85e70fc6142c29487e7028604c403e84cf053a01ae035883a8d4317743cd429d90221efc4ae80cb03b2257a133c5e70392244427d84cf0fda234c2ee8aac84c7073c0f784fb06aa0d8434d8263099e0cf43be83b10f2d098e0e784fb03de0d541b0869b08de0d544888a7f120107be27d81cf12c225f42378a7f125107662e981ef1a8a1d1c389871f0de61694130839a839f1d2c27d85e712961a843f387e300fa04c40a1850b0a52022c45c88d9105e177449f87b30f6e20540e789470ba607bc39486ef0e8a1c4c37583ff007207641dc84e683df098c38f870103de0a74133839a902b1ed406589488d4320542f381c90d4120561b086a08e97221c3eb880d154e205455987d70e96203c55a8811099e261255ac1450fba133c31b81450fba17d43a581450fba203c4c24ab3902a2a9c46489570c5625f419e846d0bea05c41da85071275205640a8aa7122a1f5c3f684cf116624444078aad954a17cc6a682670e7207bc1cd4815954e205448a4a2588da289240ac4cf028a1f74488880f120e17d42368d4d144a141c40a4aab8b2214b2553c94b0fae1a82552c5f319fe0a7254cc4bf0db6151254ac3af123d1b166d786fe81e3133407844c18d8a1c1a18cc4c10e5909b622a854284c715342d2826304da0c641cd47098ba61d12348c6910e112a4e26683b10a890f0e157833d07852a361b985a6950b17dc2fa8a9481e3115c078463388ae0f84319440b899a0ec4237840a887f10fc296475b886a13a220bc3ff0eb6105a540c3ff082d243e2c7890e94ff13341094a7b8ba61c4a518c6930ac528961da840a941f0a8c0e644658172118205dc46501760b32504c4810dc1268e157833d02f5268624085ce930b0cf46a648a1855e0f0a44fcd0310751fa637184e68e4f1bec393471d8de21c723f3c3550fcd13ae2ed84eb1a6919f61d68d348c9319f448940ed8c9203b20e2c1c50fd122762f387e2910f0d54164483b88de139a181c10b060520e62378cf8906f17dc2fa8a92906716d40b84831922a0cf4464471b90620c1c38d483191060c2c469482f8bee17d4540482b8bba17644d14827936213344cc481f903e2822399c733125225ac266894a8e67209c3108732904f247c2688940903f134c4f8481d934213444c7441d903e18ac20e881c8a6b33ac61e853519dd2096170832e903f2094411881e904b29ec54284cb1449208e26284d11461207e52784c31519207653f84c71459206e22a8457122d205e264891a902b22dc19e89029027153c2c048118bee17d44ae480f8bba176c46d480d8d0225aa22dc45b1229202e462833d12211ff614982ca8ff701f403f83328ff3111c68d47f788f21b82170c2e105c6008a3f3c33300fe1f9a2fdc5fb0fc51fd61aa83848fe7115c67b47f18bee17d454c47ed8bee17d450747e98526096a3f3c3550d7e0a7c19947e5888e14b23f1c3550c111f863a386e319f1102622a845114850d4e22884d30a71072616d840881170d4c0e485ef01151f7616d836106611f6e16d8361065d1df62fb877c8faf0b6c1b085e908111da61a9838483fb07f43b447c18bee35323c7c4c909a628da204c08b065d00563c7801508111e66185888e8d0b1a144874797860e23523cac4510a711e4e26985610f2333fc2f940158a0600523c7c4f700291e2e26989168e6b080c397440b80d2109a109c3b1085a01a61098706806b1cd441e833d10890056034878b006a00540408441081600842c9825b0bfa0d9405e478b80d2102622084088f13191449d4783876a05c23c0c4cd076212223bec46f02e11dce1da816c8577080c15d477191260c24470476f829a1db600e825a8ed70ebc48c476986aa17f23b3c73f0e16159a034c4f900d11d960f98c428ec717644714761858e0e0a399c4d312311cbe16d86c78bda0bfa278c4f10b9d05c62ea8170887b11fc20cc5ef021612da0c0c29f065d022e04582fa80d313ec0c080690c8e0fec4a389430ba61bba034c0690832175427d8181109220f442a8851108a0ed419e8744883301a40c0858f07f610f449b88c512de25d41da80890a96106439786c6887b0fec39a81550baa163c3b087330bea25b4325854f08791d8649988b706821bba3adc3a7084d1d66183890c8ea322bc18388b28e970c1c45747458a9a17d41e4473586820cfc4594733876a) (ReplayFast.packedGroup 6 0x33a208cb2d08222caa019c28f17ad00c6013803100662c125eac921122e0ed448c4bd18bca1822329c6530c1129a62078d408faf1d342db855e8ecf132c1e587670e9102660d980c280b3160402c83208087010c04c43a9875e15341d4842288131f5c2048a68883f16241418441083d2c26110821d042a2c225e7c4cf1a9910d621a8560979709541414b7988aa168a1afc10705b60d7a5bac2c50b5d00fe024803f025509961ac808c84c309945bc8b6b04c22dd221fc191087d0bf62e285cd05f92cde59783f1166d2af60cf8abd0cb12b962a58ae48e5b13143964bc985820e2244fc33911e90d3e12a858884df17dc2ea889e849b0a94126426985da0d3a132c265192209a4625426584de09946234bbf85262efa5e2c46309fe119a5e1c447084916ae2d58466977f09dc1654b438c0e0e02597cb43165e0fac66d4b4387c60f9c5a146678bea199a4f0c24103dd23ae19c833d11d516a610685a90475050641381408dbf17bc25b46678bee17e44f041c3807e070c0f544a5894a1b7c3334bbd808603e25ddc04b01f1196619f86588443310c1108b148b9f0cd40c7832e864f173c1938588829703940a5485f867e0cdc42f4bb987d60f8c5984bb780420f025d8c19f02c12ebe3d083390f0d1b765d286dd17392eb63af83410f0d2eae2e88d48974f115429f4b0f88da1314245428b85162c3a5d2c07b00fe0a0a36ec00b00321b740f5437d866e0df25d1c50b08491d6e1ff875b07a12e86058801b07b12e7603d807f05012e565ca8355058200021b5c0af015a00041b545c18b8e17025ccc2db01e92e5e3fd8b84972b1fec04f80009727008400f82e48f23176c213c791084d2e4612a8b8f81320a0a5c4c3411a892e1e17a894a970b0e340004b83929a255422b891a911b2364184888c970322444b181db117d2df620d83a70ac52dee6b1855e953b147420c464f950e193c54e4a8389a22a0a5bbca470c9e289a5b9c44509652a0e2698a8284c70ffc1314b71956a10925b6c18b030a17ea5b3c2a70735073615081cc96cb0d6404f4b6186aa0e0a5afc36105752d760b6830096b7003c6f04b5987e232b2417c82f00452d5e1ac842516a70e141c18ab5888e2ad2546c22104462a342b14b4f8bce14ac30441978322065a5a6c47f07412d2e46188f9048225d239bc737019d2d2623c8b418bde042c25c4b3f8bb6143469c4b3d89ea14040a640ef88f203ba362c46f0a9a0ed42af83ff0d8910b621684d10f2113c627883348a830954199832f0b9603942a0858896770a841044b338b3e111c3044437886e0f7a591cb23042a087c6344b23989608646214b219566182258dc5d51a892c5e1ac8384961f2d2c5c98159172d2c1e0ed89729603137c0a64afb801a2bea57ec2d506452bee00f83be8733008400f82e507310a8e151820c86b706cc28e835b0a8d2be6085812c95eb143429d4af3809a07b22aac55507aa15ca146c5d3051a16cc2d88da495df17342e384b695d7114c1d78ae58b460dcc2af4ad387621344568c7910ac5159e10182f880ab01542b347cb8e7e1d223d6c2f902320e0239bc1a906ae0e021cdc54d0e0a1c441cd856081a7060c24f80d28dbb0b0c0f6460586763532065c7bb0f861f4c2ed84c90be61ce43a086d50df6032c3d387c30c0a114428187ac81971eec3e1805d00b613743da80cb0255181627b85390a1a1efa300c1370d2915ae0cd87f48a2b34f419144a78f86179c3dd85150a1a1efc253846d09ee1ed2253c5e70f761f0c2f4879b0bca1f2c3e984c90bae1e9c3a483cb0e7e1cdc38586dd094e0bc42b5854b0f8d14562f4879b00c2017c02e86010a2a31fc3028bc28a2b179c2f285150f4d18062f4879b00ba1804178860305da2f42302c60505de31aa567c3e719b92b362698dbb0e912b162f3806100ba11fc29184bc9587172c2e182fe87370e6c0eb823d04fd15c604c8284863b15c418e4ac18ba6351255fc2b901792aee1d6877c86b702341ae835b1b690016002838083030a7c0c0833301ca053255cc5f90676351255bcab30c120e141c18ab585320922559c35d06b602f2556c19f0a752a9e2578b46821b043425c8985096d20be413882e94ff040c17f481d8bda15ca3f4c81d0fd129e616d8074934317bc4d04a1792020c2c4444a0d866e22c21d1c88909a62242198c5eb074503d603e807f0669013e07a804e81ff020407f4197832e0cc207fc3950045034e06980fe917b0b141424837906e23221d0c3a10809207640e84d31179261622183da92bf12fc25a841c917b26244c784cf13311e663cc89068d5f1abc482483791fe09044be482f8bde0e8a413c2dd104d118621d8460904f0b7c011431d8546082a0b3cca3199e0c7460f416382c6059c097481f88a214fa40ac10b083212d424083da8fdb042c17c47e9904e2692070c0e113fe28342668a1281c3207c26884cf13ed037e06f80e10b9d1f864b588910616242a3dbc4510f6d116e38d845a8faf115c2048a168f6f0eb42668cda8f6724544bf82b111351d463a884d1098a246a3a8c919099624f2391c7230e9713442628a2e8e4729e42658a228e270ec43a246f397b22bbc1f58bd48ddf1534211469187260f72274c54d09d11a062f987230e7d197e2ed8d4c85eb0ed417a464986aa023230bc7e90e8d10d6348827485b3))))) (q (q (q (ReplayFast.packedGroup 6 0x115c49448c5857216d46a6489788aa169a42ac4cf068d06260c48b4e8ffb03940a7818f02691f3e2e887448f2b1afc09346eb80f609f235fc01f002203e235cc985093510e621c8afc8d1f12ec1d084b88d1307840f18022868b0d1457e44ed89da240a33ac96310a2067c486463791be134c46a460d909e0cec47a40e581ca05422f5c0f301ee008a2c3c7fb0d7d161613c87fc8aab0b1413f454389ae2d220c6c5eb0aa9054e0c6815283030d8c0c044ef8b121114306443f89de10fa29dc0491a85130602481ec87a317142c342a185422cbc1f683e907ca2cb2150c2a107a20fcc1f78b3487a333441fa8b2885432cdc669420d85420832186c54b098a0c321bec5f906f90dd61da84cf16b9022e2e884cf0115086e2e8874d1a9a1bf42d9842281fb134c3ca86f50dee1c0439d868f0845022e23787290efa1bac53483d0800b25f400289670116254c26485db0be603f44bd89250e7e1c2c4b7858f0d7225d2045c97d043624440458925060e23941ba83610c5a25f4002896709a603f444b897a86eb25f410d8911066e161447d408b800a259c07e897b0b1e25d44be85e70c12142c0458acd1249022e492800512ce0dd44a3896f0116086c488819f10aa25f41d88507126e114429d8377084320cc5e74375843624440028967033e141442a417d8e02174421185b71a89022e10d8911000a259c0cf885512fa133c04540fd800a259c21084a512fa00144b384c1128e133c2e8821b122203f41ba837b0a8503f631b8975094a25f400289670982251c26785d104362444312830711ca080c07e85f30bb6254c53c88fb066e05f449240fd92de25f400289670982251c26787390ee624dc252821b01fa141c31f463792fa00144b384c1128e133c3a487390f9e2492252c97d000a259c2608947099e16c440885f30e821bec252867485530aa42d244a58436244400284a512cd13064be85d1000a259c10d89110982254c23c84d70a0a215431f819f0a0624dc22a84f7102214f428584190c6d130634484c1126d1a26002896712fa13242ed85f30e821bec344850710a91a26002896712fa132410d8911033e19d2260c97d000a259c2648455167e1a221fbc4c107ed202e2a583190d260c7a29dc3ad000a259c10d89110b72204424486d50dea14fc252c19f09f6215210dc97d094a086c4a985db000a259c264853b12f6085e10b85f28fa317cc30dc6e50e7d129600289670a7610844bd421b894a086c42a85070c351f3e1f0896e8c3724dc30d897c8dcb187c5bc461b8c361cfc30f853b12f600145bc89668c371f3c3e885f30bba2d5c472421b8c362f7407e853b12f600144b3892508ae1bd439c85390a161094472821b12f9186e2f381550f9e1f4430d83550fc62d3c2918529030202f233ac4210a7d14ee4b784a512fa202c4a9800512ce19d43e787d117da163c4ba87490e7214ec286895d158218b42fd8147019d14ee002896712fa2fb42c789750e921d0437d87390e02152c21288e51016254c2ed85d30a76066c37288c507762fba372c6e501662f641aa88fa97db1f443e78bed102218b4293852506aa0afc1c14bed92fa202c4a985db0cea3532405c97d0cea202c5eec5e710222f7431646e588da1b9244bc96f10172b0439c87490b1e25d23eec5d91a99129625289248e9f164416286e795660e0a33ac00517da19d431d46e5928e11cc344c4f712b919d633a83550c3519d60028bed035a030a30bc3550c751296002896709a625f2186cbf7090d093e6a685f30b6e10ca103c271065d075610381d481fb2b044b74005800a25f207dcbf70cd1001600287cf0fa2148428f80fd12220c1c472874f049e03f4488830711ca1894002851b12ba14744a984730bb6147c2858897061a0be407d8505128e1314252430d8402080c2cf424f81fa244418388e50bd2001428d824f000a146c4ae88550a3a254c23985db0a1623ec09b84e70dce249439d86e4857717a4127c7dd05b60d8434440fd849e001428d895d0a3a254c23988110ba2142c3e787d101fa215415c872911f61bac1aa8be309ce171c33a42b9826e185a07ec0050a3e1f3c3e88ab301f9093e002851f0a42225c3e787d1057206bc12787f5071223ec55f83391189093e488880b0c4a0cdc18388fb11ca17a43ed8361049e0aec59942b98f9e1f4442a863f0c360d043fa8b61118a0ae4124400592fa00146e180050bb612fc26d8925128e17cc5f88738853710ec126400589fa140427a8947102225742ea8bfd0a8e001431f8897053625ea002c855084a2394002834306aa23ec30d82d5061900165e8800497fb25f4280885509ea204427e89470baa13fc49b81b312222fe436b873b0f9e1f445fe8bff12a619f44924bff849a02325fec59b12ea37143a44bf9867e1d3244bc89712f92fd62e9854b1a46108a55dc4d90969225e44b892509fa140427f84f5128e18fc49b895d09a22aea44bcbf5084a23941848273112d2fde349855e97eb14843e887cf019d2fc636a866912dd2fbe06c8896966f2cdc6714bed918a0ce41a088fb00d621522d5c43b0b552fae2e985d5144d2ad655a85ae97cf2e4c001420f84660a841074be582ae35225a9cb530c112f8e1aa8b530fc510f6291843c97bb148c3f14bd98bf20b543954bd7898e14346a04b2b8bea05f2582cab3169e) (q (ReplayFast.packedGroup 6 0x28ea033c7070db61bfc371846f00ce1514273848d07fa127c0c180d30cae1adc28b82590a5e11a466e405d8b2a245c48c805d0aee0b4c235817f17d6064c1da8c0f05ee022c521824905e607020c9c0090b8a01844038a5714a2176419389670fba2f3c51984bf148e1204046851d0b2e05dc1ad8815096a064c32942d382fe27244e089c5076a0b4c0e082f78b2e0e8202ec595122e24642bb817f17d6018417f83fb097601741da8c0f06420c8c23783b505ee04dc18d8315062d01765f58061147a272452b8a5108de0c9c3ee896700ba12fc519850b0b590c9e5288a5514ae0cec4378501148e133c30d874885ff15dc0bf8beb05fe0ed4607808b14860c8e4e78a6114b604dc2ec887506ea1404526408b876a01840458321938a291451f85d9141e0dd419d8a3b0a0221b2045c3b5181e336423781c109c20b4c09b808b062a0c6e438850108d2292422a8cdc862b01842a58493141e0c5437f408b876a018418b8a5d10e227ec28083370116292218bc0610926095c382831b0f9627fa18ac061062e0c5430c8cc10bb217841ac899886370384280886285ff00242bb8061147a27244038a5714a20bfc4fc831b0a0221bc19d87dd12ce12fc1ad8a32863729542348a4708aa133c6748c1d0e9213843a086fb0c150bfe2ec8061066e1f744b38bcf097e28cc1838a47153a264217bc3b513a2272c169830d0926270c38385e7153212ca17ac009156d0bce3038cc085a70ed44e889cb0bb20dd418689c70a3a270a12bc337141d092603089cf14c2296c18d85d90a962dea10bc33b0fb907066708cd909c2303a096c9291232248c5ea8921061a246a030c06102c103b651682f514ad018610b81c1025a0184291841d0b1a0922030c217038204b4030859501da12fc20e847f0bce144c304819d02ee0e7c19340ed8b1a03b2124c1c1042e13742ca857715bd03b610b8595038215dc56f84dd0bce03b4304421789ea04b20e0c4f7025905a62db84330e9105862fa800481db03b4030836109a903b60768900825b17dc48e40ed80c217d42fb80ed025a146c28f8161148104b62fb891d01da0184292812d02c300241aa87fb130a1fd42e3824904ae1ae2096c0ed0a46142c03085f50b62292c52f878f0ad61b3a076c06106aa03b40e980610e620d545e885fd0cf222742fd81f7048e17d42fb812d02c228ec520858d0a0610220b0c06106aa1cc444e8bd1048e17ec0fb85fd0cf213dc096c41d09ba2b7456a8ac715ae2ac425082f7131503b6004806106aa17ec44e87fb025a03b40a380cf113a13dc27c841d09ba11a456c40ed8bea16c42fb8a3b148228bc522858d099203b2096c061113a17d42d885f709fa13d45208a450b1a1c8c076c2171485032e1ac82c880c317e4476405f97a20d0c19085bd0b0101762fb8d0480b71044570405187ce31d2009c54f0cd9002600980090195004e3e98009025a12fc028838f01d605a43da87390daa2c3c247834710020ec4009405180a211640e0401389ea2082004c32305a61ed416987d300c2014402f805d00b6004c00480ed01f204940cd837f05f21a8425387c3099e0bcc36740ed8f861f4c267805100ba016c0d6812501d605842da85f30e721b5407641618fa6133c03082a702c2014424586d90db6187c3a085f30bba0ecc16382ff0922169a1d9c05108b21de217fc05108b21faa076cac510aa1efa030c06102d20bfc030c06100a2004c0048d8301f101863d3805b00ba04940cd838f0256137425f87c30fa6014425380610a16116435086ce80c31f4c030805d01da12f423587b50f3617742f987390daa1e043e3438f80a2017402d81b3024905860b087d2864713640964161861205843cd42ff81960b4e26b848483831f7c2f941af86760ae207dc3b10a9603ea0b4c4db025b014402e805b036604b20b0c45900a104ee19b834481db018402f805d07a205a206dc5d501b50146030805f00ba1e9c31483d100a203b406584a7097103b602d805d0fa604b40958ac10f76132c2ed81af0eba066c07584710f3e13d43df81610c72198a028c6290f4e018402f805d05f20f4402880cb0c0e05aa028c7a30fa611c43cf83370bf21d5c02f805d0bd20bfc16982f9068612fc35880511582136c3dd87b50bb611b42f987390d461b5439583230642070407684f50f7d03b62368489161e0e3c1d98137027603b2560c05d00be0f44030851d02d529a617782ed178d254e4a98c6e941f174c33849a191820d04428498586aa1fec5f147df8bb617743ef46058bb618124bec3af16f9128e2518b45159e3392152c2a5070515ce2e585c70b9a283c2b9497b86720cec41f4975875e2b42251c4a317722ce24b7c1d705190bee13882fa905f0da45a745eb8b1a01aa29bcc3f0a6e33b2113ccdf19ce0f8c67541c3844e070a24dc5ef0972126c2e689a1105d0a3e2f5849681d3053c0744033851e00cc5a8841517c1259e26287dc888311041a74627908a189c01a82550fb62104183867692bb240c19f884890270cec42c460f8cf208ca194c2550501063e03f860e8297063c194814a8d730d5419740a38e92028c40945338d723472298c533187614c429a495385e22f4a299c5330a69251e23f84b682df05bc27d8152926f152c21149258bd2146c3044911898e11cc286845c91e717dc2fc88f291f7) (ReplayFast.packedGroup 6 0x1cec37a83070e92095c28581d9155a163c43842578b1e1cc44c9424d86c21cc42278aaa8493240449480e117d6248428084ff01da01843a686d7122e1cb448d85910a3a13642c7881509a9072626285db00cd04c61b0808c81c3038448c40e58ab22822070c90112520394070805d17d604c439980610e9a1cec0e44131849203b2072c4ff01c903b619f884681cb0024070805d011a0d941b184f501ca27e43f789ef13ea0ed4069844b13f9039612b824901c201840728a5701da21dc098833f0b2a283c52e40e580ba14743988beb0d760394004851d0e6202340308259067e2fe436683070236228437e89870fb2232c224831f025a151c2a488e50882093212cc30710b5095e26c80e0849324a428087331242141c15441c98e92135450b81c91245039e16d83610269038603080e10492107407384f904b2095c4ff8877149e291419f8b1b033e1bd457a425784ae0962124c91b09fe2484124892881c3141c28080e084b328e417989f281cf137420e8beb01ce0b5c12c824905e721ac19f826a85af018452a89f9148e21bc50c82d3833e0cfc13640e19242107407040e788d205fc5308a1f01da039c52742578bb613144808061108e0cfc6a64249898a0382098cbeb13fe03b452f8877067e1d12070c91700d224a202ec05d09f22464004813100ba0384124825705ae0bcc070813111da2fac20e830d12f624842c782f701da0b4a17bc0610e9a1cec36b874905ed0c361c68315062e0c3450f8a39144a297a186c0610e9a1cec2c7830c862f018419d887710d221ac439808b08da1cb42ed854d10b61b4c16a8618862b018452b886f0c0a28ca124c5e70a460de42c88b2081c304c4476805d05e6095c49082d705fe163c0308beb0e9a1cec18a830d0492038218acbeb01da1d1452f424984920c363a48a1b035e292217fc3370676218a17bca1b14920c6451a42f389f6017216bc58d02610b4e030817108da246a135c0611a9a176c48d4249860e09aa098c05d09f22464004813102fe248402e825708d20b4c4048a1f14c203b452784550492336c20e85e70a46144c2228b208493002440484dd0bce148c572824914b90b4e12b81311242017415484bf083a144c222841d0bce133c40282f48553245c034c3b500d2019a098c9191242095c12c8131143a2984526868b035d04c6476833700ba2fac030874d0e8e1b5c6d582a9143e03b4527839d08aa0c641fd8a3909f611fc291887709e61964098834504d50aa60308beb0e9a1bf4183826b1a9a16cc5ea855e84d712fc20e843d0fd109664f789ff01c206bc4fb425789ea0172124c59b1641077638f8b7883830dec5d341af876a0dd4034c5b30b6a01a42af40e788aa336a033c7730601017648c80090382017403380e709fe10742c881af099e202458241af801213fc20e8591100a2c12073c1af00ce2fac03088ed049225ec0738a450e9a1cec0ee40e792522fac03381c1035e23b4124846f12f62484423858d01cd0926283805c835f019c0fa81c081cf01840738ba3035d039e030874d0e761d242c7899314b2153407341f580120e343a741c1838224620ecc58f149107060ec80670d821ccc0e041dd8e92163c51f41d989fe01720e0c06112522c6c39c87490327163c4914151867222d2033c91912522fac02e806702a2249c03086cd0c3e064c0cac3590715064e03088d50bba2f3c27f891e82a323b419d805d0a0e211a033c91900ce2402096c61f16ce1692033c92711da2fac0338921066e0184366861f114216941538005073622d2033c06712390396183899680cf2fac02e806701ca165449140e591da0394360892900c21b343828493076e06fc2a58d450e721d2409684ff01c104b623780610bb2340416b830b0bb20184366870b05ce15a409684ff0d1504b6366861f055222840fa855103b90396072812d02a216544fd4151860e165452e412d8b2a264a072c46f00c2152c07282d50bc21b0468040e580c2260c4cc83370bb22f3c27f898e80cf27e4033859514a1019e52b85d913920cdc0308bcf09fe291a02ec91700ba04b4072858f00cd039e16a85dd0e1d019e004892100ce200c5118a4504d628fc1868a2f0b222c12033c92117d616340338a2d145217640048a2b0a9a0ffc3ff859109d21c5c0738473160a2882073c06101ce1d6a033c15100ce297a0a8c46f076a034c1da806114b2152c2ec830d16f60dd451b82d5149609944ca40e5825a01745f580e5147a288c13589f5066e16343a28a40827b133c21040e5825a017409e81511232163c1da8beb01ca0cdc1da80d300c219c452c41518b1a017209ec12d00ba2fac0308a2714ae27e423783370b1a294c1ff81d90b1e29442ec854f1bea04f2096c05d139227044e2858d00ce2732073c70f0a160b54212898880bb017448b408b80122d5a02ec91900122fac02e808b12420ed40738803148a29043a28337067627d44368b57131a17741ba85011475039e02e8921076a034c00240e593fa034e1ff8194811727344e489c500cf0ffc1da819480bb165448b891900ba23b42bb8153026205fc49083b517b6022c51f8a5d00ce0c7c2a485b306ea2924280815101ca039c370812c81170ed409880610926095c045806713e9022e00483b5026201f424987050e7e019c522830d0e92133c51784bf06b6))) (q (q (ReplayFast.packedGroup 6 0x145a289c4fd059f147c35485130d3e1354167451f8a06147a28bc51711a511ee23d8d4c8a3f17d41ba85d10a3e15ac28b85488ad7141440686450d3e06bc35445498d9a1c14322869f0dde0b3a28fc37511a513be39c873b0e0213ba1bac6b5060e0dd42b884ff0bba147c2a485030ad515c62ee85050d521d6421682ce8a3f140c28f456b8c8e10b404b451f8bea177428f880c86eb0c1c3c483750bba1d642b586a909a20b3a2b5c42700ce0ebc4f8437589fa0dd440684d3059d144e40684cf0d510dd628983748a37191c033895c86eb177440687590d520dd432245138bba146c28285dd0be61ce438085128917122c49e84c91281158626580088aa3153c3b3454982a2219a2a3c5f51711144e04b85130c9514ee1d784268a3f2f3c354451b8be61ce42fa861c8a330cfc427428588a224e212ec28304ba0a1228bc33f1081144e377895c89e7115c536440f8a56103a1b5c35506d506be26781ae894b17d425242b98bf20ae206ac5f501a913be2e987d6852317dc5eb4181816e06020f7c5f503dd09a6148826889cf132c3c842f389b20bca272c68512f10c563fd83148027177c00944d5885a16d410944c589a2002225cc30911cd129e1aa8b32893f22e419e8904893701ac47e8339118d1246489833711f90bfe17f890c891f179c17a445f88be20f419c8842891b0d545e8448b899e208a097c1b3025d0316062808c8913176c2ee89a8890b17742ec89b28907003c0f08570847316a411c447b8b6a17742ec882b08f6267223fc5dd0ec511ee3c189b284ff176413f447191a20ce4457446b91ee0ce4460446591d62834459445f86820cec458419385aa064a13fc5db0bba26aa022c04504fd0e2e1c5884688b3231c1a08856889f16e4244444b87060e140d48256819b164c18180cc8893176c2ec89508843147c05e440d86d237e214ac27105290fee41780ce8793042c55d410d8906043214ac20b052a09fa1abc357020d04362f7810c877311940da4045808a0a0214dcb75053618ea1afc45f01790c9605c81b4860717a41b4840c85ff0cdc47b42f9858615ba103c2db040e0c0a068c0d10b5d02ce2fc80b28333069c1c2410f821e0662131c33711e1041e08382f8849b0b7c53f424986c2113a122c4470179073e2ce859b0179054619f890c816717d44f340598686016204bc0ed120101e624081ce807314644a340298582354200ac5d3079100264948139002a00243fa8b6d07f50056014801509ee2472014c9210ba204e4004806111da09242c684250b1e142c014809702a204dc3a386cd05721b8c6d587050b7616fc272832500f200e40428004807316ec3c688cf119a09141318493077200e42b04097801204e4014858d00c2054404b883f13c221ca014c59306b2163c212838d16ca02cc2bc80290641092609c88ed002a018428286d1084223520d8c58f0af1064e120866a827324a448081930ba200240308449059e17a41b082db0e620d7c09a891f0a1609340d880ed0272211a0c9c9011242005400482ff0a0a112442388ed09ee01842e8891f1a8a1ce436687050bfe19940c9891d0e92124c5d88249097e0e94075813e889313f400a42ff8a0a0bfa21ec5e70a46182220ac2bd017906562f283fc8013249c49480150012018420a8195084317742108d4c886716642cb80bc884312fc3d484fd0362179c23c82f50a522dca0cac0091242105403085d30d9a187c0ca88d4882b002404b89290da2211c1c587a911da0d5420a809f11aa0c2444444158bd20c8a13ec05704f90cbe2f2837884d70a9c1e3400984d60b3c2f4835f06c20b6c2f4860900120cba135c26b1201104e23c81ce84d724a44938015012e211c49084fd0ba60bfc03082cf123e067c13580ef0a16140c40d853c84d7005427e81b1012e0bfc1354411856e02f217fc85f05fe26e2207c5290179016e02d8413081e1054571436b86b20dac17b440d8a421822204c7f90c110ff62cd82f48733132432f42ef87320efa167c4d51201092603089291236197c0d8c817123d0386167827e812f141400a405d83fe008a00ac05d01c20bbc0d8835504920fec0d480b3070e00540c8858d0fcd005605b83550b1a17ec2fe80150b56051c12d8509001e2edc04b842887f70d543fd80ce863f2db43fa41b183620c7c16285ea863f0d543fd8387034e033a177c05d01c20924177839d08390bbe02e80e1073a092426e805d01c20d543fd8b610fea0c8c18f85c71a2634cc66781f717d20bbc46a43b38fca1f8a1d0c5e906f10e762f38378871f171c35c438b868222d2124c05d01c2063e1aa81d281c3246448082490e660382004c009031d0dee004849a86f300244c2428f80120a3a1b1c0090dcd0d6e004853a868b00243444327801213ba14dc00905350c8e0048b528643002455a41cb8012072a0e7c009039d033600480cc828300240a0431f80122dc218dc0090e6d0c5e0048b20862b0024412430d80122afa17bc00915650bce004835a81ff002407f42e18012209a16bc00905c10afe004840c85530024705425980121852068c00901a1015e0048056819f00240674029801200a212bc009057d02f600480bc8047002401141d9801211ea070c92900ba03841248beb04ae141c0ec425784ae24820ecc0ed03b1095e48f81af122d0766030874d1a8a) (ReplayFast.packedGroup 6 0x17e430f8963126625c447b8897054e2d8220fc169058e093e5b084851a9a17e447b416982d2116420f85e50b3a0de4127845e894b234419d884088b32d945d6808a883f05a404c820f04fb107c22f835506f22d843b085d7054e1a0422c416984fa16740b4824f8582093a0b4c27d013205a42c785d1043622fc4b48931109e129404487290d96190a13ec169043605a404c8965126209f447a83790bce051213ec5f90c1d086e269800882d305a4160821b0b3a093e04f838906ba166c13e421b82d218a40b48b65058215542e288bc82d305a412785b10bb6177432b892d11ae042c1ac856682d305a410d85d1049e16c42ec8d45126a07744bb424f8ba217cc6a6824f0e7217d400286c10f621bcc3fa81a90865086e00484ef0b62176410d893482d30264498816912ca163c33241698fba1b040b44665926225a4252865784360022252c5950949151e2e885f90b6223f437285f289df17cc39c84ef00120ebc2a388b68ca7212c0d788488c5315dc314464392622a5433240618b6217cc39c817d00c10fa610d83af07d109b62e8826d174e16c436446298582190a30dc3b50409131636084ef001217cc2d8821a813302640d98b1689070ec4275438b88e60ae2180c6b51241026627e80990ee2223413884c500d109c6329888a813313f40148099134218a432b830100d21774138885c8603195c1c58300813300a40d98483013218e43fa85950ea2000430d409981322524356893884fb0afc13e46ad8d6a0022241c4fd0132120c6a882a703660e1425c847f0d020d541a482f30ea1120e0148744841f0b043568483000e083a3a2c4fd0e8a18e43a84745836618e413f84f50fea117c00485f31a9a1ce42fb85f90b6e0f3c4eb44638876118a39bc2bd172a02f204cc0990b2206cc2abc36b0709043600f810c83ab155c0ea44018ab21002391c5f712210ae619d82b88937126c22c471589da24ea298c50b0a611c4e2ed87668dcb1ce439f86e50de51c2e54d8aa316f229c230cc5f70bf2229c27b86188da31b4449c46f390922ae4477454184aa15042fe46e7917e22dc0d788b8880b09545c8800d002213dc20285cb0e2a04ca202c34f08821012368c969035e2522360c3af00110e2e31483cf07151aee044897c89d7134427546b7942e1ad626883ad04091ac60b5840f01270d9c10087ec809f024c02740e181c20a52351c8111a9a0aec32646058f4a0c2c3bb428f88f2135c14742fb8bd20d8417d87da840b174410287390be616c441942058daa08122e6c64709a2025a0b0c1611a990316062851d0c0912f608584d90255075616e81d480f301e401185cd07aa12f2350c7ad04651a2e29184248d130c0c219466b8c5a35342f9873f0c3e19aa336c5f70bf22602335c66b16f222dc19c88ee8cd7227c45f461b894a353440782f30c35199631d841a897312e444c466390962ae4478464989ea17dc479893f0c921d2a32bc38b09a218a2196c32d11210e8e1d183090c6d194e18488d68a8f174442485470c9f1634002463d916a134c45f463b88a6206c48f46398c920004179462991720d04425461b8ba235346a285dd11ae077446f447d92d2134c493444f8f1624c220fc38b09a6213c1a088be8663248c2698964832b00040ca4271868222da0a2c14509a6205a102c44f1a890386138820501c1094e129841e827f135c09f402580120cc401285af001110fe23e8687096d07f621f81fc8c33229445588a9035e228a30ac9b5135e2de44cd461183a218f2307cbf50011085e43d8a9b042e2792190c321135a177c4db43218bc2178c54842f58b220bd2125c24b064110362f4840c8c170ec4004410f817a103c1b4810e89e7114c27943cd87fe0f32302c445079117564df89e5033e21822dfc5f70bf226f21f7c17f0012107426e846907dd16f62fc85f513d916a628e84d9102900c62f483671b6d00ae0188b6900562b9a1f7c5a90b7a336a1f4c5b1049d0f9e150822f044d0f965bb8a830c9d089e11383e519ba0fa466a43e587de0f94672405187ce01422afc6d90db61c143a085f30b66157a2dec5bd0b7e2a1a2e2c0070c1d16fe1d683b114e516f61d783b114c516b667885ac895712ac59242cd8ba6369205bc0b7059916e62fb85f913c516de2fb85f913bd100620085888b571d4c23b457180360f0403d808101622f1421443f599e229dc2288aa087e716ac2b8438d871a16dc1f983f5195516de58e83ef16310e361c68b1e84eb0d040448274895733341f88cbe866312ac5534079866201e401145af8b5e16dc1f983ef168916de59883f519b916be66f8ceb07e22d1a2d6ca61143e1154527450f8a0a141c0bf429b8536030a1f3c2f10de60f9c2878af08b5716ac58883f318e916ae1fa83ef161516a66788a7715121edc55045a78b1615e22c0c04b07810e365ac8cb885370e3414d4571962631dc1f88c8887c70304308405180a20f8a257c3d301790fae2518008838b09dc0e243e396222c2c1f18b0c80a301441f883eb18e101460288c7c87cf0fc41f38bde841f083c1c144ab895e12aa2b5c45114ed15462e987128a930ec451886688a3f175436687050762157c2dd8170807317bc26c810b0071145e1b089248a270c0c0e743758bb61542167c6b50a261aa416783750a2e191427f82ce8a2f1a7c1da87090a02)) (q (ReplayFast.packedGroup 6 0x177404b880d02a20c6c31a415191a617740a8890e812f018446985dd059e00e40eb80970b2a13d427e86850d36191c2a581bf08de1bfc0d186f105d215a204bc061059e00e40eb85950d0a152c16685f709ea1a72030c09700c107c61bc85e7134d025e01c83010676025c0f3866f16c20de413b838e812f0c0419d81f10072075c04b827d05822d84306865511a2177418dc21b0fa1025e1638b610c1a117c46880970bba23e40a8c54b02a10c060f8831b03e200e40eb835305820c021a9c1f10072075c1a9828d001211f431d86bb0c790d4e0f8803903ae0b1c180cb6100120ebc1c08d250bf223d20f8c1f106760c040d987f50cdd0c06014818f08bd07c627e803903ae0a343248d25076a1daa0b4cb5b15e5025e2ba829a80c321042ee88450072075c04b8061000a153427e884f02a31e4c0044061908a210404b85dd0ebe00e40eb84fd109e04c442684c90be61ce439f87010c3e06fc5bc80608263165c24740978ebe00e40eb884b0ca60ed4427856305e61c1c42686db0e590186429858b10ad00e601c8933012e00e403081310c96253c4b1867509920e6413685f50c9e25c2098c0610072192c0f88097129e176c0a88d4d0bee17e4098415189962482098c95b0a2e23da04bc13100c20b3c0a88097007217444288005067e1c9437a84fd12c603bc2858353124104c601c816900c2025c09881510ba221444b1867503e2135c077850b124211442698abd0a7a0ee456c41f18072018434f416989fa054604b803910a2250c19f83008263054431340ed83fe01d204bc0610072219c0a880970ba21a7c077850b09fa28444fc835309a61bdc37d873b0be616c4394409780c200e4433815114161ad44fc403980c200e44ae803902d20cfc04b884d03e203b204bc061007205a419f86270c7e025c09886ef0a321c1c22884d30df60ddc29f416980c200e40b48907012e07c603080390c9a00d41d784e709d618fc202864682d3018401c80350c9a04c448581af0c8e101431f809708a20ea41ff84f7121104c6030803902d204c43264039874200e40f8814506620e8c4248931125a067c2ed86cf0a1a13dc49743a380c200e448143a1807207c40b485d1074203bc285852307462124498844f125e067c2fb8d48874705a40308039074203bc0f885230012142c27685d110ca280c50084d30bee35342da85d9057228145af89ba874300e40f88733001224ac1abc3b1040907c601c81f1001213d4496892f0bb6132c3e043319256245c241892c83e3018401c816909b2042c276851d07921b7c2228cfb0b5104e620e84c4807300e40308139007205a404680ef098a00241d783810f9e148c4ac80050bee2fd42ca8330827305141f4813883df242c0d78904811b1ccc262403989fa00e403086b70d5d00e60b48061007202340f7893c811b1ad409c4039821613641ab84d9021600e42e883a10be20c0c098808d0a3a23cc1b38419079235141e883c5088a1c340f880bd0ada1f321d0c61b128a1ee42ec830308661a8a1abccfb153905a603082cf02d2257401a864d080a191c2e680688683137c25d416980c205a4406878907021e5c0308169101a1e241c0890082d313f40b441ef8012132c1f4416980c21e2435686a88133241c18388da80c3018404c87c9011502660b4877100c302641d0809900c207bc19d87a1011507be04c875f011502660b4827103de01840b48099065a12e422a83410612210419d88d1065e0c2423f88e30b46082c3904341813205a419681af00c2220c41a888d0bba0cec1a08885110210140028009074614ea0f7c06103de0c24420833b0682234430b88ae83df05a4030883506760d0444286171101018604c85d100c20d5c0f7841f1a8a1c7c21a8939089e0a3410f85a4886b05a404c835703de018420f8459070210d44934459813205a4030835703de107c4b484358ba215f4234863b02f6087c62f441f8bea0f1e2ca80048703134c1f4435782d20d5c1c0877b01150e060b481ef06ae0e041e3816901320e8430c43c78ba2351438f808b16f21e121c0c09902d20d5c3bf808a86af05a404c80610ba20cb413881ef097211542f28379023617e42c1861883bb35140ee431b874613120f7c58f00c307bc030820f86b217a45d283228417152c37e87030d3206fa0f7c16901320184107821b0bd20de41ac81ef0b1a16642a3820b089235320f7c0050c5a07bc6a685d91695083e5c0820f1122259445f8931109e1bfc2ec854b01121bc46a9843480c302640b4847f04e20e8c0308d4c84171fb46a7820a842f225418488e2841f2e040df896482d305a410785e5042e0de43174217841e16742f281690b1e0de410b820306b22f0c1ab86a10b2a0a9c05983c7105a02f210bc5c5041e05a404c858f0ba213bc328871f09de177430a420f82d2085c4d08459041d085e04c8169083e17a41bc82170636258c26483810bf216dc34589da870310941ac85d11a8a1c7c1c182a7057a1694416840f151d0c6e163831b0012134c41442178bd20de41c082170c5217e42d889e90fa2274a314c5d11a9a35142ec871f0e15085e10b85f913c90e06212850b0bd20de41ac82c70b1a0c6c1c080b31052066c5d5441f82d202642b3841e8b8b05a404c8567801215562698962883f05a42428099083e13be2f98d4d0e7e) (ReplayFast.packedGroup 6 0x1ec04080b117321b74326844d08ce150c1e0808d08521ec2012c0a307f604e401580a301ae042c27c82bb0ffa0674012811f0242015c0c4801100da049411d832504b20f6c17e816a80af024c090810b00ae01b4091810f088a05ac128848100ba0f42090c1e509521ac208fc4f905761ff408f8121046e08040ff840f021e02e42228251177a10cc12e40258216043401281291a320c942078814804b1afc07c8bbb00da00920cec13909f20aec32681d512dd015e0928d19064a119c02b41899afe0f041cb816a80af0024251819d0852062402b41d58056028c06b8732827300ac05180d70e6600e40eb828d058a257206bc4d701de140c01c80d70c0e092c09c40d781de150c22184d708f2042c2f7803903c2078c27b868f0a560aec06b800908220e4c1cf84690b5e001c14083270c2104e63f681c315f103a6283804e81af008c0ec80e88147075428380d7027216340ea80d70a0e028a0eac0d70552035c2458449005617cc39c873f0e0209c413c81d703aa02540b08661025a18fa0eac48b0be61ce42e9864d1a8a137456f40d78a0a035a0dbc4f70575035e06b81038a0600e2074c2df020603cc20680e881af051406b4141821602d401f814105c2355c03a416d942e1e640b1c4830d5d00ae0b1858f005615e20b1c02b0af90286045809b8032002c0f5404f8e2a1f840d786ae805700ac027809b0aea1364086850109fa0284083c4ff007102860f1822f097a140407c409b8aee013c01580798bde13640858cfb0a3a12da027cb650056019c0158079009e15dc17480918406042c3f68cfb020e0d9c35883d7017901e6281804f8056013c033c6dd07f5016e1d8892a809f00ac085806700b617bc2bb82030d8e093456182dd01220adc116823102fe013c5d28078812315dc01580670406042c36382dd158617bc12687ed06ce0244119826300da01e620780788123080c36382dd15861cbc39985ef03ae078c048809b0f62181c03c409b80121b0456885b315d50246248828c80cf141402dc02b0072075c1148a7900b61934032c7330519016e3f6860701dd00ae015850702d900ae0b6821702da140405082b909ba05fc033857508d205142f68203049a05b40aa8009020e058c11882a10d06013c5d0820302fe0fcc150821104be10441e9817f0aca0b9c01181b703aa07e404d867b005636a402d809115ce2e2c1f88b7e80b71b0402d806516fd058e13181ce81430ae426e817f00ce15d42348145045a08bc2f68203049a1594108825f05ce0024083838d07ce0fcc14481fb0cfe36c43598697014212ac1b38ba1095e0d12050c28906de09a405082b280cf05b428082b900ce04e63a8844906621b0413b4067857213743a8857708920cc4033816302720be410d4163857215dc161844902da075c117829305b60ca40b1813285271d44198829300ce086a15cc50502db2d940b682b909fe1d4401c81d706620b1414942b9857215d40b682cd05b20ba6005857085b30ae416bc203020e073a166c751037a0cc4162c0690c8d0ae60b68577055300242c684490ea20014216864702c10a4e3a8828c82db05b428181c084fb01b417042498c9a25ba0e0c03903ae2d7c3268a7b078d06f601c81d7028a0a32083c369020d05b628184fd028a00e406bc1d7089217cc39c870104f1028e224848b0be61d0437d873f0c3e1ce436a87010ba60b9c05181c100ce05b4481892d126a1ebc3d583b707562c3c236854b037e07c439d87390e9a1cac19b81bd01ae0b620f8c5f70bf224bc12488ee83831b444958905038207c213cc1bf0d1a0a32138c03903ae1124245851b0519098e03f86ea8437098c48241a7834e086a11ec0610a0208f40308279042e1414138427980c21404030823d0a0a06b413880d900c214143998061035a0e24164835d047a09c439b859704f109c6196888d035e09c213cc06105920d740d683890fea08f439b859b09f6199c23d84710936177433541a7834e10ca10dc7f50002086a13bc427000908f6283806084370e141ae8432842f0b046c141fd86b602d601080b483e31b4444b892a814725344a0872d126101860518277101a086c15c80a30d520b3c03081f103fa165404a84e503ae0c420fec0a302a300d40a841f18146193435481518c160812051c0610a06028c03084ff0e65028e030815116c20de419783550fea171c3fd8b6d0d7234cc11e82930866001427c814d003a096c16080a3042d0546030850303e217742e985f302a21ce20f8c27704fa07c4030850304fa09dc0308b6106f20d543fa85c70bae179c3fd8b6d0d7234cc14982a9087610cc16281fd0be61ce427c814d003a096c1608279111a10a41d2816c858b0a4c16284f90edd09f613b863704fa0ae6281806084fb09f4252800511b21544004427d84fa19b42528d4d0b2a11fa13ec4f900c109de27f8060834711bc15c41518cc60f3c004409584aa2f2c04a840100f60b5c2e78432812f174c4798d44803f007c0a6406180c2025c46b85dd0072075c0d18061012e16540a841a3800a113c5524151926a152c49888d70bba00e40eb8793122d025e03088d70bba00e40eb84fd12562b4c48b406180c20c1c1b682cf012e0544406838111a90546030830706da0b3c04b88d506da1ad427e86a8812f0db419f862680c3018401c81d711a6)))) (q (q (ReplayFast.packedGroup 6 0x332076c0030042079c4bf889b11920ab40ed808b01d30b442be8c4a819b033449440e191f605ea065c3b107c2032a068c1710b760052066c3b107c2115c065c6c3151a0fe2062ca7b0c9d028e19b8914812f04dc4b04093875e0fdc49b404f8a060efc24b40218042000c3ea40218006013c0108093005206cc3b4806c8127013c01080030a0219da018c915066e23fa010c04f00420b6c018830308421cc2010c04f019a0082012c46d0986084a010c04f0042000c00480930142252c04b83b10049028634480c4812f17e44f580fb13b9024e289804e811b204c47f406d91920ce447f405788ae14e439385a2809f01b41fd8003004201b404680570b1e013c36c40138026188a046c60b129501d62ac853280db0084001897f129601b44b540579296015c243895680db18cc49440138e3a004a034c57719b9015e4b5862b1295013e382849312f1008627e808b0a0600842c9804f081e03ba027c50500420b5c02b40218006141401082d7009e11a42e980090cee15dc033800515b61c2436683af0c3e168c53b40678b5a2a842b58a6080cb07445c7404f809e03bc2958432809f174c004805d0cee13dc02780650b722fd202bc1b7000600242e9858d09ee01941d7805680cb299c537887913aa29ac286838a80af16f402b405d85b60d8405440578cee0092010c5030a0a000c16b80350012015c01084f70b1a1fc202bc4690aee00841fa8ada8043009401085d30d9a1c140128057037d013e52e804f153d015e2ae893b084624a2027ca9714ea2a44228829080971654012c5d30ce225e2010ca5d075e29d2001c02100160064001804b03d2015c0018021009601f40278407175e1e1c1a8805d00ce019401284bf05190196001802109160192033c0cb009d0176027804b09ee017426b802480bb0174010404b8096000c010804f036602c42ab404b80960084001804f001600640f680b1010201ec00d80cb00720f042148467058e0dac1c1406580fa101c5d7800b00321ef40f68039080e176c2f9873909f2025a02ec0b1015a14b4212404f80060084027800b003207b402bc501020d013e01087c500961ee4267802100961ee4001815100421f1402587b9035e141c3d8404b8042000c005801903da1414081403f8ba60682019c35917860c0c20a8e088057055c34a402582160d646a787ed05fa0c745a04021811600cc27f8003007e0084019802b004a000c01a8733001213e407385bf0a3e2412012c03f00060084015803500661ccc00484f906ae009201fc507006500962e9849f1172250449f85f70d9a1f7430f89450fe60092019c003004200ac01981e7009e140401c403380060084085804b006600d401c81d703da0a3425f803e806714040198003004200ac0f7890280671404019404b85ba03b2019c003004200ac373833d006600e40eb80648067000c010802b0e66023448b892b03e2147a015c50308f2135c282810b0bde00e401f8754804b163c4a440218042012c0b6402180961d4401084490be61ce400483cf128a00cc49e40218a26012c010800300ae009400187510892141c01a858d02c100963a884490be61ce4004802512160f8448240258ea211242f9873f0c3e0094019802a80af163c001875100122d7c23285950c5a015c32f851f140d015e0028057127a25341d8813c80af176c2f9842d0e7e25244a082671171012e28180208067152c389402b92aa2e0c67b88ba804b259446187f312ed008601080030ea20cc42628069093d008627e80030a0a00d40de40038042083c001402180420284001402196ca000e015802500061814019810b00ae136450b84fd0d5e13441d88cdf00ba1604025802107aa0dea02ecd550255015e00187e1004a00cc50b84d300ba1abc26a805680bb1f8450b80ef0a1603f42818714806700cc2c780248067000c3cc803309fe285c26585db0e2a07244ba86af03ae141401c403380061e6450b816300061e642ed87e10992285c281803280af165431240338be61d0437d873f0c3e1ce438a817d103e0ddc5bc8912800700942c780250bda080c12682110056000c0858079031a1fb403a85c107ae015c03e807f001601ec04084670c0e03bc0c484290f62016c0198c79192e37446074057868a015a001c0030a02000c01284ff0381000e001850700060514015850509ba05fc02d8cde800700942f68203049a1594015825f05ce051402e806709ba01b4174800280db322c108823718c201b40dc80f903f22ed433d86731abd000e10185ed0056078c1a281cb103a000c16d824880cf140c02ec1c1004b0094280802500ba13fc27e84d9021a042c01c8511097a070c03a851d15dd01760128501004a13fc02e803903ae11243a8805b15a1017627e8025804a141407480a300ce00942838025005601745cc87b10a0a1ccc234817f0012016c1f48cdd08a6124202ec0a3004a1414015846902fe042c24c82e70126002402d8bdb19ba0174068840f19c103460c1842f09c6040202ec4570da1016e00486c100b5015e03a827d046d0096051802b004a181402b80d100b9035e09a87ed05ba0a52068c82f0b2616441af80d080bb028c012805d14f2081c6ab80e080bb009405180570a061abc50b83b10fc2133c326820480af1814027803909ae0502012c0a3004a006400580170036) (q (ReplayFast.packedGroup 6 0x17942cf408986aa002a03fc457001101ee0ba817902e62f1c6468bfb03ee148c0a9407586ba021c2194013869a09d2005c07901120e140d483830006002c03f809b0812179403d830d011625e400b8075022e25ac2cb80050026002204dc0790112026c005808b12c20b242f3810711fe003c191865d0eea068c40c409b8016022c4b0807f12d6142c28686090bce005a044c07500f2042c1c1407f83a601e203ac07900062e5c2c8844a807f23244b983bb007e1bfc175830e80a3022c44d401782da035c447400b80f201d40d4843d0016073c03f857b00f201d40d4843d019e002e0018017003602b4058811107b201e40058d0b015e000c00c82090162006c27b8b97178a002427c83bd00a21e7203fc4f709ea10f426e841d011201f403f87fb02ce1e82044c4f709ea01e421e84dd00ea06a40e7808901ba10ec2228009013603b206ec3df04ae119c00480df013735541134089870601e203dc7fb069101d61c28078803f1f8c0cb83b2801b053c0a6800d003d01961aa82550bfa0ccc0c88432809f24ec42c8089119101364a5854512c100be12a833306ca10ca010c139000608f403080210047141407440218012134c001823d035e0ec407e84f902c6157c2a2400f8a0a11e42f38021005e01ec02684f700ca003c00180e509ae013c06e802280cb071c2ad825280470394172802300ea1b82027c4d7001e000c010807b01ca11e4027404d8b2a0082017c0210b2a000c010807b01ca00bc3fb800f0bce11e426b8503027e019406e82e4805f154c2ad84d7051e00bc299400f8a060084001807b0136163435e84f70c9a13f400782a701fe16e40338104801f003c026800f001603da04dc021010e04c203dc5030a0a135c27b80210bce165c2a083650c0e10fc0808036804300840018505059e03cc04d40218a0a1f5401084f709ae179c23c807b021206042078b73017901ee26b85e708f201ec25b40f78022196c14740f3913a0d5429187fb00f70604207404d80f60044023828e804303cc010804c81e7179c23c8610809b179c0018283050203cc09f8503009903ce07b84d709fa179c0018479038e01bc281800903d60b0c116846905de16ba04dc5e7000611e4281861100420a0c14082c1031a03cc04d418d8bce04fc026c04d05dd00862818043004204fa00fc315003e0cca04bc09711fd05ee33b80610c9504160bd810e81ff01840704023820a1a1c01180ff006e00ba0c5c30d071104be0c5824481bf11dc34885ae81bb037429980de815706cc055812f03ee032414541898b4e15f2034c561000601a44a74183809a1d520bec979000608f4025416d8006236a015c02b15e901d62a980748133000c04c40fd80061912045c0fd011505ae13f8320822f045c4bf416380061a72039c07307c505862fa819282af099431c4151964e08746374145847a258a0a0c00312c604f411e896a827b000c4064139800608f440640e59726039209ac453126e0ebc1d3841a826719a4349893682570eb4004412980060002092c00311d104860d581ce823f075c1b8411792e203be077810f800618d2086c07f01021622080cb4d0201042e14c82ca820f0de403c41038a6214dc29a4101897612ca04dc09b03f903f6001823d0ee103be001823c81db16ac2d740e980061aa2073c0030f110386001869e81af0c244ab40d1800602644ab40cd94d2254a062c89b160e2322050c4ad10b1024624e84a117d1022e001871a80f3000c22d4069847a0b3a025c00309c900de09985cb069d00862828503006d000e01080030f9101161bf8044804301a4001804b004101960e3806480d301a41fd80a080d3028403c80910142042c010800308d20314282817f011625c44b189211266250c06683ad0d6a01a439a82fe818b024401080030ba20284045897112c62484428864b1266134c35a826d128613dc07780e712b616dc28588c50ba9024628380a10a06008400183e5011625c44b1892108ae02444b687490e821bec33a853e8143008400180a1129e163c2c6896d12420dd400240a1818a0284001894f128624844b98933075a13aa050c4fd014203140018469083a0fbc26e80d10bb617cc00487390daa250c33e893281a305fc5458a7d14661edc53240cd89e6115450c40a1800625c40628469000624844b184f305ae253c490857712da0f2c67281df09ee028467640c589fe141c001808b0d7a24844b1894f098e25c422b850309ba03345af859505fe02cc32f80c4819b131c2bb896d19d60f2c21b8ce6818b21fc32c8a14814314344ad407980f20282051c5f70a1a045a025c08b11260c2c486402192e6000e00187d50146140400180210146022c0628677001213f44a583b10aa2001402e88ff0bf2012a062c91511360c0c0f388c903b60aac06780e88147008400180cd0116038447f85f901460314282850701a2252a062c0030116008406680c501c223fc05185f9122a226c3f085d310b216340cf862514f61d340eb821f06fa0d0c2c7897901ae255c2ef820a81a32e1c39980d081c3163c17d40c58042022c06680031062226c46481db01890336010800312fe226c0708505129603344b540e18006022c07680e111fe000c33b80210f6625fc4b585d300ba1894595892881c3000c4b5808b0cee00843d9897f0ba617e407040cd8e66) (ReplayFast.packedGroup 6 0x4401e8003001a014c12381770bce2f9a029c011173a022c152805300af165c17b809e80a7003400f859f088e08f40088503009200fc11c81190052048c25a895f19de339c048894e80930044022c389007b0b04045401f802200fc14d40118022000c00687448023000c11e800d090a002400882a70ace05142f9808b0e7e0b1c30f864112e10046001823d001215540068003047a2684127400d8006007c008859d0076165401e8355091a161c290800c807b00ec11e8595150a007c4d08011008a001447b85d10d9a1c442ff86ab0482035402f85b30a3a00f2022c23d1181007e008859b0b3a007c18180870179007e11e87c90022166c2f2812107120066022830c8023000c11e801106aa18bc11e858f007616dc02980088023004400485e5000608f401d858f0b2a2a14024803f013e15cc00c80f3003d00660048003047a00ec2c78595150a0062008c0090bca000c11e803b0b1e1654542804917a2004400cc62f00a5004604f803b1a5e03cc2048ba9002202d468580390a060062024c9a100a500fe01f80490aea022a024c003047a00fc004803b065e16dc317804900a715542e88d4d0bba25c411289ae809300fc2be832f000600a40ca40458a420c5a01fc5770af209cc001803b00120b1c5b0823d090a0e0c1a1862f11c2256c428814111ee134c16a81370a2a17ca01dc08b007600fc0948b65047a1f2201fc4f5004200fc291804900d2000c24480450be501262938432808b00ec0598739008a18bc30e4045807e149c292800301161cdc6c1403f89f61094022803b009218242cb835d09f200e401f800103ce10541b1403f808a012430484f90b2e022c01f8bc88093180c024804d813e002a024c04509f200e42c684f50bce16543a183dd09ee18c400484dd0aee11a41134045884a08f401d88e10bba02cc02284fb0c5d011627a8141179e13dc4a1403d80d2353201dc4f506aa00f401d806b008a17f414f80a509f200e2022c3550ff60224292804480770d543fd80890b2e00ec29381470bf5011618f803a807b0d5404f8088807710545b0401989ba1e5200bc1c70306130424b400d829a1db400640138422000c009800b041a2cec00c801700f1004e06f8012804f002440d82848027011406e8027043208541768013007a00ec0a8806f194d00ee01380dd0076011410a82ed002600f411582110e7900ee0228013042200ea01ec2111646313c01dc2970595004e06e802705e20bb410a80450612084412f801316462c246278bc10232045401d80c9050500ee5cd8c230b0a2dac060815d1a5621645f9832b02dd004e108807901ba009c178821d0432004c5e6806f15ed004e0098d990455004e01d800306fe09ec06e802703e60874184897900de2ba4581803d09f6004a01ec7d510b205640ae8aff15da052c0fb80e30092104c07c403b81ba009c17680cd02a204641c24027808a03741848211007a018c111822104562b2c5648027019a00ec613818702262efc5cf804d04be09ec5b780bf1a562fec0718165167a003427c8141022e216449d815f00e1013601e80630422079c110403b804e066c1c2804c804f00f4031822b009a0dfc61382210446011406e8309060a0844001835500f61f5447f81e706aa08fc632811706ba0dfc61380c715922b2c029825f04f60c3403a8b6f0856001401382430075013606e8309060a245201ec21100f2084458a80c916de037400983090e7a342c026803d184e13ec5cf815d10b100ee01d808f00e60cec038404581ba0c2418289150422000c0058355170a015c108857901ba0c24108804500f21f5402bc5e505e90116108800305460112026cb09164603741bf81190199011606e8309060a084448a829b03ce03143b28978807f0afc022401780160d740e74013815e084406e8013002e11cc01f805704220134009801701ba035c18480b11296130c057803f10b2000c05580eb068e1b4c6d580e4816313f405780dd007e0844009801708e6015e0a0850d015e0c2442c821100160d541a180cb11fd00fe06e8013061206b4280803f0a0a252a01fc0d70422005c0a084c7015e1434061897301e200fc08b4013809a0374184801310b2141428087330282252c06b897300ae0ec42878cde8027004c281801309fe02bc06e8309129611bc06b814112e6015c3c086d90e0a0a74464829b0162045a072c15500160d541a188ff011a025c57e401382aa013406e83090faa035c108893b0026252c1d6800b05e60d741aa8733029e025c0bf8c0c802711e410880dd061224ec0aa80030016179c1ae8355001e0d0c0e6814f11fe023404b88c9009e02745aa8afd0432085400986a6818715f44b980c3018a1522026c04d01bf08440d8857c81af000c46a83091251015e0578211011625cc494894b08160624002404d897e08440458057053624a406289731192035c01f84d712960ec414e8693009900fe108808b12d625cc092829b018a02bc2fb801708e614342f1803f0b1e05f206bc4db09b2035c4a54057815e0024108808b097e045c4b980df12d602c44a584d712ae143402b40df8422022c4b984db09b2252c4ab802501f600142ca817c81bb0844045812481af152400b40cb811a025c21c40af815e0c244b040b188ae133406540af80062372056cb6d08e9026e2e386b9053e))) (q (q (ReplayFast.packedGroup 6 0x641c3834306b22bf403a404b802a01ec02f85f9011a1d1c3718053001e012a02fc01500f617e404680610e8e1b8c02f850300a200f400d81371076142c212860900ea0d0c03b405f802a01ec2fc808d0bfe1aac028805b80fa005403d8061006b04dc09d803480130f2c004404d898e0022025c4df0a11010e27d804a80530cfc3a340218052055a00ac02109f2008427f80430e66012c021803d08de0054002800d04260022021c5030043022400a8005001a1534008804d022d00560088117002a012c2fb8595015a008400686bd0086047c04a4043809617dc307808880771af408b807b067217e40a082250011008604f802100ca029200ac4f909ea005201ac00300e900ae00880b700c2013c03e819f013a06d405d8b62804b013c5574015804a2f2c5d284fb000e15bc0218255002a110414c80bd028e1c640dd8332802b0054041800d0aa602b409a8008804b075c0068595005602b40df87010e3e0094086834f00be019420182e3002a2de42d28345011e0ac4038402584aa172c2ac80f5066a05241a2803a803b02b40a0805b112e0dcc24940158016039a008c0670022141c282801b002a13ec057858d001a012c30480050a1600f43628088802b004400e85ea8023005427c8089001a00240128069002200d45fa85f50c9d00962c780ac802b163400680250b1e02b4002854f003a012c008801500110096002804b0022140c00680e70d82034a008c069000600942c6801109f2002a034c58d000601e4161800503ea003435e817b0bea0e6c36640678006009202cc2270011009632780b10b1e02b400e857f0bea153c012814100ea01ec03180ab05aa019c00d865d007a016428580690096148c315809108da117400440698b1e02b42f0854f08de058421883ff00c2141c0444067804a018c03d807505aa15fc055801d0282163c056854f0162003403385e700b20024291804b00d20f34044406980f6163c056854f0a0e018404b808480cf1af403d807505aa00740a0858f015a153c04880090e460172012c009001a07d40588025001e154407440258b1e05ac00680ad0bea02c400e806f00ce0b5401282b480cf23d404c80930aa201a42818066804b07d4068800d004a11cc02584f701d101be037809b01260094045850300e5016602c86088167148c02540b1806207d4036401d89fe022427a804b001a163c2c680ad000a0ffc27487170dfa0072057c3650dba033a00ac0a50cba17dc3a680150dae0ec44a0800d152603a203cc1f500f10036006897280a70034029404f801a013a04bc00d012d02b600689788063003401840ab801a20da036c00d00d9028600680a0811b003404640a9801a204a052c00d0ced027e00687d4813700344d64099801a2772048c00d12ad023e0068a12811700344cf4089801a24ea043c00d10f10206006887c80fb003448a407b801a23fa03ac00d11d101ce00689a480e30034456406f801a26c2034c00d13a9019e00689d880c700344644061801a216202fc34f04aa13c202ec4f70095015e27a804a80a7050442c88ff0c02255a028c4f9009501365758008809725840b18003047a256a024c453001101161f68008807f03bc4bf40138026014201bc08b0189009e0138140805f05ec01a805d0c9900860108037010200ba010c07d028610ca006c0210a02000c030800d01c1006e01f800d0bca012c01f800d003600f42f485e700121a7c3228133013100fe4b9801b1276179c4ab85e512f200f40998928803713fc00d403d92960034074401b80360086006802101c100ae2e3803c8017002c3fa401d926e002200dc01b0bca25e400e865d0bce05044ab894b008a045c4b9880b127600ac28380a110b2012401cc5f70a1a09bc5f280da805717944bc85e712ae25cc405893b0faa17a447485d7007e141c01c86d90056069201cc705025a06fc00281d7007100ae42c86e90df200ac024c4f912c101164a585e712ae25cc2c68005004a24a201fc8ff05aa17e4236880b056a24ec283808c807b180c054403b811201e201cc5c30b8e15bc12a85cf0882104200ec5e70839002e0068355003a10f40d9800b0ec213dc1f7401d86aa06b45b6801f0072171c35c8d33053e053400e804d04b500e61aa87fb0fc60604097401f8b2a007c2c68576803f007c01c82c1173a015a01cc0390352000c00f8b95086500e600f81ad013a06cc001858d0afe00345b08001026200e43a1816908d20f7403140398006084411d8235023a19e42348067194209845d98cbb18be0a1c1a5401f801a006e009889a801b003400d835d0331006e00681ad0076003400d801f007201ac001823d08d62a1404580d9071209ac4b8403980720d543fd84328073003400f80030002069a00fc00d035a011200dc501001900463f3835516c20de43fa800b057a171c5b6876f0d71003601d8009007e0034008801f00360d542a0803d0b8e179c69980390a0613fc04d84dd017210ec222814d1c2e089a01cc01b00760034008801f06aa150401e85c71a661ae401c81c5015a053404f85c8807b0604253401b801a007c01f8049007a118c0298063048e11140bb801b091d014e008803f001a012401e8039003e118c02f8b6503c6014c17786030705018e00483eb0246089a02fc73d016a05dc30983ea80a70b041bf800a807b) (ReplayFast.packedGroup 5 0x46003865d003200f400880010a5e009c0448043001a0ed420b4017800e00f400880010a5e009c044850b0166008400b8004804314ac04f80150a520c3400f8b428013001c32e8001001617e4189801100da045c0ee8088800f001c048850500ba00440008089022e002c0548008802b000c000800b062600c401680e7000e024402e8009809a1af405140038cba0084011400182820054001800b0626009400084fd0012006c1fe4025801a0044029401580920502005c00b00c2007403d400b801600540aa801100fa00ac01a809d0022118c012402b82aa00aa005c00b00f500b6008810e802b005403d401787fe00b2007c01d073a001c32e8022800f003c00384790bce135c00b4007800e004427e8503004d001e281800709fa1182003c503000e1414020805d0bee003c050800d0ba60224360802f023600fa017cc53005e15d401b40418082003c02a4041874a0034384800500ba17dc025402f802215da003c05d000e0d0426b8ce519d601640228395077e01045a2400799d20224017800d0d8233741c9800f0a0a135c6758ce5008a2d14003804f171900be26b800d005e33743608088805f141467584fd092a2bec1df8bb30082011c5a28b8d008a339402d80870102015c1ff819b005e001202bc1270962040a017cadb001a174c61d8057183a138429e801f005d016e0ae815b1876307402bc18516010156036801d0141014e029807c8077018c18984ff0075014e03185d3022e17e41e14033807a1ccc0958170804700ac03e40218a0e039c02980330086008c095802080a7140409e40338062007600a850100d616540088505110e043c44385010a0e0034019807d01120abc00e404b941e16540564033802a018a016c12b005a029c54040218c421df2004c013015a00342a585d30366012c04f805700421fd4019809100f601d40b5847300120b5402a40498a02006427e865c806b045c024808880570064031802b006a02240088117009601244d1404b8bee015a01ac4ff005705041b6801900c600d42fb8011022e0abc0288089009e1154015809d155100d600c806300c2004408b814117121c7c03f8cf68053004408b401980c2005403d80110bf2045c02f8089003201f40148dab006a0504169805b00ba1cca01ac5f9005236ac01a80568033017c00a807b0bf2023400c86cd0c3e0224008811700ae2de40a0401980be022400a807b011a018409b804b09fa00f400d846f00a600142ca80ad0b2e027c34480750bc2005403d82d5003e006c2fc8019070e0d0c57e86a50e1e152c0064053802a01ec04f83ff10721ba437687110d560e44056859b0242)) (q (ReplayFast.packedGroup 2 0x3c00e809100c2063c0a0841d00720142002c0010cba141c02f4001801617e400080070cba0034054874d0dae001404480090079003600380010a5e002c2fc8313001a01b40028089007a11b4019400d802a085c009400986320032002c00901220054003801b013e005c304835d0022001400f85970315) (ReplayFast.packedGroup 0 0x30a060002001c0290b42001401e865d0006000401d805500f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26462 : (runProg 6 (evenMask 217) (s26462,get4 s26462 0) p26462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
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
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h54 h64 h72 h76 h90 h94 h100 h110 h114 h119 h124 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s26462 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4478 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z948,Z5600,Z948,Z948⟩,⟨Z1903,Z7339,Z1903,Z1903⟩,(R u127 (R u119 Z3254 119) 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5057 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5764,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),Z7618,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3505⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5340 u26 26) u90 90) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1392 u92 92),Z6787,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u126 (R u110 Z2390 110) 126),Z3776⟩,⟨⟨(R u7 Z722 7),Z5423,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1653 u92 92) u94 94),Z7016,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R (R Z2740 u54 54) u55 55),(R Z4168 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4626 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z984 28),(R Z5663 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u110 Z1959 110),Z7405,(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3337⟩,⟨⟨(R u7 Z304 7),Z5098,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z5850 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,(R Z7680 u52 52),Z2207,Z2207⟩,Z3589⟩,⟨⟨(R u76 Z587 76),(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1469,(R Z6837 u52 52),Z1469,Z1469⟩,(R u127 Z2437 127),Z3828⟩,⟨⟨(R Z779 u12 12),Z5466,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),Z7112,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2878,(R (R Z4260 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4937 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,(R Z5683 u100 100),Z1032,Z1032⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7495,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3388⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1219,Z6379,Z1219,Z1219⟩,⟨Z2243,(R Z7774 u52 52),Z2243,Z2243⟩,Z3651⟩,⟨⟨Z623,(R (R Z5375 u26 26) u90 90),Z623,Z623⟩,⟨(R u62 Z1520 62),(R Z6872 u52 52),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2489,Z3863⟩,⟨⟨(R u1 Z830 1),(R Z5522 u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7213 u52 52),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u57 Z2948 57),(R (R Z4284 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4973 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z5705 u100 100) u124 124),Z1077,Z1077⟩,⟨(R (R Z2078 u72 72) u100 100),(R Z7562 u52 52),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,Z3447⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5321 u26 26) u90 90) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z6723,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,(R Z7815 u52 52),Z2310,Z2310⟩,Z3732⟩,⟨⟨(R Z675 u46 46),(R (R (R Z5395 u26 26) u90 90) u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u127 Z1592 127),Z6940,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R (R Z2582 u52 52) u54 54),Z4064⟩,⟨⟨Z891,Z5562,Z891,Z891⟩,⟨Z1817,Z7278,Z1817,Z1817⟩,(R u57 Z3033 57),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4508 u100 100) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z964,Z5610,Z964,Z964⟩,⟨Z1921,Z7364,Z1921,Z1921⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z267,(R (R (R Z5076 u26 26) u90 90) u100 100),Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z5786 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u46 46),Z7623,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3522⟩,⟨⟨(R u76 Z526 76),(R (R Z5344 u26 26) u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1403 28),(R Z6804 u52 52),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u110 Z2396 110),Z3783⟩,⟨⟨(R u71 Z739 71),(R Z5444 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z7025 u52 52),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R (R Z2770 u118 118) u125 125),Z4196⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4652 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1000,(R Z5667 u100 100),Z1000,Z1000⟩,⟨(R Z1973 u118 118),Z7428,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3353⟩,⟨⟨(R u7 Z316 7),Z5108,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1191,Z6059,Z1191,Z1191⟩,⟨Z2216,Z7706,Z2216,Z2216⟩,Z3595⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R (R (R Z5361 u26 26) u90 90) u100 100) u124 124),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1485,Z6856,Z1485,Z1485⟩,(R u127 Z2444 127),Z3833⟩,⟨⟨(R u76 Z790 76),(R Z5475 u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1717,Z7146,Z1717,Z1717⟩,(R u119 Z2911 119),(R (R (R Z4268 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4941 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1047,(R Z5688 u100 100),Z1047,Z1047⟩,⟨Z2030,Z7516,Z2030,Z2030⟩,Z3417⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5206 u26 26) u90 90) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u72 72),(R Z6441 u52 52),(R Z1229 u72 72),(R Z1229 u72 72)⟩,⟨Z2248,Z7784,Z2248,Z2248⟩,Z3675⟩,⟨⟨Z644,(R (R Z5379 u26 26) u90 90),Z644,Z644⟩,⟨Z1565,Z6895,Z1565,Z1565⟩,Z2507,Z3874⟩,⟨⟨(R u65 Z847 65),(R (R Z5526 u100 100) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,Z7232,Z1771,Z1771⟩,(R u121 Z2961 121),(R (R (R Z4292 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4991 u100 100),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1082,Z5729,Z1082,Z1082⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z7586 u52 52),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,Z3470⟩,⟨⟨Z436,(R (R (R Z5325 u26 26) u90 90) u124 124),Z436,Z436⟩,⟨(R u28 Z1343 28),(R Z6729 u52 52),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2319 u46 46),(R Z7835 u52 52),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3738⟩,⟨⟨Z689,(R (R Z5400 u26 26) u90 90),Z689,Z689⟩,⟨(R u127 Z1598 127),Z6955,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R Z2635 u52 52) u55 55),Z4084⟩,⟨⟨(R Z913 u114 114),(R Z5574 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1823,(R Z7288 u52 52),Z1823,Z1823⟩,(R u127 (R u121 Z3057 121) 127),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4556,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z5632 u114 114),Z970,Z970⟩,⟨Z1928,Z7377,Z1928,Z1928⟩,Z3320⟩,⟨⟨Z272,(R (R Z5081 u26 26) u90 90),Z272,Z272⟩,⟨(R u7 Z1146 7),(R Z5809 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R Z7641 u52 52),Z2171,Z2171⟩,Z3534⟩,⟨⟨Z545,(R (R Z5348 u26 26) u90 90),Z545,Z545⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6813,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,Z2406,Z3789⟩,⟨⟨(R u71 Z746 71),(R (R Z5448 u100 100) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1680,Z7062,Z1680,Z1680⟩,(R u127 (R u119 Z2859 119) 127),Z4212⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1015,(R Z5673 u100 100),Z1015,Z1015⟩,⟨(R u7 Z1990 7),Z7468,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3373⟩,⟨⟨(R u71 Z326 71),(R (R Z5194 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1200,Z6219,Z1200,Z1200⟩,⟨Z2233,Z7718,Z2233,Z2233⟩,Z3609⟩,⟨⟨Z599,(R (R Z5366 u26 26) u90 90),Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6861 u52 52),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2459,Z3840⟩,⟨⟨Z800,(R Z5492 u124 124),Z800,Z800⟩,⟨Z1726,Z7160,Z1726,Z1726⟩,(R u57 Z2938 57),(R (R Z4272 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4946 u26 26) u90 90) u114 114),Z88,Z88⟩,⟨Z1054,(R (R Z5693 u100 100) u114 114),Z1054,Z1054⟩,⟨Z2041,Z7540,Z2041,Z2041⟩,Z3425⟩,⟨⟨(R u7 Z344 7),(R (R Z5313 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1234 u72 72),Z6577,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2256,Z7798,Z2256,Z2256⟩,Z3696⟩,⟨⟨Z650,(R (R Z5385 u26 26) u90 90),Z650,Z650⟩,⟨(R Z1579 u63 63),Z6911,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u57 Z2521 57),Z3878⟩,⟨⟨(R u65 Z854 65),(R (R Z5530 u100 100) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z7262,Z1787,Z1787⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4300 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4997 u100 100),Z194,Z194⟩,⟨(R Z1098 u54 54),(R Z5738 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u57 Z2091 57),Z7605,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3488⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z5330 u26 26) u90 90),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u28 Z1349 28),Z6757,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2339,Z3756⟩,⟨⟨Z705,(R (R (R Z5405 u26 26) u90 90) u114 114),Z705,Z705⟩,⟨(R u28 Z1612 28),Z6976,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u119 Z2658 119),Z4108⟩,⟨⟨Z917,(R Z5588 u100 100),Z917,Z917⟩,⟨Z1831,Z7314,Z1831,Z1831⟩,(R u28 Z3081 28),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4584 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z975 28),(R (R Z5657 u100 100) u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7385,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3325⟩,⟨⟨(R Z295 u72 72),(R (R Z5085 u26 26) u90 90),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5833 u124 124),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2189,Z7673,Z2189,Z2189⟩,Z3550⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1455,Z6831,Z1455,Z1455⟩,Z2428,Z3806⟩,⟨⟨Z754,(R (R Z5452 u100 100) u124 124),Z754,Z754⟩,⟨(R u65 Z1695 65),Z7089,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u127 (R u119 Z2866 119) 127),Z4244⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4908,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1021 u92 92),(R (R Z5678 u100 100) u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2012 71),(R Z7477 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3382⟩,⟨⟨(R u71 Z331 71),(R (R Z5198 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,Z6325,Z1210,Z1210⟩,⟨Z2239,Z7723,Z2239,Z2239⟩,Z3619⟩,⟨⟨Z611,(R (R Z5370 u26 26) u90 90),Z611,Z611⟩,⟨(R u62 Z1509 62),(R Z6867 u52 52),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2475 u46 46) u64 64),Z3859⟩,⟨⟨(R u1 Z814 1),(R Z5509 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,Z7175,Z1734,Z1734⟩,(R u57 Z2943 57),(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4950 u26 26) u90 90) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R Z5698 u100 100),Z1070,Z1070⟩,⟨Z2052,Z7553,Z2052,Z2052⟩,Z3441⟩,⟨⟨(R u1 Z398 1),(R (R Z5317 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1256 u26 26),Z6675,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u76 Z2275 76),(R Z7806 u52 52),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3712⟩,⟨⟨Z654,(R (R Z5390 u26 26) u90 90),Z654,Z654⟩,⟨(R u127 Z1586 127),Z6923,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u121 Z2550 121),Z4052⟩,⟨⟨Z871,(R Z5549 u124 124),Z871,Z871⟩,⟨(R Z1813 u100 100),Z7267,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z3020 57),(R Z4324 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5010 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5753,Z1105,Z1105⟩,⟨(R u121 Z2112 121),(R Z7610 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3498⟩,⟨⟨(R Z491 u90 90),(R (R Z5335 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1388 u92 92),Z6767,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u126 (R u110 Z2382 110) 126),Z3761⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5410 u26 26) u90 90) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1620,(R Z6990 u52 52),Z1620,Z1620⟩,(R (R (R Z2716 u100 100) u114 114) u124 124),Z4130⟩,⟨⟨Z941,(R (R Z5592 u100 100) u114 114),Z941,Z941⟩,⟨(R Z1844 u52 52),Z7328,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u62 (R u57 Z3131 57) 62),Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4484 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z952,Z5601,Z952,Z952⟩,⟨Z1914,(R Z7341 u52 52),Z1914,Z1914⟩,(R u127 (R u119 Z3255 119) 127)⟩,⟨⟨Z247,(R (R Z5073 u26 26) u90 90),Z247,Z247⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5768 u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),Z7619,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3517⟩,⟨⟨(R u76 Z522 76),(R (R Z5341 u26 26) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1393,(R Z6791 u52 52),Z1393,Z1393⟩,(R u126 (R u110 Z2391 110) 126),Z3778⟩,⟨⟨(R u7 Z723 7),(R Z5431 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7022,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R (R Z2741 u54 54) u55 55),Z4176⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4628 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z987 28),(R Z5664 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1963,(R Z7409 u52 52),Z1963,Z1963⟩,Z3341⟩,⟨⟨(R u7 Z305 7),Z5104,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5854 u114 114),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2210,(R Z7683 u52 52),Z2210,Z2210⟩,Z3591⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1470,Z6850,Z1470,Z1470⟩,(R u127 Z2439 127),Z3829⟩,⟨⟨(R Z780 u12 12),Z5468,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),Z7114,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4938 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R Z5684 u100 100),Z1038,Z1038⟩,⟨(R u71 Z2021 71),(R Z7499 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3412⟩,⟨⟨(R u7 Z337 7),(R (R Z5203 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1221,Z6425,Z1221,Z1221⟩,⟨Z2244,Z7776,Z2244,Z2244⟩,Z3653⟩,⟨⟨Z628,(R (R (R Z5376 u26 26) u90 90) u114 114),Z628,Z628⟩,⟨Z1553,Z6874,Z1553,Z1553⟩,(R u110 Z2495 110),Z3866⟩,⟨⟨(R u65 Z840 65),(R Z5523 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z7220,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u121 Z2955 121),(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4979 u100 100),Z141,Z141⟩,⟨Z1078,(R Z5715 u124 124),Z1078,Z1078⟩,⟨(R (R Z2079 u72 72) u100 100),Z7572,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,Z3454⟩,⟨⟨(R u65 Z424 65),(R (R Z5322 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z6725,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2313,Z7823,Z2313,Z2313⟩,Z3733⟩,⟨⟨Z680,(R (R (R Z5397 u26 26) u90 90) u114 114),Z680,Z680⟩,⟨(R u127 Z1594 127),Z6941,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R Z2586 u52 52) u54 54),Z4072⟩,⟨⟨Z902,(R Z5564 u124 124),Z902,Z902⟩,⟨Z1819,Z7279,Z1819,Z1819⟩,(R u57 Z3034 57),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4516,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,(R Z5611 u114 114),Z966,Z966⟩,⟨Z1923,Z7371,Z1923,Z1923⟩,Z3317⟩,⟨⟨Z268,(R (R Z5077 u26 26) u90 90),Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z5796 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2159 u46 46),(R Z7628 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3524⟩,⟨⟨(R u76 Z529 76),(R (R Z5345 u26 26) u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1412 28),Z6810,(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2401,Z3784⟩,⟨⟨(R u71 Z740 71),(R Z5445 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z7027,Z1659,Z1659⟩,(R u119 Z2852 119),Z4204⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4664,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,(R Z5668 u100 100),Z1008,Z1008⟩,⟨Z1977,Z7438,Z1977,Z1977⟩,Z3355⟩,⟨⟨(R u7 Z317 7),(R Z5109 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,Z6077,Z1193,Z1193⟩,⟨Z2220,Z7707,Z2220,Z2220⟩,Z3596⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5363 u26 26) u90 90),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1487,Z6857,Z1487,Z1487⟩,(R u127 Z2446 127),Z3835⟩,⟨⟨Z794,Z5476,Z794,Z794⟩,⟨Z1720,Z7152,Z1720,Z1720⟩,(R u119 Z2914 119),(R (R Z4269 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4942 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1048,(R Z5689 u100 100),Z1048,Z1048⟩,⟨Z2031,(R Z7520 u52 52),Z2031,Z2031⟩,Z3418⟩,⟨⟨(R u7 Z341 7),(R Z5210 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1231 u72 72),(R Z6443 u52 52),(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨Z2250,(R Z7785 u52 52),Z2250,Z2250⟩,Z3677⟩,⟨⟨Z646,(R (R (R Z5380 u26 26) u90 90) u124 124),Z646,Z646⟩,⟨Z1574,Z6897,Z1574,Z1574⟩,(R u57 Z2509 57),Z3875⟩,⟨⟨(R u65 Z849 65),(R Z5527 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z7242,Z1773,Z1773⟩,(R u121 Z2962 121),(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4993 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1084,(R Z5730 u124 124),Z1084,Z1084⟩,⟨Z2083,Z7598,Z2083,Z2083⟩,Z3471⟩,⟨⟨Z440,(R (R Z5327 u26 26) u90 90),Z440,Z440⟩,⟨(R u28 Z1344 28),Z6742,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2320 u46 46),(R Z7844 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3739⟩,⟨⟨(R u110 Z693 110),(R (R (R Z5401 u26 26) u90 90) u124 124),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1600,(R Z6957 u52 52),Z1600,Z1600⟩,(R Z2637 u52 52),Z4092⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5579 u124 124),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1825,Z7295,Z1825,Z1825⟩,(R u121 Z3058 121),Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4560,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R Z5636 u124 124),Z971,Z971⟩,⟨Z1931,Z7379,Z1931,Z1931⟩,Z3321⟩,⟨⟨Z290,(R (R (R Z5082 u26 26) u90 90) u114 114),Z290,Z290⟩,⟨(R u71 Z1158 71),Z5819,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,Z7654,Z2177,Z2177⟩,Z3545⟩,⟨⟨(R u76 Z573 76),(R (R Z5349 u26 26) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1447,Z6814,Z1447,Z1447⟩,Z2423,Z3801⟩,⟨⟨(R u71 Z748 71),(R Z5449 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z7064,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u127 (R u119 Z2860 119) 127),Z4216⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4724 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1017 u92 92),(R (R Z5674 u100 100) u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1995 7),Z7474,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3375⟩,⟨⟨(R u71 Z328 71),(R (R Z5195 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,Z6245,Z1203,Z1203⟩,⟨Z2236,Z7719,Z2236,Z2236⟩,Z3610⟩,⟨⟨Z602,(R (R (R Z5367 u26 26) u90 90) u114 114),Z602,Z602⟩,⟨(R (R Z1497 u94 94) u125 125),Z6863,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2461,Z3841⟩,⟨⟨(R u76 Z803 76),(R Z5494 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1727,(R Z7165 u52 52),Z1727,Z1727⟩,(R u57 Z2939 57),(R (R Z4273 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4947 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,(R (R Z5694 u100 100) u114 114),Z1056,Z1056⟩,⟨Z2042,Z7541,Z2042,Z2042⟩,Z3427⟩,⟨⟨(R u1 Z389 1),(R (R Z5314 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z6579,Z1235,Z1235⟩,⟨Z2259,Z7799,Z2259,Z2259⟩,Z3707⟩,⟨⟨Z651,(R (R Z5386 u26 26) u90 90),Z651,Z651⟩,⟨Z1580,Z6912,Z1580,Z1580⟩,(R u121 Z2544 121),Z3879⟩,⟨⟨(R u65 Z856 65),(R Z5536 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1803,(R Z7263 u52 52),Z1803,Z1803⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4306 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4998 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1100 u54 54),(R (R Z5741 u114 114) u124 124),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u57 Z2095 57),Z7606,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3489⟩,⟨⟨(R u76 Z470 76),(R (R Z5332 u26 26) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1350 28),Z6758,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R Z2347 u125 125),Z3757⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5406 u26 26) u90 90) u114 114) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z6978,Z1614,Z1614⟩,Z2663,Z4112⟩,⟨⟨Z926,(R Z5589 u100 100),Z926,Z926⟩,⟨Z1833,(R Z7318 u52 52),Z1833,Z1833⟩,(R (R Z3092 u52 52) u64 64),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4592,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,(R Z5658 u100 100),Z976,Z976⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7386 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3326⟩,⟨⟨(R Z296 u72 72),(R (R (R Z5086 u26 26) u90 90) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u71 Z1167 71),(R Z5838 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2193,Z7674,Z2193,Z2193⟩,Z3559⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5354 u26 26) u90 90) u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1459,Z6833,Z1459,Z1459⟩,(R u127 Z2430 127),Z3823⟩,⟨⟨Z758,(R Z5458 u114 114),Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z7093 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u127 (R u119 Z2868 119) 127),(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4917,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1022 u92 92),(R Z5680 u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z7481 u52 52),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,Z3384⟩,⟨⟨(R u71 Z332 71),(R (R Z5199 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,Z6327,Z1212,Z1212⟩,⟨Z2240,(R Z7725 u52 52),Z2240,Z2240⟩,Z3620⟩,⟨⟨Z618,(R (R (R Z5371 u26 26) u90 90) u124 124),Z618,Z618⟩,⟨(R u62 Z1510 62),Z6869,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2477 u46 46) u64 64),Z3860⟩,⟨⟨(R u1 Z817 1),Z5510,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7182,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u57 Z2945 57),(R (R Z4278 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4954 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,(R Z5699 u100 100),Z1072,Z1072⟩,⟨Z2054,Z7554,Z2054,Z2054⟩,Z3443⟩,⟨⟨(R u1 Z405 1),(R (R Z5318 u26 26) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1274 121),(R Z6683 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2281 76),Z7808,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3713⟩,⟨⟨Z657,(R (R (R Z5391 u26 26) u90 90) u114 114),Z657,Z657⟩,⟨(R u127 Z1588 127),Z6926,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u121 Z2551 121),Z4056⟩,⟨⟨Z877,(R Z5553 u114 114),Z877,Z877⟩,⟨(R Z1814 u100 100),(R Z7270 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z3021 57),Z4328⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5036 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z5754,Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z7612,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3500⟩,⟨⟨Z493,(R (R Z5336 u26 26) u90 90),Z493,Z493⟩,⟨(R Z1389 u92 92),Z6773,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u126 (R u110 Z2384 110) 126),Z3762⟩,⟨⟨(R u7 Z716 7),(R (R Z5412 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1623 28),Z7003,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R Z2717 u100 100) u124 124),Z4148⟩,⟨⟨Z942,(R Z5593 u100 100),Z942,Z942⟩,⟨Z1871,(R Z7330 u52 52),Z1871,Z1871⟩,(R u62 Z3183 62),Z4456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4488 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z954,Z5603,Z954,Z954⟩,⟨Z1919,Z7347,Z1919,Z1919⟩,(R u127 Z3256 127)⟩,⟨⟨Z261,(R (R Z5074 u26 26) u90 90),Z261,Z261⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5772 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2136,Z7620,Z2136,Z2136⟩,Z3519⟩,⟨⟨(R u76 Z523 76),(R (R Z5342 u26 26) u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1399 28),Z6798,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u126 (R u110 Z2393 110) 126),Z3780⟩,⟨⟨(R u71 Z733 71),Z5439,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7023,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R Z2744 u54 54),Z4180⟩⟩,⟨⟨⟨Z35,Z4632,Z35,Z35⟩,⟨Z997,(R Z5665 u100 100),Z997,Z997⟩,⟨(R u110 Z1965 110),Z7417,(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z3351⟩,⟨⟨(R u7 Z306 7),Z5105,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z6005,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2212,Z7699,Z2212,Z2212⟩,Z3593⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R (R Z5359 u26 26) u90 90) u100 100),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1472,Z6852,Z1472,Z1472⟩,(R u127 Z2441 127),Z3830⟩,⟨⟨(R Z783 u12 12),(R Z5471 u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1712,Z7122,Z1712,Z1712⟩,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R Z4264 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4939 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,(R (R Z5685 u100 100) u124 124),Z1041,Z1041⟩,⟨(R u119 (R u71 Z2022 71) 119),Z7506,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3413⟩,⟨⟨(R u7 Z338 7),(R (R Z5204 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1223,Z6427,Z1223,Z1223⟩,⟨Z2245,Z7782,Z2245,Z2245⟩,Z3658⟩,⟨⟨Z635,(R (R Z5377 u26 26) u90 90),Z635,Z635⟩,⟨Z1554,(R Z6876 u52 52),Z1554,Z1554⟩,Z2498,Z3868⟩,⟨⟨(R u65 Z843 65),(R Z5524 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z7221,Z1765,Z1765⟩,(R u121 Z2956 121),(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4980,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1079,(R Z5719 u114 114),Z1079,Z1079⟩,⟨(R Z2080 u72 72),(R Z7576 u52 52),(R Z2080 u72 72),(R Z2080 u72 72)⟩,Z3458⟩,⟨⟨(R u65 Z430 65),(R (R Z5323 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1282 u90 90),Z6726,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2316 u46 46),(R Z7825 u52 52),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3735⟩,⟨⟨(R u110 Z682 110),(R (R Z5398 u26 26) u90 90),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u127 Z1595 127),Z6942,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2613,(R Z4076 u100 100)⟩,⟨⟨(R Z911 u90 90),(R Z5566 u114 114),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1820,Z7280,Z1820,Z1820⟩,(R u127 (R u121 Z3055 121) 127),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z968,(R Z5615 u124 124),Z968,Z968⟩,⟨Z1924,Z7373,Z1924,Z1924⟩,Z3318⟩,⟨⟨Z269,(R (R Z5078 u26 26) u90 90),Z269,Z269⟩,⟨(R u7 Z1141 7),(R Z5800 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2161 u46 46),(R Z7630 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3527⟩,⟨⟨Z535,(R (R (R Z5346 u26 26) u90 90) u114 114),Z535,Z535⟩,⟨(R u28 (R (R Z1415 u12 12) u26 26) 28),Z6811,(R u28 (R (R Z1415 u12 12) u26 26) 28),(R u28 (R (R Z1415 u12 12) u26 26) 28)⟩,Z2402,Z3786⟩,⟨⟨(R u71 Z742 71),(R Z5446 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R Z7029 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u127 (R u119 Z2853 119) 127),(R Z4205 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4684 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,(R (R Z5670 u100 100) u124 124),Z1009,Z1009⟩,⟨(R u7 Z1984 7),Z7455,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3357⟩,⟨⟨(R u71 Z324 71),(R Z5176 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1195,Z6079,Z1195,Z1195⟩,⟨Z2222,Z7708,Z2222,Z2222⟩,Z3606⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5364 u26 26) u90 90),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1490,Z6858,Z1490,Z1490⟩,Z2449,Z3837⟩,⟨⟨(R u76 Z796 76),(R Z5479 u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1723,Z7158,Z1723,Z1723⟩,Z2923,(R (R Z4270 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4943 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,(R Z5690 u100 100),Z1049,Z1049⟩,⟨Z2032,Z7533,Z2032,Z2032⟩,Z3422⟩,⟨⟨(R u7 Z342 7),(R Z5253 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1232 u72 72),Z6469,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2253,Z7787,Z2253,Z2253⟩,Z3682⟩,⟨⟨Z647,(R (R Z5383 u26 26) u90 90),Z647,Z647⟩,⟨(R Z1577 u63 63),Z6901,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u57 Z2512 57),Z3876⟩,⟨⟨(R u65 Z851 65),(R Z5528 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1777,(R Z7246 u52 52),Z1777,Z1777⟩,(R u121 Z2963 121),(R (R Z4296 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4994 u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1087,(R Z5732 u114 114),Z1087,Z1087⟩,⟨(R u57 Z2086 57),Z7599,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3472⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z5328 u26 26) u90 90) u100 100),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u28 Z1346 28),(R Z6746 u52 52),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u110 Z2330 110),(R Z7846 u52 52),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3741⟩,⟨⟨(R u110 Z696 110),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1606,Z6965,Z1606,Z1606⟩,(R (R Z2638 u52 52) u55 55),Z4096⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5582 u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1827,Z7301,Z1827,Z1827⟩,(R u121 Z3059 121),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4576,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z972 28),(R (R Z5641 u114 114) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1937,Z7383,Z1937,Z1937⟩,Z3322⟩,⟨⟨Z292,(R (R Z5083 u26 26) u90 90),Z292,Z292⟩,⟨(R u71 Z1161 71),(R Z5824 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u110 Z2180 110),Z7661,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3546⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5350 u26 26) u90 90) u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1450,(R Z6816 u52 52),Z1450,Z1450⟩,(R Z2425 u63 63),Z3803⟩,⟨⟨(R u71 Z749 71),(R Z5450 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z7076,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u127 (R u119 Z2862 119) 127),Z4224⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4905 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1018 u92 92),(R Z5675 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z1998 u55 55),Z7475,(R Z1998 u55 55),(R Z1998 u55 55)⟩,Z3376⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1207,Z6269,Z1207,Z1207⟩,⟨Z2237,Z7720,Z2237,Z2237⟩,Z3611⟩,⟨⟨Z605,(R (R Z5368 u26 26) u90 90),Z605,Z605⟩,⟨(R (R Z1498 u94 94) u125 125),Z6864,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2463,Z3854⟩,⟨⟨(R Z808 u72 72),(R Z5496 u114 114),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1729,(R Z7168 u52 52),Z1729,Z1729⟩,(R u57 Z2940 57),(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4948 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,(R (R Z5695 u100 100) u114 114),Z1058,Z1058⟩,⟨Z2044,Z7546,Z2044,Z2044⟩,Z3428⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5315 u26 26) u90 90) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z6587,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u12 12),(R Z7801 u52 52),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3708⟩,⟨⟨Z652,(R (R Z5387 u26 26) u90 90),Z652,Z652⟩,⟨(R u127 Z1583 127),Z6919,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u121 Z2547 121),Z3881⟩,⟨⟨Z859,(R Z5540 u124 124),Z859,Z859⟩,⟨Z1805,Z7265,Z1805,Z1805⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4308 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4999 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1102 u54 54),(R Z5745 u124 124),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2100 57),Z7607,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3491⟩,⟨⟨(R u76 Z477 76),(R (R Z5333 u26 26) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1351 28),Z6759,(R u28 Z1351 28),(R u28 Z1351 28)⟩,(R u126 (R u110 Z2377 110) 126),Z3759⟩,⟨⟨(R u7 Z710 7),(R (R Z5408 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1617 28),(R Z6980 u52 52),(R u28 Z1617 28),(R u28 Z1617 28)⟩,Z2699,(R Z4116 u124 124)⟩,⟨⟨Z938,(R Z5590 u100 100),Z938,Z938⟩,⟨Z1836,Z7320,Z1836,Z1836⟩,(R u62 (R u57 Z3129 57) 62),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4608,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z978 28),(R Z5660 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u110 Z1952 110),(R Z7390 u52 52),(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z3331⟩,⟨⟨(R Z297 u72 72),Z5088,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u71 Z1169 71),(R (R Z5841 u114 114) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z7675,Z2194,Z2194⟩,Z3581⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1461,Z6834,Z1461,Z1461⟩,(R u127 Z2433 127),Z3826⟩,⟨⟨Z772,Z5459,Z772,Z772⟩,⟨(R u65 Z1700 65),Z7101,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u127 (R u119 Z2869 119) 127),(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4921 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R Z5681 u100 100) u114 114),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z7484 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3385⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z5200 u26 26) u90 90),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1213,Z6335,Z1213,Z1213⟩,⟨Z2241,Z7770,Z2241,Z2241⟩,Z3627⟩,⟨⟨Z620,(R (R Z5373 u26 26) u90 90),Z620,Z620⟩,⟨(R u62 Z1515 62),Z6870,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R Z2478 u46 46) u64 64),Z3861⟩,⟨⟨(R u1 Z819 1),Z5513,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1760 u100 100),Z7196,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2946 57),(R (R Z4280 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4955,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,(R (R Z5700 u100 100) u124 124),Z1075,Z1075⟩,⟨Z2058,(R Z7555 u52 52),Z2058,Z2058⟩,Z3445⟩,⟨⟨(R u65 Z415 65),(R (R Z5319 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z6691,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7810 u52 52),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3716⟩,⟨⟨Z663,(R (R Z5393 u26 26) u90 90),Z663,Z663⟩,⟨(R u127 Z1589 127),Z6927,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2570,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨(R Z885 u26 26),(R Z5557 u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1815 u100 100),Z7272,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z3022 57),Z4332⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5040 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5755 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),Z7613,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3501⟩,⟨⟨(R Z514 u12 12),(R (R Z5337 u26 26) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1390 u92 92),Z6775,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u126 (R u110 Z2386 110) 126),Z3763⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5413 u26 26) u90 90) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1630 u64 64),Z7010,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R (R Z2718 u100 100) u114 114) u124 124),Z4160⟩,⟨⟨Z943,(R Z5594 u100 100),Z943,Z943⟩,⟨Z1873,Z7336,Z1873,Z1873⟩,(R u62 Z3190 62),Z4460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4492 u100 100) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z5608,Z958,Z958⟩,⟨Z1920,Z7349,Z1920,Z1920⟩,(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨Z264,(R (R Z5075 u26 26) u90 90),Z264,Z264⟩,⟨(R u7 Z1132 7),(R (R Z5777 u114 114) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,(R Z7621 u52 52),Z2151,Z2151⟩,Z3521⟩,⟨⟨(R u76 Z525 76),(R (R Z5343 u26 26) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1401 28),Z6800,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u126 (R u110 Z2394 110) 126),Z3782⟩,⟨⟨(R u71 Z736 71),(R Z5443 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7024,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u119 Z2761 119),(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4636,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,(R (R Z5666 u100 100) u114 114),Z999,Z999⟩,⟨(R u110 Z1968 110),(R Z7421 u52 52),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3352⟩,⟨⟨(R u7 Z314 7),Z5107,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,Z6007,Z1182,Z1182⟩,⟨Z2213,(R Z7703 u52 52),Z2213,Z2213⟩,Z3594⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1484,(R Z6854 u52 52),Z1484,Z1484⟩,(R u127 Z2443 127),Z3831⟩,⟨⟨Z787,Z5474,Z787,Z787⟩,⟨Z1715,Z7139,Z1715,Z1715⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z4266 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R (R Z5687 u100 100) u114 114),Z1046,Z1046⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z7510 u52 52),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3415⟩,⟨⟨(R u7 Z339 7),(R (R Z5205 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1226,Z6435,Z1226,Z1226⟩,⟨Z2247,Z7783,Z2247,Z2247⟩,Z3674⟩,⟨⟨Z641,(R (R Z5378 u26 26) u90 90),Z641,Z641⟩,⟨Z1564,(R Z6879 u52 52),Z1564,Z1564⟩,(R Z2505 u128 128),Z3873⟩,⟨⟨(R u65 Z845 65),(R Z5525 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,(R Z7225 u52 52),Z1768,Z1768⟩,(R u121 Z2957 121),(R (R (R Z4290 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4985 u114 114),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1081,(R Z5723 u124 124),Z1081,Z1081⟩,⟨(R (R Z2081 u72 72) u100 100),Z7582,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,Z3469⟩,⟨⟨(R u65 Z431 65),(R (R Z5324 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z6727,Z1341,Z1341⟩,⟨(R Z2318 u46 46),(R Z7828 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3737⟩,⟨⟨Z683,(R (R Z5399 u26 26) u90 90),Z683,Z683⟩,⟨(R u127 Z1597 127),Z6953,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R Z2634 u52 52) u55 55),Z4080⟩,⟨⟨(R (R Z912 u90 90) u114 114),(R Z5573 u114 114),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1822,(R Z7281 u52 52),Z1822,Z1822⟩,(R u127 (R u121 Z3056 121) 127),(R Z4348 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4540,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,Z5628,Z969,Z969⟩,⟨Z1925,(R Z7375 u52 52),Z1925,Z1925⟩,Z3319⟩,⟨⟨Z270,(R (R Z5079 u26 26) u90 90),Z270,Z270⟩,⟨(R u7 Z1143 7),(R Z5804 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2162 u46 46),Z7637,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3531⟩,⟨⟨Z538,(R (R Z5347 u26 26) u90 90),Z538,Z538⟩,⟨(R u28 (R (R Z1418 u12 12) u26 26) 28),Z6812,(R u28 (R (R Z1418 u12 12) u26 26) 28),(R u28 (R (R Z1418 u12 12) u26 26) 28)⟩,Z2403,Z3787⟩,⟨⟨(R u71 Z745 71),(R Z5447 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1669 1),Z7047,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u127 (R u119 Z2856 119) 127),(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4696,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1012,(R Z5672 u100 100),Z1012,Z1012⟩,⟨(R u7 Z1986 7),Z7462,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3372⟩,⟨⟨(R u71 Z325 71),(R (R Z5193 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,Z6081,Z1197,Z1197⟩,⟨Z2224,Z7712,Z2224,Z2224⟩,Z3608⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5365 u26 26) u90 90),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6859,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2454,Z3839⟩,⟨⟨(R u76 Z797 76),(R Z5488 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1724,Z7159,Z1724,Z1724⟩,(R (R Z2930 u118 118) u128 128),(R (R Z4271 u26 26) u90 90)⟩⟩,⟨⟨⟨Z87,(R (R Z4945 u26 26) u90 90),Z87,Z87⟩,⟨Z1051,(R (R Z5691 u100 100) u124 124),Z1051,Z1051⟩,⟨Z2033,(R Z7537 u52 52),Z2033,Z2033⟩,Z3424⟩,⟨⟨(R u7 Z343 7),(R Z5254 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1233 u72 72),Z6471,(R Z1233 u72 72),(R Z1233 u72 72)⟩,⟨Z2254,(R Z7792 u52 52),Z2254,Z2254⟩,Z3689⟩,⟨⟨Z649,(R (R (R Z5384 u26 26) u90 90) u114 114),Z649,Z649⟩,⟨(R Z1578 u63 63),Z6909,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u57 Z2518 57),Z3877⟩,⟨⟨(R u65 Z853 65),(R Z5529 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1782,Z7259,Z1782,Z1782⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4298 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4996 u100 100) u114 114),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1088,(R Z5736 u124 124),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z7603 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3473⟩,⟨⟨(R Z462 u12 12),(R (R Z5329 u26 26) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 Z1347 28),Z6756,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2336,(R Z7849 u52 52),Z2336,Z2336⟩,Z3750⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5404 u26 26) u90 90) u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1611 28),(R Z6969 u52 52),(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2647,Z4104⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z5587 u100 100),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1829,Z7303,Z1829,Z1829⟩,(R u121 Z3060 121),(R Z4424 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4580,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R Z5655 u100 100),Z973,Z973⟩,⟨(R (R Z1945 u46 46) u54 54),Z7384,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3323⟩,⟨⟨(R Z294 u72 72),(R (R Z5084 u26 26) u90 90),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1163 71),(R Z5830 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2186 u122 122),(R Z7665 u52 52),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3547⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1453,Z6823,Z1453,Z1453⟩,(R Z2426 u63 63),Z3805⟩,⟨⟨(R u71 Z751 71),(R Z5451 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z7078,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u127 (R u119 Z2865 119) 127),Z4228⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4906,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1020 u92 92),(R Z5676 u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2010 71),Z7476,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3378⟩,⟨⟨(R u71 Z330 71),(R (R Z5197 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1209,Z6271,Z1209,Z1209⟩,⟨Z2238,(R Z7721 u52 52),Z2238,Z2238⟩,Z3613⟩,⟨⟨Z609,(R (R Z5369 u26 26) u90 90),Z609,Z609⟩,⟨(R u62 Z1504 62),Z6865,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2472,Z3858⟩,⟨⟨Z811,(R Z5501 u124 124),Z811,Z811⟩,⟨Z1732,Z7174,Z1732,Z1732⟩,(R u57 Z2942 57),(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4949 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1064,Z1064⟩,⟨Z2047,Z7552,Z2047,Z2047⟩,Z3430⟩,⟨⟨(R u1 Z395 1),(R (R Z5316 u26 26) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1253 57),Z6639,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u76 Z2272 76),Z7803,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3710⟩,⟨⟨Z653,(R (R (R Z5388 u26 26) u90 90) u124 124),Z653,Z653⟩,⟨Z1585,Z6920,Z1585,Z1585⟩,(R u121 Z2548 121),(R (R Z3911 u26 26) u90 90)⟩,⟨⟨Z864,Z5543,Z864,Z864⟩,⟨Z1808,Z7266,Z1808,Z1808⟩,Z3018,Z4320⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5000 u100 100) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5750 u124 124),Z1103,Z1103⟩,⟨(R u57 Z2102 57),Z7608,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3495⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5334 u26 26) u90 90) u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1358,(R Z6762 u52 52),Z1358,Z1358⟩,(R u126 (R u110 Z2380 110) 126),Z3760⟩,⟨⟨(R u7 Z713 7),(R (R Z5409 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1618 28),Z6986,(R u28 Z1618 28),(R u28 Z1618 28)⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R Z4128 u26 26) u90 90)⟩,⟨⟨Z940,(R Z5591 u100 100),Z940,Z940⟩,⟨(R Z1839 u52 52),Z7326,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u62 (R u57 Z3130 57) 62),Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4624,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z981 28),(R (R Z5661 u100 100) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1957,(R Z7393 u52 52),Z1957,Z1957⟩,Z3335⟩,⟨⟨(R u7 Z302 7),Z5089,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5845 u124 124),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2196,(R Z7676 u52 52),Z2196,Z2196⟩,Z3585⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1464,Z6835,Z1464,Z1464⟩,(R u127 Z2435 127),Z3827⟩,⟨⟨Z774,(R Z5462 u124 124),Z774,Z774⟩,⟨(R u65 Z1701 65),(R Z7105 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u119 Z2874 119),(R (R Z4258 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4925 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R Z5682 u100 100),Z1025,Z1025⟩,⟨(R u71 Z2018 71),(R Z7486 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3386⟩,⟨⟨(R u7 Z335 7),(R (R Z5201 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,Z6377,Z1217,Z1217⟩,⟨Z2242,Z7772,Z2242,Z2242⟩,Z3632⟩,⟨⟨Z621,(R (R Z5374 u26 26) u90 90),Z621,Z621⟩,⟨(R u62 Z1516 62),Z6871,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R Z2480 u46 46) u64 64),Z3862⟩,⟨⟨(R u1 Z823 1),(R Z5515 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7209,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u57 Z2947 57),(R (R Z4282 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4967 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z5703 u100 100) u124 124),Z1076,Z1076⟩,⟨Z2059,(R Z7559 u52 52),Z2059,Z2059⟩,Z3446⟩,⟨⟨(R u65 Z421 65),(R (R Z5320 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z6695 u52 52),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R Z7813 u52 52),Z2295,Z2295⟩,Z3722⟩,⟨⟨Z669,(R (R Z5394 u26 26) u90 90),Z669,Z669⟩,⟨Z1591,Z6928,Z1591,Z1591⟩,(R (R Z2581 u52 52) u54 54),(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R Z888 u26 26),(R Z5560 u114 114),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1816 u100 100),Z7273,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u57 Z3032 57),Z4334⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5045 u114 114) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5759 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),Z7615,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3503⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5338 u26 26) u90 90) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1391 u92 92),(R Z6777 u52 52),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u126 (R u110 Z2388 110) 126),Z3775⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5415 u26 26) u90 90) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,Z7012,Z1640,Z1640⟩,Z2719,Z4164⟩,⟨⟨Z945,(R (R Z5596 u100 100) u124 124),Z945,Z945⟩,⟨Z1879,Z7337,Z1879,Z1879⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z4476 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26462 ok26462)
