import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s15650 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 134704671129688) (lf 155653) (lf 155653)) (lf 1062946280693858444) (lf 1585320401457315872) (lf 819747501627588648)) (node (node (lf 112711552835717) (lf 7674566185375712411656) (lf 112711552835717) (lf 112711552835717)) (lf 1432179319744348190) (lf 1080992568866095278) (lf 1053934679835361320)) (node (node (lf 14563942549) (lf 7969876242132420296752) (lf 14563942549) (lf 14563942549)) (lf 12101460473106039078920) (lf 3244321) (lf 112163072458828)) (node (lf 11476983971) (lf 8855446076609906966672) (lf 3449251) (lf 123153356161096))) (node (node (node (lf 1335443) (lf 134701315817510) (lf 1335443) (lf 1335443)) (lf 1369121227842846736) (lf 1053968771877191842) (lf 981884784794615862)) (node (node (lf 1695879) (lf 7305793433487435923464) (lf 1695879) (lf 1695879)) (lf 12953567392) (lf 974931) (lf 11543707720)) (node (node (lf 8043492070650799079562) (lf 1044953874765119568) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1679437) (lf 3408201) (lf 119859653066824)) (node (lf 100616656707747) (lf 119311307415701) (lf 954855489039663144) (lf 1053958868151484500))) (node (node (node (lf 13221798021) (lf 1103500667773452336) (lf 13221798021) (lf 13221798021)) (lf 132503030800529) (lf 16108036264) (lf 102266125484072)) (node (node (lf 11879456909) (lf 7969930265536739541004) (lf 11879456909) (lf 11879456909)) (lf 46734412161093) (lf 8121147479) (lf 918839889314283574)) (node (lf 10671579287) (lf 1062962225558880396) (lf 3391835) (lf 1053958873923010644)) (node (lf 97318121824393) (lf 66526426882121) (lf 1035927978913873974) (lf 119854821310554))) (node (node (node (lf 756683911430455428) (lf 134705745313866) (lf 756683911430455428) (lf 756683911430455428)) (lf 100617327796375) (lf 15906480301) (lf 1053947877196120104)) (node (node (lf 10537312389) (lf 7969930276531855818784) (lf 10537312389) (lf 10537312389)) (lf 113263053914246) (lf 3318163) (lf 8634031089679745056822)) (node (lf 123708011454623) (lf 53331750395977) (lf 3359083) (lf 128655746220132)) (node (lf 129205167022243) (lf 120410617757850) (lf 12885884939) (lf 1103492968507588616)))) (node (node (node (node (lf 548899) (lf 1103489670912180246) (lf 548899) (lf 548899)) (lf 4228243495) (lf 123709958062288) (lf 12483657884)) (node (node (lf 253969) (lf 882795696045457416) (lf 253969) (lf 253969)) (lf 12953575599) (lf 202317723467824) (lf 100067101671478)) (node (node (lf 118757994446996) (lf 7969930293024530235454) (lf 118757994446996) (lf 118757994446996)) (lf 113813212455107) (lf 3227943) (lf 128655746875498)) (node (lf 95119098552483) (lf 6107603027) (lf 3219847) (lf 131949449314376))) (node (node (node (lf 872488965) (lf 134704134389840) (lf 872488965) (lf 872488965)) (lf 132503030849709) (lf 23891583044) (lf 12886179912)) (node (node (lf 7600842271574581133446) (lf 1044942874816839688) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 5033746499) (lf 2007267) (lf 116559776251988)) (node (lf 720662262378037388) (lf 44535388872717) (lf 3457357) (lf 128655746220104)) (node (lf 127005875298467) (lf 1098997070629994644) (lf 12886311051) (lf 1008922872817385556))) (node (node (node (lf 581639) (lf 1103496270666399806) (lf 581639) (lf 581639)) (lf 8855301943827497320592) (lf 199018785882154) (lf 819747496929968168)) (node (node (lf 11879587985) (lf 936857584076980294) (lf 11879587985) (lf 11879587985)) (lf 117111747289283) (lf 2023655) (lf 1008911881861857334)) (node (lf 14966579351) (lf 5302214727) (lf 3375457) (lf 12885721174)) (node (lf 128104447385737) (lf 66526963769417) (lf 100064618807350) (lf 1080987063925211232))) (node (node (node (lf 1269899) (lf 1103503968992739416) (lf 1269899) (lf 1269899)) (lf 1107986125593821334) (lf 1974503) (lf 92365688209448)) (node (node (lf 954848892909928580) (lf 127556503502916) (lf 954848892909928580) (lf 954848892909928580)) (lf 1035941177349128326) (lf 3211529) (lf 1053942375477067830)) (node (lf 106113677893777) (lf 101553310987325458780586000) (lf 3285391) (lf 126456723079270)) (node (lf 97318390292645) (lf 15101321435) (lf 116557292945492) (lf 134705744773128)))) (node (node (node (node (lf 1335429) (lf 134705744887830) (lf 1335429) (lf 1335429)) (lf 1450159) (lf 6913040483) (lf 123156846313568)) (node (node (lf 1302673) (lf 7969741112153366380552) (lf 1302673) (lf 1302673)) (lf 12819325103) (lf 16175145169) (lf 12483657848)) (node (node (lf 1269787) (lf 7969885260326791331908) (lf 1269787) (lf 1269787)) (lf 129206375243971) (lf 3244337) (lf 123157785542752)) (node (lf 774711505958748292) (lf 14295916691) (lf 12886179975) (lf 1008918473428697164))) (node (node (node (lf 10000343173) (lf 1103486373450989606) (lf 10000343173) (lf 10000343173)) (lf 106114751766697) (lf 15638257831) (lf 12886179940)) (node (node (lf 5435957261) (lf 7674755336560062316552) (lf 5435957261) (lf 5435957261)) (lf 15235326147) (lf 2023603) (lf 123156846018656)) (node (lf 87971467526284) (lf 130306155323595) (lf 3375445) (lf 112163071639628)) (node (lf 8486322024707295297670) (lf 103367511432038939215151174) (lf 105565331185718) (lf 1080980466855444564))) (node (node (node (lf 1630343) (lf 1103503967650562116) (lf 1630343) (lf 1630343)) (lf 12282388627) (lf 15772442827) (lf 102265856655400)) (node (node (lf 10134659219) (lf 1044939577221431318) (lf 10134659219) (lf 10134659219)) (lf 112163408068740) (lf 2007277) (lf 1080969475899916342)) (node (lf 158336117121054) (lf 1712335) (lf 3375461) (lf 12885885014)) (node (lf 1044928033423917192) (lf 1558297154224275482) (lf 12886040648) (lf 1103458883646619656))) (node (node (node (lf 1206973497100812292) (lf 7453115184498247565320) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 991287) (lf 1974447) (lf 918826691014000680)) (node (node (lf 819742003734659206) (lf 1044939578295173158) (lf 819742003734659206) (lf 819742003734659206)) (lf 48933703852103) (lf 3195149) (lf 981884782378696758)) (node (lf 15100813457) (lf 132506252353743) (lf 3457393) (lf 116554004594760)) (node (lf 130303739125901) (lf 14967070927) (lf 9060679766) (lf 1103490769752735756)))) (node (node (node (node (lf 1597575) (lf 1103496268653133856) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 15504007363) (lf 102266796474422)) (node (node (lf 1433739) (lf 7674638242969750470664) (lf 1433739) (lf 1433739)) (lf 7084410014100092207262) (lf 132507057660081) (lf 126456723505254)) (node (node (lf 120409073885339) (lf 1044953873959813188) (lf 120409073885339) (lf 120409073885339)) (lf 8043708269824413548682) (lf 3350935) (lf 131953878564976)) (node (lf 88858040197222780681601030) (lf 186922882998354) (lf 10469965835) (lf 1053954471044661324))) (node (node (node (lf 11074117765) (lf 134705745018918) (lf 11074117765) (lf 11074117765)) (lf 132504104607917) (lf 16108036326) (lf 10469965896)) (node (node (lf 3288604689) (lf 972867688861466636) (lf 3288604689) (lf 3288604689)) (lf 14161633475) (lf 1108019663920054450) (lf 1008908583326974006)) (node (lf 6375596055) (lf 114912724033677) (lf 3490133) (lf 116561118150740)) (node (lf 2751782921) (lf 48934106603593) (lf 100064618528822) (lf 8053882966))) (node (node (node (lf 79791760605864921497911300) (lf 1103500669249847366) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1499191) (lf 15906726093) (lf 105564391260200)) (node (node (lf 12013756563) (lf 7674728328156437577760) (lf 12013756563) (lf 12013756563)) (lf 1630279) (lf 16577716415) (lf 1053942375476953142)) (node (lf 106113677910173) (lf 14966972615) (lf 3506533) (lf 123158188032096)) (node (lf 96218878664867) (lf 122610245001371) (lf 12886040662) (lf 1103473177297993736))) (node (node (node (lf 112710479126669) (lf 891794099207192584) (lf 112710479126669) (lf 112710479126669)) (lf 104466155454634) (lf 1925327) (lf 981877085797302312)) (node (node (lf 10805764233) (lf 8191246172719034187814) (lf 10805764233) (lf 10805764233)) (lf 44535120437257) (lf 3326223) (lf 1035927977907241014)) (node (lf 11208532131) (lf 132506252353681) (lf 3506547) (lf 6711590984)) (node (lf 792728653582860428) (lf 53332690018385) (lf 131950455947364) (lf 16443015316))))) (node (node (node (node (node (lf 286725) (lf 16443572372) (lf 286725) (lf 286725)) (lf 3288719403) (lf 123710025179345) (lf 102265856950312)) (node (node (lf 112711552966797) (lf 7969714090555602108424) (lf 112711552966797) (lf 112711552966797)) (lf 106115691405495) (lf 1974385) (lf 1080956277599633448)) (node (node (lf 14563844233) (lf 7674737344151785357360) (lf 14563844233) (lf 14563844233)) (lf 1663051) (lf 3277089) (lf 116561118969940)) (node (lf 12013887651) (lf 1080987069898670224) (lf 3473785) (lf 8053882952))) (node (node (node (lf 1597587) (lf 134701986906160) (lf 1597587) (lf 1597587)) (lf 11216124826914795094032) (lf 195719848542276) (lf 100066027929654)) (node (node (lf 1433759) (lf 7453367386077380771848) (lf 1433759) (lf 1433759)) (lf 106115624206496) (lf 811091) (lf 954875282731991116)) (node (node (lf 8043618172539944263818) (lf 1044957173300052048) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 44535388921925) (lf 3490121) (lf 123158187999304)) (node (lf 127004935774371) (lf 1098997070630109380) (lf 92368037134376) (lf 116556286312532))) (node (node (node (lf 7231862348606289805445) (lf 134705745100848) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132504104607889) (lf 1925227) (lf 864791195287994408)) (node (node (lf 14026940557) (lf 1044953870201716748) (lf 14026940557) (lf 14026940557)) (lf 55530505183301) (lf 8121147447) (lf 954868686333313078)) (node (lf 12819095707) (lf 1062963875027648652) (lf 3440987) (lf 1080980471687282772)) (node (lf 128104984289447) (lf 53332287332425) (lf 1053942377423388726) (lf 1080983765390327898))) (node (node (node (lf 106507) (lf 1103500669920936016) (lf 106507) (lf 106507)) (lf 855784546461073558) (lf 1080994218401956012) (lf 105564391538728)) (node (node (lf 14295474325) (lf 792724804888559654) (lf 14295474325) (lf 14295474325)) (lf 1035941177349128326) (lf 3482023) (lf 954863184614424630)) (node (lf 10805813393) (lf 62127843418185) (lf 3391851) (lf 131954281152612)) (node (lf 6862972516324592599178) (lf 1826911) (lf 12886040696) (lf 1103496267042521096)))) (node (node (node (node (lf 1106053) (lf 1103490770423824406) (lf 1106053) (lf 1106053)) (lf 11879702699) (lf 123709958062240) (lf 12886311068)) (node (node (lf 81605370723245044590002182) (lf 127554355789832) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12953575583) (lf 202317723467824) (lf 100067101835318)) (node (node (lf 118757323341960) (lf 1044953873557159998) (lf 118757323341960) (lf 118757323341960)) (lf 120410416455883) (lf 3260711) (lf 12886425720)) (node (lf 95119098552453) (lf 6107619411) (lf 3416479) (lf 954875279242330188))) (node (node (node (lf 4630585349) (lf 134704671260760) (lf 4630585349) (lf 4630585349)) (lf 106114751783081) (lf 1892455) (lf 112163072213068)) (node (node (lf 1140957193) (lf 7674737322161552801800) (lf 1140957193) (lf 1140957193)) (lf 13356277955) (lf 2007251) (lf 11543543894)) (node (lf 87971467575444) (lf 1495239061920104516) (lf 3178833) (lf 131954281152584)) (node (lf 6715398561535624495238) (lf 52232775721031) (lf 116559776374868) (lf 116556286427220))) (node (node (node (lf 1122439) (lf 1103490773510832196) (lf 1122439) (lf 1122439)) (lf 8855301943827497287824) (lf 1630361895557480490) (lf 8264961092519480180776)) (node (node (lf 14027071633) (lf 7969741119849947774998) (lf 14027071633) (lf 14027071633)) (lf 117111747289221) (lf 2023607) (lf 105565330898998)) (node (lf 14966841503) (lf 14027448523) (lf 3440993) (lf 126456722931798)) (node (lf 128104984289417) (lf 15101272277) (lf 12886425735) (lf 126451891093604))) (node (node (node (lf 1400971) (lf 134705745428568) (lf 1400971) (lf 1400971)) (lf 1107989974220062870) (lf 16175128783) (lf 92367030386728)) (node (node (lf 10256632915856606773254) (lf 127556637720646) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 44535120453701) (lf 3227913) (lf 100063611895862)) (node (lf 123705863938193) (lf 101553901283135817486237712) (lf 3375473) (lf 128655746334826)) (node (lf 97318390292621) (lf 123710025195679) (lf 1008922873824018516) (lf 134701181403148)))) (node (node (node (node (lf 1597573) (lf 134701181567008) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 7181475939) (lf 11544002660)) (node (node (lf 1433745) (lf 1044926382142177288) (lf 1433745) (lf 1433745)) (lf 12819325087) (lf 16175145137) (lf 12886310984)) (node (node (lf 102815008792731) (lf 1044943978355015748) (lf 102815008792731) (lf 102815008792731)) (lf 129207314784459) (lf 3260721) (lf 12483231844)) (node (lf 92370051022980) (lf 14698569923) (lf 10470121544) (lf 1008918474770874444))) (node (node (node (lf 11074084997) (lf 1103489671985922086) (lf 11074084997) (lf 11074084997)) (lf 97318390276241) (lf 15503777959) (lf 126456723374182)) (node (node (lf 2214731785) (lf 7969930263337716285448) (lf 2214731785) (lf 2214731785)) (lf 13624729795) (lf 1859795) (lf 126455380754532)) (node (lf 1302559) (lf 114912724082829) (lf 3391829) (lf 112163071754316)) (node (lf 1384489) (lf 103367511405016791359471638) (lf 105565330522123) (lf 119854821228630))) (node (node (node (lf 1122313) (lf 134705745264708) (lf 1122313) (lf 1122313)) (lf 12550824099) (lf 15772246187) (lf 105564391145512)) (node (node (lf 10403094675) (lf 8191246163922941165590) (lf 10403094675) (lf 10403094675)) (lf 116561454579844) (lf 1999084) (lf 105565331062838)) (node (lf 1297089471455674384) (lf 13893198023) (lf 3391845) (lf 119859653148762)) (node (lf 1044931881915957384) (lf 1558297154224209946) (lf 112163072073804) (lf 134700107628552))) (node (node (node (lf 9887797105876965343236) (lf 7674476113383164837896) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 8120623145) (lf 1925351) (lf 954855486690852904)) (node (node (lf 10805764245) (lf 7674728331454972461094) (lf 10805764245) (lf 10805764245)) (lf 44535120453641) (lf 3244301) (lf 1008906380142968886)) (node (lf 15101075617) (lf 132506252353741) (lf 3482023) (lf 1008922871206674504)) (node (lf 97318390243469) (lf 14967070879) (lf 119855827943514) (lf 1103500665357533196)))) (node (node (node (node (lf 1204363) (lf 1103500666699710496) (lf 1204363) (lf 1204363)) (lf 1433767) (lf 15504007331) (lf 105565331357750)) (node (node (lf 1695883) (lf 7969786148149640167432) (lf 1695883) (lf 1695883)) (lf 106115691323553) (lf 132506789224625) (lf 12886311032)) (node (node (lf 120409073901723) (lf 7969930297422576746566) (lf 120409073901723) (lf 120409073901723)) (lf 8634004080183119200394) (lf 3162439) (lf 112163071557704)) (node (lf 88859811084653856798556166) (lf 186922882998340) (lf 10470121592) (lf 1080976068808933452))) (node (node (node (lf 13221601413) (lf 1103489672657010736) (lf 13221601413) (lf 13221601413)) (lf 132503030833297) (lf 131957033582760) (lf 119857237393498)) (node (node (lf 5436219409) (lf 7674638245168773726220) (lf 5436219409) (lf 5436219409)) (lf 15235375299) (lf 2007253) (lf 1080966177365033014)) (node (lf 10805829787) (lf 130305886822541) (lf 3359063) (lf 1008922877649223764)) (node (lf 3288670217) (lf 66526426882133) (lf 981884783385329718) (lf 1053968763756265558))) (node (node (node (lf 9740205152083120300038) (lf 1103503967784779846) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 4228309031) (lf 15906726061) (lf 1008911880922333224)) (node (node (lf 14161240211) (lf 7969876233336327274528) (lf 14161240211) (lf 14161240211)) (lf 56630687899719) (lf 1827007) (lf 100063611781174)) (node (lf 123705863954589) (lf 1695943) (lf 3359079) (lf 1080987068757049440)) (node (lf 102816082665643) (lf 122060489244874) (lf 123158188318816) (lf 1103478674856214536))) (node (node (node (lf 112711552868493) (lf 936830095480979464) (lf 112711552868493) (lf 112711552868493)) (lf 104466155454618) (lf 1925295) (lf 1008898683561574440)) (node (node (lf 14563942551) (lf 7969930279830390702118) (lf 14563942551) (lf 14563942551)) (lf 48933166948361) (lf 3162391) (lf 1053942376416755766)) (node (lf 11476967587) (lf 1080987069898670284) (lf 3252619) (lf 8053768264)) (node (lf 1062946280693907620) (lf 53332689952801) (lf 9060679780) (lf 134703328952388))))) (node (node (node (node (node (lf 548869) (lf 1103473178237517846) (lf 548869) (lf 548869)) (lf 3288719399) (lf 123710025179297) (lf 92369446699048)) (node (node (lf 7526974222789667537028) (lf 747687707224096776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12953575611) (lf 24696987728) (lf 102266796605494)) (node (node (lf 14563942537) (lf 7969930285327948841008) (lf 14563942537) (lf 14563942537)) (lf 58829979623499) (lf 3162407) (lf 123158188736608)) (node (lf 15235113123) (lf 1080987069898653840) (lf 3506553) (lf 1053968763756265544))) (node (node (node (lf 1597603) (lf 134703329083460) (lf 1597603) (lf 1597603)) (lf 97318524526761) (lf 23891583074) (lf 12886425756)) (node (node (lf 1695903) (lf 7674728314962298044424) (lf 1695903) (lf 1695903)) (lf 12953452704) (lf 203417570787410) (lf 112161729740876)) (node (lf 8043618172539877081226) (lf 44535388921869) (lf 3342667) (lf 12885721160)) (node (lf 100617059377319) (lf 1098997070630109332) (lf 92368037412904) (lf 981901275053113428))) (node (node (node (lf 73735) (lf 1103489673596534846) (lf 73735) (lf 73735)) (lf 7084346957107568115856) (lf 199018786078794) (lf 7527091329569755938856)) (node (node (lf 11879456905) (lf 891820488291565636) (lf 11879456905) (lf 11879456905)) (lf 55531042054213) (lf 7986798679) (lf 105565330784310)) (node (lf 14966579355) (lf 5436465227) (lf 3473755) (lf 116561118429268)) (node (lf 97318121808009) (lf 66526963769429) (lf 1053942377691824182) (lf 123153356193888))) (node (node (node (lf 614411) (lf 1103503968455868496) (lf 614411) (lf 614411)) (lf 1107989974220161190) (lf 16175161575) (lf 918826688061177896)) (node (node (lf 14295408773) (lf 127554490236966) (lf 14295408773) (lf 14295408773)) (lf 126457193447558) (lf 3514795) (lf 100062269718582)) (node (lf 12953329821) (lf 62128917192781) (lf 3441003) (lf 12885885028)) (node (lf 8633859947400709554314) (lf 53332690034775) (lf 9060401224) (lf 1103500665089097736)))) (node (node (node (node (lf 1138821) (lf 1103496267982045206) (lf 1138821) (lf 1138821)) (lf 11879702695) (lf 123709957996704) (lf 11544002632)) (node (node (lf 1187979) (lf 7231871349203642138632) (lf 1187979) (lf 1187979)) (lf 105015911309471) (lf 16175177937) (lf 12886425772)) (node (node (lf 118757994446984) (lf 7453376426261984362564) (lf 118757994446984) (lf 118757994446984)) (lf 129206509478091) (lf 3309863) (lf 12483231816)) (node (lf 774711505958748292) (lf 14698586323) (lf 3383707) (lf 112156897624140))) (node (node (node (lf 4630618117) (lf 16443572388) (lf 4630618117) (lf 4630618117)) (lf 132503030849705) (lf 1612353544697692230) (lf 116561118724180)) (node (node (lf 2214731789) (lf 7969885227341442498568) (lf 2214731789) (lf 2214731789)) (lf 13624713411) (lf 2007219) (lf 11543707734)) (node (lf 87971467575436) (lf 1495239061920055308) (lf 3244369) (lf 12885885000)) (node (lf 8486285992611741450374) (lf 52232775720983) (lf 11543830648) (lf 8634112170965712289876))) (node (node (node (lf 1237127) (lf 1103496271069052996) (lf 1237127) (lf 1237127)) (lf 12550856883) (lf 15906726091) (lf 819747497869492264)) (node (node (lf 14027202705) (lf 1044926383081701398) (lf 14027202705) (lf 14027202705)) (lf 116561924366530) (lf 16577781943) (lf 1035933479626129462)) (node (lf 1318945) (lf 14027448519) (lf 3490145) (lf 128655746220118)) (node (lf 792726454291169416) (lf 15034163412) (lf 12483231755) (lf 128650914381924))) (node (node (node (lf 1663115) (lf 134705745477726) (lf 1663115) (lf 1663115)) (lf 9076653868811560468630) (lf 16175128751) (lf 7822338313941447966760)) (node (node (lf 12282159251) (lf 1044931881713664038) (lf 12282159251) (lf 12282159251)) (lf 48933166964805) (lf 3260681) (lf 981884781036519478)) (node (lf 123708011454621) (lf 101553901350691461298487312) (lf 3408241) (lf 131954281218160)) (node (lf 130304007577771) (lf 15101321423) (lf 116557293224020) (lf 1103473177566429196)))) (node (node (node (node (lf 1204359) (lf 1103489671583268896) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 7181492323) (lf 131952939335792)) (node (node (lf 1695889) (lf 7231916385199915925512) (lf 1695889) (lf 1695889)) (lf 12819292335) (lf 16174948529) (lf 116561118855252)) (node (node (lf 120407194837147) (lf 7969930296323065118788) (lf 120407194837147) (lf 120407194837147)) (lf 120410416439491) (lf 3309873) (lf 126456320426086)) (node (lf 94569074278532) (lf 14698569875) (lf 10470121572) (lf 112158239916108))) (node (node (node (lf 13221568645) (lf 1103490771497566246) (lf 13221568645) (lf 13221568645)) (lf 132503030833321) (lf 9076843046387410583718) (lf 128655746629738)) (node (node (lf 3288473609) (lf 1044949471886704648) (lf 3288473609) (lf 3288473609)) (lf 14161600707) (lf 1859763) (lf 126455380901990)) (node (lf 4228128799) (lf 130305886871749) (lf 3424597) (lf 1035940077366984780)) (node (lf 3288670247) (lf 1777753) (lf 100064618414134) (lf 123152013983830))) (node (node (node (lf 9740061023700435124228) (lf 1103492972668338246) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12550824083) (lf 1062978719843958954) (lf 918839888374759464)) (node (node (lf 14161191059) (lf 1044953870872805398) (lf 14161191059) (lf 14161191059)) (lf 954875284410613892) (lf 2023647) (lf 954863182198407222)) (node (lf 158336117121040) (lf 14966972619) (lf 3424613) (lf 1035947773948379226)) (node (lf 1044931881915941000) (lf 1558295504352788506) (lf 116561118552148) (lf 1103464381204840456))) (node (node (node (lf 1207006482449645572) (lf 7969624018563054534664) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 991273) (lf 15772475599) (lf 954855488033030184)) (node (node (lf 10134659209) (lf 7969876236634862157862) (lf 10134659209) (lf 10134659209)) (lf 48933166964745) (lf 3326221) (lf 1053942375477182518)) (node (lf 123708011454609) (lf 123709085556881) (lf 3359091) (lf 116556286296136)) (node (lf 130304007577741) (lf 1008928926708908190) (lf 119855828107354) (lf 134705744805900)))) (node (node (node (node (lf 1335435) (lf 1103503965234642976) (lf 1335435) (lf 1335435)) (lf 1564847) (lf 15772442819) (lf 100066027700278)) (node (node (lf 1302663) (lf 1044931879700398088) (lf 1302663) (lf 1302663)) (lf 106115624206496) (lf 1085497268139327664) (lf 116559775957064)) (node (node (lf 120409073868947) (lf 1044949476047454278) (lf 120409073868947) (lf 120409073868947)) (lf 8634058124478226456714) (lf 3227975) (lf 116561118134344)) (node (lf 88859811120682653817520134) (lf 119311307530437) (lf 819747500218302504) (lf 1008922871206690900))) (node (node (node (lf 11074183301) (lf 1103490772168654896) (lf 11074183301) (lf 11074183301)) (lf 106114751733905) (lf 15638249640) (lf 10469965924)) (node (node (lf 9731940489) (lf 7969876222341210996748) (lf 9731940489) (lf 9731940489)) (lf 8338874188302428700867) (lf 2023543) (lf 102266796179510)) (node (lf 12819112095) (lf 1062963875027697860) (lf 3490135) (lf 116561118265428)) (node (lf 92919941079177) (lf 53332287348809) (lf 1008906381149601846) (lf 128650914381910))) (node (node (node (lf 11342520453) (lf 134705745281094) (lf 11342520453) (lf 11342520453)) (lf 4228309015) (lf 16175177933) (lf 105564391374888)) (node (node (lf 10537312403) (lf 1044942876427452448) (lf 10537312403) (lf 10537312403)) (lf 98531217785703672605851654) (lf 16510599358) (lf 8633995060882726027318)) (node (lf 12953329823) (lf 1827023) (lf 3408231) (lf 123158188195936)) (node (lf 102815948431523) (lf 122060489244826) (lf 12886040676) (lf 1103489669972656136))) (node (node (node (lf 95118293049477) (lf 7231844327605877866504) (lf 95118293049477) (lf 95118293049477)) (lf 104466155389082) (lf 1892559) (lf 92367030616104)) (node (node (lf 14563860617) (lf 7305793455477668479024) (lf 14563860617) (lf 14563860617)) (lf 48933703852041) (lf 3293463) (lf 1080963974181027894)) (node (lf 12013838499) (lf 1008921229322190992) (lf 3408249) (lf 119854821228616)) (node (lf 1062946280693907596) (lf 53332287299617) (lf 9329115236) (lf 134703463170118))))) (node (node (node (node (node (lf 286739) (lf 1103486372377247766) (lf 286739) (lf 286739)) (lf 4228259887) (lf 123709622460577) (lf 100067102130230)) (node (node (lf 7527046280383705464964) (lf 792723703497883656) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12953575607) (lf 24696987696) (lf 105565331488822)) (node (node (lf 87970997764232) (lf 7969876249829001691198) (lf 87970997764232) (lf 87970997764232)) (lf 99740291179273090748661770) (lf 3211559) (lf 12886425700)) (node (lf 8338730055520019054755) (lf 5839167571) (lf 3187075) (lf 128650914381896))) (node (node (node (lf 7158066364012550996100) (lf 134703463301190) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 106114751783085) (lf 195719848542276) (lf 12483526728)) (node (node (lf 1695919) (lf 7969876220142187741192) (lf 1695919) (lf 1695919)) (lf 4765294659) (lf 2023669) (lf 1008922876307046484)) (node (lf 88521223397517) (lf 42336231399437) (lf 3440973) (lf 126456722931784)) (node (lf 127005875314855) (lf 1098995421161226388) (lf 12483657867) (lf 8634085149367948017748))) (node (node (node (lf 319495) (lf 1103490773108179006) (lf 319495) (lf 319495)) (lf 8855234388183685070992) (lf 199018786078762) (lf 7822239234749645635624)) (node (node (lf 14026940553) (lf 936856484565352516) (lf 14026940553) (lf 14026940553)) (lf 55531042086981) (lf 7986667575) (lf 981890284097585206)) (node (lf 12819095703) (lf 5436465223) (lf 3318163) (lf 123158187999318)) (node (lf 128104984289445) (lf 66526426865737) (lf 1080963975187660854) (lf 1053965466160939104))) (node (node (node (lf 1155211) (lf 134705745363024) (lf 1155211) (lf 1155211)) (lf 1107989974220161174) (lf 1974507) (lf 954855485617012776)) (node (node (lf 117108525670533) (lf 127555161325616) (lf 117108525670533) (lf 117108525670533)) (lf 126457663250566) (lf 3178761) (lf 1035927976699150390)) (node (lf 15100813469) (lf 62128917192777) (lf 3457387) (lf 1053968769527660646)) (node (lf 8633913991695749628042) (lf 123710025195727) (lf 9060679752) (lf 1103503963624030216)))) (node (node (node (node (lf 1204357) (lf 1103500666028621846) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 123709555343520) (lf 116559776546900)) (node (node (lf 1187975) (lf 7674593206973476683784) (lf 1187975) (lf 1187975)) (lf 12819325111) (lf 16175177905) (lf 12483657828)) (node (node (lf 118757994430600) (lf 7674737355146901635140) (lf 118757994430600) (lf 118757994430600)) (lf 120410282221763) (lf 3178801) (lf 112162669264972)) (node (lf 94569275629730) (lf 14295916739) (lf 11544002699) (lf 112158239801420))) (node (node (node (lf 9463472261) (lf 1103475378334548006) (lf 9463472261) (lf 9463472261)) (lf 132504104607919) (lf 15638257863) (lf 12886179926)) (node (node (lf 3288473613) (lf 1044943974328483848) (lf 3288473613) (lf 3288473613)) (lf 14161584323) (lf 2023635) (lf 119858311135322)) (node (lf 86321998758028) (lf 114912724082885) (lf 3342673) (lf 954875284074168396)) (node (lf 8486322024707362447494) (lf 52232641372183) (lf 102266796335158) (lf 1053958869091172436))) (node (node (node (lf 1368199) (lf 1103500669115629636) (lf 1368199) (lf 1368199)) (lf 12282388643) (lf 130307900137643) (lf 8855256902879259574312)) (node (node (lf 7674638256168252833928) (lf 7969849206241004863510) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 954875284410613892) (lf 206716307161176) (lf 1053947878135644214)) (node (lf 158331889238032) (lf 14966989007) (lf 3514795) (lf 131954281152598)) (node (lf 1044931881915957412) (lf 1558297154224275530) (lf 12483387512) (lf 131949449314404))) (node (node (node (lf 1155085) (lf 7231754255613330292744) (lf 1155085) (lf 1155085)) (lf 450601) (lf 1974479) (lf 918826689671823400)) (node (node (lf 12282224791) (lf 7969849215037097885734) (lf 12282224791) (lf 12282224791)) (lf 40136939708425) (lf 3293449) (lf 8634058111277509328950)) (node (lf 12953329809) (lf 123709085573325) (lf 3441009) (lf 112158239719496)) (node (lf 95119232770189) (lf 15101321375) (lf 123154362794070) (lf 1103478675124649996)))) (node (node (node (node (lf 1335431) (lf 1103490771094913056) (lf 1335431) (lf 1335431)) (lf 1433771) (lf 15772475619) (lf 11544002680)) (node (node (lf 1302667) (lf 7305703361494888349704) (lf 1302667) (lf 1302667)) (lf 12819292319) (lf 132507057856689) (lf 12886311012)) (node (node (lf 120407060603027) (lf 1044949475913236548) (lf 120407060603027) (lf 120407060603027)) (lf 129207314800843) (lf 3277119) (lf 128655343681642)) (node (lf 94569275629700) (lf 1531272257522516036) (lf 10470088824) (lf 8634112166567665778764))) (node (node (node (lf 10000375941) (lf 1103500667102363686) (lf 10000375941) (lf 10000375941)) (lf 106114751766673) (lf 132506789404841) (lf 12886179960)) (node (node (lf 5435957257) (lf 1044953869933281288) (lf 5435957257) (lf 5435957257)) (lf 15235342531) (lf 1728691) (lf 102266795786294)) (node (lf 6375612447) (lf 112713566560397) (lf 3473749) (lf 112163071918156)) (node (lf 26940786663433) (lf 53332287348821) (lf 954863185621057590) (lf 123153356161110))) (node (node (node (lf 9740205138888510980100) (lf 1103496271203270726) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 837769598262853778) (lf 16175177963) (lf 954868685393788968)) (node (node (lf 10403111059) (lf 7305793446681575456800) (lf 10403111059) (lf 10403111059)) (lf 116561924366468) (lf 2023615) (lf 1008906378532159542)) (node (lf 10805829789) (lf 1695947) (lf 3457381) (lf 119859653312602)) (node (lf 1400875) (lf 122610245066907) (lf 12886007894) (lf 134701181370376))) (node (node (node (lf 95118293082253) (lf 882786899952435208) (lf 95118293082253) (lf 95118293082253)) (lf 105015911211163) (lf 15772475567) (lf 92367030501416)) (node (node (lf 14563860629) (lf 7969885243834116915238) (lf 14563860629) (lf 14563860629)) (lf 48933703852101) (lf 3162383) (lf 100063612010550)) (node (lf 1335331) (lf 132505178579089) (lf 3424627) (lf 123151745466440)) (node (lf 130303739076749) (lf 1843297) (lf 123154362990688) (lf 134700913033248)))) (node (node (node (node (lf 1597579) (lf 134705744969760) (lf 1597579) (lf 1597579)) (lf 1450033) (lf 15772442787) (lf 918834390011314230)) (node (node (lf 1433735) (lf 7969849198544423469064) (lf 1433735) (lf 1433735)) (lf 12953567408) (lf 974947) (lf 123156845822024)) (node (node (lf 6862900449933387776138) (lf 1044953874094030918) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8634058124478159274122) (lf 3293511) (lf 12885606472)) (node (lf 88859811120685952419553286) (lf 117112149942421) (lf 105564391694376) (lf 116554944135252))) (node (node (node (lf 13221666949) (lf 1103496269726875696) (lf 13221666949) (lf 13221666949)) (lf 132504104607913) (lf 131957033582760) (lf 128653330415722)) (node (node (lf 10805715085) (lf 1044942875085275148) (lf 10805715085) (lf 10805715085)) (lf 1613893) (lf 8121147495) (lf 105565330669622)) (node (lf 14966595743) (lf 1062963875027697804) (lf 3359067) (lf 1035944475413495892)) (node (lf 128104447402149) (lf 66526963769431) (lf 100062269456395) (lf 131949449314390))) (node (node (node (lf 11342585993) (lf 1103496271471706186) (lf 11342585993) (lf 11342585993)) (lf 3691307031) (lf 16175177901) (lf 1035933478686605352)) (node (node (lf 14295408787) (lf 7674737335355692335136) (lf 14295408787) (lf 14295408787)) (lf 127007486173379) (lf 3187075) (lf 8265096208204882935862)) (node (lf 15100813471) (lf 1712209) (lf 3457383) (lf 126456722931812)) (node (lf 129205167038635) (lf 122060489179290) (lf 12886007928) (lf 1103490769484300296))) (node (node (node (lf 112710479093893) (lf 7305631303900850290696) (lf 112710479093893) (lf 112710479093893)) (lf 102816283967642) (lf 1892527) (lf 1035920281325846568)) (node (node (lf 10805747849) (lf 7674728336952530599984) (lf 10805747849) (lf 10805747849)) (lf 12101460473106039095364) (lf 3211553) (lf 12886425672)) (node (lf 15235063971) (lf 1080978823360118928) (lf 3424633) (lf 1053965465221333064)) (node (lf 1062944631225090188) (lf 1585320401457315920) (lf 126452897874022) (lf 134704134258768))))))
set_option maxRecDepth 524288 in
private def p15650 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x199a0c1c183030a12e24f7c0cd070107ae06081eb010d27b60a18277023d27ae06489e9827a02a2476c0c9027e02a244ec35b05cd224e449889d037223b2449c1b50376224a213c413084d279e4ef80a900d209fa4f2c4e30b05278e21981b093c325c403849df80d6085405449dd81b225a24edc041004d276620c84cd0971275e03d81fc814f029c04a81ad002201821a9c14101ae03c2159c353056527560a18277042a0a624e9c1f50182021a4e8c0830261273e1bf840c930f261c15242d782e60b5a4c3c987081d00c601880609197097446549cd882210924e5c387076e0e6228ec4110a39272622b84d285670acc17442d7881e102c152898705410b36166801305ad271e271848a938b0e341d249c38a66154c21184a3072d27061c683a6937f020c08c812e937b077c13f49bb895a134a4dcc16d054126de18983da936b04641ee49b3847e0a92073c0e7074d26c61e28398935f0e341ed44fd845213f24d6c4a709a526ae238846f0152056c4d4c3790819123623880a882d71234269415b82d6056c05449a781c60e924d2c45912c5268e11c82a4934308e4151499f83be09e24cec5290a89266e118829e8b17136413d44018b1610024ccc45b09a5265e03380bf015122ee18e831f055a0d0a296c0b7015602d445d42dd85ba14b402c4995805e02124c9c211092a107e1a88480816311841a04073816200b419480728247047c09180db07b50e8601f83a0883b107c20e4421884212e215bc20f04910ad615b82b5097126461a682e8931f125412445438aaa150c1e7498d88b2115224cc49909a5262e0fa84d29313117c0ff4987841e052c4b949438296250a20bc41708a9261622e84d293070344078497b86b216324a1c21d1285249e1ac82e68b1b0aac1704587804a0b421d0c3a105a516060be819485c70d6c17142a7854e0b7229ec53d094915e605e80608aef030c19c80868aeb0aac169457388b607f2157c2b1055e12e22b4c1f709a509ae01480b284c7098c258826a8093004c4bd4005809200121b4c0b706d1088e103822289f31d1c493430780c613e20bfc2fd02fd0166022805880ab011402a4057808a015a039c06300e501d6031807485bb012416e407180c601c2032c065060d0676023819c8337011c0cd419f808e067a2b3c365065515562c085768a9f16042aa40078b0e001a2a6c54f0a9914f62a7853c8a73153c29c45238a9e148a2b0c5730acd157e2b9855e8a5315cc29445578ae6155a0a7c58d029d156e2c685608a5f16342ad45198a3214ba281c5690a0512962bc84a4829f15d425240b3816601140a741ab809e06aa2bfc06b0afd24e60288938863301b418c408780ce021a18dc06d063506c602781b0835b013c0d641af809e06ba0f3c06b03cd078e03581e283cb01ac0f243a589760e92078c04d01e102160338084875312ec1d443a389760e8a1d3c4bb074d04860348120823f01a408f42e580a20b92173c05105cd0b8602882e0928f0acc4a34929809e24a24c0c21d0531053e0a78054883b1074013497f88b2134a4bec461067925ee012819492f3101c1c142e980a20ba2000c1b70001149628c852492ef008c00782d292eb0314030c04b00c124fe019893e92e703341a780a88a8f02a406080c9026114b628d84e680b7011402d450d80d6082c054431d80da0c7227ec23b01510c7e036831e841b013c10680a886d30be41b444fb82e60a8a27cc02900e5022e27c808a89ef03bc133419989d614b2003c4f70115000605a80450002151c2868199000e000c27d4001808a13bc27e80008a2f15a428b450182f607f20c6c03903de05ec0c6414f8a02053a122c091048925c627584f287a30e2c1f283d092df05cc207458b829a0a820d5c20d035513962728538870b0e1420045418b161502299c58b0a6525160d282648b1305b4151457b82ca04c228fc351015114262bd85088a031404275c57b09d513c62c484f08a3b1094282c4a5128a1542270c16d0549137e0178031025d0016282850d09be1384273851f000a0162075c57b0a39000602a800101d524f6019893c8a2b138428a4005800a0b724b6c165054925ae2c385048a37161c28d412380d2048a27dc0eb00aa13ec2c384e6928b16342ba456380da25120cbc58b0ac5063e0c78011032d049603480d7024915c624384e389c615c24b4c0690249259e0b982a492cb0f241b3854a89cb13942c249638976134a4b0c0790685257e25f84ce8763131416d83b092bb058c4adc0e3025515de2bb84a48a6b160429a495981960a9229fc58d0a7d255e1d885310a77163429d495584f609f412981e4845f090c11780a892a705a403c812c92a312a4269457f842607922a5c4cf07fe0e162bf85810a950dee1bd80950709253e1dc894d870e0e5a4a5c00f00460b3a4a4c28504f505fe17888ae82fb05f40bf84b8928f01441a982e0928b0d5418f494386ba02a24a0c13f07e90db61a2836c927f012c06281c500c124f602581c900c124ee264843885c7014415582e292730d3417049378956134a49ac305089124ce2be85538b16154a498c4ab125f1184269492d896e12bc0d3826892570e3c1c880269253060410981b0924b0ef41b089248e8f1d1c1df83c10e451d1e38f83c90e8d249e3a8875d077a1cb23c9c36306ce1e4a492c2db05fd) (q (ReplayFast.packedGroup 6 0x1646185809f00da08545248291050a16444ebc4fd13ae02a2327c27104ea193a51dca7d0ec9039e16580e683b3177c13885b0813f027c0ec8a3a94eb05b451c444b8026064a0ecc44b013e076453a46c384e21b0a363c2710d8d028600c80a0950308c41004a7583b6020c0368357063e00641568457150209dc53a4a81825a032c53dc157015129e60b1812c8143028418f49b18afa14cc4d8444b813e112c51d4a6d8a72156251dc357042e079c012831e8eff0f1c3bf481d81960e0a3b8c28514e9112e0ec877114ea0a140eb8303089618c23b8ca75050a0a3c53647098ada121229ac36709091126146826683b30d5c0ec43fb877e0f243b841ef80820b4a0ecc09f00da0c7c00c881d03b214d427e41d9813e20741fd81ef08920c7c156801906860ddc0ec444983de0c7c00981dd032600640ed806d089202a429ac29309ba12c413d444986ee033c0e4849c87f7027c18f8019040201b40ed807b015208561498a4883b3134c4ef84ad04f5027e036830f06160fec0418a8314f604540ec809f010601b453c8a3a83b301b4187830b01062a0c53d81171502076410a820083b301b4187830b01062a0c53d811503b2027c28680cd06861c2415f81d706061c0c38584490e0a159429a83c5073528ee100820b0a1a056c51d4a7b825e04b41ee8395150a08040bd803d14f52a1604f80c902ae14324c1c983021908560bd81e714f6024c54241d99506027c041830b061e01b410a81d902d20564286829e83b3027c04189d103b204b210ac09f042a2a1c0a181590259027e00b809f03cd2a16020838308ad076608b8115150e07641058a8514f52a1e0f380a902f608dc1004a85807a0802540ca8100da0c2c5418083022a29dc00b817b09fa0802541c119150324c41ee442d85b610b253fc2c5129d0fee1fd8a7294f7079c04f802694e724dc1ee49ed8c6e09c430d43fb93da0fea537c173081927b6185806d103a29c44f6830b00da29d410b837303ce103400b8a1b827602a2225c4131436112a330c2750cc10fee1fd830b103a29cc5378a7114f60e0a53ec2710d9529ee24a820114f305ec53bc21703cd084e11c829e8303060410981e694eb1374264800894e7004400781e70146047a538c0930122079c010811e8ef70f0c1e283b70ef529be1fd8343061e0b4a40ec27714910fee185807b00da27b452443f987f60fe41fe881c93db08544f68143002a02a2536c76b14d709c436743fb90360fec4344a4989a6129c26e4a4189a2290243ec0b90441000610280008bd70d7c43e406388b617aa023c04700c5291e5238a4893d7083c4f542238172088a4f1c21b13c50c1e055830681b7051406d4579805e15e2534c31d06360e3415683a694cf04641ef4a658232298e1ee84b704fd0256049809503ca009418d4a6186ba085c0544a5f896209e252ec1730815296e0b6840c94b304645284a578962252252ac24d04c9286e50d8564800b02d40024a53896e09a24c1c983021d00261ab821708a61202002c009000928fe01e80e891a70b1c213487d85e621f20bfc8d3116a05fc45b48d3947e234a332c2c7058a19923c2c79705861e1243fc8bf11520f5e014887e81b7036c1eb4995817a2652528c38d07b9293e20d802693c30aac49c4881885e0b922bfc1810afd21fe05589e100a917be0bc81b08bd7077c0fd45e98bde17ac1df85e88bdf0f141dd85ee872f0e241cb43358032002c19a82d090fb244c17c891c811721f444082eb10fd018e0318205015e022a4f2c9e50909293600a800b079603a2525c4e5099d292648982fb123d291e17782f51231291642b82f9109528fe17a82f3124123e645782ed1151238e22f84d29163006400584bb05a50c9e458832710e5236608c8a3e84db132c13648d791ae0bcc46c48d3923a0bf448f48c58602148c2c24497892e110222bc46101060d0a16ec0a10032117422b831a8013002400182dc90f30c8416a487780a221dc17982f9118921de028804b10f20bac43b437d8032002c169408f8142023c1c1845d06f92216028804f009a234c12f88f88a930464095453d850a0a8a136c04f009a0a3c126826c832308e40c841bb809e14f40dd88e28a7b013c02588848763131429e83b087ff0e1c1d883ff0a761522521c04f009a0a1c1314a41832607fa002c005033528fe126827a87af0f5c4b442bb857612e251ec17514770dd42064a39825a28de09880d312d128d61ab845105760c6a519c15b081915162b0854494630b142134a2f89960a1c26e4a2d8586108a4efc13d13bd28ae1e18a29858a270a513c12d025600dc0434a2586260d02511c4130aa2156c2224a21882a111250fc461010607f250ec3cb1389105e036806b082d15be2a7856e9437153c2124a19847e259a50bc17305412856163842294271294508c539072d283e208842c941711745054a0d80ce01ac11c89fc940f019c0348a06941701b40338373067d2826036806907d20f7a503c16d02590f3e18283ce940b0e241cc4a0380da01a4500c38d07c127fe014805493fb117c0fe45578aae108a4fdc4130849025e04b801b01e127e649f82a493ef15f426749f587060cfa4f9c02900ae25c418349f182ca0a82339c06700d2059c096466d89ca0e622d7c5af04e2173a0d6c213030206b2333c03b010d0616339866d0586) (ReplayFast.packedGroup 6 0x134c16e809e8b87132c298453b92be19b2298c2710b710ece2ff85f5099617242f885c30bda12f42de86d9070e272c298853b04be0eca36cc5ff0bea17c42e18051009e0f3447b45ff8be213242ff82db0bcd1b3e17789168beb16f426484cb0be2179c2ff85c905b617d444284d913e2165a2fac4a7095e027400a83e307ca17d41ed83dd09a60b7419a809f074e038c08f438587920e144af466d84e217022fbc0e90215176e0b2810c8b7b17dc2ed85bc8bef09c42fb45db9486176a2f4c66d099d171604282008b8717a42f683b70bed000612f800089db020c05844e588b2289202bc2f90056015a02ac50b09da000e02a80030335089e11b822701510e5e36c86cf0df60e5c37484c107821bbc1e586e10b862c3c1b786dd099e13944fa45c38782130458385c50b861bd41458289099e1b942be86dd0a6627d2587cb070b8a170c5868b01019a0a92586c99305391bbe58386cf072e17142e18b0d0dde0a82586cb0712e70fb420546f58992137414e847f07de25ca377c28b1602031c4c142cf807e0b3a1cbc6fb160e103c37484c1076a0f2c37086d913ee2c1c299840d07d21bbc1cb82c50de9036610b8abd04fa03640904b0b82ea2c02584c3cb07491236237848c960f05cc3674b0586160f6a581cb0109ba0a8414f88ed842223b2580c28b051202a257fc2890422162252ec3cb14b92bf61f4840c825300ec01f812895f7019c036834095f301a403683e095ef291c45b4af5879a0422076c0ed04d12bce26681a7155102f605e808695e304140984aef82da04c23bdc4cd086919ae335877a95db0e341c8896895d7038c55b446d88ca11b40f34ae9827a04a2329c2750ca51ce639c8ae787760f1c38f4a1d81c62872572c06900d609fa569c0e100851b5e03686d69207052c13d4117822e2b4a122c0a304891b7e0a189688daf0ab4013466b8dbe0f243354389913223fc177890281430e2405087a48dab04541ee466b8daa1b5c1e286da878719ac33a83c30cf52b8e2668add0971196613a86588d3b1a7c1e2869c95bb093c56e4577807615da570c6a10d620f0c3544adf8292043256ec251004d2b6e08a815702552b66098812f02ae25a256bc083067d099625b82648ef71dec3714ad18e761cb43a283c30eb91cee39d83c7078a1c8a53dc16314f5196e32d875c86c30d845684ad582b602a403b8a3895a70e541ee4ad185820f0c48a456387260c6a184c33f11760c242b147398e3a0f0439c4acf8662134a566c167081d2b2e204840f07da056a564c41308892b0e1638ac2958f0fa44da4ac58526044c13d4ac3858a1dba1c4c38907161e8a55ec29104811b961ba836f0151151613886e487a711142a283d2949f106452741a38836068c21a468785920e9a15dc7b70d360aec343499d870e2af21fac46f07e924ce267893313f5129626384a486572674195407f80fe04c22aac4c70aa928ae2918558888f104c223470986ce28ac384435586aa0fd21e8c11107a1280608c8a008a7f0f4429f855095830b1c1cb8abf94da10a255ec2c70f650c761a5831c8e570d941b0872a957700ec097456b8902084414f452f8a5e15aa4aac28512a9253e2608a4b129d27d6160894e8f6f0a144f840bf825604bc05f80868ef71bcc1e186da8eef09d413886468c9709c4325473b8e760f2438e46df8dbe0f1c36b46638c861b4c13786628c8709d413886428caf09d432b477380ce01b4046809b13e90fee3b9877b07f62aea3b9c7730eee1eda3cec35302111dce3ce87a907821dca3bbc3bb078e1dda3dbc78107721eda55dc7a3077a1dd24aec0e312ba199c0974ab9827a04aa4a0c06900d609f212ac35d1281094e1298255004d2ade0348067025d2ad626184c10d89255613e806b12a9295e52b8ab095670a141504955850a255410b827c95630a1426e4aaf82d20a8a556c0e30af52aae3ae82710d912aa621a8aa786b60b821eac11107a92a6e126828f04f51dc6126828f04f10aee126828f09960aea10ac2830541027e3b88a9a812b025404f821485770aec13c4aa5899a106c25c464d84e209d43264aa381c60e9a54ec933099d027e04f8a218976261216bc3cb05ad284651087ca93cf0e34020803d074d1ece18f842686ef0b14518831f9422156210ac46f063902861c387b2813f0254551809f08de2a74050831f004a0ab423881e50c1611742698a5f095a08544f3837712c12a761428a5f06ae11c454e831e813f117404a80a100da027c10a846f09f92a8e04a835706392a861628824953f059c2064a8f858e270a2c8c1a7151d027e2c8809f143d2a7601281e49493048401081e4812b292408d8095050a117c34d8a8708be1a1a04ac45d05ba117c0368a5f06ae11c404a80a895370a1452f4a8d951a15620d5c0110355046e08d829307ba2a6625784dc8d0f09c43434a9784e21b7a54ac23f053d15fe1b9840c8483085c13c422d848208b405442bb8afe295215cc2b905752a4e1ab80a895230934141827a951f133452a46c38d861d1232dc2750cb52a3629c839a951307544ca82008cab09d432a411d872a04741ee4a4995120a145244a8b86960c6a544c9d713da2a1e14784cb09b92a16163894c94e709344ec49d7823229ca2c8c09f0b2202840368a5f052611bc4eb4a5f94be1372541c279028604824ebc21d13ad))) (q (q (ReplayFast.packedGroup 6 0x77c0ff481386ca121206bc2831522035c1334807871e2bca224c0ef049a11223fbc2cb074d1fae23082008ccf01b4027821b15250d560a283548beb029c17c88ac879f117c230837e86570c1419583ce8bdf11bc44280a8816f013c05b445588b6077c22a451f8626263227ec02712561a1a236c46115ad11ae10e89e88503096c14043fd82862ba21fcc211131d0e1601d86d6866f0cdc33340b782f202da02cc02b05f201621c1c21104950a9e1a382eb054d0a36065849106a225e211dc431087108a6155888083e703340f9420786ba28ba0f9c2110a3d06ae2178926830712541c1414d8306079a0a5c43305c905260a380f0826b012c06280a8800f04d41038006816f0abc4ed4059816e0162004c21706ae114c004831b004a238c0f24061838206ac030413d80ee04c2053c0a7114e0bcc48a40a785d60bbc4594095835e17bc0ea4031892602543f482350472198c0188149014e03e43fb40a7829608d4018804b094e12b411d845f021209a41338033027a0e142bc8061014e07fc008828c829708d40a484a7095a041407e82690066204a018c235047600c20a4c2350472198c0f9814904521254027814d094e12b413383f90296201a1fcc4bb161d0a36235846d051a0e12019c03309f908a60a4809501fa08a20a4c14d046a08ec1fe83f90bea052447b849b10d50fe60a6840f03e6013c3f588f7029a103c11a82390cc60fe4077880786ba0e123f5c3fd046a08ec0a685f5806204221fec14d07fa043227ec17903250ff60268239046a025433180ef070a05343f2814916320ff43f141f383e608e411a823b009a198c0778385013612320a4c04d081e102c1b88149070907ce11a8239116107a64038862812b13f404a81f309261fd204ac7eb046a07cc04a81e9148217d441183290926214a411c0b713e517d605b84bb008217d23f5c493154d025641181f30fd613f405589f3065220941af8094920300dc0744823843e208c4164879897624022fac87913e5143601f80e883e707cc249882c89fb124c2fa43858476117c27e850d00ce0e140ff4b1989760dc41fd43fd87fa196a458c4a7095a2c621fcc86307f2196a3fcc4ad04d108a624987e8812b117c25d8235059a0254169802500460ab40c98ad701d21fe204ac4bb059a22c4256823b0452117c008800d008202040ff833f06ae114c054809514ed2c7601a8060948300940098a408beb17d45534b1984d2198a553c49510cd17d611a823b0bea0bac17c885d0fd201840098aa68beb08d42fa85791632214c58dc03b11d92c661af8b068beb117c1af84ad097608ec1148853059a2c6419f81ff08a622c415683570a1a0b4c00881e7012b17d404a4b1989760b34020833f055a0b4a58bc15f08152c5617982eb115127f6008802505a526264c4838513f90e661c383bb07312626033806b13110e16006801d070a064a589c09b003e0b8220bc45b082d27f6033806b13f92a762aa82850b5d16761268ae48aab25042d7444587160c142aa85650889109e260830a87c3008c1c983e10b3a0f6a185ca9d084d02c6164830f0161021618583e707b5018e0ef806303fe03040424b118cee09bc3754b078fd22c1c4334b0f881a0f32183c971060d257e17982f912be2172583c2f310b9295e25d83cc906319643a8480785e62162402c8051062097c4034a4b89261102402c25d04b62012512c4ad15ca16ba509c0b7016a20fa411c8290936208a49fc033032605ec0c784d10af224fc0fe49b5893611024b2c16d08151416282842292bf214c02088ec92af0bec17e884c833708140cd4903885e10e2480c3390599015e05b8056910b0de444248f789760fea476c4bb0ae9239e0608130910b05c420743d3860a0f4a2ffc5ff145d1bd609f813b14ad1bbe143899a8dd308c4370c285053d1646147859084ff270c4fb41dd83ba09fa2c3c0110b0d1b7617c89008db30a1c517866d85420a7c2ffc35d11d917d60a289028be3222c47281b711cd177e0b7848c8a9713041f2854a817b0f2c1d4402f805e02f22ebca31078e2a722eac94d070e255a1e7c38b079d035606980d507b9099625782648b9712041ae84dc8b930d3417345c7960213722e1c4090196102a2e0c2870541144e28185128b7b007c1684277828609dc09145bb819a0dfa2dbc091014a0dfa2c5c00f0b1516c6011800f08b20b422cec145023d162e01182d08b0b117c0fd454d87d20f7229dc2710d810cd6020819485bb2a742144005840a0012085c13b023d0276085809d05ba0cd42cb42dd8bbe02762de82dd0a76042c1388275013a16c4136c26d0b950e1611a8194813b1304027804b0016005c52183350b3a16d404e89650b8e08fc0e681d3086e06542e089a3029a0e1204ec09d002a0f8c1f28ab10b76047c528453b8be2175c1388a430b71042e2de804d0096005400583fb079a043408580e902ca175c2ef85d50982292c4e54531898a284a19ac04d00960cd2200c4b1095e04642c589b485bb0b742ef82dd04e2132c2d843b388a60c6a19ac16501c6041a16ec3b30b7a100416e84d70992132c19a4401899616f41df8530866b14ec2c2854d08010b762de83b307c6132426585c3077e0f9429d857d0a6609c42dd89cb0b6e0b7425384af013a00541ed83dd09a6047c0718335074d0b7625384af07b6) (ReplayFast.packedGroup 6 0x13f600584fc8bbf002c57145478016151a2edc00b0bfd171e00585c6844f002c11345d180162c022e1c00b16151236005848c8b73002c53d45b580161b5a2d6c00b0dc916ae0058adc8b4b002c56a42538016094a2d1c00b13bd157600589ea85af002c16b444f8016265a0adc00b02b5107600589aa87eb002c4a1422f801608ba054c00b0151009e00580268743002c495432b851e2a1c46c83f4832f065c2ae431d83220ecc39286290ba21cb418e871b058e1c7c472844e863b0c7420e8b1e863b002c1f4811b1355064638e871f03220fec39683870982133c4d8872283230644314430987d226da0c8c00b076606441f084ab09a212b45728ac5157a1b94195831d05762a7c0418ac706110cae0058aca863b002c3728167153e0fb4054896100f204c419f8311074106461d9831d07d204645638a670322298a18ec71f0e4a169418e847d0b460ed41dd8acd0b861df43b783250f0e0d7c1f1832a8b471c6c18f872c863b16941c382cd0e4a168c2d583b507762b343be831d0edd16ae3d987288b4b11cc16687250872168c42984d308b61a4a18ec31d0f0d158e1f4854d0ac60f7a2d1c2c70e35168609183de8b2f002c52d81f309c115be2b788128a3f05cc57e431f858e0c7c245449f88461c8a24bc00b099211f42e34423858e09fc18fc49f09420c7c211448b951e27da228c00b14160dcc22e83ef08ce22cc24642138016283410989a30516177a227c4690e4d10b649780310aae287c0bd846714ed0f5604184ed025e0c0c1ea441d86e61174041846d06ae119c45d43b38dfe1c34028c0510c4d0eae230808303fd0c76182835f063a172419583ab12190e6e00586d88733002c581823d14a50df642984d284ef0c4c28f827707bd0c963ba8ac30f0508361f484b308a20f6a0ecca6713ae113c53241bb801610720dac00b07d22824574419187260eca0aac17115f90276163871c811f279426740099562129c2578285115a297c1ed84d3013e1174004405184e21adc027c28713e101361f4840a80970b241d14019819a083200bc32510dd005620a842c8017027400a8887076a012c00581d9002e08c447881730b56160c271857d0a660e641cd8a050bca0b1400c404b83b2290c0dd401983b208fc10f85f90be629042454017802e005444383b511e2168c2f485a0802b002c00b85a503b208c42d6400b8016076400a801902e6027200cc04d0096041c526809c802b07640b282a503b1002e0ec804d0096176c00c800b110e005200cc04d0bed00560478962801716e400c81d9002a002c4b680e88033013c00c87eb04e216d200cc37d0031013e0ec896d0b2d0066028804b10ee232446382ef10f5005e00b82750bce06cc00c800b0bf606d40c88155092e258c26985ed05a62a8200bc1b3009e012c00580170882064c44245b991e202720ddc5b9099d06e64e482ba836b002c00b819282ab06d40dc81ba82a30554044815091270bbc46f419183b2013c025800b002e224c0c88884931f0b14208898e91e30f2c443c1d9009a012c0b9810c8fd7290c0ec455781061faa136c4110aad076613681d8836b012c0dd81b5110d233612e825b1199234646888f0962b0eec4a64abb807e2aea4ddc45b137626f2337c285128219ba2dcc4c1098616e2528c3f114a11b3e11e8b148bd717ac45a86cf12392c560b782a4915f0b0c16e45eb8bd62c54457488986a6222258fc4670575286e0348a1a963312ec1fd886a837b246448f82eb124100ce0de8032961f24ac1d34669898219a2579c3950726009a14dc0c905360922574c4dd0816032c2044ad786ae1152553c05f02e2033a552c1df0ae50ece1ab83b294c301ac530400585e60012549c29f054a05bc2354a6d850a09e234fc3c7078a1a7a468c25f11a1294e14f8b0b054929061af8afc945b10445164a3589960fa426e43b1877a0e2c1f283b08b7b00342de4a2b80ce07e24ffc023002603a22fbc00b002a012c2fb49db808215d24a5c1890316009a289c0b90442144c0a9491b92961432055c0ab13fd244613886be921f0dcc24e48ab8a761cda452ca3507b5161606f80e5004d032e065891a87c325fc4ed40d784a2035a187c30f07c1060e066818280c3031403043f9819a0fe20a0c2390b0904960a0812481b30a4406c411b87e6046a450c24f15491b1e4a389e1067d0f66363875686ab0f641aa45f5895e294a053c5f5014e0bd417882ed114917d62fa88a105f60bdc45548a1921e0bf445045f58bea2442472c4110776239213fc2c7078a09fa4f9c387136127a610f835f09152496515892493b724bc15d48e591ca25320c3c1a9030d263e4728a7e930f261c4dc498181c6043a4bec3cb134d25e64a3897c92370d4423542e585ca247a472ca6d084522ce03d83088beb17d448d45c38b860dfc20448b1859a0b4c01d833e8cc319843b546d18da209c43b6418386a2060a451c47901520fcc2e34219839a08640d84889805e041a336c66d09b919be142866d15610dae1a3836a8cd30efc4994665857e109a2f4c387098217a2247c48f09a50c9645283251145061633281850cdd00b6014802d111106160c28665058219a2332c665030922b626484dc914f260426e403d807a00e4097488b88be258a15ac2b505c9221647281b911151b561f586d49103129c497482388b6)) (q (ReplayFast.packedGroup 6 0x1266207840b019a12641a7837e9123242417c89068d831b0457b488f85f20bcc47e476f8ede223c17d82f71169223e45482fd122d1e2619e82b30bd51dbe48c892105f222da1b2c7890ede0d943c0488d854a032c14f45d18ba22c32444c4310399221e22d8a808f631ec444782fb11e51ec617e82f711191e6e3c9879b0f620d843e441e3842e078a442c03f05a505d60ba848c8dbb1b744824877912223d417c88fa84b721dc12f825b119d21de46588ee89d70b7c0544003816a0814110851109d61424001474b89a616b42314147828e0a82365ca2313f51b2644a82eb112d086610c829e8d83291c47c46bf858a2a345184687903a0a92332c0ff13f1177e1628abf14fd11461b98451081915ee12b84a107d216841ab831b0ac612fe011811e89430a3c51a415584ae11f423f85ad02aa02a21d5c24d061e16aa105c9d90bce177a0a6c5570756082c0a6448b897e13043a543c594d629f41e286c304e21b142608876878b29f413883c50c360f2c07186c5075219942bd43c589161b0c1e28a7d094215ea245c48b097624bc343448b84e21b0436586c90d8a2ad41df830b05861afa1ddc3bb091507fe035806703fd21ee0b1813c90ef175c2bd409d858602721e2caab078a1b0a3c8c62d091618aa236c3c100a1115e22b85b508d913f627e85568d9b0d9c3c846a780ee02a2343c8770c1517a61e581248a9728242f4431787960c5a19dc2850675108e1e2842288a30fa4228429b877e152a140c20f053503661c786868173028c06c40078172001a104c2090501018e22d8062884f0f04213469f8d9a1da234ec69d15c1005626280148d3b1a7434f83c90d4d12862eb84a106ed12e611281ce873f050c1ef42cf89720abc1cf82ce8ccb0f04332487785761a322f4c3e908fa11fc2f441479306051c08647a189861922373c4c9036917161e283bf0f41004600881890b89025604a81d2847312fc11c46cd84e21b321f5c16107d508e626084c30dcd056611c815890e311844b1486f81c60594098888902550a8e151811507d2229a391c1670e462b322f2c47104ae0f2c2f2481389660fa44524807805e04c23f5c2330f67017c0ea44f7852e13da3c3c5b9026119b633683da8efb08c4270472987421ca2395c0a30122091a1c0c9ef12b20e02394c58516110fae1f5840c84af132c14b82568e4715dc0984721801e021a37fc3cb12dd1a8601d81308cd703ec134463981de098a1d2c4d109390b2631c83a507460b242c24639871e0e842c282cb0751189e20d84b3083216141d241fb935202a20c8c1fb032207f2122c0310489123e07d840c81cf038c07343e7871a123a18bc167130109460b8846a81db0944076431587ce0f6c0428a5b062a0c5c54545f3851e23622c0c47f08fa02a2247c4bb13ce160223bc2710cd511d60ba823d0549117622e890e864f1c8c0418326837708c44b3412582da281c2f989648213059c0958125021106e623a84770151064601c819280a306440dc8051091e06ea028c051037106460dd819111161a820dcc6ff032206ec314888b097606e230ec3ef162d164e11e822b01510e66264839883771c840dd86390b26189c13882850c3a132c2f6455b889e07e2223c5510ab6111a390c1bb0c511c7e3fb80268b63089411980a88af7244439643d18a7a0a144a08127025a044c11341bb83760f44559816507a1049e14281f503e214f4093827c864f27141d2839115b1005e00b832706460ca443841bb87a206440dd80db81c6036a1d3c72109b90cee14385af0ba10a8e36f896904af0fbc26e40db8976134c12b84af071a0e440b280db0255095e1d3833b0af506ee1e881910976134c38f846301c612ec2698165026206ec25783a70076274c26b82a28377059409581bb071a0e4406d41bb82ca04c455b84bb09a60e9c2c385b1007606ec4e984b905460a1c12b4723938a0e941d48391071e1ca238fc19101c61c7a06dc6df01b6137212ac25509b91c864d786de8e3f0f440c884bb09a6059409881f505491a4e06684e0873311f41cc44f9844e13821e8c69303221bfc1e780e30e4613e4396871f0982133c2be85410e56020c4df812f07a21c82395c71b0efa1cac2a587208efb04645008a51137629a21e7c0e30976059c26983cb0816103c09e83ed079d13f64f4845681cf039c27e472985a200ec56c4249842209221fec8a707fa137238ec4b3100d1c362f4815b0152030c09843b382862ae218ec97d01c60f2c0b3840b01b604aa0c8c3b303220c74247c2850e1a05744d082a3091e05142338954891f2ac4253848e8e1b0a144a085db05461b960b7848c8db31bd455945db8486123206bc00909962a4451780d707de04820acc28512820a8c557815909190c7618e83fb063a0f341d981910f6e0a144a086e1156617b42ed84b112762524485835311aa097430e46d7899617fa24fc09306fd0c761d98191050a285a004c3e90011064638e862903220ecc18e87250e5a2b4424f871b07c212b4562832b1221002e0058b0e8d6f002c530466f8016286a336c00b15e517fe005866e8bf7002c57445f980162a4a2fbc00b1295161600585848197002c06545f38016261a2f7c00b114517b6005866c845b002c11645e9801628ca2f3c00b149d179600585ee870b002c1c241f3801607ca235c00b08d5) (ReplayFast.packedGroup 6 0xa760d3823908fa11fc14bc5ad015216c403d8aa684870204121427f80be1602121c24304fe10e2144c4cf061615f43a68533129a1d0213fc05108ce122c39c84cf0afa14cc13f85d70c5909fe3a68a7f0e8109ce39c879084870204107423d89760e3418788a10b0a1c7a040c5910c49010e04080e50596010a11cc2970c71083e44584388253122c267857d0aa604a20fac75b0e8627cc3a741e38afa154c4e6873e82c3122c39d827f09161dc40ef8796810b2be404280a8828f0a3c52a4129939a18ca06dc06b14550266034801f0132026c57d812905a5018e2e2877e807f004401f8063140e138411882d701b60eea031c1470022059401f82a508b6018c55681f512c5051e01f801101b70594041812d00d227c4559828b12620a9405f8239044d00fe00880db007e26e42708a0710de0eec23a87050286164c4dc814307da058206dc011007e21bc23b803f01b6018e18387770846018a06dc01102ca0a9401f8051079a0a240e58146807f00fc25d801107c2036a070c38d047100fe01f801102ca00440708ab30b5e078a070c0e1041e0a9412189b3079a2c740a3423987e22c12107c011054a087c150828b057611dc139823d08fa08e4267858309c609c424386ba81c30044070845915f6078e22c8ab305420a944a88937041e0a2c14e84c3004203740f1830d0a8d0a764a9870081c3004415d85af01c20a84152824305390386008855b01c204aa2adc05105420a2c152855b047a193c18387090eed156e028847d06b60d4421c81bd020617aa139c64104e61a12261c6df09b626da22dc23112d903861a98af480ff038403f4427862604541ef403f802200fc15d844b07d20fb41f78a7500f20cec4dc403f940e11644bf84a7084e0fbc380809300f20dd44b08aef116a00fc18882d28897281c0b68a5b147a125c1b785d0884f281c52d8a3d06de171a20dc02508950e162c3858b07090d1e382872112d10a76145848c85130b343518918850708f427d42198b0e0cd2008c27104ea186c30086070dd21862007c00f002218c2007c0110c56004431786290022189430582c3084e0f1c31a800f0c59079e3978731097e1c6a0c0c2570e01050613886c4802309d40a080110dae180a0a0c2750022106a031c27504e21912008c0630022132423f86cf0bfe1824118828280c71bbc2c7839a8023018c008829d068d004636782311336060410c86e10512117c0a0801103cd0d1e30482850bfe1b8454a84bd043e185426785710b050a0e4cd82a5051611f41a34181887208c422d81d5039e0a7c4ca81f912520a0c0c0445b8462116c544406380c605cc2e044bf858a0f1a1ddc64d04ea09c43d086450c920eec323406380c609d420dc2710c01018e031841b02e60f2c37f8a5d069e0c64451441b8376184c307861108360c7c261861e8837184430689f6868f168c2ad42198462116c4438011132a086218cc0c706fd08f611e822b153a02a2031c46f00c605cc2d7831904860cec150431988de17e2002c1b70009061e20d818680970e3c02541fb80d207ea18acab70f0d05865038596800b0d1c00240d78caa1cda069c4bf151502fe096813101a61b7a052c4810b960d5c1ae84af07b5018e142894101ae1b842ed80a502c100de50383151149003e0ef8063017e00dc007801313820c6425a8a8313790c6622a8ad70631226e25d899890470b0c028460d8c1e28a430641618aaa0a840b0822e878f0f1c4a7466d8b6a19b2094c00d0b7204a203ec07d15a5107e20f840c8f7b28d457e8295083d1a8607086a08cbf09d432f459f84ea167a120c4cb049a0a3c12085ca8e431c8453a470582da289a381c3cd021d061e12781868c97040c44d46118c1a0f1c307430784ea192a0bac16102e90a7630683c90c2104ce19d829c81570c1c05540bf80c600ec4114087828a02a2023c133008d00e605f8ad90072021a360c6c10922029a29fc4030b5a0a5426e435580a21b044c8876f00a1027e1aa809e888f14fc4fd4421888e27ea0bec17d084102fe01e80be8e0311ec23c80a884ff1c04381870504fe1c1a3d0c4c10f411e9e4fa80508eff1dfc3d343b78f7a1f1c1db87ae916f0e84584488f8516047a364c0a3014a12020aaca0902aa11cc2bd43898712223c36448b58b5a0cfa27bc4cb09ed22ce16280508d9b0d8c36643258f160c92116c25708de08b40548379154d1e6e166805107f60f341bd879a8f77086c0d8403780c600dc4114785899e15f42a98429126627343c24309801a0c223d6c25709191e5e267857d0a66154c49989cd0f761e5c54287ac91271b040284309803e0b4c57d427789960a544a2420d87d2083418482771531022e04588d705f2224a452c6d5015116ee1a685ba8663134c201833107b500b601688b89107236c47082f911051e6e3cd878b1229228e56f898281e303c4083489f80ba0732043cad9010e02444b4489b805e2bc244cc05f021d225e0288889814e07240de410d80be05c408641bd837a222448b82f11225222617b82ed12391e5644481d48f27270c2b6478b8f161e4c3d541e383c626323c9c2c1058a1e523c5c2c3058a1e2a1b2c79306c9096e12d86d29123224444f48959592284243bc2e302fd1a8e16182c50d451ec63d888768dbb1b7444a82fb05fa23fa44ac89905ee225236ec6dd1135)))) (q (q (q (ReplayFast.packedGroup 6 0x17ac082812a8133162c4c58ad8811b0b2c0718adb015202061f88357135d005e027869b001b0204006801700d22a442d34081801a16a400b404b850e081c12b859309f5005e1cd804b002e0362025c017001a1ce4025848b099e15f40288a290d2901ae1e582c90342093c265825704ee09a42d6806a80ff073c0e880f500be0adc131406b879603cc2074017801a005c305402f89760e3411e802f14e622842c2402f89760e3411e87f7049a082a00fc2db11d5005e00b86590ca60f0426084cf0afa154c4998661139a11cc32f4017802e00340178747001a012c245801e8097003426681a7028e1a32017c0e30796059c4be8317143a0b241d484b300be04240988337057607844c64017802e003439c81e7063e1a5200bc017001a00bc0078039879608641d183a9071e16140bc85f501ea17941d1838f007210e41aa403992c611cc231402f82ce038c4038316802f005c234848b0e8e003400fc4cf0afa1a642a989cc802f003400b87470c16007c017865900d6194a017c4cd034e03b4077802f039a00e4025839d00fe1a8407d828104c501fe2c3895d01c612ec168820b14e62774336824904220d7406083148097038c4d3810f05020992017c0e3005e192c09889a701f224b201cc0e315460ea425b82650cd6239c15b401f801a182c07184cd031e0f9c0d380ed0b2200e200bc48b0e8e133c2be8553029a0232006c00d009e005c006800f08c207fc1cd4017802e026400640178dde003600f86590b3e003400b807f0ca6020405384cd0796012c3138aa903520b22040c653078201ae260806a80ff007c32d8659001a19a4239866080d722bc06b401f801a11a400684cd034e03b400b8081003e059c33983cf00d601fc2f3877b128e15d4276406b8102007c0068673079e0b340d9801704ae160404e805f00d5020600684cd034e03b400b801f01021184041877301360f3458c892e8137133438e8aa301ce1b1c0d14081803e1d1c0068017060e0f34166809d1231007e040800d8136197c32c800d003e122c00b8653113a0f0416d891f0796036c32b409b801a007c22f8017046a12741bc809b0ce61eb204dc00d002e007c11a845d091609cc0068017003e08d422e83cb0bca01442e985bd0bb20f041618918803f003400f809b0cb2194c1e780a68137003400f809b003b059c4e880dd010604b40948673099600740c082770f7a172c12086de8137005c006801f079e0b3404e88530ce6059c12b84d313321ef41208a3903ee006c20f83ed0b4900ce0d2822503a5007e245800d002e007c32c86530782133c2be8533029a197c16d80330cae0b1458a40338796012c172401f8916003400b81b3003e0c84230803300ce01b41848afb067e0f2c15f835f0bb201441e088c3099e02ac462408d939a1c9a019c00d003e118400b84cb04ae0144019801b052e16b41f685fb081a22740828b0709a500ce006801f00a2132c04687390916005c04d812f00660afc16e403388c21e241a180fd00661fe42b4412f84ae132c29f412986ea01ec1198aa68137007c046873908c2005c43584d28087062c021408d802e00341e5804b0996095c2fd83ed052e09dc00d818b0b55007e006800f0312062c09783cb0252007c046809b0b7a0ba41bf8896825f122c39c809d05b904a600683cb074222dc39483a3056212ec26582cf049a1892035c07710fd0076256892e8037069425c400d891604a400e806b001a006c0978aeb13121cec0b084cf08ae287c2c181f506be087c4e34129891604a432d8659077e133c2be853302ae272c32b41578252122c32d8659077e21c40a68652825304a40b1815700eb132c03a415782ae0a2423381638252055c39d848b099e15f42c185530a82138c0b081f503c6270c15f84fd139a1094251816312661d9a0b1c4ed0106139418885f701ba0f543aa412982ae1cec0944157913621c424587470f090536267857d0aa627344578734827b03841d5827709ee02a2021c05d008504be3a3812881b7175c233866081b3194c32c80a7897e195a00bc0a708d2005c21e40a7802e110204cc39b005b00740068192802f1bbc00b824308c200b404c87390112059c228829d08710226016808901060c840d983cd125e1fcc05587e48113072c0e4855680eb10b4224832a805b2bac07189d102ae020c09780d9059612ec265888b0872069c0dc859101da2bb42fb814c802f090c22d8243002e0f3c166873902ce19cc10784cd034e03b40288591047211f423f85a5015216c40da881300be04f4239842f039a03dc2fb85f5057a0c0c365874d09820b7416282c30e5d005e044830b079a0b34107843706f61d1c26681a701da090c028823901b6072c053894700fa2c4c0d382cd0f62029c0d985b105be0b342158259004e05dc0c3819d03d6141c01684f1002e01d443a88c105f222f200bc823002e0f5c45e40db839a036c13f408986160f34166820f086e0dec3a38243038e0724044409d813a079a044c4cd034e03b421581b304b2014411c86dd11121ec4102819f0a16142428b851110fa220c0b1808911220a5458984eb0bed0226102820901120882185c20f04860c1e57582d681df038c07783b304c50b5e0d382cb04721602165c0e310f5083e21c820f08ce0a2639c848b03ce208c14441b9882e06e2121c6ef0485) (ReplayFast.packedGroup 6 0x1ec23980d30ac501ee1f480370246024c57e8379147a031c08a807b145e10e404a81af031e003c2f88604824704540858132823f0fa4106857f0901045601b8afd02160fa45048495019a07cc24b86c9041a0dfa01bcafd07d204542c484dd0422033401b411595fa042c349833a821705cc1a88afc80f70fa40048123022a05841ed807b0696147a03dc3e90012048c08a816107b6282403d810b1332129c26e810f0bde170c229823715fa030c2b9411582460fa45048a5b022a0d4427c407b801201ec497410b87d20024091816107b60c6c011811f021602441f584970ba105862578395111e1372091c3e90a9a0f7c255839312620d5c4cc831a81a7034c091414d80160534340415b801616ba0abc3790919053613786fa8297134c2568278806f12bc01b41478016193a076c0ed0283002c368406380c60eda09ec7a900162a5a094c15b021f0fa410e84dc821b0844123404f809e19ea02bc223000e143a019c057033200ca084c35d015103fe4b8807281f3200c26940ef801600fc32640ed801600fa075c3b901ad039e03a86b501d6002c07386f881d70a1438a40e7933609bc33f40e590ee1dba06fc00b0d85021600588aa80f708341f484610956129c1ee84dd0286087404285ad00f629c457e80c903f903760058a7c81b709c433b40d7801605043a840bd93c600940a540b7919a2342058c18f1059027600586428117002c331402f89ea146427980eb054e00bc21584830875022601f83c480eb002c34f406b937a12d422a405d81c602f2027c26f0de5010e0498091053100e6217889c80670d141918368805f0bac1b5401d81460244125401785722a2a005c01d002e002c2ee401d802e002c027859480370d9c1ff4017802e002c06b80b0802f005c00d801d07ee02c411a81b3001600bc3a4872509820f04019873304ae11c423785e501b611a4233848d0e7a0b34227875f05ce0de402f89f505820e240458afd05b614dc2ea87610ea604dc2898561040624d2019c01b002e007409487ac805f005c0dd801d8162005c00d800b07361d243ac84c1077e133c2be8533003a1ccc44587a70e790076005801b0736005c03a86308037005c00d801d037600bc00587490e7a1c943b2873305820f1a017c00b003a005c0dd801b09760f2c26580390bf6037c1f6806b0086095c1f685b1099610e449381d30066075444980a9016e0984086401d803a006c00b800b06f60fec3cd83cd005e130426780510afa14cc377873d13ea1cca017c2cd0f6a1e7c3bc83610f190076005801b06f60e6c39287630eb21b3402187490e4a10e43af82db123a0acc49389af12460f943a9401b802e006c017829d003900be00b801b0376002c318401b8016005c00d839b08c2020c04687250eb21d241de8089005e0f3404e84cd034e10d4076841900b9027600587490eb21c941de8461013a0b6c3af402f90e2005a00dc00b07361c943ac87490ec60d9c00d83cd005e010e2c88706805f0ef421c875f12420b6c2e4891e8037002c1cd87590e4a1d241b384cb0036069c076802f01ca18f200dc00b07361c943ac8367002e010c3a48439134a037400d80e585361d4a06ec7c50f721e0c3e580190f99036e238822c81b3031458e40d7873609d432e40b180160e6c3b2408f87920d9c260808e802f0e6c0058696801b16d419f400b801a002c03485e31522173a005c00b01b2013c00680d7079e1d1400680b08017035c06c80db01ba002c418800b001a196c2f98a9b002e1d5c088844681bb036c006870a81b7013c06cc00d073618da06bc00d07361a6a067c07b019d029e16280a680970b0c4928a2c8017002c2ce85a70dde002c00685e280170034025800b037605cc10a869080170034005874501631d442ef872c81330ee404c409b859a17aa03fc38707720dda025c39b001a002c025809b00fe11a429b826d0ed1029e16d84c5129a14dc2af8a0e813b020c044808d123d026e45987448033006429a40178e16005c3b5405d8bee017204cc3870a6102364a386c7068101760e781d100ba179c554843503060aac4bc404b801600343b6874500961d7203fc75d0e8a272c3a8404b8e121cb200cc52f0029002e005804b0016179400c406b81fe0c6420740198016006400683cf0c6d00e612b84cb079617ec1f685b1161212dc1c8838f04ee00e42fb80a9034e10e43f5403987962c241d4838f0bee227c168401980160234035800b011a03941e584cb04ae17ec1f6803900a210e4493801900fe06840d281950f6602a203fc07f03a6086418c88888033014421c8927013201fc00c81c102fd026610c81c5112500e626583cb0bf60fb412b84bb034e11fc054817100be00e424c81cc811b0f2c58484af096e095c2fd827707da02a40b8889880170e6c005401b827a006c03d80b08017002c00686368037010c2d584cb09760e3409e817d0fd5005e126828f133d002e00b845b002e21c400b80e3001a006c0c4818b00160afc44584290aa615b43b683650909006e00b80e30976132c445805106f60b5c21c801b049a0a3c15a8267011a0ea407e85ea811b0abc168805d0d4203ec0bf401b802e132c44582d70872006c046837b00a2038c25d83270136162c56c8099070a0754082812b12d205141d3409b8996038c25d8aa3096e0e4427b82b512d2)) (q (ReplayFast.packedGroup 6 0x6c00480db0142039c05c84bd00a20244162850481b704041e2401b8032132c00d86e304de19d406381bb0e89031e354801b8202037a00cc0190202005c06e40198036031c253892f0031031e00d879b094e238c00c409f802a2aca027ca2d00a1006e26480e7097a006c027809f027a1f143e3807f0f01013e050804e813f1324073801b0172027c26586e30dee1bec03f86da8173104420a87cc813f028426480e7094a14e402883b10f4a29fc3e0401b8036132407384670f921efc3e787c30822036a00dc4c901ce006c09e87a30f4a1eac20883b10ee9006e05084c901ce12f400d804f8a3a1ee200dc4c901ce013c3e284c901ce013c3e084c901ce0fec1f2801b00a1013e4c780508043013c04540158bfe04041428941004205cc258801512922a54044809f07e226bc3cd4021850a05bc0b286f5021202e42588a6d1292085c090802101da079205cc28512822ac405c80c6821305bc0ae800b153a1c02082c4cb081a0fb4141407982d2254c03c8a3682030414005803f02020594559868e820b04040b28104820f255414286e10bfe2acc00a822b09621bd45248a6c820b0a94118807a8203002c01f82710c4503be113823701dd03c623e847f09920dd42d680ef87de171a076c99b0029022636c808881cb0a144cd804e8113164c37040578112015a003c089000d02060d9808b04de002c0d9807b002a0a1435e404f850a005200cc6910802185a00ac08b01de0a840ae829f00160204076825509921554113807b01ce028c0728015009e11e40a6801900a1036606c867881df039404582a1053e05bc08640ed942e022a06dc3b100a10366005826f0de1010e00586bd04de194200ac0150085028e051826f01b5028e00580a30c91020604580ed02ba03640b78581010210fc072c08b01da057437280d980161552040c00b0aaa0204004808b079a03b40ae816f0b0203bc072835106b60362072c2e7045e207406cc05101ca03640de40819406022c2f680ed011605740b78a0309920204380848d0ad503be14f808a81db0a8404540d581220b1406f4087869e021a044c0d50016022401f82710b7d0356044800b04e216ca044c0890bc1034e0ef827d05261c02047c3b3015102262e6828513e2166200bc017001600fc02880d70112023c07640898016119c04440cb937200241458346819314041004027804e094c0ee40c7827e0422061c6ad007e1aaa05dc46d001602242a240b781ce002c01f8074815f1a2401f868a814b14b405d80af10e5028e00582750dd502761eb832c8137002c29d4091801628ea03dc0ef0139013600583d8800706dc0014043828e1a0a01bc00b1555005e005803f15550056005826f0df9003e388800b04e21ae2004c017001e11fc1f488ad08fa2824004854d02860052004c017001e11fc1f488ad08fa2824004811b002b16b401b400989560054004801707d2003c456847d09922824128815515fa229c567839e802f005400b83e9001e22b4373847f08e611f426480091412158c2bd81430152229c08e8149009a101c021404d9412003c23e83e9115a00de1288afc802b005c00784c9141211f409485490a961b9c00483e9002a00dc097833307f900de007801708fe0fa423988ad08fa28242b181430e19005600b800f0992282423e81290a920fa408b8009002a0f7a00bc00b07d20354007847f08e622b4373847d099211a40048a0902020f2c57e801707be0f6c0a189d5095602a445381f30186046451f81f90e95005e00786e702022bf4239800b099200dc25584b7159e005a01bc00f08fe0fa423988ad0dce13240048a090a9a050c45385ad158e026a00ac00b0545003e01b8afd06a20fa400780a3002a16dc2408427023d005601b8afd06a2119c04880a5094e05aa007c03715fa28240ab8a09006e2bf4007800907d2013425784cb09ae0f6c2a6835308720052026ca09006e2bf4007835100120fa426e810f0152031c0058299023a03c200ac303020e031c3808667078a00540284043818e041a007c07b008600dc57e80b7041a0fa423380d5009a0f2c48d8a3f0b6e003c2d08439064a11341be407b816e11ec01b8afd0012119c02681031412128408d81f300f502de01b8afd009a0fa405b857f06de032425784a7066103260878480816f010c01b8afd016e0d440528562816f2bf402683e9095e0f6c04dc09b1515029601b83e909ba043c0a181fb0901026e1e589fe808700dc0268afd07d2010c25784a707b60cc44d6844d006e2bf41f484af07b60d2c36a8a0909ae107424f80a4812b1fa4049c85d05de214a021c3e909ba002402181430232002c4534043806e2bf41a8810f07d213740048091083e0764049800b0085024e1f483df006e043c57e83510122107c18989ce81230fa4233857f0ac500de0058091006e28242378250812300dc1f484dd095e11bc238854d02e219ba01bc03702e20fa400484dd095e153409d8a090e020f141ed866706a60c0c0288439002b02dc07383970dd600540cb8894806f00dc0048a0907d208740658409020a01ee21c8095011500de0048a090192092401b855d14120fa4065835701020d6c20483db126204140288439013500de06483e909ba12bc10883db06ae28241f4866f08d62a642a6400982e600dc57e810b00120fa40918091147a) (ReplayFast.packedGroup 6 0xe9401c802d005e001425d80410fce1f9402387de808300341d2803900a210dc25d804105e6218c4328047879a0ebc50c80d68083002c00684bb09a2216c42c883d02720f34000840d02be05c441a821b0362199c01288b0805f212c42682f30fb900b60068003074a008c01c805109760afc36083cd14320352011c0030146020400683a5087a1194028802300f619f2011c4bb00f619d403f8680800b0ed420488f6800701440028023001a073425d802d005e1f744bb82cd000613440f78041004a0ab4024833f08ae24043e9402f800600b43f182eb0fbe240c3f4402d800600bc016884d05de215c4818866805b000c01784bb059a25dc01681ef0082009402484570a1a1ffa017c2f3000600b44af8439005e10bc522402f89760b344bb81ef0082276c012804908ae27fc3fe402d808e001600680650102001401680230006014c030802f0882219a017c00d142613440c7819102ee10ac017805b09ce13bc4b5851503360884101882e805f11044af400580060034035817b03260104002883f0fb620ec17c8050800b00140118061036e0152002c06b031a000c0bd8193008200b4011800d00de029400287e30fa21f7403983290fd200bc21787de800b13441a184bb000a06144264005885601644298833000a10bc42540598856016427384e90a3613c415380730fea10bc3f8406f801a20fc3ed87ef107603fc02c406b801a014c032c4411085018622087e880ab110441c4053805a10ac01180030fae20844148005104e10bc416402d800610ec0354023805a014c21d81ad105a003426881790045014e0068053005a10e40ea4053801605e43dd802d8866000c2188b0700a1000e001802d088220b2023c00d03aa08ec0e6402d805a000c006879480670d34028858d012900b621c80031059008e0c8818e80070d7c011802d00061f7402382d9069a00cc02884bb0122037c21485590a4603ac17f404780a2003441d80b5010212ec049884b037e10e417a88330856213c102828d00aa0a9440a85030282024406f8709006e054c201813710a1000e25d804111da000c3ef82cd01020c8405940038006010402987e105520d2400687db005a12ec2688051059a07bc1908309067201240fe87d103ae1fa40df87d90056085c0a0809101be1c24210803700ca16b42928046800712ec166802d01020034190833901561fbc3fa81bf08721fb4215800280a712ec156832f05a900d6020800d097613440c7841b03260b5419c80c8805b00b4015808a806700344b3868680470afc2688351004600c457d802a806312ec04888b301bd00ae006888c8047003400e89670701007625d809101be0b1c042400d801a00740e18a4a803b003401580330fd10036028800d003a2274011885d001600c411880c305b602dc359403180a201d406b4023892610e200ec00d005600740e381cb0fad007600682110056028402884a9094e12ec21a8aa90fd220e41ad8023055604d4429801d006208c406a4031801600ac3f480c5049202bc0ae825f05420524408401d801600c411f8465078a1a6a006c02b0952129c0068a4b15521fa40098974801b00ac05084a7113a10f442e87e90af200340f9849506a2060c00e80ef0e5500ce0058060805700d426889470066023458d833d1272008c01584ed0976004c074803901f100ae01a84d1128e00cc0468b1b067a24e40378053009200aa019c035007212ec1668035128e014404a886b079a0fdc04d85bb0065026e01a84691139014e01a8053019a0d3404d849506fd026e01a8053136a12ec02889e1012a21ac1e685c9019a0284078809a80a700d44a384d100a602c40464053949600d44a3805300a212ec166876f079a0fdc019c86110ce00cc4294035806a02e4525885c817302e401a805105e6219c2208031031e20a205cc035136a020405c4035836602e40e38827036602e40e3805105e620a402882ef05ea0bcc0d980b9038e028410f84bb093607cc2db8321015600d411880910282037c3c984888173014c02884bb01260b341908b07067202ac3fa40b3867202ac3f8402b806a27840d98051097600ac01c809510d60f34201840710da207c09b80b2812b0bec429402b8056209201ac0b90142014404a849b006a10e204ac7f50aee025205cc1cb105900d601a83f881632c6c19e407585b601d201ac3990305003602884bb09a2219c3f482eb10a60b344bb89fd006a0032053c4bb01320c92050c4ad15ca056a04dc0b100620e0a03bc25d0da50076122801c80d7219c3f48051160e0b8c17c885280d301dc552823300d201ac03680d280d301dc552823300d2026a03bc06700ee034c04dc1130e010266005810101b611cc02880df01ba035c05b8739014d007e08080dc8037007c253897f0132040400d8ae70132006c08080dd063e026a04cc01f08ce026426480e700a224ec16d80a1064a0b3444e89128143007c253897e8133006400480a10992039c00f801b097a129c3dc8411029e154450a897f0f1d007e07684c90032026400f836f06ea0cec4c984fa803f006407680991102132426580db017224ec02886c901ce29bc26c892702e604140c7801f162102e607680190132282c26a81750afd026626580db00a2132407380b900320024050801b097a0c9428280990f7103b626484cb0032))) (q (q (ReplayFast.packedGroup 6 0x111406b404384f212c413e801d022200140108413002e118426e83e307a622aa010c01500d2008201fc01d007d000e1ee8002807f0f7c001403387e6000a017c3f10005007608c800280370e4c001400d8b960026004846700290026028801d001a0024017800508d200fc51080330096006a006c009003a031c00280510d3a1afa004c00d0086002401940438012084c006808480130024001800508d2119c01f8015060a2b242b2854f009d008e52c800280230044011400580220012020c011008500fe00880e6807700442f140398022185a01ac0110e1500ce00886a480630044369402f80221ac2016c0110d3500ae008870e80530044348401f80221c6200dc0110d59006626f8abb00f90056008863f00221c5c00a801900220aec0ac876a802b004415d8119003e005c3b58015024e04b200cc011000a006400b801f0ed6006c231401980520d7400c402980220aec001801f0f321dac00a83d112c61ebc0318ac08033004415d801f0ed600541428ab10a7a297c00c81ed12c5009608b80028023002c008401b8bd2116c003801b0102061200dc5e9000e0b3422d816d07ee007422088dd02a213fc278801b15de22fc0568071005223a433288a88037006c4744023800a02040118025024a17a400380010efa0ed433886810cea267433b4025804600941e780de804b008c00e8141000a020401283b501ae01441628007010a2a141b18a8f0a6e1484294809d06010096011800b003a059c30e8007081e25cc18c89828047059c0118ab30d35008e0028023063a037c06b85df00a1008e339816709c226e40048023004a032a002c091000a1c4a011c02308960fb41f78aff00f202a2002c02b000a027a015c0e50e25009606080be800b00944d28004804b007c2fe800b0dee09bc33e8089000a0384083400180022662011c00112fd007e00083e0803b0004471401b800215a200bc00109a5004604c801101c6007c00b8011079601741e787228007000c005804d04e200fc376400380061abc026845b01b100360008984800f00044974005803617fa001c63b001609c4310400189760264000800d0006259c045805f0976037c028801d0016001c0118167004a040c07a840f08160fd40028879025a035c04383b90436096a012c0030046059c0068967000e0004045805f00a20074098802501fa00ac206835110f2001410e808e8057000401280fd0006008c0b3812b001a259c003808b00be002c268835d07ea051405486b70436052c40286bc804b000c01181670256002c3ce4023801a000c4b386368027002c4f640078ce6166a001c4bb079a000a002c00b101201dc422400389760fec000800300be20ac000893d10d5000e0408001097624fc03d83c310550006000800300a2001401182fb000e0d64015803312f6249c1708437004a004c0c98824800f00b4002805100460bd417d82fd0006001c1b9885680570034015402d91ee0012015c3a50452255a011c0050006008c015837311ed00ae00280510002000c25d82cd0fba0bb43c587df124e119405d4023800a0144001800d074a1f8c17882f70fbe08a43ee400580a2000c00287e500561f7c01187dd05d61fa424887e28047001401187d7097600ec16982cd12ee0124041850d0fa5008e011800509760b3400184d109220cfc15681ef0fad008e3f4800589760014011802b109e0aac0f7882a80570004001800d14ae100c01c83a4804700140118003014e0dcc52b849110d5008e0008003001a06ac1d2400580a2000c25d8005059a024c00382f905de00aa003c05109760b34003400580a2001401182ef0006024c17c802b8922215a011c051000f024c0018491005d0016190800510b2001c19c87f1015606cc01a8826800f12ec1e684bb000e215415688850ff9001e0008405102e0fdc42b8003001a20f405a8321008a120c1a2836d0a56001c26d8846800b12ec2688309008a0144000800305e600140118373080a00ac458885f069220a40128819001a20fc00080030906106c19a81b3019e015c1fa8848805712ec15688850ffd008e25d805105e60f34002c86310d612440014001800200140058097005612ec0028001005a008c166803101e61fea018c4bb0ff603dc2058ad1109d008e25d800500060dcc5688023000200b40408031008203dc427886910360ce409b826b0fe50106002800100060dcc25d8ad10e0600c607d80f3100100b6018800b012e00aa00ec4bb01a9000601180050006000400e8869005a216c25d8051079a0bbc1b982cd10a100b6005800d09760d344f082e700a20f34428846506e6259c1e2878a803b00040118005008e216c4f0802d10a10006011800500020074020880b008f0bd4028404193c22024016c2fb00a100760008023000a000c25d880f003a01441e682ef06e60b34404400180460014001800d027200b41d683af001600744208859000202f441b401d89760f3400684bb06e60dc44b382cd003a212c23482e6805b001400580d7144a00aa011c4bb0fce008c3ea802d0fca0eb41fd840b02e6035a016c0050006003425d83cd06e6101c16687dd054a0072011c00b094e1f4c068814909b900160118005000600341d284bb007200b43ea87e5091e0f32016c051097607a41e6840d01f62034179880a80470034001802300a2) (ReplayFast.packedGroup 3 0x1edc01640038016001c00c800312b600341428011000a008420980170039000e00c8011000600341428021000a006c2098017005d006e57582910b71006600682850022000c149829100420024018801d005e0064096803b0b71006603386a6800700440068285004200240118031003a000c01f8025003601b4013803d003100c60028085060a050401b80df058e159c293854f11a5008e0068285000a00842098023002f035c0428305071600c401b84c707ca150a006c0e5000e00140108413001a011400e400d800a008402181db1282110c13d84b109ba00340238033002e16040f88a78808f104c022c031010a)) (q (ReplayFast.packedGroup 1 0x27c0094003801600060148003006a000c00081bb008100060008015000600ac004801f001e00142b789fa8007027c0018012801b00a401c800b8006) (ReplayFast.packedGroup 0 0x1000e0032000c0010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15650 : (runProg 6 (evenMask 217) (s15650,get4 s15650 0) p15650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h46 h52 h54 h64 h76 h90 h94 h100 h107 h110 h114 h119 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R u30 (R u28 (R u26 Z1289 26) 28) 30)
  have u18 := (R u30 (R u28 (R u26 Z1299 26) 28) 30)
  have u10 := (R u30 (R u28 (R u26 Z1300 26) 28) 30)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s15650 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6154 u10 10),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1128 u94 94),(R (R Z2477 u46 46) u64 64),(R Z4906 u14 14)⟩,⟨⟨Z292,Z6788,Z292,Z292⟩,(R (R Z1578 u32 32) u63 63),(R u119 Z2874 119),(R Z5188 u124 124)⟩,⟨⟨(R u76 Z585 76),Z7708,(R u76 Z585 76),(R u76 Z585 76)⟩,(R Z1844 u52 52),Z3471,(R (R Z5510 u29 29) u32 32)⟩,⟨(R u65 Z849 65),Z2080,Z3861,(R (R Z5691 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6350 u18 18),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1203 u22 22) u32 32),(R Z2556 u114 114),(R Z4958 u14 14)⟩,⟨⟨(R u71 Z329 71),Z6856,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u57 Z2940 57),(R (R (R Z5256 u22 22) u100 100) u124 124)⟩,⟨⟨Z647,(R Z7844 u52 52),Z647,Z647⟩,Z1924,Z3653,(R (R Z5590 u32 32) u100 100)⟩,⟨Z945,Z2177,Z4150,(R Z5757 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6518,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1227,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R Z5059 u22 22) u29 29)⟩,⟨⟨(R u71 Z363 71),Z7027,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1723,(R u57 Z3021 57),(R Z5432 u32 32)⟩,⟨(R u71 Z742 71),(R Z1975 u110 110),Z3735,(R Z5613 u32 32)⟩,⟨Z1002,Z2250,Z4350,(R (R Z5826 u114 114) u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z6666 u52 52),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1381,(R u126 Z2818 126),(R Z5123 u32 32)⟩,⟨⟨(R u76 Z477 76),Z7479,(R u76 Z477 76),(R u76 Z477 76)⟩,(R (R Z1813 u100 100) u107 107),Z3326,Z5469⟩,⟨Z794,Z2041,Z3801,(R (R Z5639 u32 32) u114 114)⟩,⟨Z1067,(R (R Z2346 u110 110) u125 125),(R (R Z4463 u32 32) u124 124),Z6006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6202,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1146 7),(R (R Z2501 u110 110) u128 128),(R (R (R Z4923 u14 14) u22 22) u29 29)⟩,⟨⟨(R u7 Z304 7),(R Z6798 u18 18),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u127 Z1588 127),(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R Z5216 u22 22) u114 114)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z7787,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,Z1898,Z3501,(R (R Z5517 u29 29) u32 32)⟩,⟨Z891,(R u57 Z2089 57),Z3868,(R (R Z5705 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6382 u18 18),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1212,(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R (R (R Z4979 u14 14) u32 32) u100 100)⟩,⟨⟨(R u71 Z333 71),(R Z6861 u52 52),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u1 Z1672 1),(R u121 Z2951 121),(R (R Z5275 u22 22) u124 124)⟩,⟨(R Z699 u94 94),Z1937,Z3675,(R (R Z5594 u32 32) u100 100)⟩,⟨Z958,(R Z2188 u110 110),(R (R Z4204 u22 22) u32 32),(R Z5772 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6582,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1232,(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z5093 u107 107)⟩,⟨⟨(R u71 Z368 71),(R Z7153 u10 10),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1743,(R u127 (R u121 Z3055 121) 127),(R Z5436 u32 32)⟩,⟨(R u71 Z749 71),(R u7 Z1990 7),Z3758,(R (R (R Z5619 u32 32) u107 107) u114 114)⟩,⟨Z1012,Z2259,(R Z4362 u124 124),(R Z5850 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6690,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R Z1391 u92 92),(R u127 (R u119 Z2856 119) 127),(R (R Z5132 u100 100) u114 114)⟩,⟨⟨(R Z491 u90 90),(R (R Z7544 u18 18) u52 52),(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1817 u107 107),Z3352,(R Z5477 u107 107)⟩,⟨Z798,Z2052,Z3823,(R (R Z5645 u32 32) u124 124)⟩,⟨Z1103,(R u127 Z2430 127),(R Z4554 u107 107),(R Z6022 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6226 u52 52),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u119 (R u71 Z1165 71) 119),(R u57 Z2509 57),(R (R Z4930 u14 14) u22 22)⟩,⟨⟨(R u71 Z320 71),Z6814,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u127 Z1594 127),(R u119 Z2910 119),(R (R (R Z5233 u22 22) u29 29) u124 124)⟩,⟨⟨Z599,Z7799,Z599,Z599⟩,Z1903,Z3547,(R (R Z5570 u29 29) u124 124)⟩,⟨(R Z913 u114 114),(R u121 Z2119 121),(R (R Z4070 u14 14) u32 32),(R Z5732 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6414,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1219,(R u119 Z2646 119),(R (R (R Z4985 u14 14) u32 32) u114 114)⟩,⟨⟨(R u7 Z338 7),Z6869,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1695 65),(R u121 Z2957 121),(R (R Z5296 u22 22) u124 124)⟩,⟨(R (R Z704 u94 94) u110 110),Z1953,Z3707,(R (R Z5599 u32 32) u107 107)⟩,⟨Z969,Z2210,(R Z4318 u32 32),(R Z5786 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6618,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1277 121),(R u119 Z2757 119),(R (R Z5113 u29 29) u124 124)⟩,⟨⟨(R u65 Z415 65),(R Z7263 u52 52),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1761 u100 100) u114 114),(R u126 Z3204 126),(R Z5440 u32 32)⟩,⟨(R (R (R Z781 u12 12) u14 14) u32 32),(R u119 (R u71 Z2013 71) 119),Z3775,(R (R (R Z5623 u32 32) u107 107) u124 124)⟩,⟨(R Z1020 u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z4424 u32 32) u100 100),Z5954⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),Z6725,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,(R u28 (R u26 Z1398 26) 28),(R u127 (R u119 Z2860 119) 127),(R Z5146 u124 124)⟩,⟨⟨(R Z545 u107 107),(R Z7603 u52 52),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1823,Z3373,(R Z5486 u124 124)⟩,⟨(R u76 Z802 76),Z2064,Z3829,(R (R Z5663 u100 100) u107 107)⟩,⟨Z1112,(R u127 Z2441 127),(R (R Z4614 u107 107) u124 124),Z6074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6330,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1172 71),(R u121 Z2547 121),(R (R Z4952 u14 14) u29 29)⟩,⟨⟨(R u71 Z325 71),Z6834,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1600,Z2920,(R (R Z5242 u22 22) u32 32)⟩,⟨⟨Z635,(R Z7813 u52 52),Z635,Z635⟩,Z1919,Z3613,(R (R Z5584 u29 29) u124 124)⟩,⟨Z938,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R Z4115 u14 14) u124 124),(R Z5748 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6442 u52 52),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1223,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z5000 u14 14) u100 100) u124 124)⟩,⟨⟨(R u7 Z342 7),(R Z6955 u18 18),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1703 65),(R (R u121 Z2964 121) u125 125),(R Z5424 u29 29)⟩,⟨(R u7 Z723 7),Z1963,Z3713,(R (R Z5608 u32 32) u107 107)⟩,⟨(R u28 Z978 28),Z2244,(R Z4334 u107 107),(R (R (R Z5805 u107 107) u114 114) u124 124)⟩⟩,⟨⟨⟨Z164,Z6638,Z164,Z164⟩,Z1341,(R u126 Z2806 126),(R (R Z5118 u32 32) u107 107)⟩,⟨⟨(R u65 Z430 65),Z7463,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1765,(R u127 Z3256 127),(R Z5450 u100 100)⟩,⟨Z787,(R u71 Z2021 71),Z3782,(R (R Z5632 u32 32) u114 114)⟩,⟨Z1050,Z2336,(R (R Z4436 u32 32) u107 107),Z5978⟩⟩,⟨⟨⟨Z288,(R Z6741 u10 10),Z288,Z288⟩,(R (R Z1495 u94 94) u125 125),(R u127 (R u119 Z2865 119) 127),(R Z5170 u124 124)⟩,⟨⟨(R u76 Z577 76),Z7615,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1831,Z3390,(R Z5501 u124 124)⟩,⟨(R u65 Z840 65),Z2076,Z3840,(R (R (R Z5674 u100 100) u107 107) u114 114)⟩,⟨(R Z1123 u94 94),Z2459,(R Z4682 u114 114),(R (R Z6114 u10 10) u18 18)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6162 u10 10) u52 52),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1132 7),Z2485,(R (R Z4907 u14 14) u29 29)⟩,⟨⟨Z293,Z6789,Z293,Z293⟩,Z1580,Z2878,(R Z5190 u124 124)⟩,⟨⟨(R u76 Z587 76),Z7713,(R u76 Z587 76),(R u76 Z587 76)⟩,Z1871,Z3472,(R (R Z5511 u29 29) u32 32)⟩,⟨(R u65 Z854 65),(R Z2081 u100 100),Z3862,(R (R (R Z5696 u100 100) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6358 u18 18),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1207 u32 32),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4960 u14 14) u114 114)⟩,⟨⟨(R u71 Z330 71),Z6857,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1656 u94 94) u128 128),(R u57 Z2945 57),(R Z5258 u22 22)⟩,⟨⟨Z649,(R Z7846 u52 52),Z649,Z649⟩,Z1925,Z3658,(R (R Z5591 u32 32) u100 100)⟩,⟨Z947,(R Z2183 u110 110),(R Z4154 u107 107),(R (R Z5759 u107 107) u124 124)⟩⟩,⟨⟨⟨Z87,(R Z6526 u52 52),Z87,Z87⟩,Z1228,Z2719,(R Z5089 u32 32)⟩,⟨⟨(R u71 Z364 71),(R Z7032 u52 52),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1724,(R u57 Z3022 57),(R Z5433 u32 32)⟩,⟨(R u71 Z745 71),(R Z1976 u110 110),Z3737,(R Z5614 u32 32)⟩,⟨Z1003,Z2253,Z4354,(R Z5835 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6674,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1388 u92 92),(R Z2821 u114 114),(R (R Z5125 u32 32) u124 124)⟩,⟨⟨(R u76 Z479 76),(R Z7490 u18 18),(R u76 Z479 76),(R u76 Z479 76)⟩,(R Z1814 u100 100),Z3335,(R Z5471 u124 124)⟩,⟨(R u76 Z795 76),Z2042,Z3803,(R (R Z5640 u32 32) u114 114)⟩,⟨Z1070,Z2401,(R (R Z4464 u32 32) u124 124),Z6010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6206,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1158 71),(R (R Z2503 u110 110) u128 128),(R (R (R Z4924 u14 14) u22 22) u32 32)⟩,⟨⟨(R u7 Z317 7),(R (R Z6804 u18 18) u52 52),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u127 Z1589 127),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5220 u22 22) u124 124)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z7792 u52 52),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,Z1899,Z3503,(R (R (R Z5519 u29 29) u32 32) u124 124)⟩,⟨Z902,(R u57 Z2095 57),Z3875,(R Z5715 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6386 u18 18),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1213,Z2613,(R (R Z4980 u14 14) u32 32)⟩,⟨⟨(R u7 Z335 7),Z6864,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1689 65),(R u121 Z2952 121),(R (R (R Z5279 u22 22) u107 107) u114 114)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z1945 u46 46) u54 54),Z3689,(R (R Z5595 u32 32) u100 100)⟩,⟨Z964,Z2194,(R Z4214 u22 22),(R (R Z5777 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6602,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1233,(R (R Z2744 u54 54) u61 61),Z5095⟩,⟨⟨(R u71 Z369 71),Z7223,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1756,(R u127 (R u121 Z3057 121) 127),(R (R Z5437 u32 32) u114 114)⟩,⟨(R u71 Z751 71),(R u71 Z2007 71),Z3760,(R (R Z5620 u32 32) u107 107)⟩,⟨Z1015,(R u76 Z2281 76),(R (R Z4370 u29 29) u32 32),(R (R Z5855 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6694 u52 52),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1392 u92 92),(R u119 Z2857 119),(R (R Z5136 u100 100) u124 124)⟩,⟨⟨(R Z514 u12 12),(R (R Z7550 u18 18) u52 52),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1819,Z3353,(R (R Z5479 u107 107) u124 124)⟩,⟨Z799,Z2053,Z3826,(R (R Z5648 u32 32) u124 124)⟩,⟨Z1105,Z2431,Z4562,(R Z6046 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6294 u18 18),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1167 71),(R u57 Z2512 57),(R (R (R Z4931 u14 14) u22 22) u114 114)⟩,⟨⟨(R u71 Z321 71),(R Z6816 u52 52),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u127 Z1595 127),(R u119 Z2911 119),(R (R (R Z5235 u22 22) u32 32) u100 100)⟩,⟨⟨Z628,(R Z7801 u52 52),Z628,Z628⟩,Z1905,Z3548,(R (R (R Z5575 u29 29) u114 114) u124 124)⟩,⟨(R (R Z914 u90 90) u114 114),(R u121 Z2126 121),(R (R Z4076 u14 14) u100 100),(R Z5736 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6418,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1220,(R u119 Z2658 119),(R (R Z4986 u14 14) u32 32)⟩,⟨⟨(R u7 Z339 7),Z6874,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1698 65),(R u121 Z2961 121),(R (R Z5298 u22 22) u114 114)⟩,⟨Z705,Z1954,Z3708,(R (R Z5602 u32 32) u114 114)⟩,⟨Z970,Z2213,(R Z4319 u32 32),(R (R Z5794 u107 107) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z6622 u52 52),Z141,Z141⟩,(R u121 Z1279 121),(R u119 Z2761 119),(R (R Z5115 u32 32) u100 100)⟩,⟨⟨(R u65 Z418 65),Z7275,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1762 u100 100) u114 114),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z5441 u32 32) u124 124)⟩,⟨(R (R Z783 u12 12) u32 32),(R u71 Z2016 71),Z3776,(R (R Z5626 u32 32) u114 114)⟩,⟨(R Z1021 u92 92),(R (R Z2319 u46 46) u61 61),(R Z4428 u32 32),(R Z5958 u10 10)⟩⟩,⟨⟨⟨(R Z270 u22 22),Z6726,(R Z270 u22 22),(R Z270 u22 22)⟩,(R u28 Z1403 28),(R u127 (R u119 Z2862 119) 127),(R Z5151 u114 114)⟩,⟨⟨(R u76 Z573 76),Z7607,(R u76 Z573 76),(R u76 Z573 76)⟩,Z1825,Z3375,(R Z5492 u124 124)⟩,⟨(R u76 Z803 76),Z2070,Z3830,(R Z5665 u100 100)⟩,⟨Z1114,(R u127 Z2443 127),(R Z4626 u114 114),Z6086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6334,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u119 (R u71 Z1174 71) 119),(R u121 Z2548 121),(R (R Z4953 u14 14) u32 32)⟩,⟨⟨(R u71 Z326 71),Z6835,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1640,Z2923,(R (R (R Z5245 u22 22) u32 32) u124 124)⟩,⟨⟨Z641,Z7823,Z641,Z641⟩,Z1920,Z3642,(R (R Z5587 u32 32) u100 100)⟩,⟨Z940,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R Z4116 u14 14) u124 124),(R Z5750 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6502,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1224,(R (R Z2714 u114 114) u124 124),(R (R Z5034 u14 14) u124 124)⟩,⟨⟨(R u7 Z344 7),Z6987,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1704 65),(R u126 (R u121 Z2997 121) 126),(R Z5428 u29 29)⟩,⟨(R u71 Z733 71),Z1969,Z3716,(R Z5610 u32 32)⟩,⟨(R u28 Z987 28),Z2245,Z4338,(R Z5807 u107 107)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z6642,(R Z166 u12 12),(R Z166 u12 12)⟩,(R u28 Z1346 28),(R u126 Z2807 126),(R Z5120 u32 32)⟩,⟨⟨(R u65 Z431 65),Z7464,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1773,(R u127 (R u119 Z3257 119) 127),(R (R Z5452 u100 100) u124 124)⟩,⟨Z788,(R u119 (R u71 Z2022 71) 119),Z3784,(R Z5635 u32 32)⟩,⟨Z1051,(R (R Z2342 u110 110) u125 125),(R Z4442 u32 32),Z5986⟩⟩,⟨⟨⟨Z289,(R Z6743 u10 10),Z289,Z289⟩,(R (R Z1496 u94 94) u125 125),(R u127 (R u119 Z2866 119) 127),(R Z5176 u124 124)⟩,⟨⟨(R u76 Z579 76),Z7623,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1833,Z3422,(R Z5504 u124 124)⟩,⟨(R u65 Z843 65),(R Z2077 u100 100),Z3854,(R (R (R Z5678 u100 100) u107 107) u124 124)⟩,⟨(R Z1124 u94 94),Z2463,(R (R Z4686 u114 114) u124 124),(R Z6138 u10 10)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6182,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1135 7),Z2487,(R (R Z4919 u14 14) u124 124)⟩,⟨⟨Z295,(R Z6793 u18 18),Z295,Z295⟩,(R u127 Z1583 127),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R Z5208 u22 22) u29 29)⟩,⟨⟨(R u76 Z590 76),Z7723,(R u76 Z590 76),(R u76 Z590 76)⟩,Z1879,Z3498,(R (R Z5514 u29 29) u32 32)⟩,⟨(R u65 Z856 65),(R Z2082 u100 100),Z3863,(R Z5698 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6370 u18 18),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1209,(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R Z4966 u14 14) u29 29) u32 32)⟩,⟨⟨(R u71 Z331 71),Z6858,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z5266 u22 22) u124 124)⟩,⟨Z651,Z1928,Z3670,(R (R (R Z5592 u32 32) u100 100) u114 114)⟩,⟨Z948,(R Z2185 u110 110),(R Z4182 u124 124),(R Z5766 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1229,(R (R (R Z2740 u54 54) u55 55) u61 61),Z5091⟩,⟨⟨(R u71 Z366 71),(R Z7145 u10 10),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1726,(R u57 Z3032 57),(R (R Z5434 u32 32) u107 107)⟩,⟨(R u71 Z746 71),(R u7 Z1981 7),Z3738,(R (R Z5615 u32 32) u124 124)⟩,⟨Z1008,Z2254,Z4356,(R (R Z5841 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6678,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1389 u92 92),(R u119 Z2852 119),(R Z5127 u100 100)⟩,⟨⟨(R u76 Z481 76),(R (R Z7499 u18 18) u52 52),(R u76 Z481 76),(R u76 Z481 76)⟩,(R (R Z1815 u100 100) u107 107),Z3337,(R (R Z5475 u107 107) u114 114)⟩,⟨(R u76 Z796 76),Z2044,Z3805,(R (R (R Z5641 u32 32) u114 114) u124 124)⟩,⟨Z1072,Z2402,(R (R Z4478 u100 100) u107 107),Z6014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6214,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1161 71),(R (R Z2504 u110 110) u128 128),(R (R (R Z4925 u14 14) u22 22) u100 100)⟩,⟨⟨(R u71 Z318 71),Z6810,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1591,(R u119 Z2907 119),(R (R (R Z5222 u22 22) u29 29) u32 32)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z7797,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,Z1900,Z3505,(R (R (R Z5530 u29 29) u100 100) u124 124)⟩,⟨(R Z911 u90 90),(R u121 Z2115 121),Z3881,(R (R Z5719 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6394 u18 18) u52 52),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1215,(R (R Z2634 u52 52) u55 55),(R (R Z4981 u14 14) u32 32)⟩,⟨⟨(R u7 Z336 7),Z6865,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u65 Z1692 65),(R u121 Z2953 121),(R (R (R Z5283 u22 22) u107 107) u124 124)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z1950 u46 46) u54 54),Z3691,(R (R (R Z5596 u32 32) u100 100) u124 124)⟩,⟨Z966,Z2196,(R (R Z4246 u22 22) u124 124),Z5779⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6610,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1274 121),(R u119 Z2748 119),(R Z5096 u114 114)⟩,⟨⟨(R u71 Z370 71),(R Z7225 u52 52),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1759 u100 100) u114 114),(R u121 Z3059 121),(R Z5438 u32 32)⟩,⟨Z758,(R u71 Z2010 71),Z3762,(R (R Z5621 u32 32) u107 107)⟩,⟨(R Z1017 u92 92),(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R Z4415 u29 29) u124 124),(R (R Z5858 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6702 u52 52),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1393,(R u119 Z2858 119),Z5138⟩,⟨⟨(R u76 Z522 76),(R Z7586 u52 52),(R u76 Z522 76),(R u76 Z522 76)⟩,Z1820,Z3355,(R Z5482 u114 114)⟩,⟨Z800,Z2054,Z3827,(R (R Z5650 u32 32) u124 124)⟩,⟨Z1106,(R u127 Z2435 127),(R Z4582 u124 124),Z6050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6318,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1169 71),(R u57 Z2518 57),(R (R Z4934 u14 14) u22 22)⟩,⟨⟨(R u71 Z322 71),Z6831,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u127 Z1597 127),(R u119 Z2914 119),(R (R Z5237 u22 22) u32 32)⟩,⟨⟨Z629,Z7808,Z629,Z629⟩,Z1908,Z3550,(R (R Z5579 u29 29) u124 124)⟩,⟨(R (R Z915 u90 90) u114 114),(R u121 Z2128 121),(R (R Z4100 u14 14) u114 114),(R (R Z5741 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6422,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1221,Z2663,(R (R Z4987 u14 14) u32 32)⟩,⟨⟨(R u7 Z340 7),(R Z6876 u52 52),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1700 65),(R u121 Z2962 121),(R (R Z5305 u22 22) u124 124)⟩,⟨(R u7 Z713 7),Z1956,Z3710,(R Z5603 u32 32)⟩,⟨(R u28 Z975 28),Z2242,(R Z4322 u100 100),(R (R Z5796 u107 107) u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z6630,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u121 Z1280 121),(R Z2770 u125 125),(R Z5116 u32 32)⟩,⟨⟨(R u65 Z422 65),(R Z7288 u52 52),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1763 u114 114),(R u127 (R u119 Z3254 119) 127),(R Z5444 u100 100)⟩,⟨(R (R (R Z784 u12 12) u14 14) u32 32),(R u71 Z2018 71),Z3778,(R Z5627 u32 32)⟩,⟨(R Z1022 u92 92),(R (R Z2320 u46 46) u61 61),(R Z4430 u32 32),Z5962⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),Z6727,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,(R u28 (R u26 Z1409 26) 28),(R u119 Z2863 119),(R Z5155 u124 124)⟩,⟨⟨(R u76 Z574 76),Z7608,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1827,Z3380,(R Z5495 u114 114)⟩,⟨Z804,Z2071,Z3833,(R (R Z5670 u100 100) u124 124)⟩,⟨Z1118,(R Z2449 u107 107),(R Z4642 u124 124),(R Z6094 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6338,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u119 (R u71 Z1175 71) 119),(R u121 Z2550 121),(R (R Z4954 u14 14) u100 100)⟩,⟨⟨(R u71 Z327 71),(R Z6837 u52 52),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1653 u92 92) u94 94),(R Z2930 u128 128),(R (R Z5248 u22 22) u100 100)⟩,⟨⟨Z644,(R Z7825 u52 52),Z644,Z644⟩,Z1921,Z3645,(R (R Z5588 u32 32) u100 100)⟩,⟨Z941,Z2164,Z4130,(R Z5754 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6506,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1225,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z5045 u14 14) u114 114) u124 124)⟩,⟨⟨(R u71 Z361 71),Z7012,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1706,Z3018,(R (R Z5429 u29 29) u124 124)⟩,⟨(R u71 Z739 71),(R Z1971 u110 110),Z3722,(R (R Z5611 u32 32) u114 114)⟩,⟨Z999,Z2247,Z4342,(R (R Z5812 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z6646 u52 52),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u28 Z1347 28),(R u126 Z2812 126),(R (R Z5121 u32 32) u114 114)⟩,⟨⟨(R u76 Z467 76),(R Z7466 u52 52),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1788,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z5460⟩,⟨(R u76 Z790 76),(R u119 (R u71 Z2023 71) 119),Z3786,(R (R Z5636 u32 32) u124 124)⟩,⟨Z1054,(R (R Z2344 u110 110) u125 125),(R (R Z4448 u32 32) u114 114),Z5998⟩⟩,⟨⟨⟨Z290,Z6785,Z290,Z290⟩,(R (R Z1497 u94 94) u125 125),(R u127 (R u119 Z2868 119) 127),(R (R Z5181 u114 114) u124 124)⟩,⟨⟨(R u76 Z581 76),Z7705,(R u76 Z581 76),(R u76 Z581 76)⟩,Z1836,Z3428,(R Z5506 u124 124)⟩,⟨(R u65 Z845 65),(R Z2078 u100 100),Z3859,(R (R Z5685 u100 100) u124 124)⟩,⟨(R Z1126 u94 94),Z2472,(R (R Z4688 u114 114) u124 124),(R Z6142 u10 10)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6198,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1137 7),Z2498,(R (R Z4922 u14 14) u22 22)⟩,⟨⟨Z296,(R Z6795 u18 18),Z296,Z296⟩,(R u127 Z1586 127),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R Z5209 u22 22) u32 32)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z7772,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,Z1894,Z3500,(R (R (R Z5515 u29 29) u32 32) u114 114)⟩,⟨Z859,(R u57 Z2086 57),Z3866,(R (R Z5703 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6374 u18 18),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1210,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z4967 u14 14) u29 29) u100 100)⟩,⟨⟨(R u71 Z332 71),Z6859,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u1 Z1663 1),(R u121 Z2949 121),(R Z5270 u22 22)⟩,⟨Z680,Z1931,Z3674,(R (R Z5593 u32 32) u100 100)⟩,⟨Z952,(R Z2187 u110 110),(R (R Z4200 u22 22) u29 29),Z5770⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6574,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1231,(R (R (R Z2741 u54 54) u55 55) u61 61),Z5092⟩,⟨⟨(R u71 Z367 71),(R Z7147 u10 10),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1729,(R u57 Z3034 57),(R Z5435 u32 32)⟩,⟨(R u71 Z748 71),(R u7 Z1984 7),Z3756,(R (R Z5618 u32 32) u107 107)⟩,⟨Z1009,Z2256,Z4358,(R Z5848 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6682 u52 52),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R Z1390 u92 92),(R u127 (R u119 Z2853 119) 127),(R Z5128 u100 100)⟩,⟨⟨Z484,(R (R Z7520 u18 18) u52 52),Z484,Z484⟩,(R (R Z1816 u100 100) u107 107),Z3351,(R Z5476 u107 107)⟩,⟨(R u76 Z797 76),Z2047,Z3806,(R Z5643 u32 32)⟩,⟨Z1075,Z2429,(R (R Z4506 u100 100) u124 124),Z6018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6218,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1163 71),(R (R Z2506 u110 110) u128 128),(R (R Z4927 u14 14) u22 22)⟩,⟨⟨(R u71 Z319 71),Z6813,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u127 Z1592 127),(R u119 Z2908 119),(R (R (R Z5229 u22 22) u29 29) u114 114)⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z7798,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,Z1902,Z3545,(R (R Z5540 u29 29) u124 124)⟩,⟨(R (R Z912 u90 90) u114 114),(R u121 Z2117 121),(R (R Z4056 u14 14) u22 22),(R (R Z5723 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6402,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1217,(R u119 Z2645 119),(R (R (R Z4982 u14 14) u32 32) u107 107)⟩,⟨⟨(R u7 Z337 7),(R Z6867 u52 52),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1694 65),(R u121 Z2956 121),(R (R Z5290 u22 22) u124 124)⟩,⟨(R (R Z703 u94 94) u110 110),Z1951,Z3696,(R Z5598 u32 32)⟩,⟨Z968,Z2207,(R Z4316 u29 29),(R Z5784 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6614,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1276 121),Z2755,Z5099⟩,⟨⟨Z386,Z7261,Z386,Z386⟩,(R Z1760 u100 100),(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5439 u32 32)⟩,⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R u71 Z2012 71),Z3763,(R (R Z5622 u32 32) u107 107)⟩,⟨(R Z1018 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z4416 u29 29) u124 124),(R (R Z5860 u114 114) u124 124)⟩⟩,⟨⟨⟨Z247,Z6723,Z247,Z247⟩,(R u28 (R u26 Z1396 26) 28),(R u127 (R u119 Z2859 119) 127),(R Z5142 u114 114)⟩,⟨⟨(R u76 Z525 76),Z7601,(R u76 Z525 76),(R u76 Z525 76)⟩,Z1822,Z3357,Z5484⟩,⟨(R u76 Z801 76),Z2058,Z3828,(R (R Z5661 u100 100) u124 124)⟩,⟨Z1108,(R u127 Z2437 127),(R Z4594 u107 107),Z6058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6322,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u119 (R u71 Z1171 71) 119),(R u121 Z2544 121),(R (R (R Z4935 u14 14) u22 22) u124 124)⟩,⟨⟨(R u71 Z324 71),Z6832,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u127 Z1598 127),Z2917,(R (R (R Z5241 u22 22) u32 32) u114 114)⟩,⟨⟨Z632,(R Z7810 u52 52),Z632,Z632⟩,Z1911,Z3610,(R (R Z5582 u29 29) u124 124)⟩,⟨(R (R Z916 u90 90) u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z4114 u14 14) u124 124),Z5743⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6434,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1222,Z2699,(R (R (R Z4989 u14 14) u32 32) u124 124)⟩,⟨⟨(R u7 Z341 7),(R Z6879 u52 52),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u65 Z1701 65),(R u121 Z2963 121),(R (R Z5419 u29 29) u100 100)⟩,⟨(R u7 Z714 7),Z1957,Z3712,(R (R Z5606 u32 32) u124 124)⟩,⟨Z976,Z2243,Z4330,(R (R Z5800 u107 107) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6634,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1282 u90 90),(R u126 Z2800 126),(R Z5117 u32 32)⟩,⟨⟨(R u65 Z424 65),Z7461,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1764 u100 100) u114 114),(R u127 (R u119 Z3255 119) 127),(R Z5447 u100 100)⟩,⟨(R u76 Z785 76),(R u119 (R u71 Z2019 71) 119),Z3780,(R (R Z5630 u32 32) u124 124)⟩,⟨Z1023,Z2334,(R (R Z4434 u32 32) u107 107),(R Z5974 u18 18)⟩⟩,⟨⟨⟨Z287,(R Z6740 u10 10),Z287,Z287⟩,Z1487,(R u119 Z2864 119),(R (R Z5163 u107 107) u124 124)⟩,⟨⟨(R u76 Z576 76),Z7614,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1829,Z3382,(R (R Z5497 u114 114) u124 124)⟩,⟨Z811,Z2072,Z3837,(R (R Z5673 u100 100) u107 107)⟩,⟨Z1121,Z2454,(R Z4666 u124 124),(R Z6110 u10 10)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6342 u52 52),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1182,(R u121 Z2551 121),(R Z4955 u14 14)⟩,⟨⟨(R u71 Z328 71),Z6852,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u57 Z2939 57),(R (R Z5251 u22 22) u100 100)⟩,⟨⟨Z646,(R Z7828 u52 52),Z646,Z646⟩,Z1923,Z3649,(R (R (R Z5589 u32 32) u100 100) u107 107)⟩,⟨Z942,Z2171,(R Z4140 u32 32),(R (R Z5755 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6514,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1226,(R (R Z2717 u100 100) u124 124),(R (R Z5052 u14 14) u124 124)⟩,⟨⟨(R u71 Z362 71),(R Z7014 u52 52),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1712,(R u57 Z3020 57),(R (R Z5431 u32 32) u100 100)⟩,⟨(R u71 Z740 71),(R Z1974 u110 110),Z3733,(R Z5612 u32 32)⟩,⟨Z1000,Z2248,(R Z4347 u114 114),(R (R Z5814 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z6654,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u28 Z1349 28),(R u126 Z2813 126),(R Z5122 u32 32)⟩,⟨⟨(R u76 Z470 76),Z7469,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1803,Z3318,Z5466⟩,⟨(R u76 Z791 76),Z2030,Z3789,(R (R Z5638 u32 32) u114 114)⟩,⟨Z1058,(R (R Z2345 u110 110) u125 125),(R (R Z4462 u32 32) u124 124),Z6002⟩⟩,⟨⟨⟨Z291,Z6786,Z291,Z291⟩,(R (R Z1498 u94 94) u125 125),(R u127 (R u119 Z2869 119) 127),(R Z5185 u124 124)⟩,⟨⟨(R u76 Z583 76),Z7707,(R u76 Z583 76),(R u76 Z583 76)⟩,(R Z1839 u52 52),Z3470,(R (R (R Z5509 u29 29) u32 32) u100 100)⟩,⟨(R u65 Z847 65),(R Z2079 u100 100),Z3860,(R Z5689 u100 100)⟩,⟨(R Z1127 u94 94),(R (R Z2475 u46 46) u64 64),(R Z4702 u124 124),(R Z6150 u10 10)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15650 ok15650)
