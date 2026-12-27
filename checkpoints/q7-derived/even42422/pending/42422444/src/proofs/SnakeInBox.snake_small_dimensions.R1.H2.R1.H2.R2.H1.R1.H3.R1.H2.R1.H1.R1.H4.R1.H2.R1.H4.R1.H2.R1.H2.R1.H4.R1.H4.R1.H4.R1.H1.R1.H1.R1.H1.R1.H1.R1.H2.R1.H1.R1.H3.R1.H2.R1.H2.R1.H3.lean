import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s37413 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408201) (lf 8560181039900245147660) (lf 90117)) (node (lf 123708011454623) (lf 1035940071326973963) (lf 118761215950928) (lf 123708011454623)) (node (lf 56630151028807) (lf 1008900881645305900) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074085041039229124) (lf 1103486372377247766) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1155211) (lf 3408241) (lf 7305604289999667413014) (lf 1155211)) (node (lf 1400875) (lf 8264916049926136627228) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 9150449853951027707962) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1957999) (lf 1103509465611436106) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 112155286634507) (lf 7674593216869081333786) (lf 5570207763)) (node (lf 1532083) (lf 981879282806915112) (lf 1532083) (lf 1532083)) (node (lf 1008921229322158224) (lf 918844280784126024) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007261) (lf 855771894291628040) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236565) (lf 136347495333899) (lf 7305766427282834440228) (lf 18143888236565)) (node (lf 12953575583) (lf 1117012562409111592) (lf 12953575583) (lf 12953575583)) (node (lf 12913153249393488019486) (lf 1035953265466703958) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326235) (lf 127557845188616) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597573) (lf 3244369) (lf 8559964871516177481748) (lf 1597573)) (node (lf 2886000675) (lf 119852807929867) (lf 999917877686157380) (lf 2886000675)) (node (lf 57729259987013) (lf 981890277923356724) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777095) (lf 1103509462792863776) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552966797) (lf 3187075) (lf 972867689532129302) (lf 112711552966797)) (node (lf 3020251149) (lf 7527136358968959959068) (lf 3020251149) (lf 3020251149)) (node (lf 121509793800333) (lf 1116994970223018042) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007735) (lf 747674506507681800) (lf 1007735) (lf 1007735))) (node (node (lf 10182836931262867980292) (lf 126450682626059) (lf 6125057710773940551712) (lf 10182836931262867980292)) (node (lf 12013854871) (lf 7113965608) (lf 12013854871) (lf 12013854871)) (node (lf 1531287650685190164) (lf 109958277021768) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17249018081) (lf 765703198936973320) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521223348365) (lf 102261695397899) (lf 999900283486847014) (lf 88521223348365)) (node (lf 9445602264933595545760) (lf 981879282806980652) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025212065) (lf 16443179131) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227943) (lf 8781316788803793485836) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 7305658332095684329492) (lf 1409392645)) (node (lf 55528894341157) (lf 1035951068658057312) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035271) (lf 112155958018100) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274569) (lf 1103490771497566246) (lf 7047274569) (lf 7047274569))) (node (node (lf 1302673) (lf 126452897726475) (lf 936849887629803542) (lf 1302673)) (node (lf 1062952877763625100) (lf 918820091662532636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375989319) (lf 7527172407557188288576) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 882786895388639240) (lf 1728691) (lf 1728691))) (node (node (lf 12416458903) (lf 1008900883591462956) (lf 936849888300892192) (lf 12416458903)) (node (lf 11585104751532957843482) (lf 1116998268757737512) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909840411) (lf 1026932871938080844) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 104465953177608) (lf 3514795) (lf 3514795))) (node (node (lf 6375612447) (lf 1026926277217255488) (lf 8191291208715307974694) (lf 6375612447)) (node (lf 14161633475) (lf 864785692092792876) (lf 14161633475) (lf 14161633475)) (node (lf 9445746397716005126304) (lf 134704133701640) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375413) (lf 7674566187574735667212) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3391845) (lf 972886381095862292) (lf 319495)) (node (lf 10847144907794660253702) (lf 774704900767809564) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291233317385855918090) (lf 1026940568519524404) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1117020816129425608) (lf 1103496270666399806) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 139277) (lf 981870486713761803) (lf 8191291199919214952470) (lf 139277)) (node (lf 16040452263) (lf 981870487788011548) (lf 16040452263) (lf 16040452263)) (node (lf 6510223437) (lf 105560230494272) (lf 6510223437) (lf 6510223437)) (node (lf 206716307144808) (lf 936831191234035720) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 85232590831888008332066826) (lf 9060384820) (lf 999917875270238240) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 1117004865827602472) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253801626) (lf 1008926169741606996) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293455) (lf 118760409694216) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 1008916276754251848) (lf 936853188446388286) (lf 14966841503)) (node (lf 125907571876035) (lf 94563772039212) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 1103486371706159116) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3195211) (lf 8560226075896518934540) (lf 548871)) (node (lf 106113677893777) (lf 119852807913483) (lf 127557845844072) (lf 106113677893777)) (node (lf 98531217821732469624815622) (lf 1116987273641803820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 1103509462121775126) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155085) (lf 3391859) (lf 6125039690877872898070) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 9150359765465805717532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 8412616119798322495546) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076833839) (lf 134705074339934) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013707411) (lf 9328820264) (lf 7453250302382673575962) (lf 12013707411)) (node (lf 12550824083) (lf 94565113888808) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 8412634141893413404744) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 936836688792256520) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305635348) (lf 864793392365174842) (lf 972886382169604132) (lf 1279039888305635348)) (node (lf 12819325103) (lf 1117015860944044072) (lf 12819325103) (lf 12819325103)) (node (lf 15101321375) (lf 136347495776342) (lf 15101321375) (lf 15101321375)) (node (lf 3473693) (lf 6051198665889813790732) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204363) (lf 3391829) (lf 8191048004439824875540) (lf 1204363)) (node (lf 15235063971) (lf 126453166162006) (lf 972891882009526342) (lf 15235063971)) (node (lf 57729259986953) (lf 105560230330420) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526567) (lf 1103489671851704356) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 7231871356900223533078) (lf 7527046286980976582794)) (node (lf 103915460059301) (lf 8265006121918684200988) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 8265123232001670463546) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007715) (lf 891789696731021320) (lf 1007715) (lf 1007715))) (node (node (lf 85771907383428) (lf 9329000488) (lf 7674584212968361459744) (lf 85771907383428)) (node (lf 101167016493206) (lf 981886979388424232) (lf 101167016493206) (lf 101167016493206)) (node (lf 52232641372183) (lf 9150566955237920948296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 891803990382395400) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 1116994971498381370) (lf 972881984257245222) (lf 121506840682637)) (node (lf 1597507) (lf 94565113954348) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 82471224000520) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162411) (lf 7305586270103599759372) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3277151) (lf 8560036929110215540756) (lf 4630683653)) (node (lf 125905692565637) (lf 123154631311456) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906181) (lf 5772050484) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258185) (lf 1103509463195516966) (lf 7047258185) (lf 7047258185))) (node (node (lf 1433739) (lf 774704906874748956) (lf 7674701301061115166742) (lf 1433739)) (node (lf 516143) (lf 85767679016988) (lf 516143) (lf 516143)) (node (lf 14027448519) (lf 8265042170506912530496) (lf 14027448519) (lf 14027448519)) (node (lf 958565) (lf 118757188075528) (lf 958565) (lf 958565))) (node (node (lf 14563942549) (lf 1035922479140667403) (lf 7305793446681575456800) (lf 14563942549)) (node (lf 105015911276715) (lf 981894675969933352) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696388194831515674) (lf 8265123241897275113548) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260681) (lf 114361557975048) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 105562176831552) (lf 8560289140584953397286) (lf 4228112407)) (node (lf 46734412128323) (lf 8486367059599694495788) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913040483) (lf 134706147213320) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 828752500785184780) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1630343) (lf 3539301) (lf 8191264177221939052564) (lf 1630343)) (node (lf 15503581351) (lf 900805692213231644) (lf 15503581351) (lf 15503581351)) (node (lf 8043708269824413548682) (lf 123152416636980) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355080093896) (lf 936856482887630916) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5435957257) (lf 85769020735499) (lf 1044953870872936470) (lf 5435957257)) (node (lf 385065) (lf 8486529180390187106332) (lf 385065) (lf 385065)) (node (lf 101553310987325458780586000) (lf 1026926274868330560) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058410180968632) (lf 720660604922314760) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 102814874558611) (lf 5771788299) (lf 7674593222366639472676) (lf 102814874558611)) (node (lf 1564735) (lf 125351037141032) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 123152416637012) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 936857579513495560) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293661) (lf 1026930675532202056) (lf 118760410644548) (lf 53330676293661)) (node (lf 125907571875973) (lf 1116987273641623596) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604255219359170628) (lf 1103512759985618956) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3522881) (lf 909828289194442764) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3375437) (lf 5903633724897170210836) (lf 286739)) (node (lf 15101075617) (lf 125353386082388) (lf 7674737355146901635140) (lf 15101075617)) (node (lf 127007486173379) (lf 981886979388424244) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 1103490770692259866) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 7674566193072293806102) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 1116978477548339228) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 8265060181606887161914) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944145) (lf 134706148081774) (lf 7449944145) (lf 7449944145))) (node (node (lf 14161207443) (lf 119856096297000) (lf 936849887898239002) (lf 14161207443)) (node (lf 1387172460461588500) (lf 109955995041832) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6107586579) (lf 981894675970031688) (lf 6107586579) (lf 6107586579)) (node (lf 16040845503) (lf 1071944679626637320) (lf 16040845503) (lf 16040845503))) (node (node (lf 88521223397525) (lf 102263641767994) (lf 999917875538673700) (lf 88521223397525)) (node (lf 1581121) (lf 1117019159478976552) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1026940568922259546) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 7010429357724455305228) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3539285) (lf 8191075026037589147668) (lf 1597587)) (node (lf 12013887651) (lf 1008926172358901850) (lf 1071975471858434118) (lf 12013887651)) (node (lf 57729796874249) (lf 109956934729780) (lf 57729796874249) (lf 57729796874249)) (node (lf 1044962122311188646) (lf 118758262661156) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 647185) (lf 3539325) (lf 8191102048734865047574) (lf 647185)) (node (lf 130303739125901) (lf 9150449837458353291292) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 8412724206189379584058) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 999876089398525960) (lf 811059) (lf 811059))) (node (node (lf 1252047977422446598) (lf 94561490010123) (lf 7305658338692754096160) (lf 1252047977422446598)) (node (lf 16711688377) (lf 1116994970222805032) (lf 16711688377) (lf 16711688377)) (node (lf 12618104419007622332438) (lf 8486529204579442917448) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3252619) (lf 999890383049900040) (lf 3252619) (lf 3252619))) (node (node (lf 8117414157133615939732) (lf 918839882200645643) (lf 8191237165519779430438) (lf 8117414157133615939732)) (node (lf 5033746499) (lf 837764094328520748) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 134701180551176) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440941) (lf 8191029985643268849676) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 936849887495585812) (lf 13221601413)) (node (lf 125355399856260) (lf 125351439925259) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044953874296258756) (lf 7114227764) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8121032777) (lf 134703329247300) (lf 8121032777) (lf 8121032777))) (node (node (lf 1695879) (lf 837755296490422283) (lf 8191237156723686408214) (lf 1695879)) (node (lf 7449468971) (lf 1008892084881113116) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 9150485886046581620800) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 720658405899026440) (lf 2007269) (lf 2007269))) (node (node (lf 118757994446996) (lf 1116987274916986924) (lf 8560172043696106668064) (lf 118757994446996)) (node (lf 855787295844221098) (lf 109958276907048) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350171) (lf 9150593979034708475980) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 130854232637448) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 918844284206678088) (lf 972885283060613162) (lf 10805829783)) (node (lf 55531042054213) (lf 8412616112101741101100) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024067) (lf 1103466580496564236) (lf 6913024067) (lf 6913024067)) (node (lf 3440955) (lf 7231871351402665394188) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605864921497911300) (lf 3228009) (lf 8560226080294565445652) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 1008892084880736284) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982089117834) (lf 1117019159478976564) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355992209000575549514) (lf 1103496271203270726) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 10805715085) (lf 94560953106443) (lf 6051252716781923729434) (lf 10805715085)) (node (lf 532525) (lf 1116978477548781596) (lf 532525) (lf 532525)) (node (lf 123709085556937) (lf 8265123235300205346880) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007707) (lf 891797393312530440) (lf 1007707) (lf 1007707))) (node (node (lf 120409073901723) (lf 123154631229492) (lf 7305676355290286866468) (lf 120409073901723)) (node (lf 1432179870104141854) (lf 119852807929896) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 14832738461) (lf 1117019159478976596) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 936859778536783880) (lf 3277079) (lf 3277079))) (node (node (lf 87046201075363972919820304) (lf 109958276907019) (lf 936857586492899398) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 94565114232876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604255219358924836) (lf 1103486372243030036) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3227973) (lf 7305766414088694906892) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 7305586274501646270484) (lf 1106053)) (node (lf 2617548835) (lf 9329000532) (lf 972888583340376132) (lf 2617548835)) (node (lf 1035941177416278150) (lf 1116994970222805044) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108203214782563847118798886) (lf 134704671178778) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552868493) (lf 3449251) (lf 8781370837496880168982) (lf 112711552868493)) (node (lf 837764100167843978) (lf 8412553052910864777244) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323589) (lf 981886979388637242) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522337872) (lf 675616911396012040) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 29139004465171) (lf 125353386082344) (lf 7674728324857902694426) (lf 29139004465171)) (node (lf 12819308695) (lf 119852807651368) (lf 12819308695) (lf 12819308695)) (node (lf 46734814781461) (lf 1117002666804412488) (lf 46734814781461) (lf 46734814781461)) (node (lf 15973728446) (lf 882795691481792520) (lf 15973728446) (lf 15973728446))) (node (node (lf 103914386186389) (lf 1008908580172857402) (lf 891813892429758502) (lf 103914386186389)) (node (lf 141300197744801) (lf 900814488306352172) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457250336) (lf 1117015860944126048) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195173) (lf 7674512144379207122956) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3359067) (lf 972867689397911572) (lf 872488965)) (node (lf 55528894275619) (lf 119853881704459) (lf 1044957173837004894) (lf 55528894275619)) (node (lf 114912455614661) (lf 1035937872303685684) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274597) (lf 101166210785318) (lf 7047274597) (lf 7047274597))) (node (node (lf 647215) (lf 112159246352395) (lf 972870988067061782) (lf 647215)) (node (lf 1062952877763674276) (lf 8265042150715703230492) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449747535) (lf 1026922976736215098) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 738671705165299720) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 94567060373548) (lf 7305676353091263610912) (lf 10671546515)) (node (lf 34638576115755) (lf 981890277923356712) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885001) (lf 9150620998433449492552) (lf 16711885001) (lf 16711885001)) (node (lf 3326211) (lf 882798990016725000) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 105558888153099) (lf 972886382303821862) (lf 1302559)) (node (lf 15235326147) (lf 8412553061706957799468) (lf 15235326147) (lf 15235326147)) (node (lf 141302345375905) (lf 134702925594632) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211569) (lf 7453178237092054122508) (lf 3211569) (lf 3211569)))) (node (node (node (lf 882795696851353733) (lf 3514795) (lf 972885281584218132) (lf 882795696851353733)) (node (lf 56628003282983) (lf 126450951569419) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829174317131) (lf 125351037157428) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835916005) (lf 134704134553680) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7600842271574581133446) (lf 85770967351324) (lf 8191246163922941165590) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 1116978477548617756) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 981890277923520576) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 101165136265224) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 109955995041799) (lf 8560181050895361425440) (lf 50031738724379)) (node (lf 855786745484361882) (lf 1008918473160097832) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 125351037157460) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 118760006991880) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 109956934729735) (lf 8560199070791429079082) (lf 12819095707)) (node (lf 55531042021381) (lf 8043699245025388494892) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 1103473177566429196) (lf 15504023779) (lf 15504023779)) (node (lf 3162431) (lf 972868788372684812) (lf 3162431) (lf 3162431)))) (node (node (node (lf 106507) (lf 3457387) (lf 5903651740395191353366) (lf 106507)) (node (lf 2751766537) (lf 1116978477548240924) (lf 2751766537) (lf 2751766537)) (node (lf 42336231399437) (lf 864793388808405050) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 1103512763877933126) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 102263909990440) (lf 8560009910810986151962) (lf 1204243)) (node (lf 1466419) (lf 900814488306286632) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 9150593972437638709312) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105581) (lf 738678302235164680) (lf 2105581) (lf 2105581))) (node (node (lf 8043618172539944263818) (lf 9060565044) (lf 909828290805055524) (lf 8043618172539944263818)) (node (lf 12953575611) (lf 7114244136) (lf 12953575611) (lf 12953575611)) (node (lf 53332690001999) (lf 1035947767908483158) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195163) (lf 999913472794427400) (lf 3195163) (lf 3195163))) (node (node (lf 106113677910173) (lf 981896874993221643) (lf 1071965575314260038) (lf 106113677910173)) (node (lf 1630279) (lf 981879283881033772) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 1103509461987557396) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227975) (lf 972885281047347212) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 972888579582279692) (lf 155653)) (node (lf 10805813393) (lf 112157300195339) (lf 999913478834339920) (lf 10805813393)) (node (lf 56630687899719) (lf 9150593961442522431532) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229092) (lf 1103489670912180246) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1269899) (lf 3457393) (lf 7674539171474529533974) (lf 1269899)) (node (lf 58827831877675) (lf 8412490002516081475612) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920055308) (lf 900822185693216826) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7449960551) (lf 1103512764146368586) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812127763) (lf 112159514787880) (lf 972868789312208922) (lf 1812127763)) (node (lf 1466531) (lf 1008900880973791272) (lf 1466531) (lf 1466531)) (node (lf 1008921229187940496) (lf 918844280918343752) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007229) (lf 882793492458504200) (lf 2007229) (lf 2007229))) (node (node (lf 18143888236557) (lf 136348770959412) (lf 972881984123027492) (lf 18143888236557)) (node (lf 12819325103) (lf 1026943867054456872) (lf 12819325103) (lf 12819325103)) (node (lf 12913148743045081579550) (lf 125351439925334) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375389) (lf 5534689831825006821388) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204359) (lf 3260753) (lf 828747003763834900) (lf 1204359)) (node (lf 11208532131) (lf 123154362794070) (lf 1044953873959944260) (lf 11208532131)) (node (lf 40136939708425) (lf 1008911876090232884) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777063) (lf 1103473179177041956) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 8191093041535610290198) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 864776895999770652) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1008908577555529786) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 765688905285599240) (lf 974947) (lf 974947))) (node (node (lf 10182981046450943836164) (lf 126453166161960) (lf 6272631663363885400096) (lf 10182981046450943836164)) (node (lf 12819161239) (lf 136347495333928) (lf 12819161239) (lf 12819161239)) (node (lf 52232641470535) (lf 1117002666804428872) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018049) (lf 101166210138120) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638229) (lf 102263910383674) (lf 1044936279760633894) (lf 103914654638229)) (node (lf 1153027620231151776) (lf 1008900880973856812) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123710025179345) (lf 134703731400778) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260711) (lf 5903633720499123699724) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 7674593213570546450452) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 1035951066443415563) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107668906183) (lf 1026932871938015284) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274537) (lf 1103492970520854566) (lf 7047274537) (lf 7047274537))) (node (node (lf 1433745) (lf 85770966990876) (lf 118759605059606) (lf 1433745)) (node (lf 1433647) (lf 8412634117704157593628) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 900825484228100160) (lf 7449731143) (lf 7449731143)) (node (lf 134155586912434) (lf 891794094777597960) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 14563942551) (lf 1008900880973791243) (lf 999900283084193824) (lf 14563942551)) (node (lf 11585104749883086422042) (lf 918844280247222312) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696389844703002698) (lf 112157300260940) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178761) (lf 107764488110088) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 1026926274868150283) (lf 8560226090190170095654) (lf 2080595991)) (node (lf 15235375299) (lf 864785692227010604) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397715736690848) (lf 16443441160) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3391797) (lf 972865489837752332) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3424613) (lf 8191246162823429537812) (lf 581639)) (node (lf 10847144907794593103878) (lf 85765396955164) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 119853881704500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080093924) (lf 1103509464806129726) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5435957261) (lf 1008892087498440732) (lf 8560226081394077073430) (lf 5435957261)) (node (lf 16040583343) (lf 9150566931048665137180) (lf 16040583343) (lf 16040583343)) (node (lf 6510223433) (lf 1116998268757901376) (lf 6510223433) (lf 6510223433)) (node (lf 141303956185305) (lf 118757322309640) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85232590957989897410068490) (lf 5637570571) (lf 1044953871544025120) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 5772050472) (lf 12953559197) (lf 12953559197)) (node (lf 990912328639266970) (lf 1026940568519524436) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326223) (lf 999906875724562440) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 1026930672914726919) (lf 891820490707484740) (lf 1318945)) (node (lf 125907840311491) (lf 981879282807242796) (lf 125907840311491) (lf 125907840311491)) (node (lf 1035953273856082082) (lf 1103490769752735756) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408193) (lf 972870987395973132) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 8781587004781436207116) (lf 155659)) (node (lf 123705863938193) (lf 119856096297044) (lf 972886383914434622) (lf 123705863938193)) (node (lf 98531217821735768226848774) (lf 900822184887795764) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 1103475377529241626) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 3424627) (lf 7010483406417541988374) (lf 42333143965709)) (node (lf 90068884478223274941366282) (lf 864776894657495068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 8486403096093294919738) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 122060287205470) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 9060401192) (lf 972870988335497242) (lf 14161191059)) (node (lf 1387172460461703204) (lf 1116987273641295912) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107619411) (lf 918844282260521032) (lf 6107619411) (lf 6107619411)) (node (lf 1153055660864929980) (lf 118757993480200) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1279039888305635340) (lf 900822189115768890) (lf 8560181053094384680996) (lf 1279039888305635340)) (node (lf 12819325087) (lf 1035953265466703912) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 8486511200076538052698) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 6124985642184786214924) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3424597) (lf 828750302298767380) (lf 1335435)) (node (lf 11476983971) (lf 7114244107) (lf 8560226107782356140102) (lf 11476983971)) (node (lf 57729796874309) (lf 1116998268757737524) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 1103490771363348516) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980775231620) (lf 3441021) (lf 7305658333195195957270) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 8412580074508629049372) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 8412697184591615311930) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007699) (lf 909804095508938760) (lf 1007699) (lf 1007699))) (node (node (lf 1237015) (lf 136348502523944) (lf 972867690203217952) (lf 1237015)) (node (lf 104465954029718) (lf 1008908577555300392) (lf 104465954029718) (lf 104465954029718)) (node (lf 65426780905495) (lf 8412724213885960978504) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 909818389160312840) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 900825483422728199) (lf 7305793449980110340134) (lf 103914386137229)) (node (lf 4765294659) (lf 1116987273641361452) (lf 4765294659) (lf 4765294659)) (node (lf 123710025113761) (lf 134700240912392) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195179) (lf 7453160222693544607756) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 7305676346494193844244) (lf 4630814725)) (node (lf 94569074278532) (lf 1117015861950873696) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668971721) (lf 119852807913524) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258153) (lf 1103512761730449446) (lf 7047258153) (lf 7047258153))) (node (node (lf 1695883) (lf 774704900767711243) (lf 7305793441184017317910) (lf 1695883)) (node (lf 909359) (lf 85769021194268) (lf 909359) (lf 909359)) (node (lf 14966989007) (lf 8412616123096857378880) (lf 14966989007) (lf 14966989007)) (node (lf 958549) (lf 999880487445102600) (lf 958549) (lf 958549))) (node (node (lf 14564139157) (lf 94565113888779) (lf 7674728328156437577760) (lf 14564139157)) (node (lf 105015911276699) (lf 1008916274136809512) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 8412697194487219961932) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293449) (lf 14497021960) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 105560230330379) (lf 891813892698193962) (lf 6375596055)) (node (lf 55530505150531) (lf 9150449846254446313516) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181475939) (lf 666609718516678668) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 7674584201973245181964) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40134926016521) (lf 3359079) (lf 8560199058696801173524) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 85767544438812) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 927853687049044106) (lf 1117015860944044084) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136355080077512) (lf 134704671522884) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 270353) (lf 1116978478555529244) (lf 1071975468637208598) (lf 270353)) (node (lf 532527) (lf 1026906484061798428) (lf 532527) (lf 532527)) (node (lf 114912858317001) (lf 1035933474257289280) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058410180837560) (lf 747682203089190920) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 120407060603027) (lf 119852807651339) (lf 972868789983297572) (lf 120407060603027)) (node (lf 35738356244527) (lf 126450682986536) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853149) (lf 1117015860944044116) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 118760543928328) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293649) (lf 1035937872303685643) (lf 999906881764573252) (lf 53330676293649)) (node (lf 125907840311429) (lf 981879282807259180) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604255219359170596) (lf 1103464382010146836) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3547567) (lf 936849886958714892) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3391821) (lf 6051207677487115059220) (lf 548883)) (node (lf 123708011454609) (lf 125351037141003) (lf 972886384317087812) (lf 123708011454609)) (node (lf 927851487757353094) (lf 1008908577555300404) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61029808365639) (lf 909811794976522266) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 972865490508840982) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 837755298235498524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 918836585679126586) (lf 121509793849485) (lf 121509793849485)) (node (lf 909417) (lf 1103509466953613406) (lf 909417) (lf 909417))) (node (node (lf 12013756563) (lf 123154362794024) (lf 118759605092378) (lf 12013756563)) (node (lf 12819308723) (lf 112155286732840) (lf 12819308723) (lf 12819308723)) (node (lf 14698569923) (lf 1008916274136907848) (lf 14698569923) (lf 14698569923)) (node (lf 17181819102) (lf 747687700647411720) (lf 17181819102) (lf 17181819102))) (node (node (lf 88521223397517) (lf 102260219002891) (lf 828755801064947750) (lf 88521223397517)) (node (lf 4362592289) (lf 136347495776296) (lf 4362592289) (lf 4362592289)) (node (lf 53332689952801) (lf 9150612001129799385178) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 7231790286609372577804) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3359063) (lf 6125057704176870785044) (lf 1597603)) (node (lf 15235113123) (lf 1008926169741606923) (lf 999917878088810570) (lf 15235113123)) (node (lf 12101532530700077023300) (lf 981894675969933364) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1071984270166769830) (lf 1103503965503078436) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 253963) (lf 3383707) (lf 828755799991205910) (lf 253963)) (node (lf 103915460010125) (lf 7527172387765978988572) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 8486511182484352008250) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 1044912086343319560) (lf 679987) (lf 679987))) (node (node (lf 10256777031044682629126) (lf 837764097751072812) (lf 7674593220167616217120) (lf 10256777031044682629126)) (node (lf 2039993) (lf 900825483422728232) (lf 2039993) (lf 2039993)) (node (lf 136904298930377) (lf 1026930673317609544) (lf 136904298930377) (lf 136904298930377)) (node (lf 3285391) (lf 1044926379994693640) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939724) (lf 105562176651328) (lf 8560172046994641551398) (lf 8117414157133615939724)) (node (lf 13356277955) (lf 837764094462738476) (lf 13356277955) (lf 13356277955)) (node (lf 141302345441489) (lf 134701314785288) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457325) (lf 6272586616372495335436) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 7305766418486741418004) (lf 11074183301)) (node (lf 1026915284114751620) (lf 1117018059967332359) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874766045382) (lf 136347495596084) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8121032745) (lf 108864000139334) (lf 8121032745) (lf 8121032745))) (node (node (lf 1433759) (lf 864776894657298443) (lf 7453376400973216923670) (lf 1433759)) (node (lf 4228243495) (lf 1026906483659030556) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 918839882871832640) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 738672804676943880) (lf 8121147495) (lf 8121147495))) (node (node (lf 118759605059732) (lf 102258474123275) (lf 7453376406470775062560) (lf 118759605059732)) (node (lf 855787295844221082) (lf 1117002666804314152) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733373595) (lf 9150611993433217990732) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 882809985133166600) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 109956800512007) (lf 7674737340853250474026) (lf 12819112095)) (node (lf 55531042086981) (lf 8486403088396713525292) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 693631316683603980) (lf 6913024035) (lf 6913024035)) (node (lf 3473723) (lf 7305658327697637818380) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205152082650513412) (lf 3359083) (lf 999917874464931860) (lf 9740205152082650513412)) (node (lf 2751782921) (lf 1026906483658653724) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 136347495776308) (lf 1679437) (lf 1679437)) (node (lf 13355992209000575549482) (lf 134704671539270) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 14026940557) (lf 94567328481320) (lf 828750302701420570) (lf 14026940557)) (node (lf 532521) (lf 94561490010152) (lf 532521) (lf 532521)) (node (lf 114912724066449) (lf 8412697187890150195264) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007675) (lf 909811792090447880) (lf 1007675) (lf 1007675))) (node (node (lf 120409073868947) (lf 125351036878859) (lf 972870989006585892) (lf 120409073868947)) (node (lf 1432179320012783646) (lf 123151745466408) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1826911) (lf 136347495776340) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 118760812396552) (lf 3293463) (lf 3293463))) (node (node (lf 10625756967207516225552) (lf 1117002667811340360) (lf 118760544862278) (lf 10625756967207516225552)) (node (lf 1026930679425286276) (lf 1116987273641639980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474425541) (lf 1103489670777962516) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342661) (lf 7674701295563557027852) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3539277) (lf 7674521155976508391444) (lf 1138821)) (node (lf 2885984291) (lf 136348502523988) (lf 972891881875308612) (lf 2885984291)) (node (lf 1035941177349128326) (lf 900825483422728244) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777123) (lf 1103472079396962336) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95118293049477) (lf 3473785) (lf 828752501456273430) (lf 95118293049477)) (node (lf 837765199679471754) (lf 837755299711893532) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724033677) (lf 1026922976333430842) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 693631310173929480) (lf 958563) (lf 958563))) (node (node (lf 46732801122323) (lf 125351036780555) (lf 7453376403172240179226) (lf 46732801122323)) (node (lf 12416508055) (lf 123151745187880) (lf 12416508055) (lf 12416508055)) (node (lf 1531287650685304900) (lf 981894675970048072) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105593) (lf 909817289648668680) (lf 2105593) (lf 2105593))) (node (node (lf 121506572230805) (lf 1026922976333217803) (lf 909828290939273254) (lf 121506572230805)) (node (lf 141300197695649) (lf 918828887084269612) (lf 141300197695649) (lf 141300197695649)) (node (lf 193520556703776) (lf 9150621013826612281444) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309861) (lf 972858892767887372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 8191093040436098662420) (lf 1409359877)) (node (lf 29140078370853) (lf 1117012563415990362) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 109958276907060) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500755045) (lf 134702523793446) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723245044590002182) (lf 9060384779) (lf 882806692101259286) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 8412616103305648078876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 9150611983537613340730) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 747678904554258440) (lf 2007219) (lf 2007219))) (node (node (lf 10805764245) (lf 94563637493771) (lf 8560054950105794822176) (lf 10805764245)) (node (lf 34638576050203) (lf 1026926274868150312) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354476007624) (lf 1117002666804592712) (lf 136354476007624) (lf 136354476007624)) (node (lf 3350935) (lf 909820588183601160) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 981890280943468608) (lf 8560181054193896308774) (lf 2214846491)) (node (lf 13624729795) (lf 837764095804915756) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005191888) (lf 134703328296968) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244337) (lf 6125039685380314759180) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3539297) (lf 8191237155624174780436) (lf 1105927)) (node (lf 10846892702916925472774) (lf 1117019159478976523) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 58829979623499) (lf 126450683002932) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608659657) (lf 114361558327376) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187857) (lf 85767544340491) (lf 8560181045397803286550) (lf 1187857)) (node (lf 12819226795) (lf 8265123215508996046876) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 1008911876090396736) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583272) (lf 882787994900283400) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 50031738740763) (lf 109960223064116) (lf 7674755349754201849888) (lf 50031738740763)) (node (lf 12953559227) (lf 1026932871938015272) (lf 12953559227) (lf 12953559227)) (node (lf 120410684874907) (lf 126450683002964) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 891820483057057800) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 109960223178824) (lf 972891880130478122) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 8412634126500250615852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 747674512212148236) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 8191102043237306908684) (lf 3244351) (lf 3244351)))) (node (node (node (lf 221195) (lf 3506539) (lf 828747003898052630) (lf 221195)) (node (lf 7046766629) (lf 774704901304713244) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 8043645209526441345082) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 1103496271471706186) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 105562176487464) (lf 7305649328194964455450) (lf 1543675923)) (node (lf 3959857203) (lf 918828887084204072) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 9150611986836148224064) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105565) (lf 747685501624123400) (lf 2105565) (lf 2105565))) (node (node (lf 8043618171440365453450) (lf 7113965579) (lf 936849888569327652) (lf 8043618171440365453450)) (node (lf 12953575583) (lf 136347495612456) (lf 12953575583) (lf 12953575583)) (node (lf 53332690001951) (lf 1117012562409111638) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244315) (lf 1044949469739221000) (lf 3244315) (lf 3244315))) (node (node (lf 123705863954589) (lf 1008918476045942860) (lf 936859785516154954) (lf 123705863954589)) (node (lf 47833655337027) (lf 9150566939844758159404) (lf 47833655337027) (lf 47833655337027)) (node (lf 130307766132901) (lf 1103512760522489876) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260743) (lf 7453376395475658784780) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3490121) (lf 8781559983183671934988) (lf 286725)) (node (lf 12953329821) (lf 9060401236) (lf 1044949475108126800) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 9150611975841031946284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003056068993060733092) (lf 1103496267982045206) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1400971) (lf 3482023) (lf 972862191973908502) (lf 1400971)) (node (lf 58827831894059) (lf 8486276978811053899804) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 8043681238323460374586) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960527) (lf 1103509466014089296) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570224147) (lf 9060384808) (lf 828755800259641370) (lf 5570224147)) (node (lf 1466515) (lf 1026915279751708712) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 8043699260418551283784) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 891800691847462920) (lf 1941725) (lf 1941725))) (node (node (lf 15944730714125) (lf 864793392096739386) (lf 7674728330355460833316) (lf 15944730714125)) (node (lf 12819325087) (lf 1035951066443415592) (lf 12819325087) (lf 12819325087)) (node (lf 15101321435) (lf 1117018059967332438) (lf 15101321435) (lf 15101321435)) (node (lf 3391773) (lf 5682263784414951669772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335431) (lf 3342673) (lf 7305604288900155785236) (lf 1335431)) (node (lf 11476967587) (lf 123151745466379) (lf 7674755370644922777670) (lf 11476967587)) (node (lf 57729796874311) (lf 1026926274868150324) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608413863) (lf 1103475378200330276) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7526974222789667537028) (lf 3375485) (lf 8560027923010472411158) (lf 7526974222789667537028)) (node (lf 3020201997) (lf 864776896133988380) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898132676) (lf 1035930175722405946) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974931) (lf 101164465094664) (lf 974931) (lf 974931))) (node (node (lf 10537312403) (lf 9060565032) (lf 7010501426313609642016) (lf 10537312403)) (node (lf 104465954128038) (lf 900822184887795752) (lf 104465954128038) (lf 104465954128038)) (node (lf 47834326425623) (lf 8412697192288196706376) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248821441) (lf 855775192826560520) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506840682645) (lf 1116994971229945914) (lf 1071957877524906022) (lf 121506840682645)) (node (lf 1153027620231119008) (lf 1026915279751774252) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345490649) (lf 134699569741832) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309863) (lf 6124994649384040972300) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3162463) (lf 972868788909555732) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 123154362876000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013061) (lf 112157300195380) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500754985) (lf 1103496269055787046) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695889) (lf 85764591550475) (lf 999900282413105174) (lf 1695889)) (node (lf 385067) (lf 918820093004709916) (lf 385067) (lf 385067)) (node (lf 7449862223) (lf 900825484362317888) (lf 7449862223) (lf 7449862223)) (node (lf 2007157) (lf 909808493555515400) (lf 2007157) (lf 2007157))) (node (node (lf 14564139159) (lf 1026915282100977708) (lf 7305766425083811184672) (lf 14564139159)) (node (lf 105016045559963) (lf 109956800512040) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696389844703002650) (lf 1117004865827668044) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211529) (lf 108863999754248) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 1035933476472012864) (lf 999917875672891430) (lf 4228112411)) (node (lf 1613893) (lf 8043645201829859950636) (lf 1613893) (lf 1613893)) (node (lf 9445746396616225063072) (lf 134705073340424) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3424565) (lf 8191075021639542636556) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3457381) (lf 8560181044298291658772) (lf 1237127)) (node (lf 11745419427) (lf 837755296490520604) (lf 11745419427) (lf 11745419427)) (node (lf 120410416455883) (lf 1117012562409111604) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108541542600) (lf 1103490773510832196) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2214731785) (lf 1008892084880637963) (lf 8781587010278994346006) (lf 2214731785)) (node (lf 3154485289) (lf 1008892085552283676) (lf 3154485289) (lf 3154485289)) (node (lf 5436416017) (lf 981890277923536960) (lf 5436416017) (lf 5436416017)) (node (lf 136904835801273) (lf 999881586956746760) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 102815008792731) (lf 9328820276) (lf 828753601907441700) (lf 102815008792731)) (node (lf 12684992669) (lf 119852807913512) (lf 12684992669) (lf 12684992669)) (node (lf 999919527894007962) (lf 119853881704532) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178773) (lf 1044942872669356040) (lf 3178773) (lf 3178773))) (node (node (lf 35736342749213) (lf 1026930675263766600) (lf 909834889216999492) (lf 35736342749213)) (node (lf 125907840344261) (lf 1008900880974118956) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1103496267310956556) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 882806691430170636) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3260747) (lf 999917873928060940) (lf 286731)) (node (lf 123708011454621) (lf 123154362794068) (lf 1044953873557291070) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 102260219002932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 765696607303057434) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42333143932933) (lf 3473779) (lf 7231844335302459260950) (lf 42333143932933)) (node (lf 90068884532267569981440010) (lf 900805692213329948) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849541) (lf 900822187169611834) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 134705745428584) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 9328836648) (lf 882806692369694746) (lf 10403111059)) (node (lf 1387172460461703188) (lf 102258474123304) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5839151123) (lf 9150503904843137646664) (lf 5839151123) (lf 5839151123)) (node (lf 17248936159) (lf 999887084514967560) (lf 17248936159) (lf 17248936159))) (node (node (lf 1279038238836817932) (lf 900822184887795723) (lf 972891879727824932) (lf 1279038238836817932)) (node (lf 1564847) (lf 1117018059967332392) (lf 1564847) (lf 1564847)) (node (lf 14967070879) (lf 1008926170412744794) (lf 14967070879) (lf 14967070879)) (node (lf 3522845) (lf 6272559594774731063308) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3473749) (lf 7305631310497920057364) (lf 1597579)) (node (lf 12013854883) (lf 136348502523990) (lf 999917877820375110) (lf 12013854883)) (node (lf 44535120437257) (lf 918844280247222324) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071984270166999238) (lf 1103496268921569316) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 253969) (lf 3473789) (lf 7674593214670058078230) (lf 253969)) (node (lf 130303739125925) (lf 8486367050803601473564) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 981886980462428218) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007667) (lf 936825693675814920) (lf 1007667) (lf 1007667))) (node (node (lf 1252017190627065862) (lf 136348770959400) (lf 828753601639006240) (lf 1252017190627065862)) (node (lf 104465551376534) (lf 1026922976333217832) (lf 104465551376534) (lf 104465551376534)) (node (lf 12618104422856248672326) (lf 1008916274808094792) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3219847) (lf 936839987327189000) (lf 3219847) (lf 3219847))) (node (node (lf 6936696433977169445004) (lf 900825487650652224) (lf 7674728331454972461094) (lf 6936696433977169445004)) (node (lf 5033730115) (lf 7084387488397454164012) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490593) (lf 82471626653704) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260715) (lf 7674521151578461880332) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 7674611227969055965204) (lf 10000375941)) (node (lf 125355869642914) (lf 1117015860944044043) (lf 125355869642914) (lf 125355869642914)) (node (lf 972891882211819716) (lf 125351037141044) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66527500738633) (lf 134704671309866) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 774704907143184412) (lf 7674728322658879438870) (lf 1302663)) (node (lf 3154468903) (lf 1116978477548601372) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 8486403099391829803072) (lf 16040730831) (lf 16040730831)) (node (lf 958517) (lf 1044916484389896200) (lf 958517) (lf 958517))) (node (node (lf 14564139169) (lf 1116987273641295879) (lf 972885282389524512) (lf 14564139169)) (node (lf 105015911211163) (lf 1026930672914726952) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350227) (lf 981896876067078220) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326217) (lf 122058139484168) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 1116998269764829248) (lf 118759605223466) (lf 6375858207)) (node (lf 46734412161093) (lf 900814489111822380) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806339) (lf 1103463281961631756) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 972867688861040652) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061023700435124228) (lf 3457383) (lf 972891878654083092) (lf 9740061023700435124228)) (node (lf 2751782949) (lf 85767678656540) (lf 2751782949) (lf 2751782949)) (node (lf 981897982156300426) (lf 125351439925300) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 61030076604459) (lf 1103509465208782916) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 1116978477548142603) (lf 8560289131788860375062) (lf 5436088337)) (node (lf 4362444841) (lf 9150611967044938924060) (lf 4362444841) (lf 4362444841)) (node (lf 123709085573325) (lf 105560230510656) (lf 123709085573325) (lf 123709085573325)) (node (lf 1121530463204868280) (lf 101165404733448) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 120409073885339) (lf 119856096297012) (lf 8191102056431446442020) (lf 120409073885339)) (node (lf 35738356244511) (lf 7114227752) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305037) (lf 125351439925332) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 999907975236206600) (lf 3211543) (lf 3211543))) (node (node (lf 10625612834976808796176) (lf 1035937874786959432) (lf 1044942878038360132) (lf 10625612834976808796176)) (node (lf 1026932878649893058) (lf 1008900880974135340) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 107598678058756990325784612) (lf 1103469879568367636) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178821) (lf 999900281742016524) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3440973) (lf 6124994653782087483412) (lf 548899)) (node (lf 8265006124671624773776) (lf 126450682986507) (lf 8560181070686570725444) (lf 8265006124671624773776)) (node (lf 8486430125394151096454) (lf 1026922976333217844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 909811795379175450) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 3408249) (lf 8191075027137100775446) (lf 95118293082253)) (node (lf 783720904639398026) (lf 837755298369716252) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871693) (lf 9150503897146556252218) (lf 130305886871693) (lf 130305886871693)) (node (lf 909393) (lf 1103512766159634536) (lf 909393) (lf 909393))) (node (node (lf 14161240211) (lf 123151745089547) (lf 999900282681540634) (lf 14161240211)) (node (lf 12416606375) (lf 5637570600) (lf 12416606375) (lf 12416606375)) (node (lf 14698569875) (lf 1026930672914825288) (lf 14698569875) (lf 14698569875)) (node (lf 17181819070) (lf 765702099425329160) (lf 17181819070) (lf 17181819070))) (node (node (lf 103914654638235) (lf 102260353220619) (lf 855785095410728998) (lf 103914654638235)) (node (lf 175926223028256) (lf 837764092583641132) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520556818512) (lf 1117012562409242714) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277089) (lf 7305577262904345001996) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7305649324896429572116) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 1026940568519524363) (lf 999917878491463760) (lf 8338730055520019054755)) (node (lf 12101532530700077023240) (lf 1008916274136809524) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1071983720075411622) (lf 1103509463061299236) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385055) (lf 9060024331) (lf 7305676347593705472022) (lf 385055)) (node (lf 130303739076749) (lf 900805693153017884) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 1008908578226700346) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 675621309442588680) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237139) (lf 900814492534374444) (lf 972868789714862112) (lf 1237139)) (node (lf 16711688377) (lf 105558753935400) (lf 16711688377) (lf 16711688377)) (node (lf 15101272265) (lf 9150611991234194735176) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 1071947978161569800) (lf 3293443) (lf 3293443))) (node (node (lf 8117414155484147122316) (lf 105558753935371) (lf 7453376409769309945894) (lf 8117414155484147122316)) (node (lf 13624713411) (lf 8043618180232095678508) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 134701583253512) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522861) (lf 828747003226963980) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 7305793440084505690132) (lf 13221666949)) (node (lf 125355869642884) (lf 1117018059967332363) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044953874766045380) (lf 119852807929908) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7047028777) (lf 134703463465030) (lf 7047028777) (lf 7047028777))) (node (node (lf 1695903) (lf 900805696441352220) (lf 7674737329858134196246) (lf 1695903)) (node (lf 7449468967) (lf 1035913683047989276) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 9150503900445091135552) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 747680004065902600) (lf 8121147479) (lf 8121147479))) (node (node (lf 118759605141652) (lf 105562176487476) (lf 7674737335355692335136) (lf 118759605141652)) (node (lf 855787295844155546) (lf 112155823800360) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066955) (lf 1117004865827848268) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 909831583300042760) (lf 3260685) (lf 3260685))) (node (node (lf 14966595743) (lf 109960223162440) (lf 972886382572257322) (lf 14966595743)) (node (lf 46734412128261) (lf 900814490588217388) (lf 46734412128261) (lf 46734412128261)) (node (lf 7181459523) (lf 1103472078054785036) (lf 7181459523) (lf 7181459523)) (node (lf 3506491) (lf 7453232280287582666764) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205152083120300038) (lf 3391851) (lf 1044953870738718740) (lf 9740205152083120300038)) (node (lf 7046766631) (lf 1035913683047612444) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921925) (lf 7379562422871689527354) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355992209000575352874) (lf 118760544362566) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 14027071633) (lf 3489988619) (lf 7010483408616565243930) (lf 14027071633)) (node (lf 532497) (lf 837764092583575592) (lf 532497) (lf 532497)) (node (lf 123709085556881) (lf 981890278997311552) (lf 123709085556881) (lf 123709085556881)) (node (lf 25502367860) (lf 936833390257324040) (lf 25502367860) (lf 25502367860))) (node (node (lf 6862900449933387776138) (lf 125353654517812) (lf 882806693040783396) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 125351037157416) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034775) (lf 1008926169741606998) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 999910174259494920) (lf 3326231) (lf 3326231))) (node (node (lf 10625756967207516209168) (lf 1117002668079775816) (lf 999907981276201030) (lf 10625756967207516209168)) (node (lf 1026932878448541828) (lf 8265123224305089069100) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474425509) (lf 1103490770289606676) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162439) (lf 7305793435686459179020) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 972859992816402452) (lf 1204357)) (node (lf 3422855203) (lf 136347495596043) (lf 8191291225207982391364) (lf 3422855203)) (node (lf 1646665) (lf 105558753935412) (lf 1646665) (lf 1646665)) (node (lf 128108608643271) (lf 891800695001890848) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112710479093893) (lf 3506553) (lf 7305649325995941199894) (lf 112710479093893)) (node (lf 1417261) (lf 9150422815860589019164) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 1035930175722389562) (lf 121510062301325) (lf 121510062301325)) (node (lf 958547) (lf 720652908340805640) (lf 958547) (lf 958547))) (node (node (lf 46732801187861) (lf 125353654517800) (lf 7674737332057157451802) (lf 46732801187861)) (node (lf 12819259559) (lf 125351036878888) (lf 12819259559) (lf 12819259559)) (node (lf 1531287650685304852) (lf 1008916274136924232) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2105569) (lf 118758261948424) (lf 2105569) (lf 2105569))) (node (node (lf 103914386186381) (lf 1035930175722176523) (lf 936849888703545382) (lf 103914386186381)) (node (lf 869299194305118368) (lf 94563637559340) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123710025212121) (lf 1117018059967381604) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162407) (lf 8191020978444014092300) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 828753600833699860) (lf 2483101701)) (node (lf 55528357437477) (lf 1117012562409111563) (lf 55528357437477) (lf 55528357437477)) (node (lf 128106595147973) (lf 1117002666804314164) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273498665) (lf 101166210834470) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187979) (lf 9060401163) (lf 891813891356016662) (lf 1187979)) (node (lf 1062952877763674252) (lf 900805694495195164) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6375989323) (lf 9150620990736868098106) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 101165002031112) (lf 1859795) (lf 1859795))) (node (node (lf 12416376981) (lf 94567060389932) (lf 882806692772347936) (lf 12416376981)) (node (lf 11585104751532957909034) (lf 1035933474257109032) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1794139) (lf 112155958083660) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 936842186350477320) (lf 3449251) (lf 3449251))) (node (node (lf 2214846487) (lf 1008911878707740736) (lf 7674755353052736733222) (lf 2214846487)) (node (lf 14161600707) (lf 9150422824656682041388) (lf 14161600707) (lf 14161600707)) (node (lf 8302034753247350751392) (lf 134703462531080) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260721) (lf 828750301761896460) (lf 3260721) (lf 3260721)))) (node (node (node (lf 73735) (lf 3309923) (lf 7453376399873705295892) (lf 73735)) (node (lf 88859811084653856798556166) (lf 136347495776267) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 7114244148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915977) (lf 16443441336) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140957193) (lf 85770967367708) (lf 7674755344256643710998) (lf 1140957193)) (node (lf 16040452267) (lf 8412697168098940895260) (lf 16040452267) (lf 16040452267)) (node (lf 6510223439) (lf 1026926274868314176) (lf 6510223439) (lf 6510223439)) (node (lf 1693419988264583272) (lf 891795194289242120) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 50031738707987) (lf 109955995041803) (lf 972891879459389472) (lf 50031738707987)) (node (lf 12685107373) (lf 1035940071326973992) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867210) (lf 7114244180) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244303) (lf 909834881834975240) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 981894678989979720) (lf 882809992917844030) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 918828889097732140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 1103475376589717516) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 8560036924712169029644) (lf 3277119) (lf 3277119)))) (node (node (node (lf 352267) (lf 3285391) (lf 7010456384819777716246) (lf 352267)) (node (lf 57727112224777) (lf 7379472334386467536924) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495239061920104516) (lf 8265006138411358617658) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906480301) (lf 134704671572042) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 109960223064104) (lf 828753601236353050) (lf 1812111379)) (node (lf 3557187619) (lf 94563637493800) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 9150620994035402981440) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105533) (lf 765699900402040840) (lf 2105533) (lf 2105533))) (node (node (lf 8043618172539877081226) (lf 9329000500) (lf 1044936279626416164) (lf 8043618172539877081226)) (node (lf 1581247) (lf 1008926169741606952) (lf 1581247) (lf 1581247)) (node (lf 105784551419033653416149022) (lf 1035951066443415638) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 1071971067906097160) (lf 3277083) (lf 3277083))) (node (node (lf 12953329823) (lf 1026932874287022156) (lf 118760813297738) (lf 12953329823)) (node (lf 56629748359235) (lf 8412724198492798189612) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108474179749) (lf 1103469879702585366) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293511) (lf 7674737324360576057356) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 8191291194421656813580) (lf 548869)) (node (lf 15100813469) (lf 5772050443) (lf 122060287705182) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 1035922479409578028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 134704671146006) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1663115) (lf 3359091) (lf 6051252714582900473878) (lf 1663115)) (node (lf 58827831861283) (lf 774704904928591900) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510062301387) (lf 8265042167208377647162) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927727) (lf 1103512764549021776) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094675) (lf 5637472267) (lf 7305676349792728727578) (lf 10403094675)) (node (lf 12550824099) (lf 1035922479140667432) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 8265060189303468556360) (lf 5839167571) (lf 5839167571)) (node (lf 1941693) (lf 909815090625380360) (lf 1941693) (lf 1941693))) (node (node (lf 18143888187405) (lf 864793387331960843) (lf 7674737337554715590692) (lf 18143888187405)) (node (lf 1564859) (lf 123152416636968) (lf 1564859) (lf 1564859)) (node (lf 15101321423) (lf 126450951569494) (lf 15101321423) (lf 15101321423)) (node (lf 3440925) (lf 5903624713299868942348) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3375445) (lf 7674539170375017906196) (lf 1597575)) (node (lf 12013838499) (lf 126450683002891) (lf 972888583474593862) (lf 12013838499)) (node (lf 44535120453641) (lf 1035933474257109044) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 101166076616740) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 828753600967917590) (lf 7527046280383705464964)) (node (lf 1351104630041640972) (lf 8043645193033766928412) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8117504253868195217548) (lf 1116994970223034426) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974899) (lf 882782497342062600) (lf 974899) (lf 974899))) (node (node (lf 10537312389) (lf 7113867275) (lf 7305649331493499338784) (lf 10537312389)) (node (lf 104465954128022) (lf 102260219002920) (lf 104465954128022) (lf 104465954128022)) (node (lf 65427317907527) (lf 981894677043822664) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162371) (lf 882796790993436680) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 1116994970222805003) (lf 7305766428382346068006) (lf 103914654638221)) (node (lf 1153027620096901280) (lf 1035922479140732972) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 123710025179297) (lf 134700106678280) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326247) (lf 7231799293808627335180) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3211615) (lf 8191102047635353419796) (lf 2483200005)) (node (lf 125905692565667) (lf 123152416636939) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035269) (lf 1117004865827602484) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032805) (lf 134704671277094) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302667) (lf 85771235426332) (lf 1044936278686892054) (lf 1302667)) (node (lf 385063) (lf 9150503880653881835548) (lf 385063) (lf 385063)) (node (lf 14027448523) (lf 8043681241621995257920) (lf 14027448523) (lf 14027448523)) (node (lf 991349) (lf 936830091722391560) (lf 991349) (lf 991349))) (node (node (lf 12416458901) (lf 1026915279751708683) (lf 8560145022098342395936) (lf 12416458901)) (node (lf 103916399583387) (lf 109956934729768) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696389844702937114) (lf 1117004865827684428) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227913) (lf 111063023042568) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 1035933474257109003) (lf 1044953871946678310) (lf 6375596059)) (node (lf 46734143692867) (lf 8412580083304722071596) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859683) (lf 134705744510984) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 6125057699778824273932) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3506533) (lf 7674755343157132083220) (lf 1368199)) (node (lf 15503515811) (lf 864776894657396764) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 1026943867054456884) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117020816129425608) (lf 1103496271069052996) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 139273) (lf 1035913683047514123) (lf 999917874599149590) (lf 139273)) (node (lf 4362461225) (lf 9150593952646429409308) (lf 4362461225) (lf 4362461225)) (node (lf 6510223377) (lf 1008911876090413120) (lf 6510223377) (lf 6510223377)) (node (lf 1153058410180968664) (lf 1044917583901540360) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 120407194837147) (lf 9060401204) (lf 7305658340891777351716) (lf 120407194837147)) (node (lf 864795044787617948) (lf 123151745450024) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101305051) (lf 1117012562409111636) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 909835981346619400) (lf 3195157) (lf 3195157))) (node (node (lf 53328528777233) (lf 1026930672914726923) (lf 936856486981271620) (lf 53328528777233)) (node (lf 112713432342661) (lf 94565114216492) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731139018789) (lf 1103509461450686476) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506497) (lf 891813890684928012) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548875) (lf 3342667) (lf 1044953870201847820) (lf 548875)) (node (lf 15100813457) (lf 123154631229524) (lf 7453376426261984362564) (lf 15100813457)) (node (lf 127007486189767) (lf 102260353220660) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616103) (lf 134702523695130) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 3506547) (lf 7305631311597431685142) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 1026906483658752028) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871749) (lf 9150485882748046737466) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407076245678) (lf 127557845344360) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013723795) (lf 119855827861544) (lf 891813891624452122) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 105557411659816) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6107586627) (lf 109956934828104) (lf 6107586627) (lf 6107586627)) (node (lf 17248805055) (lf 1044923081459761160) (lf 17248805055) (lf 17248805055))) (node (node (lf 1279039888305586188) (lf 918836583665713163) (lf 8560226089090658467876) (lf 1279039888305586188)) (node (lf 1564831) (lf 126450951569448) (lf 1564831) (lf 1564831)) (node (lf 1008928926708908190) (lf 9150593986731289870426) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178785) (lf 828743704692031500) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3490133) (lf 7674566191972782178324) (lf 1335443)) (node (lf 15235080355) (lf 136347495612427) (lf 1044953874094161990) (lf 15235080355)) (node (lf 57729259970569) (lf 109956800512052) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071984270166999206) (lf 134704671260708) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 385041) (lf 3506557) (lf 972868789043773462) (lf 385041)) (node (lf 103915460059277) (lf 864776897476165660) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898083468) (lf 9150566947541339553850) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 118756651139080) (lf 811091) (lf 811091))) (node (node (lf 10256777031044682629126) (lf 94567060111404) (lf 7231871362397781671968) (lf 10256777031044682629126)) (node (lf 1581241) (lf 102261695397928) (lf 1581241) (lf 1581241)) (node (lf 12618104422856248672278) (lf 9150593976835685220424) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227907) (lf 118758396182536) (lf 3227907) (lf 3227907))) (node (node (lf 8117288054694580748428) (lf 900825483422728203) (lf 972885282792177702) (lf 8117288054694580748428)) (node (lf 6644342851) (lf 7379535393577343860780) (lf 6644342851) (lf 6644342851)) (node (lf 123709890961617) (lf 134700912082952) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309867) (lf 972859992279531532) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 891813891221798932) (lf 11074117765)) (node (lf 1026915284114751620) (lf 1035953265466703883) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476249747652) (lf 126450682986548) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500738601) (lf 1103509463463952426) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433735) (lf 85765396856843) (lf 972885281718435862) (lf 1433735)) (node (lf 4228243499) (lf 981870486714236956) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 900825485704495168) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 693636807732150280) (lf 2040053) (lf 2040053))) (node (node (lf 101165808402580) (lf 1116987273641295883) (lf 8191237162221244547104) (lf 101165808402580)) (node (lf 102816351084699) (lf 1035937872303685672) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350219) (lf 9150566957436944203852) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 127555697704968) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 1116998268757737483) (lf 1044936280029069354) (lf 10805829787)) (node (lf 55530505183301) (lf 900814489246040108) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 666609718919331852) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 828753600296828940) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205138888510980100) (lf 3506535) (lf 8191291198819703324692) (lf 9740205138888510980100)) (node (lf 22542605918217) (lf 981870486713860124) (lf 22542605918217) (lf 22542605918217)) (node (lf 981896882577490058) (lf 1117018059967332404) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 58830516477995) (lf 1103512763743715396) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 663569) (lf 94567060045864) (lf 8781695096670051434518) (lf 663569)) (node (lf 368681) (lf 9150620974244193681436) (lf 368681) (lf 368681)) (node (lf 123709085573321) (lf 1116998268757917760) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007723) (lf 882790193923571720) (lf 1007723) (lf 1007723))) (node (node (lf 102815008776339) (lf 123154362794036) (lf 828755800930730020) (lf 102815008776339)) (node (lf 11732417495893935505438) (lf 136347495596072) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101304989) (lf 1117018059967332436) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 1044943972181000200) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884652048) (lf 109960223342664) (lf 909835988728627270) (lf 10625756950164884652048)) (node (lf 918844288368394372) (lf 1035922479141011500) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13134604253569890156580) (lf 1103473178103300116) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195205) (lf 1044936278015803404) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 7231799298206673846292) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 7114227723) (lf 7674755369545411149892) (lf 1335331)) (node (lf 1035937878814244998) (lf 102261695397940) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563847118798918) (lf 936833393143447578) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112710479126669) (lf 3424633) (lf 8560009908611962896406) (lf 112710479126669)) (node (lf 837765199746654346) (lf 8264979100320919928860) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510062301381) (lf 102260353433658) (lf 121510062301381) (lf 121510062301381)) (node (lf 860241) (lf 666609712007053320) (lf 860241) (lf 860241))) (node (node (lf 1220629) (lf 125351036780551) (lf 7305793443383040573466) (lf 1220629)) (node (lf 12819308711) (lf 5771788328) (lf 12819308711) (lf 12819308711)) (node (lf 119860928987282) (lf 109958277005384) (lf 119860928987282) (lf 119860928987282)) (node (lf 17181687998) (lf 101166075904008) (lf 17181687998) (lf 17181687998))) (node (node (lf 86322065875085) (lf 981886979388424203) (lf 882806693175001126) (lf 86322065875085)) (node (lf 106115691389089) (lf 864785690750517292) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556818464) (lf 9150612004428334268512) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178789) (lf 7453151215494289850380) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3490135) (lf 7674584206371291693076) (lf 1089541)) (node (lf 1351717) (lf 1035947767908483083) (lf 1044953874765250640) (lf 1351717)) (node (lf 12101532530700077006856) (lf 1026930672914726964) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1908841) (lf 1103512761596231716) (lf 1908841) (lf 1908841))) (node (node (lf 647199) (lf 105562176487435) (lf 7674611229068567592982) (lf 647199)) (node (lf 846771849111306380) (lf 8043681221830785957916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376005711) (lf 9150593969139103825978) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 720657306387382280) (lf 2007267) (lf 2007267))) (node (node (lf 1302679) (lf 918828887084204043) (lf 8560036935707285307424) (lf 1302679)) (node (lf 1531963) (lf 105558888153128) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 1035937872572366920) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 101166478606344) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615890572) (lf 105562176667712) (lf 7674737338654227218470) (lf 8117414157133615890572)) (node (lf 14161584323) (lf 8264979109117012951084) (lf 14161584323) (lf 14161584323)) (node (lf 141302345441441) (lf 16443179016) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178801) (lf 7305604284502109274124) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 7674728321559367811092) (lf 13221798021)) (node (lf 1368103) (lf 1117018061242564708) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 123151745466420) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 114361558278224) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1695919) (lf 918820094950866972) (lf 972886381230080022) (lf 1695919)) (node (lf 7449600047) (lf 85769021210652) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 105558888316992) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 765694402843820040) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 105557411659787) (lf 972886381901168672) (lf 1269787)) (node (lf 846779546229620890) (lf 981896874993221672) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066907) (lf 123151745466452) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 936853181466918920) (lf 3326221) (lf 3326221))) (node (node (lf 10671579287) (lf 109956800512011) (lf 972888581595545642) (lf 10671579287)) (node (lf 55530505150469) (lf 9150485875051465343020) (lf 55530505150469) (lf 55530505150469)) (node (lf 106993846205060452603936802) (lf 747674511809495052) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3522875) (lf 7674593209172499939340) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 3441003) (lf 8560289130689348747284) (lf 1138699)) (node (lf 57727112241161) (lf 85769020833820) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 864793388674187322) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355992207350703931434) (lf 1103509465343000646) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 114359947894924) (lf 9328558120) (lf 7305631313796454940698) (lf 114359947894924)) (node (lf 11215908652483279650832) (lf 864785690750451752) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 123709085524113) (lf 9150566950839874437184) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105589) (lf 118757590777864) (lf 2105589) (lf 2105589))) (node (node (lf 8043492070650799079562) (lf 126450682724363) (lf 891813892295540772) (lf 8043492070650799079562)) (node (lf 106115691405487) (lf 126450683002920) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034767) (lf 1026940568519524438) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 118761215098888) (lf 3162395) (lf 3162395))) (node (node (lf 10805829789) (lf 112159246417996) (lf 1044943977549987910) (lf 10805829789)) (node (lf 1026932878649892996) (lf 8412697176895033917484) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 125909316706469) (lf 118757188919316) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211591) (lf 7674728317161321299980) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 8191029990041315360788) (lf 1335429)) (node (lf 6644080675) (lf 119855827861590) (lf 8560226106682844512324) (lf 6644080675)) (node (lf 44535120453701) (lf 105558888153140) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643239) (lf 891800695404544032) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112711552835717) (lf 3539321) (lf 7674584207470803320854) (lf 112711552835717)) (node (lf 3020251173) (lf 7379562406379015110684) (lf 3020251173) (lf 3020251173)) (node (lf 130306155323533) (lf 102261695610938) (lf 130306155323533) (lf 130306155323533)) (node (lf 958515) (lf 738667307118723080) (lf 958515) (lf 958515))) (node (node (lf 46732801122309) (lf 126452897726504) (lf 972886381498515482) (lf 46732801122309)) (node (lf 12819259543) (lf 126450682724392) (lf 12819259543) (lf 12819259543)) (node (lf 12544308434414017740820) (lf 1026930672914841672) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105537) (lf 999889283538255880) (lf 2105537) (lf 2105537))) (node (node (lf 121506572230797) (lf 102263641948218) (lf 118759605190694) (lf 121506572230797)) (node (lf 1153027620231151800) (lf 94563771777068) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123710025212113) (lf 134700107522068) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211559) (lf 8559955859918876213260) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 7231871355800711905300) (lf 4630585349)) (node (lf 55528894308389) (lf 1026943869403299936) (lf 55528894308389) (lf 55528894308389)) (node (lf 119311039013063) (lf 112155823800372) (lf 119311039013063) (lf 119311039013063)) (node (lf 8121032807) (lf 1103489671985922086) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187975) (lf 123154362793995) (lf 909828289865531414) (lf 1187975)) (node (lf 8707709974640019669132) (lf 9150485866255372320796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 1116994970223198266) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 855765297221763080) (lf 1859763) (lf 1859763))) (node (node (lf 14563860629) (lf 94567328825388) (lf 891813892027105312) (lf 14563860629)) (node (lf 11585104751532957909018) (lf 105560230330408) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909905995) (lf 1008918473160163404) (lf 52232909905995) (lf 52232909905995)) (node (lf 3482023) (lf 118758664650760) (lf 3482023) (lf 3482023))) (node (node (lf 4228128799) (lf 1008911876090232843) (lf 972891879862042662) (lf 4228128799)) (node (lf 15235342531) (lf 7379562415175108132908) (lf 15235342531) (lf 15235342531)) (node (lf 9445746397716005191840) (lf 134703730999304) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309873) (lf 7305631306099873546252) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3375461) (lf 7674737328758622568468) (lf 188423)) (node (lf 10847144904496058220550) (lf 136348770959466) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291179273090748661770) (lf 136347495612468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899593) (lf 134705745166440) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214731789) (lf 85771235803164) (lf 972891878788300822) (lf 2214731789)) (node (lf 12819226791) (lf 8486484144393913319452) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 1035933474257272896) (lf 5436448841) (lf 5436448841)) (node (lf 206716307161204) (lf 909809593067159560) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85231410240267290920763402) (lf 112155286732811) (lf 8560226086891635212320) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 112157300195368) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867162) (lf 136347495612500) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260687) (lf 936856480001851400) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 981894675969933323) (lf 891817192172601406) (lf 14966579351)) (node (lf 112713432342723) (lf 9150503889449974857772) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007363) (lf 134702523580428) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 828755799320117260) (lf 3309887) (lf 3309887)))) (node (node (node (lf 614411) (lf 3375473) (lf 7231817313704694988822) (lf 614411)) (node (lf 7046766601) (lf 774704903586414620) (lf 7046766601) (lf 7046766601)) (node (lf 1495239061920104460) (lf 864793390150582330) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 130307430383788) (lf 118760812798026) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 3422724115) (lf 109960491499560) (lf 7305658335394219212826) (lf 3422724115)) (node (lf 3557187603) (lf 94563771711528) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322190992) (lf 1116998268758081600) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007277) (lf 101165807435784) (lf 2007277) (lf 2007277))) (node (node (lf 1286173) (lf 136348502523956) (lf 1071957877390688292) (lf 1286173)) (node (lf 12953575599) (lf 1026940568519524392) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393756454942) (lf 123152416637014) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293467) (lf 122060286967816) (lf 3293467) (lf 3293467))) (node (node (lf 15100813471) (lf 1026932871938015243) (lf 1044946176573243466) (lf 15100813471)) (node (lf 47834058006599) (lf 8486511174787770613804) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497435301) (lf 1103473178237517846) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342663) (lf 972886380558991372) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p37413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c3bbc8a10eed4e1603c80e1054a010c0475327802e4c9c3d2412d81f604b29c1c22304a1493e042924ea703135431a40bb81de12dc05d475f8ebe02ea9bfc5350b894df626580d88e771cec049537b840a0e9a399c05d01760174399537984e64b8a9abc0f926ad4dde3fa87428e6f017403f873726c94dd603384410c4a10629b9c47309f94d761d8935ca5ab0b3496a53718fee2026451880888db021c236536f80ba02ec3ac88a10e8601c40028296a6db01740378007080911c60438470a6d710b42745319838a01ec98c53698072024a97ad2f501754d6607384bb26b14d96259805d07624d929b3c05d26cb109c203536381ce130430893588ebb02ec3ae874700e14d862da85008ec71d8c05d535f80ba04ba9aec66d08c54d6e3a38820a6b309fc214873180ba1cc23eec0bb0ebe21f43ee836ea6af14a409953558eb202ea1b9c33b06e50a5e14b825c911322a444486b4a6a716d49a8c43f0a014d3e02e826f007a01b29a6c7470f754d2e072934984e60b1c971534780ba00fc217806ea5c70174980884b0f4a096c008800525c54c0602e874b0ee64c0297ad2f504c14d1643e87dca5cb02ec97281f2a6871dbc3bd472d802e02ec396872a8f5f212c3d752eb810a4baa9a0c0d70a011fc644887f0a67f089415e47ff8fc21ffa99ec84b0efd1cee39d80baa677013c1559339844a092a3adc75b01751d9e01d805d01ca0604037876702414cde98981eca66b017406e808f00de4cce3a3875285130cec14453318a1615d42a2532f80fa0a223e7c8a90f9d4cb602e80e5037a07b4096876f0f254cae41287e10ead104e03484c90766104a994c8970fc94c9e42587348dbb1b74992c6f5112a22a445347418e8220ba281c5030b2d4c8e54d811d193d20ee454883aa643110427e48979132225a3b0c761017520a64548828a63f1b3417d830ca63b08341d1531b85f60c2a3b3c76711461d1298cc10302654c5e26680d8a6231b3417d93108f5322843d4531591221e82989c7930e8f22443a3530d80c209cc98652f780be04b2099c05f01764bdc099531186164aec19f47cd91661f32987c6cd06161f0c36e530d807601b23a8c8a30ea1494635a86f524a2221a982c79f0f57228c3d552f5a5ea1e82979c06126091e760dd81830176024439dc75911421d3a39bc7ff01761cec3b147298f3a1e9439487370e861ff497947f98eba02ea398c0bb0eb21d7439487310e861fe4979d2f300e14c2e05d84070eba4c2644887f8a60f1e9442587fca60b088412e5303876214a4206530180da000c09647b9811e0bdc3a888a30f714bfe04392fd898e036297dd2f701754be639980ba8edf22443b752f78ede4bd6448875c8e671ccc3af47bf8e6e1efa979c007080d1dae450876aa5e3017c01e80e5110701b43bec0bb11061d0a3b8c87d0ef91cce399877102594b6696c80baa5bf4b7c3ce52ef838604b2976c8a10f391de64518778a5d7089414d47f591421fd2396c8a30eb500260b087790efa1cb4399875b101a02ec004845ca5d31df443e880ca5cf1e3c0f752d9a5b21d82972c8830f1d05e60418178a5c704b403692e18ed64b7e4508742a5bb1e4496dc8a30ecd09560428254a4ef021c93b52d984b64b5e39b87a490eb22a443a42978f4a02ec39b876084ab0b6c14b424d849a007c12a417d810605f296ac22104b505f6086817c8f6f0bdc05d87b7110722843ac473f8e7e220a969c0690766105a968c0210066092a452c8a50de94b3e041817ca5774aec3e6422f845a08bc36147418e822272966c15903111f0e44a873d91521f0a36fc6df0e7a22ac36386f48dbf1b5436388970dbd4b2e36585070a394b2636b84030a594afe37a8599257e229a375c6cf0e460cc437552c790ae1d043f38394a58b49ec01a52c38b2e1b2c283885310561472960c829257f22a442852bd83d20e523e2c7c5072a1cf43f252bb91661f0295cc30d24fb1bd493e87c4a56f1b1c36f52b58f0e20ae44c882a907320e44598782a56722cc41c488b8d6a20f444c888a906722cc41952b186a60d541838294a55f1e1c956c8990f894aae2b88097041606ca954c23305ba0a52953c2db05254a9616c8294a5471654281c8971132214a27cc4f9018a140a950c71b0dd14a7e36585070a354a7600e803107dd4a6e1a98357010a089416d8294a5330de41a952618776498294bc087099e0eec23852959eee10947b5529386ba0d5a948c0c1018a163a3ecc8a10fb14a3e38f928d86c21c2a945c06908254a263fd928790fa1dc2942c61d0d854a0e06580d100694a0636485f124ff1bd4431927d913222aa93dc22704521b0a93cc069099e104a93bc4d108e149d626c80d8a4e715b42555271899649be0ea858ea4db00c4094484591422112935c0bf019a0852934c6cf0dd5499e2d5926589961402931c0d30429498604384cf08d116c62dc85b10e15497e2d4859f0e154976264806908720ecc20a525b8ae20d9438552598ae21c2a92bc6f108b649562a192538dea20e4928c8b31149493e16e8296a49b08ac149524b8de2116c33a52498d8e1b742f5889510c322a443052478ada1c2a27bc6f108b61522277c4ef09ee0362922c6c70daa1b7a921c11502ed490636386df0d4e0c2a91fc6f10aea142c2a146db8d8e1b6a91ec4df09c6354291dc4030865) (ReplayFast.packedGroup 6 0x39c13f842f00e11f7616483930fb950c60708479008a024aa17c0e108f2011439d542d8ade06daa15c03f0846101c802d37700dd3fee80286151ff550a6266868ea84f075c0868174a84b19f425654238aae490aa10c5350b87170c37d85bca7db023c9f681eea83f0e4c0df9336a83b072497b541b81c6011423d8092a83305d40bc81150ab94c9e993825ca82f112c9815415807a01c2a09c53d0b1d504601881090216106c313c6270d850efe1df83bd0d85503e96f825ca81b16d427c540b87720fbaa04c4c90829501e2ba81eea75f08649d7934ea60f4c1c12f5405887a1052a01c18303d9500625b8806a7ff17f4335539980a64e6443c53fd807210b423d806f27f74ccc04852e78ed64b9a9fcc5910b1d4fde2398090a7eb035c27d53f38b56085293ac1e124e94fc61d58404a72307740329390a7df07bc04893ed8ea21e429f5c3b907e54fa618f86c2a4eb0b8c93a53e789aa1062983d30708154f963b48752a7c74c4c0f753e189aa4a2a9efc2fb06794f760f793db8f261dbc09653d988f602429d2d3a50ea54f5e0198250a7ab132494553d3887a4a2a9e8c62108354eae2fe93aaa79f17f49e6c6e50cd54f2e15a82b30e154f263058668a78f1f3445253c587664a2a9e1c529025d4f0640392e6a77f168c28053bd82fe04a29a1c12f268605829ddc3b308354ee6012824aa76f0cdc0af53b5a4f6094a9d9c74700e14ec626b83b308294ebe3a192ed04b54eb61d584068577132420d42b785761c1c15b53ab876610f41f953a9903a13a29d3c04f01e20acc0d380a2a74b4c5412d53a38bfa0fca9d0c8370d694e7e0f7939d8b2214ea9cdd2b30a854e660178128a72f1dac977536b8ea61dbc97b536981e6126c053536787660fca9b1c6f50fd20e521dcc3b9076e1b0a9afc04f056a128c053535d838e201a9acc06d26ab4b84977534b8e3649a299ac8a710ae16523dcc0e100860a943dc531981ea13ea988c819114d4c0e3728668a5eb09849838406817703bc05d400980fe0022936c02124d91ee603c87b88e7701e439d429780c20a5a978c06125e91e7606f879c916701fc9ac48b1858e4d8a39bc4bb0e6d1ca60318728915f06f4978428980fa0a22456c0e926d522ae03f935c91530b4c98c48a3897a4c0a3b3c0fd0ecd228603c9334825b06f40964899837a4d7a448c1bd2695223e25a9366910b01e49b4487d8de64c4243cc053049501c602e807080db0174036407380ba01ca037c05d00dd01d602e80748ceb1bbc33a46778dde19da339c6ef0ce519c637786708a971bc42a545478de2151a2a1c6f10a8517b636485ec8bdf1b242f7415f80f6057a12dc06104b5024e03c8092851701f4145416180f605820b1c07b02c510260318408880f018c203408f80f2023a22fc07f08bd10160318404881b018c206440b80c6102a12fc06104bd098e030826284bb018412e426180c20982097c05f025d04c602f813088bb01fc22e446180fe1182048c079012121ce270847c861f1b34187430d8d9a0c32188c6cd0621148636585208a3f1b2c28f451d8d961472185c6cd06150a3603e828c88c701fc231433d8de60cf22a4c6f10a911516378854486871bcc1a143418de60d0219fc6f3067d1b8636386e08a371b2c28d45f18d9217c22f4c6c90bd117ae36485ea906b226441a48639132218a438c8a9111d204e45488128f0b22a43c2472f91221cba42cc89110e11da64488768900f22849aa472791421c9a3f5c8a1100d1fa63f587e88faf1fac3eb47cb8fd61f2a3dac7eb0f691e363f5878c90af216442b484190b2210241bc859106d20be42c882e9033216440c480590b220123c5c8590f1521b6442887890d722144364817910a205a401c8851005219644288648e7322cc39c484d916621ca425c8b310d51f863f0884c904b1f8441247f38fc21fca2ebc84b0bad1e6e425879a909321f4424479590fa1e52395c8a30e551fbe45187ee8f33228c3cc46f591621bd2453c8af0de9223e45386f4911b22b437a488791561bd235ac88f0d69217644686b48e73221c35a45d790ba175a00bc739002d1cd639a80168e5f1cbc00b472b8e56005a393c727002d4cde072805d266d4e5619d81c5059e0dba96ac06125a94bbe081805f25dd4e2e0dd938aa6eb13249ba531b8d9a4c6a998c6f126614aa604292a8a54b021495252a7810a4a9a950c6cf2541499e07a926688d3021c23440ab810202aa053c081014d180e368860288d7021c235446f810e11ba135c06704d50a6e042829a852702141494295810a0a52926c08524990a6604282988dcf1b3c373441580d21052052c0810149028e04080a28153020405446018da21802304c6d10c11181636886048c0f1b4430346e98d9e1ba2376c6cf0dd9490e041924282ef020c0bb4175810605d20bdc08302f5105e0348416883301a420c5279877649e29c9c71d0e154e461719316a71f19e43855337a66e01b29c6c29d04954e2e03d80fd0302057a986c49b09f91ece44287b28737039c98641af87361c2c33c824e835b06bc38481aca67b0b24075839305ed49c633e84a48eb316ac93840bb8176164c3ac88a10f1e0bc40f9441b80d2106a980d3010fbf212c3ef47a5a67a1e923d0c6fb0e120e7a1d2c7a111221f6a1cec3a50dfa0e729c4c1c925c5203e3f0880ea70f)) (q (ReplayFast.packedGroup 6 0x20c2a89c03900d9544638f87168c37186c361550f911a1cfc34c550da86a0afaa85c88d10ca17a2a84c86d0ce550fe25d943eaa0f006c0158250aa0b239c33954ed8de621c239ac6f329d9175e2eb8734aa071404255550185f64ae2a7fc03900de4ccc44254fd840a0e82a7dc081010615bc10381b28e831d0428e49eb93d6221aa7cd4770a3553de36386db112a53d643088710d5217aaa79c2d9045609aaa78d2e125ed53be5b48b55079e2d12a76c283114a1f3419e54eb846208cc36154e98dfa1bdc18386c304660d5aa73c07d058a1d82a72c22304d5538ea3d836501494dc69b88462a9c3018410c8726a80b0ecca0254df897e0ec430a840ca9bb01fc25e8806a9b709fc8d154d985a607343fc54d781c203ac74e54d583b2534e1a68174a9a3074c06c54cf83aa0362a66c4d70831532e26484fca99308941495241872a1f8c3f2873d112e4902a63c5cb249153162848544a987172c2f749fd80ae4faa4f2d4af01b2020c1ab49d193ca27441e889fc93cb0f4c1e689e4a98311dc23a8f92a97f1cfc44d5005a00a1012a5ec0f501e23e62a5dc03908ee0242a5cc54108b952de0e1810302bd52d62849256a9670a841cd94b1a666023a9fbc857114d4fce06e803927e616ac27d817f27ed52be04282db01b152b62b581b4a95703ec0818f84a953044c96754a78e561d12a52c2a104424cbaa51c5fd04a1528602b8034a93f1c74389549d8bbe1b0a1d2c3a506e1526e162821b053e0a2aa40c4cf290152660de92fba5f604c2a4bc34d254d214e2ca885110a620a444b85210a3a108435286daa92b0dd41808350a92715c405081b6a92316fc2e0853509f9523ea478b230c9631baa47c6530c8e2c72a46c5c90bd5522e391870aa913041c0ba54878f0a2142a42c0f309fd520e19a9268a9030eec20a547d8f1a06321fbc5e910c621da1f6c3ed00420fdaa3dc0f3014d51e60288491076a0fbaa3bc82f114d51d641488610bd21abc28d547387a61202a35c5690142518e0b681b4a8bb22944268674a653223443686769c331af4301860100ae0edc1f74e0f8fa24ab498f4a4394861472705c56b14b137463c588a694b721442ca4a5982da157a527c5dd0069290e4178a37913a4ada513c07b00fe5154284883d13d720ac28e47898bba176c01a454f94b2153c377871b14b61b1c03f807d114a21c442688950cee1a8c95b454f94b21e2441f886d0a9e290c4f58a370b0a01fc03e867514031a0438949eb8de251ec3c4499d80fe01f433a48c186ba1c2a43dc6d5256e082e994839483f7082c0fd80d88a97142c2a547898a9e290c3c4807f00f201f44608a370b0a26745008a270e2e1c4c171868114b21a3c33a84cd10ee21ec2dd8897103211fc26f89eb0a66491452d4a15823a06324cec54f14861614389854f148616144ce855d08ca1a3c4e3c2e30e2d26762a78a430b0a1c5c38982e3133a1194347499d8a9e290c2c287170e260b8c3408505142a01fc03e8a590d1e19d4266887710da20ac28d83c528d61292473c86d1119230603d807f28e91e2603d807f0ace51d451b46c586d20e5234fc7cd0f05153ea3188c100f601e403e854f0d3e28dc52789c728e626743c4870b0d721b1436786bb14b62524a2d88e702da37442af8e0b06a6383c70c858d0b160b6ca268977829606c24a4c7870f1a225c490c6f50d424ada3c4c07900fa51741ae8789129225dc3d982a704762482a39d4730de601ec03e9476949f01ec03e8a4f133a1bcc4bb86cd1b4551de4bb8da3914a0bec3e68342949f518c2a7869f146e01fc1ad83790e161c5c36286cf0d761b4452d9299149e289c2ac86d50c8e368c36e469f8a9e518c34f88e70de201ec03f94770e161b144528a1525665152a3bc6f100f601fca3b947b0a9151de03d807d0d3a1acc45286f50f9a1e341a1945b133a0d6c4e3469f8de2153ca31807b00fe1a7ca3ad45514291a7e03d807d10864acc3eb88a50d3e1b141a1870b06be26722a7c54f28f2239a2a7c54f138e01ec03f945b0f121e0c3c68817256651dc51b86f10a921a7437a454f80f601fca3a899d06f21c5c2b9947d146e15a42a8854f14023854709947fa62251baa3ec07b00fe1bc42a3947b908251cc453547980f601fc2b58571142a28dc500945528de205c41f54758de601ec03f807d28ea0d041a183690d3e1c5c44688a50ae6205c9598547146e51dea378569140151d63eb86f528e71b2c50a547185f60d0aa36c2250529518ea31946d28de280433c8a5928ae293aa37c07f00f25182a36c07f00fa205c52c86ef0cee1a6c446545780fe01f4a2b546380fe01e443d886d1032518ca35c67914b2293c37786c9111951a638b871506a20b7426c868ea8cf225c43b5465a64a4adaa31ca0128c3138423f545f83c60e8aa2dc07b00f2516aa2ec07b00f20d7c473945b83d2062aa2cd331107a225c95b54578b9619daa2ac5090a91514e40b87888ffb01843fe930925ae51463fc800d04b9513e03f84bf100d513604080f101b1512e00e824aa89306ec08185410011511e1d9843b2515217630c886b10b9511602880a4a887014c12853f381ea4fcaa20c27f287f0ec4214943d880e50ee9bb8070a6fb075407a937ca513017c29488a3251204baa1cc76b0e9d50de0c3808e86df0b241c9836ea86b1b441285433807e) (q (ReplayFast.packedGroup 6 0x582606880bf09f9575e08181bd01ca11cc24d8f9d1d97060c9f24ebf80ce0b1c75d4eb99d7a3ae475b814d1d913ae6765806503c60544af1806503c605442d18ec72b8a1074aeb93a31d72009c00c83f30be63af40118ebf0b0a145a75fc0671d76369c361832f06263afc1c9826d11f5214e20e80d1017e164427188532c12583e2808ec6ac1b1fec98492870ff2002c09756098b225822b05c4211ebd58262718853083a034405f96090a023d22b04c14b10a6034405f841d09c6581e2808f76ac0b176430155ff804600642b88128abf719ac33485d90c0d4b66163805b25b157c6200825ca54701ec3ce485390a64a8c0a595f0a54757ec31b84e32bfe4a8c370560385a64b8aaffd5ff084657ec42984e3083a565c06880bf00ce009428091bf243658048c6826f125558062fe9442abff138c20e80d1017e01a4afe55fb90a657c4271841d01a202fc03495fb029657f62809228abf710a442995f109c6107406880bf029657de280923690a7138c20e80d1017e214cafb84292bf3140483855f789c6107406880bf00d257da429c4e3083a034405f806910a657de280905e90a7138c20e84232b2a415c03390432b2e4e8c81b826f10a557d601380190da20fcc6f955f3a3e610a490455f189c6107406880bf2bc6140490055efabde10bc21191f6abdf478c21491ecabdb47c4ad1c42323cd4e8e01380192745241613995a290a724ac4298904abd706ac05155e9804600640cc8128ab3317f4acc53e580724dac04850f7830e4f927dbcfb721ee06147df4fb7830e06047db55e78ed64bdaaf2c67d014212baaf1c41d2bc3565c29d55df87621172aeec0cd004605dc92c92ceabb7142428d882725661f342a28181271607b41b5833cab9b225439e830aab9708fc98d55b7ab6e3a740c28ee8ab6f061c0c08e9aa7cb02449f28122ab4b01e403f88b91d4a12447a3559d917a04caacbd5972b72572cae886e52b9a576c20e806900ce009c00c95a51e8a4664ae183f32b3a56daad2c41d00ce009c00c8427083e3c8c7a183f32b6e17f4ad255db9226576617989bcab9f570c7a255cdab7214e403295b92ba21b94033832905f20cac1b495cb135a27844ad89d513b6573c3e487e700ca0c34ae68394abaf01a476684251d8550f600a80052879575603480651dce109476e55d380d23c3c2128f04aba30ccc95055cf80ca20bc42b92cb0b2e573608b81e3029d56be1af95aeab970cc4ac955c9807e01bc1ee87ef0e894b2628392c891ab275408e88d4ab8f06f440355c580d25714213842d20a957160348ec3083e3b02ae1c427085a478aae0c027003217e41f955bf8cf64a3aadec3312a9156ee33d870aab730ccc9a555b78cbe138c47e44538cba114aa15c3ab285556d64aa823f13813ca603480671e5209e48b3516980ce3cb413c9168ab2f0cccacb55b3aa5a0c2aacbd597269556c600c80250cf219f4129549386ca524aad7c56b02da06c2ad6c403121556ae1bc835b074556a62b5870aab4f019c032838706020cb2ad2c26d1e2d568e0338f2304f24592acbc5390666565aad0c06900ce566e2ec8630ab2f034405f8069004e0064950959b0a0247c4ad095a307e6565c485840311f9568e7a4806923e2479c21188fcab4309cc7a4559f80d23d141379176ab3b01a41398f44ab37034405f80670a024672accc019004a0942427d2c90b2a20cc42755978cb2247aacac0d1017e1402ac9c06700ca0df4195455381a2009c243855308d15436381950ca6db1d243fd842726d90dbe0df836e8e531ca412e559185360a54ac7c3012b070d741a9538781c6071c0c2854127b24e1cac1558d84320b5412e40b9880e02e412e53b389d24ecc4105283a5061052ac5c4d70829562631294e4ab0f44c42139132ab0b0ed4234558381fa06140b05581859603843fc557f8aae4b3a92cc35f24b155f602f81cb0ec155ee1e186c2aaf315649304263859a098aabbc05507e94d0e0e1810303024d0aabac0530c0d082e10586e0a9130664a44557386ca06cca168107259d55c626983c308d555be0fd955caadb22344368670aad721b441f5569909a1f02a4ac35b2929559e033826b00560362ab2c8390315558e1ad870aa51b1b4c36d44558e4a4a3215dc45105761152ab0c3d12abf172c2f455178d4a1a9ca8b555d8ade1702aadc37d2a214c7638386f9263955660e994aeaaaf0f44a3a45198d5e14642f755558e0e1c140d981b1009a029aaa1c5d92a850fde2e583f70ce14c469888872aaa71a0c2e78670aaa30d9433e80a10579553e1f083e9006902ae02880aaaa571b34a95554d9e46465c2119198aa97464c8cd866d2349248e329863f1245551e3669546aa931c8c3745547910e4ab4185554590e21aac28e540fa81e01c2aa1c65b0c0155061b48714aa7f0a947ef52518b921b24928553d810e020c2b58560aa77138499a5539a7ee165aa9bc211074d1ad635a9535905e146a815c5710955408e815902303063e3aa93c5672a4d54ce18695318f96227c95b552f8bd654b643287c6aa430d8c04080832a4124763298647123951f6a3e86f4aa5749f498d55258d8e5492a94c5cb0bd5549e04380830b0a1582a92d3252a47194c36d55218ade08340d9551f88b619c2a8ec64b0bd5546e22d8542aa33142428e55178a3a545618688318f96) (ReplayFast.packedGroup 6 0x9cc6fa961122ba581ab0ac41d2c11584613988ee9f870b1c139802508e6121490c8fc32006580425d88af1f994866139916181ce00e48b04ff9883a108c8e885a91ff258528e8d0631cd53fe6211841d01a2033c05f806700ca016c012870b1fda488486791af0b5641cc07382c7229a13f490c81bd08e619f424f84bb052a3fe4b0891d0ac2b109cafad5f5240116e66fa8a0d142221e42d485b900d210748f99229085a484caf595f4a5e70b3497945b99422019403490d7141a21e42dc85ab22ae019c44891b89fdb034405f8fecac2709bc9d7561180724452b03c2f111f557de0118019025148d61529161910a4ccc0364f2984e63ca28aec02300320d8c09450e784de4d622dcc069245916a620e80d1017e019c032805b004a039cafb8427084610a4b0382730b52488491a90e7247258042dc84fd23224584239849b007a06f4200900c8b5301942d685a922ba224486f5607a38a16a48df55f7a05257f403488912bed57f6034806521ad57de91685ad22ad21e65088a0d1bea01a443c8f6b1e9610747bb841f1ec257ac38e95f5828e1712af5c027003215b41f7487994223d2c20e80d1017e21e427e55c19de224ce1ae817490f328346fa8a111efe24cc6e1887888030b1c10c82a5080156c605f80192bd5100639d809308021d4c98a825c90f321e423985ab0b52167c20e80cf00d2019402d80251ed63b8c7858f1d1ec206f402584211f0256c438590730cfa127c7b982951d5e12ecaeb80df2b4a1ceaad8c707066657ea43cc02300320094ad88879286a570492f4933941a37d45088f7f083a1264831925f1266008c00c802510f257061b28128926737d45068a111efe126420e906324be008c00c893306be04a2499c49b2b8237d420e9063093228345088f7f24be008c00c812906ca24caaf1c3610581575e03382c7058a3c82ae0c0cf004a0a7414995a51d3e0a7c7514933927224cc49786cb0de65402ad2c2a1054a3c52a98c9b705e224f2831c02700321b441f94fed893213f2508ca0d1bea3fb450885a320c54456150873a94233fb46fa8a1120c7052c7a64a119bea28347f690632a62107403380650b4e16742d28a11083e052c7918ed91b6e3d0c77f90770e1657a47768103058e107c7a1841d004e00641f784732b4a019c7918f4f27463c5c10c80ed00ca3b640de84b50266100c13682969e3312d402d91151e7201f416688070e9e19ac06880bf004e006433c867b0bf6029c2358f191d4e3d741518477012544560678025052a19ec3354a119fda44546fa49f782da0c041a949d193a227dc1e78a10aa63109488ac14b1e91418e7f68df500d2052c7a24fed941a37d48318feca0e7034405f848909f9418e211842d078a01a483985a320c541ce034814b2bd93fb65068df510a61074034806700ca016c01380191fda168c2d3859d0b4a41cc072814b222a0fcc83b86d10e1657a48a191f1218244448ce842900f6040c90293a322f600f410c934f0e861dac39383fb1131450e00c841d01ca01a403380650046109c21890bd23ee46640de93a322ee4d3c3a48795277a07ba88ad5c323cd4316a98931ea0ef009c00c83f30cf20fba839c06902964504213913ea0df4524213914a9fdb3fb40a5814922853fb60348fed20c7052c8fa4fed883a109c83185af0b663fb40a591eaa0d313f433c866a9fdb0394032802700320fcc1f786d10cf211cc24d870b029657a488a90c51fda040c0e18ecaa0c7052c901504da3ce168c8f54a0dabc62832813c41d0a752836826841d01a202fc8138a0d1ec2107cb034a0d90a6565c5258a0d204e0194771904d083a01a41e29595252a1b8444a88290a3e1494511502790a6413420e80d1017e109c21490632bee034405f8067274614048df90272319418e2118427083a034405f85012435413620e80d1017e01a482695e31ed6484c21695fca0af0d944a0504d90a637d482684db00d2009483190572051418e20e806900ce052c7a29199086247dc9d1959f122541364298df501a202fc20e85012099416e353830ca09b01a4033802523e246dc7b4814b2099415e7b5904d9d72412eb009027231140a6034806723713ae69148431245d37d64298eb900d240a482f8df500d23b0c21890652b8a019c820841d2746409c81a4df59d7201a4761902920be10c4832906101d257146fa906300ca4064033904110a6107405f80270032169c2ce85a5205a06f49d195c107e640d438585e5007a0864137934f0e8a1d243cc8795048a07bc0f9829d02fe0e441b380a31f2a060c1519025068e412a823c8951052148281dd5c5083a40c6013801907dd40a60348eb920c6407c2d19060a03f1074aca4eb9883a034405f8eb9084e10a480f907520e24efc83b501f9d72214c20e901f2b2a40a2817c273122540a6211842720ae40a4acc9036a053019c821902784de244a80fc41d1d72108cafa842710a602fc0338065004e006480f90292036410c82b906d0b4e16742d2902f01ca06f49d195c107e640dc38585e5007a0864137934f0e8a1d243cc8795048a07bc0f9829d02fe0e4405183671f32060c1519027068e4132814c0650b4616ac0a8501fabea019c032907320de411c80f905b0b6a16cc81880e52c1211cc24c84852bae41a481484bb0762577429e845d10164e8c3a3934f2075)))) (q (q (ReplayFast.packedGroup 6 0x19c7d78ff90936124400890429ff3019c02d8f991f1612147cb8fd980fe430a7d7c4010dca01e429481cb0982107433585fd00ce016c861903304f2242a200c4730982019480d849b0b6a3e0c80881c100ca3ad406e803908524084033901500b600640128273058e100439d8fd920253b2627280bb083a167c0328ec90a52565480d4ec989ca167c05d84c1083a019c0328ec908523ebcaca901b2086072c7fc8f9909220046833807f058e09cc07392d9002204ca7fcc41d2b2a11cc06e803900ce410c02d8019004a09cc16384010e7640dc7ecc29d0bfa093a7d7c0d1017e57e2764c0d1017e583a272c59f017613042d481af00ca109c75a852909ca164c0a68eb689cb3ebc2728ec89f5f01e403f8e9709223b12764cebf00ca3ad40e5805b0ec622fe3f08580817716a40d7859f00d222fc764905f00d23b0c2189065083a0534816903b00d2019480c8ec31d96072c07480672082016c23980bb1f2a124482e94dd0e864e8c9a79034817701a403290191d863b2c0e584b701d2016c03c803901761cea765c06700d20b1c8204ec98b52287e0a581ae917f16a40d7859f083a407c0a585af00d2418c7f685b30e1616d40138019205a22fc1f74a0d819a008c967890f86be05da45fc0691d86019480c80e5039616442b980cd08e6121424d905d1f2a01fc25e8039117e4094487941902fe4fba487c0691d86039402d8337068a1f7482948bf81ca22fa2d4c41d20c606bc2cf80d1017e01a40328027003216a45068fed07de11cc24d890f209e42f47f381cb143e1402518c7cb0621287e0348f4501ba019485e85b50b6644fc38595e9117e443a487ca0d083a009c00c83ef090a3fb42d49063035e167c2b98065121e3af476c8f470a5256542d9870b2bd23bb42b08541143d243e2cf8a0d083a06bc06880bf00ca10a448790c70a523b24280490f946210a4506841d004e00641f784851fda16a483181af0b3e15cc0338065274656542d98ec90e1614a4af490bf214e41ec84d85610a8209bc4874ec9878a14dc5028a2d208e1b82518ca0d083a06bc06880bf00ca14042da814e941b06bc2cf841d00ce01945068a3120a23d24860919d0852072c2949205274605248bd9141007a09bc072806d0e861dac0984a318b3e28342d481af0ae6109c75e81491dfe164c518871d0b8128c603288791db128360d7859f00d2413c8f88149227e164c0348f45228644fa2d4c41d20c606bc2cf8069004e006438286fb07de15b424b8569091a577450685a9209e47c48f7910f0a8205245188593227d2836382802700320fbc37d90630ad2577424684970ada3d2475e8f471dda15040a48a310b263bfa2d4c41d004e00641f78571092e008c213812920a106be0d7841d004e008c00c85a90ada15bc1f781291d9116a62d481af083a034405f84fb092e2834764c0691d9241842119058941b06bc20e85a901a202fcaff84fa927b07a42cd48bf82063b2a2d4c59f0ae601a40128fc31fb216a40a388bf10a640a475c922922ae10b42c9904b242522fe2b985a9028e16e40338065004a28342118427243646fc86f96010a524634137890a8b53051c2e141af8b3e019c0328025035e3f642d48853098216e47bb8ee31e5e03bc163841f0a523d8445e96012afa3c7496b85bd843209b412d45a99f8616a40348eb9205215cc03280252452435c21684b704e60b1c9099601231216f40a391570b2622fc45745bd828e16f22d4c06700ca009426085a90846109c90d91bf21be58040e5852901ce09cc8c688bd04324b620d7c59f0ae6107406880bf00ca016c01281af210a407c881842308524744801893d203a433c8748ff901ce09cc7f696010b62428427e9093007a11cc24d81c108023eba49ec59f220614a420e81af210a407c211893d200715cc0339045235e3fe4801510380d2019c8dc806900ca440c86b513585424752881c2c7035e09cc073859f03964b8a3e1c6db0f860c32861c0e704e60b1c40381330e86000c0365085835e01a42cf806700ca47cc861919f20db14a449ec273121506be7a5901f1d92167c2b9841d01a2033c05f806900ca00640128ff91b863dac771852909fa41b437c867d093e16fca98893d052a06bc757506d9b864e4a0d7c1af2b49400e8318fed27253fe637e81470b7d3f660348ec920c2109c8364fc380d23d2c8f98427240116e62d485b89beb484c217922e9423108c2149222941b01947858f771dc6164c43cc5291445214e0348f6a8b7301a494a8f808b53109c21492368b3f10745068a1110f216e421384230b5257ac910859f243516a643c85b9084e37d45068a110b5257d46fa8a0d142221e42dc842300ce01948018853229a433c44891ae91df088414b48539bea283450888790b72400c214806700ca214c8b191c7112243a2429cdf5141a284443c85b91ff2400c0338065004a214c84990af2c0209cc16390a11f8656c47d782a511dd3f0e0328067215e086407280cd00b60d74a44908500f606ec9a7874325da57c440348539bea283450888792006214c033802501ce3f0c89a9601037a45ac01e827900da1d243ca81ef03e60e4c8d4915d06ba0d14ad8910303063f628aec0cd00ce52249ac9102a00716ac0a392069f8721e42dc8a111bea5854239848522ba126c14e8fc3243201fc801515d90f2) (ReplayFast.packedGroup 6 0x406e27188e2a033232438487030dfa06bc00888532032138c7948912a033039401d806900ce01948db90d5223a439c8c348c9835e01a4033893311923ff47e984e3205d404e0088117200301940a748c98022061c4998941035e00ec066806900463f9c2718ff102ea0d741a388c90542474a7f8c06700d246dc067802506be0d9414991d3030e039401d94b29fcf06f407293ed20060a747b6cfd91e512506008806900ca43547d484e3128124ce06680bf004600640ce893301452506067806900ca00940c388e306be0d941498941054242d2708ce11037a019403481c121b2004408b901f0b460542708c41d01a202fc70885009d974ccc1cd4e11835e0044072803b022e02fc00c8e110f261d1c0368ecb1eda538c7f380a305663ca27f3c019004a524c1258f289edb1d1c034841d00ce3db47208ecd23713db60728117083a01949a78f6d02a23b362d78ecc9edb01a400c8025286a38aa765c1af0022039401d87930e8e1e443a8841d01a202fc7b68ecb26e602427ecc01927713b2e03480671d953db60348067030e3b2e1cd8fd29c2316440d7801101ca0334034802303de07cc0bf81871c223edc0ba8ecb068a0e4c7f84ecb819a05fc0118069002206bc7088fb702ee159c0c38fe7083a3db47f68ff5085e3ffc80085a30dca3b2a7b6c0691bc61c2c2d98ffe9c2306040bf80cd017e008c00c80a50ada126c2458f6d1c2205dc05f8019014a122c2b680691fb21ae473985a30ab93f6605f8019014a15b408b841d00ca3b340a84e1180d210747088ecd223d3db605f817f0032028c0c080e500760334034806700ca016c01182af05660d740ba911b21f6441c88b90ff21020eb49a780fb1de21d12763c1871d8d3d9e05f80190556028a778c07d04421caa76ec0411d8f037c04841af80d206bc7b54ea9a4e60fba21bc7690ef506560668023032a0d140ba41af80d210dc7b481af1e8a004420e80d1019a02fc01380230032053476e8ec70b3a159c2b6856f1eda05dc1f78469014a3bc47ad8f671d5201249c34edd8e3a06ba763c01100d206bc2c88f05086e3da40768ec71b7a02fc00c870b1dba05fc0c38ea9014a19f40514edd802201a421b8f6901da019476e81bd035e164402d93dc9d8f01a40328edd037a016c9ee8069030e3aa406680bf00d2008c00c817f030257040514ec3830e4fba429c019004a4f2c1254437835e10dc429853700d23dbc32880691ede1954495443780d210dc7b54a1f8082037c87b44378c6e01a426d8f450dca10d4401889b0dc20cbc49582f3139906be0348f45066601a48138f6a8023107406880bf035e140421b801100d2287c7a28f43083e3d2250fc011086e287a75ec0691e063c2420f8f049d6f01a475b8f5b1ed210ac7b74eb79f5e3d9420f8f7a943f287c7634eb5883e3cb22cfcead083e3a9a0d7c437002206bc2cf8eb51fb216d40a58eb69d7715cc7654eb58b3e10dc00881af00d23d147a18eff083e16d47a4459f9d76164421b8011035e167c20e806903823ad46db8ebd1e8a3d0c260841f1e9216bc76190131d4a3b340d595f6a0271d5c06880bf00b6008c03c80df008a1d8c16982cd09fa3d0479b8473012205fc0c194d51dd93b0e0348f4500ca3b6429484c1117d3ad621b81af00d23ad40a58ec29d9b16cc3858ec181a202fc24f84fc9d6b167c2b981e3035e004421b90131d6a107450f8ec108423b3429b8ecaa02f078c02d82c729ae1d8a80ac4c10382164445f50138b5e3f62808c0651db6107c7704faf884a582a4e8c41d13a13ad60088437035e3ebc2cf8eb50e1616cc7ecc14b1d8f57147634faf8296369a765c6f90e0a3ebc2e04ebf8dc252fc34c4e55883a01946d58edb083e10847708ee70b5e16cc3728e549d6b01947658ebf02963ad2765c42102963b0275fc529098207047658fd900b6052c74b8ebf00f2037c97d4ff9a50e04c27ecc019004a0acc1254ecb8e0e10747fc814b1d993aee21b81af00ce3c8c0a58eba8b53019c6d98e54886f06bc0348067086e16a48cc814b208139567d7870a8b5316a401f8437035e167c0348fd92022404c2c885af0b6a16cc80a81c11d96413c72a870b2bee039400c802502fe0d94801824b2b3d3b2e0a5806900ca406476580e526f14056034902d029644fa809d01f202316a42168437035e01a48f8814b20bd400e9f1806c9ff31b94afd4fd98b5210bc2168437035e10747ec8a1f00d2417c83286e51f5d3f662d4803f085a10dc00881af0b3e107406880cf017e01a4032805b004a57b485e90731d8a072c27e91ef227e11cc33e849f097a039414a8fe723960b3488a4faf81a202fc8344ec9854a024a762c5b52b2916a60348011086e478c0d7814b20a916062ec860089cb226c37044378846167c00881af086e1394033906d232d13962cf81af0022108c21b8067029641b481f443780ca42ec0a5901680231074013801907de16a40d7814b0021100603281c103963b4205dc0671e5a03b477d40118b3e02ec26081af00ce016c2728ec90802072c2948011086e10a48389049090a3f6483544378a52072c2c884c100ce016c7638ebb1d9a12143088ec511461fec42485808023167c05d81af0b52139476484010a520f1431b86e5002210dc401889b0dc228b2008c1af0b52167c05d84e51d92100429481cb0982)) (q (ReplayFast.packedGroup 6 0x1854520863512731afc1944905808203ec0de936b1d8d123e06880bf2619079607381e48733009c00c84a107dd079600881e5035e108c03383990736465a1ccc0110076079403683992b3224121ccc1af0852079400880670736468a0f2c1af0852109c008803b083a034406780bf00d2019c032805b004a1d143a881e52bde57cc8d190c7240a404c2da80fb09f611cc242849b23fe3fbc1d880931de20a7414a91ce83cb1d0c3b58745035e109c008806503ca404c4578fc3218203eca0e91e112820e642d3839724050e6600881af084e107483187510076009c00c83ef019a008c239848f091a12447f5809102fe06149359111073224e24a0c011035e109c03290c101f6019c8ce8743007610748fd807f076253849d1917a915f404c20e80d1017e4d8400881170b6301940a9439783964f0a0f2c7430ed606bc2138423002201948f491e7217603ec0f285b5209a44f4294889883cb06bc2118427203e479a0d7c41d01a202fc03481af03ca0e5c2d888af2b862502457c5b1035e01a41cb81e5083a034405f88af23ee10c44a0d36123e124e6ab18174915f16c40348397035e019c8cc81e5083a00640128ec523e203a44578743269e528c8bb48af872e00440328069217a03ec0f285b1115e169c8fa81cb2bcd230e1b4832a915f06bc0348397083a07942d88ec523e2138c033902f233116c603491f3072f3aa420e88c320c6079400881af00d2039c1cb85b1205209cc1639599275e46222d8c069083a034405f8019115e3ae44a084fb29c616c21cbd5fd083a01a449c8eb91ffe3ca407380d1019a02fc034806700b646e470f9227058e0e6c1cb87430e8a1d449f98ec124593ca60138019090a0fba49cc0e700761074034902904e60e6c3a187450ed61d443cc959923123ffc10c8027003224e41528473048a17941f8493980d200940488093030a3b2414e82a1127243eca4b91709d83072ca6e4ea9829a079270ec219058e4e944a2c2a5011d24e60348065213a460407d941c918706bc034801103ca24e40a688c2927301a420e80d1019e02fc0128ec51c3a3b0427e86790cfa0a54754894512720f449094ea980d244d47ff4e1f81ce01a4033806521ae46e49058273058e4e2270ec069083a019c032814d1ce6435c8dc80fb07361d0c3b5941d241656542d8819525de447a708ce11085a10bc9154e11a42210c490a4941883a01a475c8fed1be9230e909842d245122be75c849b1be91ea60d3870a878f10bc73241e5802201a403281e5211e03ec0339131035e0334011839b058e1d0c3d4876b283a45141e3817f115e3efc7db94d502ea44e419b94a4915f00440d781e500d20f1c0bf8065211e03ec033913107361d0c3b5941d0e961efc163827301ce02fc00c80a3053a0bdc1ca87e900d2387470f86f4878f01a4032908f01f6045c033913107361d0c3b5941d228a1d143cc92db0ea2039c01d841d00b6048c4579155118645241e683c701223bc47df91392676449ca70807f1172122c8a948c380d2009c00c83ef08e6126c0488fbe915f019c034913104e6039c20e80cf017e009c00c802509b610b4218906f22b24e8c1f783f3224e11cc2f28219012209147df829d053e128405191390526525c1af81b083cb00440d7803b083a01a4033806501ca38440f288af037a42ac86a842d0862138c1cd82732196436c3a287490f321e540fa806500d2019c855802700324e8c1f9909d0bca08641788244915f06bc008841d00d2019c03288c3236e43541cd8273058e48a445a88ae918706bc00880e5007610740348067085a10c427181ef0f261d1c0368f29073646ac9d191ba915f06f407d80e500b61d0c3a4876b100e1e5444c81ef0b2215e4af041e59c2206bc072806900ca079486a81bd00ca01a486a8067269246da0f2c011030e05fc0d780e500d202fc033806500b6006421688af21563ea486580a50146124414e90d3058e01fc259839b04e61d0c3a588070f7e079417b48af804605fc0668011035e10b4218894102ea061c4618069083a02fc03380191d5240a48cc8fd3235646ec05280a30922128c8da807f09663f9c7b3834d1e52459c8d382c9115d3f9e37293ff05713db62b484aa9d5322440d74a3780b64be24a0c18102fe039403480bf00ce019402d80191f6e43fc8409117014a06f4248911b00fe12cc475c39b058e1df2461ce11035e0044034841d017e019c03280190dfa1c2446185c1128223ac0bf81811d5210b451b8fb721fe445c05280a309220abc159911b220e43ec03f84b321023ca416688ae9d5301a47fe8933223923ae70887090dfa230c2e085730b8a16440d7801101ca00ec034806511d63db486a8ea9037a400a7b6c1af0022230c70887090dfa17142e0857311d625042c880e5007610740348065085a28dc754806d0e921e540f781bd03764202754c3651ed928de3838069004e006450689330ab23aa47fa49419c221c2437e88c30b8215cc2e28707035e004408b841d019a009c01180190112061c475835f035a4b3c2ac92731fe210b41f7818701ca01a403290cb241e03ec0de847727c923ae29b88d911ba23ac28386d5119314b441b8a36918738440d780110076045c46490190112061c4a081ad1fce138c0338069236e09cc46150199c222324008811700d240640d68fb71ffa) (q (ReplayFast.packedGroup 6 0xeac0a68ebd07f63d5c19781bd01f6016c45b85b903da25044578f3d1de21d6a3f0c21d035e06540f2814d1d7a0e4c46e84c3096a13047be87e11ead237610e81af032a07940a68ebd072622fc2cf83fb058e03ac0de8011019a02fc02d80230032237420f84e31ea626f40f7817f0302028c777829d02ea535419b8f390442290699787af29cd26f602d93da91bb053475e839307f60b1c0758eb70dca06f407d841d00b63d7c7ab83ab009223742dc875b1de23cf49cf8941804605fc0c094d51de9237617988b4917f06bc10e83fb058e06540f2814d1d7a03ac0de801101f6016c03c8041030e16e40f781ed09c60e4c7af8f57115e201c4828765079a048a457c4c309823df43f0c7111ef116e63c9878f0ede201c29fc3ff025d0fee0338eb51e4d08760ca81e5029a06bc008841d08460fec10e85b900ce123c89780fb0a7d16e610e81af0852108c008803b032a07940a6841d00ce16e489b912f1f76566481880dd224211cc13c92348b7308741fd819503ca06bc00885b901ce10748188473029a03ec06880bf07361d0c3b583970fc24efc7e247e187361d143a8803b01260a7407d839b0e861daca0e87450ea210a401d805b004600944578091054205fc0c287e12b3243e48a3949722751f86892912329aa43c22dcc21d07f606bc2118011032a07940a680fb083a14fe06880bf07361d0c3b58397277e453a10ec3fb032a107406880bf043a16bc280421d835e004402d88dd037a03941fd81af0852108c008803b032a03ec20e80672b2a168c2d98537043a14fc1cb848f236114fe2c880e5017e019c00c876f0f2607bc0bf80a50146127c24d91b31c7e4f2cafd421d832a168c2c881bd002203ec0d78067043a3f448d8818725ce0e5a10ec1950b4616440de801101f606bc20e806700b6009c00c83ef08e612142dc87e127463b0c6ed8dd71faa3f6c7e384bb076214a41cb8a2d0eda1dd437088090e561ffc44a845d043e0874451853f0da622223f0c0fb1fba47247639439072d16e603c807f1fa90fee0d78429084e108c008803b032a07940a680670b7222fc07287e11282470c8d683fb00da56648b443fb884e108c03391ad01f6107406880cd0e861dac3f58397113240c48e083fb07fe11cc248858f237a14f422e494180b623760de80e501f60e6c13982c70e861d1c3b592ed1132100c1ff94508fc3108c21384290fc223747fb9599201123760c380e50076016c00c8025025a1db43a8938d011d1f860728429084e00ec07d806700b623743f091c3115e463a46ec0e5084e019c7eb8fcb04de4d3c3a1876b25da0e5c44c941d200e100c7f9958d0e22402a457c079115d22fe20e8423084e10a401d80fb00d2019c02d906f2266457c45f8fc100f20374acc9129115f0864457934f07f6529a45fc8bf2b3244a245fc067226600ec02d8219206212448ad807f0762529c1cd48af843209bc03c80dd269e1d0c3b592ed29c204bc1fe80b504b91f8637290268b73109c211814d083a03440668027004616e42b3856d2bd615bc2ce817708d2452c90e9119242e14a42a093428b7310a42138423083a16e40338273238645a49d191ac8b7310a4213814d00ce16e48e1889122bd16e6073803b00da1d0c2138423029a019c02d85b92b3222d448591ad22960ffc16395c68b73039c01d806d0e864bb43b580fb083a019c2dc90630fc116e62138423235a452c8c282c70b711f8607d80e7007601b43a1876b072e1d143a88591084e10740348067004e00641f7907708e61f84ac391c1037a400c76385a503023f5c385893322011f860738427058e22449d791288b73226410c840304b915f628b86c2832b06bc03381950846109c2be85b9237e486c0738273058e56649d7918c8afb004408b80650afa05422d6c74325da09822bec5ad0afa16ac0ca81af0846019c8d7906d244116b6008857d0b56164420e81af032a03ec794848f0b5a072c2608529072e22fc3ba45ad835e10a4008803b00ce48e48e2900d246601e41d8839b0e865384acc91908afb06bc0f285ad0fc214a42be47e1835e16b40ca84272b2e407c03391bf04e624aa2d6c41d01a202fc28081af032a109c211921b00ce46fc2dc8429083a16b4294852b0db6227442b93a3231a09bc2ca89128b5b00440ca81af0852109c08b806514461b840a8889d03c6215c2cd457d866628b20cac011022e01940a881af002210742be8f77083e12d47b088dd01de16b40e481951eb116b607d805b25f201e403f8eaf1ee612448184195883a06bc2be8f77083e3d843f095eb03863bdc0ca85ac8fc307940d7857d1eee004407d84b5065e03bc45780cd017e08543f088dd03c6019c797805b25f2072c2719597137a292c4b7891304da490246ec067058e3cba457c0cd017e0cbc10a87e100ce3cbc02d82d3039203bc97c47e180f201ec75781931ded15f60d78011083a034405f850101f6033405f8023003216442d58f7f0396130429483970eea081c3f088dd0afa14f40bb8ef7030a15047578f73091602922d6d077035e3ddc25a8dc300ce3cbc00880fb0e1616b47bf82c701de072c294959c83cb06bc008806503ca3b6407d88af1e9212d44a081cb0a52019476c80671e460b1c077959c9283404c0f281af115e3d247e180671e4601a40328f4d0b4e138c19587111ea2) (ReplayFast.packedGroup 6 0x3b3c1578347052507d6032800905fa3b840f281af043a0044aea841d0b2201940138019029a3b441f983ef274617942398ed300ca019c76a8219058e09b41fd806500ce3b541368219008e03b405f80190e9e1e3c3cb8ec7048a3a6414e82f1014605fc0fa43fba5da56b412e42fd883a06bc004821d00ca079400880cf00ce009c00c80250076109c21490e3215a053484880e507e64e8c2f2909f04de08649a787450f32091414e829f052a42da10ec0652022108c21390cc832b064c05240bb8a12146a00bc82910a2166a004c1af002207940ca821d00120fec17e84b509b60534033801701763cac271807f00ce053477d81bd01f6008c246812f02661dbc16495d70f263c940f7817f03025354775448d80ce053477d85291e62123416482cb1e4a1c4479a448d837a1da200bc011035e07940ca821d00120fec17e841d029a03ec02d848d1e0e574c00b807f07624e8c2018ef9008e086413682c7264d123620e8009004e00640ca848d07de00440d781e5043a0fec17e84db20ee57ac25584b520c603ec3978529058e214c03f807b1eea3bcc2d289330e15214e07681bd096a1da607d8a368e5f03b40de88bd115d005e20e84b501f6016c78395d300fe0ec49d18ef9008e086407782c7002e04cc3ff81cb0392537c7868f010e223c422dcc6e50a75123600881af03ca065410e800907f60bf420e84e3144614a4af042fd829a10740138019091a0bf4784890508e60fba17ec48d083a0f140a6903108e60bf229fd3f70b350bf6020807901f6019c02d853f1df63cac0de818701be3b1c25d83b121ee1d4c3a787550ed21dbc39787770fd6201c3ca8121072e0bf422e82c52bb514fe044841d120a3c1ca6b82c7097614fc0e58f0d0b46578229fc05b00f203ec97c448d829a03ec20e80d1019a019c02d848d091e40c47558e9d1d4211cc03f84bb076206f407582c711ae14fc29488091d6211742d19412891b053478481bd1ee212ec03f80671e5a03ec02d80eb10a50fee004841d004e00641f7800909221074794821d035e019c1fd80791d5a3a842128eb327463a7c13688b487f70024248848d08e610740ca8f29043a07940a681af0022045c066802307f63c2474e84b52ba603bc2dc81cb03863c347748559141a06dc0bb45b98082019c77d82c700b61cec15295991df10fee004849108e610740ca8f29043a07940a6801101f606bc066806700b6008c0de83fb1d5a3a8425a80ed09c60b1c46b85b90a5207bc758817f2b6e154e2ac817687f706f410e801101f606bc033805b0082061c06f8edd1d861d44271853f058e3cb2004c21d032a079400881af07f6002480f814d0aa622ec07d85910b4623640249615037a11cc24588b9016213047618eb0917306f407d806701d63b0c75088b91d6123660de80671e4e3d8c16380eb0a52130409948bb81f6107405f8067003236bc77d82c7117656542d18f0d03961304294813329ae122ca7148bba0e6034405f87e18a0216a62d787e0801306bc0ca821d07f6154c0f2814d002203ec033805b001216a425d83b111763c9c78182c7037a03ac97c48bb81f6019c02d804911763bec78082c70392507497c876d29ae1cac77882191dfa4cec77c48bb837a108407d841d00ce016c07588bb1e663c943728393059216e49ce81f2917703ac0de80fb00b6214e16392f88b531074033805b1e0e3cac7aa81bd01d60b1c1c985b903e61644aca4009835e065410e83fb0aa607940a6801101f6033c033805b004a00247838f2b1eba06f41d5804901d60b1c29f87790ea21cac77882191e763c6c2d4949705263bcc19b8181296d16a614e82ab286e3aaa004c1e5035e065410e83fb0aa6053400880fb017e016c00c84bb076216a437e87030e1222ec49994e308e60024024885311b21db409692ef1dd12366033805b0e56236446e822104363c4a46ec0671e42086478a48d9819e00941578294801312ec07d80d1019a019c02d8f271e063bbc0de80eb058e060400485b9289214f40f793f91ec522ee38487070aa6053407d841d01a202fc03384ad09f6168c45d8f271ec60b1c2948f0311af06f4075813291771c1c38484ad019a008c00c802513a222ec50683450aba05d435e8365117f092c30348bb822e56dc0d688d9079a235a2d4c1af03ca065410e83fb0aa60534008841d117656542a9814d0b5e168c2d985370b5206f40e58f0c8b5322fc385841d2c2a11cc46e84210b523c3c75d8f0c8b53019c4a085a91e65250625d8905202e3ac4294901491bb3c0c4828ea6917f1bfc3688dbb095a274245dc4bb01f61074033901f0b463b346e28daf1b6622e60e5852901d622be16381328aa7154c2cf807f083a034405f88af091636fc7668500915f167c20e80d1017e13ec45c8ecd11760f346dd45538b3e01ec03f8079083a034405f8da51d363aac2a990730a021f862d9870a8b3f01ec03c807d019e033401180250b3e3a6c751834705260d940ba459f80f601fc05f80191266538c2458ef28a7f1db429f875a87f706bc10e83fb058e06540f2814d1d7a03ac75b86e5037a004407d841d00b622fc2cf87e1115e107c27181f30b7201f40008f391e324cecafd48af87f60b1c0a68ebd01d606f407d80cd004622bca0e87730ede1f7c3c9836f03da0cdc0bf818102ea3bd2457cf5f0092))))) (q (q (q (ReplayFast.packedGroup 6 0x385a4c7c7b100f601e40c6811d142d251e270859492831ec403d807f0ae6062c40a85471472270c33a48158f6219d438286f900f601fc03c883f1086205c3c6946f08fe291c26d88150b8a078c106894092631ec433a816d0b0a251ca378a46831724c44c787b10cea23a40c586f1147216144de418b8f6219d436687050df201ec03f80790dea22343c688170316516c23f81e3148e136c40a85c492631ec433a86cd00fe01e44e8893113e2223440b848107a6285a4f8c07b00f201f437886f3147226840b68e0d0562374a4e8c98f0f620bc44a549c3a8de26c62c28a46931f1ec44e54945902225144d8898f0f6219d438286f900fe01e44a3946f08fe291c26d88150b75251e40b894693631ec433a88e9139626c44deca4728de514ca2d49b18cea1c1437c807b00fe01e440a85bb0b7e136c0f1847f28a6062a4c7c67508e61c1437c898f02da157c2b0851308d6134c389498f8f621b3403d807f14721bc4453884112f7515450b494590221ec433a86f9128a291ca378817128e0de438b495f8d9a1bcc44649478d9a223437989a0928b204438286f9102a08442df4941831623a249bc241054d20563d88675142e205429a89f0902b01fc03c84df079a11fc40a882b253e28aa499c94b126319ec5284901841a55723d8c7b10ce923ae32c86e9062e18ba473c6cd11cd1ec637786cd00fe01f4a2e807f00f21a54446881708fd19d636686f900fe01f43d8867b0cf2280c49b86ef11ce19d433b86810d621c541b482f113621cd447547b18f621b3437c89ff0cfa251c52886ef05e2270c47386ef00f601fc03e86750cee1a0435888a50f9a1c541a1837913351ec63d889310cfa280ca2b85cb10ee218c47a89008f6301f403c8241054e1ec495687b50d9a0c2c35686f49263252ca2b85cb10ee218c47a88f0920b0c0419248f5847e5472475c379131d2046408895f0cfa23d2408c931120a25cc03f807908fe204442688ea926324144b986950d9201fc03e897b0dde5172482c67b11eb24c417788f491d7515c4bd48e386fa1c5246ec02f003a094246cd467256d22f6073872891771b0419448b9a5c201ba457c29f2679214e26982dd0d1d1ca6a1e872884c70884131479d8e3a1c5a3cbc05302511da61e994c287f719241fd448f884e3842246cc371a2a047455d440187f634d43298b4c87f719543288b8c87370f4c1e88b42835f00e40d74399822a55fa1a3c225049d0d162f08034855b0eb423a845c85531884ac5421d84564a920f2c5fd00ae093c33582a9055a1b8c2d4870b092e13e20d7c0dd296201b20afc1150ab64b3a05ac0b502be29ec11f8a8282bf08ec11e8a8e816b2984539824114c5004610283630e3e0e82004c0b5001206bc008806500ce057c857842921d2108c867959921420864163827307360fec3a1415f80ca3b8a05ac065001207940d780b502be08740a68ed0843b107406880bf0a02109c032814d2121057e0af80b500ca00240d78011083a019c1a3803b084e1004239821d2b2a42b47d68ecb1d8d0876200841d068a0e6424e821c868b107406880bf0a021074211834501ca109c032806700b6087485684a309221c2c86e807f09760b1c1cd8743100e06fc0e090c90e1e4382200c41d01a202fc013801909f60fbc10e43fd8ae206da1a3c00900ca36a46d680b503ca06bc80f8ee1084a575427186e514960bf699286e082bf02d400481af083a034405f815f078a108c280901082bf079405a814d00ca00240d78011083a034406780bf00ce016c01283fd1daa3b4417e8edb068e3b8427d848f08e6121474c8edf0082061c25d83b11d8e1d3c3bb87eb08ba14f45068ecf01fa06ec3ce815f059a0cdc14d8ed6868f002403280671daa06bc00884b52baa138c07695991da6011c10c82c708023a6449983471d9e0d940c088e28803138c0088187054a415c80d43fd829a0194033803b084e10a480f821d21c642b4acc909f04de4244072934f0e861d143a892ed00ca019c8568219058e09741fe81f51f5a24cc841807b01fa53820fac187128902d600481af002210740fa8401084602d41a2803b0b5e168c2d985b50b22019406880bf0e163b347f6908d21a23e9c07281c126e63b0a1a2c06520c6380a05ac429084600ec2d185b5083a019c032848d016a02b41a281c121da434485895992c26428a1a2c0ad00ca03340338023211a422484b9095091e56640e381cd1f46421c83c908b04e60d140ba817f1c391236211803b0b4616d4032841d00ce016c246908d2112425424784c11f4601e406e872f84e60b1c441459f8e8601b2246c4230b461074033806500b6039424696090b3e43448548fa7098224cc83f82c7073601ec3be459f80ca019c02d848f090a3e947d88fab098201fc475448d81ca00ec2c88ec308e65852200c1f50b4616d4032800903ca06bc008841d1b563b447728401091a16a43b4859f0e5e3a623b4c4c100ca02fc00c848f29c624cc76d847309163b3c1d58edf01fa06042a0845d25d20582397c065001207d40d785b50b463b9420084c11da2004402080df030e01940338ed500b60b1c3ad8751128a023c769829d1fb1123620e87071fda39521a3c2fd017e019402d80191266029c0518ecf0922069c07e8edf1da20ec40dd872c85fb033c032802500fa01e403d8ed71d32) (ReplayFast.packedGroup 6 0xc2401a5087810602040da50858bba08d2841c3932255420636692b8a0ff1bc43778d9494b7116c52d4921913e24827afcf5f095941ee16e8714a0ef05b41af905b08ce1c3ca748ecd256141ce1808387204a0cb2838c3011e560e1c837c35125521b0a836c12325ba07ba769c6c11e560e1c1a882dd1da541ae45292b309ed3b4e360871706a21be47695069876a11aa832c6d1060e17743614a5b8aea296c91f506384120e8a808c3752021418611d830aa0bf18c4317905d89ae4a2a780c6791e01416e368867924b141660ab8548a05f0c041af902ea0af19e42c0483190620c3a77dcefb01b14156180838706a5414e140905186020e1c1a8504d8c8e412e1208ef79dee53da824c65d0ddb0ccc29c86eca08f1bc47f6504587861802817c351043a40ba821c71b1f4d410641a883ca07f1c6c389503b8c8e194469950378daa3e92761cec30d421ab4a995035809a028a819c6cd0f0e1e3495686f50d5a0c32818c50b0a8540be1998904a05b090411f8b02a053090411f8b0aa04f48fc6c25025843a0d42810c35706a60b6c14a4ec38d8e3b0a80fc6c728c940761208b008dbb1b1c36e4ec39f4a221c3538ec2a03708ec5c14ef78d4e3bda80cd52f0621405e180838306a14056367901386021b0a769ced3052940461978904a01b142c5f0500ba47e357a804c30106b1401e2858d5ea00748fc6244867aabe54d44334fff8a0e35ea57bc241047e2bda7fed27f2abd3fde1e983d11a153b4e2ee8ed29fb71f2c7ed4ff587a63f027f9c3d10a353fc602b83f29fdf1b4c7d24fed8a123f027f3c3d328e93f769568fdb8d4e0c2a7ecc2411ef1251635b862c928314a47ce48158e0a20544a284d312813f5ea8a85209fa70e2c38b4fd18a0e20c27e5c84b1125293e304860307d6293a7e3c4db0a7d3f16a9683109f870d7c2b4846502da20442af86bd0d824a6c1a9860705b6124414a81b31df60094aac4fc18d9653e27ddc35f02da3eea77dc097040606ca74dc21d12091da6956882b1df60c3a326c64d2ac1120638986810ce10a8e1e986cb114e221c74d881910c612041518768902315ac1af88109f7f0f04abd4a3194621bd276bc35b1dad3eee2af86b90e153ede1ad830125313ec608e8efc9f5f07a49b1463b8c764a3277ed5171df93eb629d919e9f57131c2354fa98f921f2c41786f50d56147a7d3c3870e2d3a7674e851e9f4b1b34a324fa3a8ee14827bfc50713d53df6180949c9ef31bbc2e58f75a4fe17aa7b9c6ef0b9655b2513c11d144d3d760608f5c9ecf4ad49654f63898e14027afc471098e12ba7aec177018a00c42384f598c8e192469d4f5786c23b5a7aac6c70d9231ba7a9c1e909c6166a7a8c71b0e2d3cf600489f2935b00244d649ef801227ba79dc02f00620a6c06b84709e23034c06a8f1094b720ec52d4f3982ae51c2279c4f301b13cd60f183949e671b3c390870a9e6307dc06c4f2d878611c2795c3870e313ca638f87129e4f4aec9ef4f258de63c8636695009e37147c78cc82f10cd215626982dd1e211a6e42a869b0d3a19dcab5854890ab229475b92b310a93c561e183b50c0108ce11982250c053c4e34095409e230a6c019847091b31b4c46c95529e1b18fc9464f078ca21b6a780c3e52a853bfe0eb810d02ed3bf695b8e9f912a1cf44148e9e9df71acc28e48319062147277cc0f50a013bdeae686e09deb0de4a884ef3912e1b82778c64705f93bbe44a86e09dd721c44438895255a416c36d4ee98b9218e4a854ead9d5a14722c0c6590b013b96a3b851e9dc71b9477f4ee1a55a0c4276fc11d15c13b7611f8b929d97141c7654edb8042094276cc50714853b5e367948a9dab100c30b4ed3844a181a768c11d25953b3e1e8929e802f04740f4801725953b3606780349d9704745214ec987ca181a521c6d514853b1e1f384ae9d8b0fac12486069d874ab41864ec18d8e1b2c6294ebd839e036275dc23f0c964a0275cc05f29313ade37793289d6b00244ad4eb38d4221c2758c8950db53abe08e85211d5b20c418849d580122752755c6c91d353aa60f481889d4f08ac16c829a9d47041c0944ea1839e085274dc6ef1d353a7e28e8e9d8d660c326d1c6f31b453a6e2e593289d331b2c08e947c9cab1b54a324e1f8de61bbc60b4e1d83d214fa70bc3d112b5383607493b29c0715bcab949498d8e25226fac4bb288107d607581f49bb71bfca864dd781d24db26e9c0792b01371603094d89b5f072c9444373859e0dca6d6c4d728211cde0748736891f136c2474dab80863b226d4c4291f5d28465088df4986f038c9ec4a83808250da53dc35f28d5296607193fc85130b3c14448ab897622aa451c0631145228601c88a0903715ac40d42ad89660ab251bc1db0aa5288e0208ec6941b15c4af249ff8c7252324f8c0f329c504b602f812c910b037444249d186b64a62471c71f11c50e660ed839893871c6c37349bd83b6508a4d8c71b0e29263e16c924c928b11b423580330782296414c49418df21c4a498c6150e5121563578548903705b42b048158e0e1c14408c16d0abe1b041ab47b180f601f4a38467589b20b7406c459989aa511a0c5c811128a250440b881b0f1a1ec403d807f0ae6062c40a85471472263c47489b110aa15cc3d8867508e61b3403d807909c2166444681e313e224c46e9955501e6)) (q (ReplayFast.packedGroup 6 0x1547dd512b8e3a1c4caae868b03f5401e2849006a24b0ee41e18fba88a714cc2788452a23f2054151871d211a0d7c8558c650d9e43fc844911f17420bc4610511f86f241be8378714a22f18e43418d60a113059438e835f0a2e009c1dc83c11f7641ee1c4907b06a13eee38e856f09da129c0c980972aba161c06c44ed89ea13b406c481585461c741af90ab0ade05b42c2835320423f4c40d8fbb0712009440a92ab223e0362841d56b09ed41ae377906a868b177c1a24a0182da0d4a272c4e50bd50c262b98a008547420c18482a31fb31b1c1af8d5d1b223f6472a8d829fb33644363838720aa41440ab82811caa519435186a51fb235da841c2a310fe0c246b7830910fe36743778d970d960d7c45388411aba364c82a91171b0940e699584e89fbb055c1408fd9a1da2294420884d0a8a29043394f7984823f0a77dc7eb0e9d139643284e49ac31b244528f79109a0a7c8984a418ae61a0438c42fd858a2902151d0b105460d7c17e8efb20aa05b46b0902d0d92452c7ee88869df70a8c17e86c918d234f662b86ef1ca90bf6364887f1b32300c6358b890c963f62151c6c90546357417e8fc304822fe65fc8ef085fb0a8c6ae86c910fe0c2484f948f05f90a8e77d91251aba1b2443f907f06be0a8c453884110fe0c241af8301070e41548398e9b204a055c0a29089049a09048419182854741fc3648bab18be319463990ed0aea0a8c41788412a72531462392cb03c6055c2b88d3c9df73bec43f830906be05fc180838720e63a6c8128145063604f4126915315ee45ac78e912b2072460c8aac03b04e6507a8a9cb971852307c587948f0daa08f4a634efba24a1b2443f835f19de33fc28386ef1f82229c1e9884119aa0c0482a8efb02ae4cc467b512590fe44946ae914f8e1e45363648ef09df705b477d51258d920d7c6af8d730dde41540ab816d224a359a8a5c6c928c9451e86c87c0a0c7418c06c50418a164102683c3d31a0d410682085449a0f0f446835145a736217a151c6ef054540961809025120942361af802f2119450e38d87172246163a89dc09d07f944e63458664a26f218c4ff501d847e407289ac15703610a8e22d82a28a7f138429f51318b9619ca897c33324d13ff63778ffc97f31bc43778bf8a25356cca944d918de21bbc6c85127911a172ca845125a4a64cc2891c71b1362448626c87169df715c488f835f215640841ab8353004a0b6c1c58efaa23f162c2328560a0834104297511d89a2163a279c4d31f7e11c2275c4eb09e5446ea2a9119aad619c288bc1572661445622d847ca16b0f4c85a51078d923f62881c5750b2d43fe8108357005e43fa880c3bf083543fe019851729d543ee3648f78a1f33c642f850f787a6219a878c65f138543b637788a6a1d31b54a2c50e781aa13ea475c5d911d5438e3408573207d438626c858ea1bf0bc41778b34a1bb0bcc5df50db85e20bbc59c50d9a56615126a6c6f10dde353286bc2f315f90c2643f8308a1ab0da47a84b0185e62c02869c2f117c5434605380510369433e1e68fc0a19b553c300502f862e0d42302c3e90c0925de0a6897690ff0e1c817484b909621fa857c033215d432e19986e8a1930bbc591509d8b2a21444149544a01713442354309861235760b6835f20a934f608b81b0987f0f3494f43099a7a3b041848c3f18c9315644d886b0c3130fe84f8e5518a90c2669e8c3f18a60c246238c6b1d821424639909d24ad30fe1848d3d1d82402c84f90c91aba30fa801c5730b2930fe61f845b114e210480144818ae61202864cd5d18a1402e84f8e5518ad34f61848d3d20162fec85890c785e233da838c23b1701402e838907f0d9a229c4208d6b1ae6351422d900a9a7b34f486386cd06be0e1c82890b1050224843e590c90dde22944439465109a225c35186a50d4e1b843398fc1061618dc34083c5046e1c5437c8608a1932fe41788cf4a18f2f8c85882f119b134f618490711a7941de39387ed07b941c63668d5c9da717643024d5d8de20d7c368905502ae229c8238841078a53142b98ed320e134fe2b987169a7b34f469f86f10d9a0d7c82a905102ae0a044538841266241dc6ae4d3d9a7e1bc436688a710820d7c82a8157266234f269fc35f20aa41440ab82811a7d42fe2b98542a17b494ca6240a7836206d407880a6a177142427b50b7803e00cc1f750b1a92a08748084d618de21bbc6c64d3f8e1e34fc6b08d6920ef116c34d50378da217643614fc392421f2c18586ad0d4e5192631c28101120a9a4f7c6ad061522fe8238c628e1f1bc43778d648613416c2b8867906be22fc0b689ef0e1e0d4c1aa86c10d7e0c24042856320ee02741f59575036927be33c8fc3103522fe2b88679117e0f8c1f283eb13e627bc85849f38102021c05e80cb2a0527be4f78eb500121bbc4ed903713e542d62838fc0a163423c857c02f0a2e4192856c30706a142ae041802b204122fe33c88bf2b4e15c433c8f5f2156020404e9065211d42ae1af86bd0d82145c3038169253522fe01980210bb622fa854c46d21471344269903ea143173c3418672a13f1bc43778c62a13b15d462f509b8ca2194c58850978ca230ea84ac6c705f9424e1a98355010a0c1a848c083010a0d52847c35f060e00d4846c16920413a6e1c3907306a2050474d508997f64cc45f94307860e) (q (ReplayFast.packedGroup 6 0x133c1dd841aa5371ff42038297801e005414b5299876a402a94ac5670b0a157a129c05704a53dd61998f748b031be42c04f758c6e4a821bdc6c929ee1a8c3508f7483fb07f41bd839ca51b015c87252898916521286ad0d50729449e3649126a4ff150487e48bd858e22f2939c28f05451ea60e7808301ea4bf20d4c1a90f511d7602e875ca4d71894a025269807603f40c080e502c246dc0375101862a4402926c08505b20362920c4bb0762101291cc0fd03760582919c10d146d487e1979592a317138495f4a4b94961f8a852c5392695200641488009fa33f4498f4d3f86d234fa847c6d5218914be072812d007622e2286c0fb0a1a14ba525c7cf13c1267e37986ef133d291636394ec947f05649984105820a03ec28e49e185f60cfa4ccc0e503da4c4c037496f8846487a489c06700ca24e243cc6f305f61ce2272c4e512251d063a086da89cb48cc4b7800913c221e4525865309ca196c51f823f148a2664a9444e590f2292c329896f246601a403386312b42171c51f823f09c921e600489e112de48cc034806500320094acb908f0cba28fc128864b047e429443c918aa11f17640348067211d266643487cb2636569c4cc5233a46648d606880cf0d1d48ce47195d8a45f18ac88f41f5808207d21b9c1c506e541ce05090729c2f15ac70b49018e4a2402762c67d1d8936ae0708daa9507037c54151ff8e36271a7fac56b1fe946d633d91b49eab1b347aa47218e420ccc8ff41e5888e0792916c6c92a71489e02f92f88fbb06fc3ee44a980be5832253c4a90e0a129a910c1bd23114876216803f00dd40163d187491baf01b4002825c9133375c21392871132004c0019004a4331b2c7d152158d9253d28e1c71d0ace470a908c0552815271e4e38712a41f1a3438a520b8a1605642a25207823a4c7a8ffc53724d147ce02a83eea3d30f3436a929f105e227478351e181ea4c5a8ead2cd23a74abc98f51d18e2a0b7483d8355022605da8e4c63f0db90e061c0837f01b147161bf931ca38716142e051c183d2165a8dfc05100aa06b28dec081010e12b28bcc083010e158a508ca111ec245e47c051bb897a1504aef51b9826a0ca2766c0c91d9946de3bc8744a36b17741238602846708cc14d51b3839e4b3a8d8c16b024a06d28d7c03502d2424a8d6d5690ce546ae14093de86af020c0428356a3531bf40db51a7aa7e45ba872c08721c93f8e0f083529f9b3f3414f82a51fc53f367e682a122e53fd60b58ff4a1cf0304873519180ae180261bc045186d463e0ec92cea31b00bca2550e5876a00d284cd0e50b2642628c4c0fb025d461e16d829aa30b0f0423447c58f8a0c2a7a5cf4b04e6467a760c6cd1d81460e19281450659460616f826aa2ff119c252517988423daa7ffd0071ffe359a8b8c1670abd45a689586c2a2cf00ec037511ba2363c5c1399164a2bf0bec39a515d84764c6a8adc32902221b0a895c3032255454e0289368a29f04d40a8512b860a00d2892c4cb09f53b9e77385291edd447e170826aa1870184861511b84f209b4791511782ce07dc0d850ff9e9e09cc8d150ed814240aa86cc6c10649368e3668da2a16b0bcc58d50ab8ade3cca84ec10902161b0a847c6590c613cc61018f30a11b1b2c84e5089836605240da50738ae25092837c56b0ab940961998324a03302540d9500d83f6036404a8e029feb14542af4fdd84ea09fc7914d0589c613846824fbb98560bcc5914f798a2611aa76ac24120313a6e244870a9c2f05b42b14c63854a06ba5fcc5bb0b8a161c0fd48bfa2de45fc3369178902b192461e43fd8b9619c20c9c301102a064c8a786c917f2318c3648f7902ca22fc4bc83d307fa3112631c6ef2299309e36a86dc925f14242838ce48bc70f4c2f141938602064a43fc6831da9114e392820d06be114a3d9d0d911491b9e39085330cba1b9a2f7c7210a6e520a0b2c35f071605941a945e387a23432153c3d3054d0ff6151871d06be42ac2b7907320a20e1c74d871505ba409427681450b89064e2f1819307fa401c37886c906be17bc2e5905520a20e1c7ee45ef9ae63fd46aa45e3832620541fe907f1ace35ec85a8d4e87fb0d7c151856f0cfe3cca153c3d11a09064e151871d06be178c1fe82a30e3a15bc497887f03262fa482383d117ae081c278937e83271bc436488a5256622343d98865200e2054151871d211a0d7c8558241054e055c0b285450a9215cc22b8717071217bc37f819309e23cf427641938ade55740c984aa8bdf059484486c30b8e17bc1e28fbb05e22732153c81505461c741af90ab06a640841ab92ab21fe0e241c58025050252bc37f84ed054e161c044871309a649ca5d3c509201924be1fe88150d920a8c1af887f20fe36546b38bfb1af643b444682410a0e20bc3d9851d040e045c8288c6328590ff6151871d06be0ff42f1c20d08a70de41d143fda23e0ff45d582f118550ff640a82a30e3a42341af90ab0d9e43fc0ab8165211241bc36183890b8e114c5d48b9d125e142489283fd174e18e434188670bc6446a229c35f05461c7436790ab211a205487f908920de0e2436186f108a6309a2f1c3c508ae3eea229c025004e01a44b085e308a6385c8234c2782ca0d7c15186cf102a42ac89283fd05e230a488b8c2687fb0a8c0b284ed06be1784847809d2256161c0fd8f2d07fa) (ReplayFast.packedGroup 6 0x3e3a477c07d11dd3ed602b8dcd037207040df81bd03763e747c88f831f0a132c2d18065010604342c78557063e49ec7da459f84c24bc497680010b3d4b0e3498f9ea57709cc74b517d81de0b541398427126145c624292baa1ff156494b50679f32182c163800d034a4dbc25a84b9096e3e547d08f9d00d2402c07b927520ce3e42006c001001a503a805c60b00d218ac3108f8b1f3e0b1c13a81a50d1a4df47cc8e97086243fc8058f96a1ff01fc259936ea01718847cf8e970c563e2c13a860b0e223e448058f9326f24b7ca19506784ea182c9bc92ed0e864d22811c0ad00ea3a5a805c3b3201618847cf84850d2e3e627eecf8f028a3e6a7dac3b900693e8e70789e09ecb10f41544e5586ca02540db4dbf9b7e3d84213921a9b7f107c2118f7694331bbc50c4cad9f6a408a587c0e503d929266718ab1023a30aa521c56b22e1286637886f31959283e507906708f23e62507c47b08ea3e5a505cdbb12da36fa4f6c6d12705268e02b83f493130374a7f4975809a04a24b6c0510da225b24b8c055025125b61da943692cb070c94387710f2a04bca038160925b135c20d492380a24fca48ec01308092446138917d234609bc7a74271922209dc1388f169223459413e8f2283ff07fc2df490d9fba43fa481c11302e923de5878af7167523ce213841f1ec9094e1f9803304a5231e00f803307e50696496891d292e0694378892d11ee240c36388a5109a231c32988f9125a194c486828311e524360d286932495240e47b892d003600ac31b86510c7e240c12586790c1258141f289ec91ef24b447b867b034a1bc436389231e02550c1e28903118e116c44688170d2e11f2481c903125923fe2c7955a91ef24b4488865311fd231ea59892c834b021c04080290036020c4638117034a04a49cf94bf0ad606cc2b1835f0d7a262449686c70c6e243447b8647078a18044ba490d9d8624b247bcfa312c906964638029003604a44638117125a021c0418207034a23dca9e85630ae6141449681e30ca624344b68a43141d25b69618a19127f1bbc36f48f792da3bf450548c7918e52fc49695270ca6243436a86c711ee25c452486ef1f4923de0f180c7017a23dc10a953d127e15cc1af89a291ef078c38f88f706fa1c5c2b989a3aa72262637986ef134524fe040808329592446328892c921313842cd48c7925a24444968653125224b432988c7121224fc47b88f8927f525c4c448f786f223da484c92d0ca6231c377890912a223e2484c92d0d8e0bc472a893e91ef021c042808306aa0d6438486c10ac5231e49686530102020c0d688c70de624b432988f705f62424a6bc11d2101248e491892ca98715bc9c954bf925a244632989109207194c48154b38ca624a2a53c5732ab5446622d91190a85529696586cb28ed3dce3648f72a4b719f492d4e118c6e10a470852938ae6142c2a249f38cf227cc1f291bc86af0c041ab4951810a020c1809292925b18dca528f75125a0bbc4a854a5a92e020404282b7046e574452f89a913061bbca9554999f12179c7c95497810a020c1c39008a917060c0f75489810a020ca415485810a020c1ae8354a9070d6c1aa4a4f8cf2293aa3ec6790c014ee637788708c9f193c9dc506386ca418aa35c35d28d60a44856546b806a05cc849545d869e1b0aa2cc6ef203d514e6e394531d095106213842d288239daa29c4271ced51462ac926ea7af2c6c633823d174540b602b93d707e5406e816901b17f9512e358830a90d31b44367866a8be317c443487cb13de4a02a24d37724814be624580f325f15106736805727e550f610c825ea8734ddc039543789220fd2a11c49b2889507e2e4950aa82303a490e53fd8d9e4fe668c8c3d27ef047455f53f38da24d9a9f7c20f0b8945e638086b9019645e42c7434385f60a0c1a14f159e2a11aa9f6c1d51de94f961bc835b27c71c7c1cf53dd8782155423853dba9d60a52758d4751d614f66361831d0c694efe3408698a77308fc77b53b38de2221a9d7c67b0c0523ae38d88eb13614e9634088e29fc7076c7f1487f8c8221fa784c0e701d603bc78441f18b2607c29d1c05d01ce0b143af47b987260b243dc539f8e0a1c1c0d9539d8446510a97dd2e904f24bea836c0fb037a41b29cdc7050e120af29c6c04f28f54e1e5dc8b95047e2bd28a2c5090b960f4c2f4845b228943ce285951a9f6b4e1c8798fb48b9b0a9400a80070f3e1d443cc8dab048a17341e5950a8c1319e43045389820e042c2af5387830e3ed29bcc2d304c14bd630882d325e924c62618930a6e703740385121a2421a3a9b6c2dd05354dae2648418a69b16ec07a85be9f7b191c7fe4fb59f7a06047da50f3830a43ca6cdd34d1b362e3431c8b90a6d32e34591824116154d3e11d823d18dd4d3632986470c7e2e2a6cdc64b0c86366a974c03d25d14d2613f8074a68700f403747bd8f2a1ef2994c22f04d54c9e01c808ea64b040c0b0531d86c606ca98bd4eb05254c4e26885592b094c360de8998a5fb14f40bb52a7a9d64a9a97dd34d05ed4be626384fca5cb0b24972507d837e41f2974c27900d94b9e21c8412a5bb0ec425d8406a5b700e403752d98182035427e52bb898e41a295cc1db02e94ac603e807b1f6517de2fb8252a55f01f4162829f0f6d4aae0c1804301211fce3f98756a553176432c8602a54b)))) (q (q (ReplayFast.packedGroup 6 0x3e6412c806b001e3e2c0dc826f1f3e09dc163936e84fb2094274426f83a63e541378fa10c423e3c7cd8443260509be00a8f9904b2074c7ca800f1f1601840dc80d505aa1fe43a3921d1f260ecc9e9425981d23a5a035ce970c16074c7ca80151f32003c7c5806103720354035826f082a52041d483b31f2e3e4c03f94c1007e3e6c3fc875d0fe209dc1ee8f8f1f3e17949e6406b801e3e2c16982591f223714035426f8c163e6c0e98f95001e3e2c0dc844308763e7c7c98277007e1d7403f827c83a700547cc800f1f1601840dc84b503a63e0c0ee81d703be07447c88f851f3a3e1c169807b0b2603b43fc875f100e4c249a2881d1d2e109c274826f1f360c847d088a90c1618447cf84491f26283c429837291531ca4203827707563e7c2248f92864300547cc8e97084e003c7c5806103a63e0c0e88f8701da12d40eb8f8500f606e40ee8f9105a61fe43a393090c2a001e0378007080d09be0078f8b03a63e0c0ee8f9105a606e40eb8f8500f600547cc81d11f0e03b40308e97084e12d43fc93091f360c84394840704de09dc1d58f891f1e3e7c9e78f928643074c7c1800f1f1607740ef860b0c223e7c7a886688553107c9f841d3802a3e6425a800f1f1606e40e98f8701da0aa42948f9d03c2076c7c88f8529560b4c75c42a9802a3e640e98f87096a03b444c8e9683a700547cc84b5001e3e2c0e781d503a63a5c7c28f9d1f2203a429488a8826313041548f94802b3a5c0078f8b00c206e400a8f9f02623e440e981dd03b207847c38f831f0a52ac7ce80e500f60c848028f950552104c7c982c704e600fc44142a9898a12f47d082a91f2d40160988f9103b23e1403d81e11f3a07747c1800f1f1606e4260852921850c8620e844708823e4c7ca803f11720e5a154c3bb055104c60988f8303a23e1c07280151f3e003c7c581b901aa03041398393064207cc2c8850108963e6a190c1311f0607447c380e503ae3e1403d81df1f3a003c7c582d300c206e43c78795100e4014260860b06423e52532d3611f0d12a64488f868263003c7c58273001e3e2c0dc80e72c0500560078f8b14ca04c40728f8703a23e0c0ea8f9d03a63e4400a8f9501aa03049a98f9a802b09dc30884290a524bd400a9306826329940078f8b04ee06e42548f950c2210a494d82d31f2204c46e2d2e100e912a62548f97001e3e2c13b84091f3a299406a8f9b1b8a4d1c9e1d4471f25371603f800f1f161d0c3a3876b1b8a01ac7c85359a9d60a6a532c00f1f1609dc05884091f3a13047ca84bd1f2e12a6aba8f9a8813003c7c581b903be07847c196031f210c8625e827da54a3e5a116c43f26d504e60738e96826306e40ee81d903c23e0ca5593c31f3904be07392e880d707740ec95691f05003ea03800e80271894135400f9f063a5c00780131f35003e7c381d31f2207547ce81cf1f0a003c03584091f42131416b80e72ab101ae7c381d31f22073c7c2800f01aa034c06680c71b96373c116822b1f1a0d6419d8f3114ca37440c740139d2e003c07280131f4210241118f89007a01b43a1876b00d6558cab6406b8372076413e94ab025d004e74b80e5037255ec009800100060b2c9134013801e03940dc801300da002ca78401380ba003c0dc80e526b2220c7c282d703b23e42007c0d31d2e003ca7282791f11003eabe8f9f1d2e182c31186251f423e54261800f1f0607447c380e528563e4c06680c71b9a099ca748321027252847c4400faafa3e7c3118fa10c4a3e542618e97001e3e740f081d509523e1a007cf950a523e8430581b902621dd43ff9573081a01ac0078013244e55fe16b9544aafb09fc74b440981a609ac311922f1f2a3e7c09b8f83081214a47ce81e103aa558c7c3440981a604dc7c18f9f04d6182c0dc81310eea4a1c3ff87491d2e10a40398007081155b6ab68f9eaaf7130c25c84bf1f2a3e647cb9575887e49e2ab9c52908150dce1b98f8ca203112c9b044a9aac63e7c74b80e51f2203546e68f8f2ada3e842548f950c4a4402ab6c0d501a6188c34744a983720b5c26184a90a523e740ed8f8529563ae603d9226895312a475c807d2ad7003c7c6840d0c1653caab4d2ef1f09558e74b8f9103720b249805561a5d23e22980c0e5072609fc9808370aab3040c03d81b90e652506074875c84fb08ac7c682231f1200ac01295590c5609f44a08f94aab300cc4968f950a5255563888f9caa8b4e0c7c85541a5ee3e6c0de814d1f0d54fe19086c30772044428b553589660eb422f55338726201c3c787610fbe0c6c1b793951f060cdc7c29227161e03e4a7f5531837a54c2a4cd52f1f0509f674b821b046e18ac7ca86231f3e182c06d80c5007a10a413e8071287e1d147cb8799053e0914a4c8697076a3e64242846aaa633e0c0df952f86463e42a8ec6911f3d544696f8070aa1b1c447d0550986323e3a7fccff90ff5540e2138f990b463e6aa80c33729ff05fc0ba54f9837e0b2440354f780fa0b3c3fc54f584b64b7c03a54e984de539e7c7831b1f1552861dc94a0a9c7019c6e692e900da3e2401b8223007e00d41dc8f92a81f503c7c754e18d2e3e7aa6fd413055953660a18f9aa97f52f474b943704f200f4a564941a4ea2502a59c6951f4152b60748070a86f109c74b540f86363e0aa03c31b1f1d4f7626893dca7e704dc1935383862e) (q (ReplayFast.packedGroup 6 0xa269678f8482c70704a6e40b189823e54220813080573e1c74b80b102c6008c015801b005a021c0d28f971f3e12ec7ca862108824a0a058c0670161058e7c38e9701f212c400780d911220c847c540f985c202c64488f8a804700c41448f9502c63e1401184b1098212ec4968f9c804704e41448f9501623e0c7cd87331f1612a47ce81631f0a03e40118029060e06f40e48f871f22169c3888e9725363e847cb8615076222ac9be8f99111e1fec94395411f1d22ae2d380c301ae49bc1bf816b1d410c1e0588f83060e03e491384a91f3a058c7c2803100fe3e5c26888aa925b3e5c455c55908e11cce39982d91f1a01f4183813901623e0c02f82df1f2207243b087df11563e1c1c981c906e122ae39982d91f1a01f4183813901623e0c02f82df1f2207243b1880f05c23e8406b84a91f3a058c7c282891f2a3e6c2d3929b24de3e5c29e88aa8e673a5c0588f831b5e12a47ce892d060e03e48f087330392551294dc4d128a147861448f95084e12a47ce81631f0a00c4007807f00023e5c03784d10ab211a43a6858f08e620942c884e89b5f12a47ce892d02c63e140588f83060e03e40118029001e3e649be84cb1f0e06f474b8f9b0b46163c2ac8f9700fe1cca496c0230052003c06d825901b2132c7cc44a989523e2c49682df01623e0c0e582891f2a14a40b18f85060e03e46d7813300fa3e341a68ea69b5f00bc6d7860b04d524b67c882891f2a03e40588f83072e1dd43ff876f09523e2c0e5852900be0c1c09c813329ee55aa254c4a91d2d1ff630a92bb052d12a609c80b11f06072c1448f950a52058c7c28307006200bc13982970c2a3e84254807d00fe3e347cb82dd09a60a6c0b98470895302c47c1830703960a249ab8f94852f1ff414b840c82c7058c09c91e11f1624b41448f9501623e0c0118029001e12c425a80d903cf52f42548e9682c704e494d8fa123c23e2c0588f8303860a247ca830701f200c406b82e305ba3e447c6833b03ce058c496529b82720a2494d8f949b5f0a247ca80b11f0603e40118029001e036c12c80d91f32132c2638f9d1b5e3e5a8f0c13923c224b2961c4cb0b46163a8f0c2891f2a02c47c180230052003c25884c3096a3e847cc82e123c203641908e96a537130c496c0b11f0601ec0e180f9060e489a00ac62b0029186e34a950c85130a2426a8f9d01623e0c25881cb09923e6412c80f9060e133c7cb807f244d0a26018928b0c364a1c3a48e971f3610ec22182891f2520369358f9e8f4b189c038477984e609bc313c00504b5186e0588f830062373430d81c31f0a044c08a841b0ef2189c7cc8fa10eff110496147798062373420d86272965186e0588f8306e703e497b4289a8663e7a0f3c77f0fbe1ebc3bd931504420a2412d82ed272902c6018892d1f420dcc0f380b1125a3e841708f8b0c360b747c692bb25a9186e058892d1f420b847c58061021a3e141718f9105ba3e3419d8139101a035c03d830701f200c43cf93150ef2058c3fc4373816224b47d082e11f160b747c6822102720b8c7c880d7021a3e14088810f060e373430586270c363e547cf827506e61e9412e492da9ce4aec018892d0972130c7cc8f951d731024961492d82723a5c406810d1f0a01ec18380b101ae00c44968f950c2a4bc2496c41b2516182c20e936e901b02c406b80c3021a3e14088810f060e00c40118029015a071c0e28f9d1f2249d416f8fa11d2e3e2c139880d1f2a24c48be841d2a0614047cc480d9b9a1a4c7cf928508351eb67cb860b254902c605895091f210dce0e2830701f200c419d88ef02c7058c25d853d08e23e5a058c10d1f0a043c058934506d200bc6e283728f4711c423585690abd079e4968f948163043c058810d1f0a071403d8307280e3e2c03087ad0ebe12c43d18369005e3a5c139868f0c164bcc0f347ad804600a400780db04b203642668f98816304347c281c506d2043c07c8023005200bc0078fa10f5a036c12c80d91f32132426584c71f2a3e747cb85411f3602c440688ab03cf37147c640b184b23e642658f9d098e3e5c2a080b10ee221240b0857f03ce050c7c347ad9f4204347c281c506d2501c7c5806100f6043c18380f9006200bc6e28f8d04420cec3d6828d0cda3e5c75c875f0ee2058c29e92770e313ae601880230052003c25884b9098611ac7cc8f9509d64f523d6c07b060e03e43d687ab0ee21d6c0b184c3097e14f47ca92971f2d371614d958305290c1e6e283072afe3e82183cdc5058600bc183829b1f1a0b3caa2430780520b0c0118dc5006200740178dcd060e3ae4135921d8c521b0a75cc2c3005e045475c5005ab0608741ac4eb9870e56448044dc5858e3e2a48ec02f053522e60e581c11f0653647c34415806624b420b84151f4122a60e581cd29311056a8e84431f35102622093d486433e1c0de80db05c23e3c18b8f9105920e4c98083711f3e1f6c311874704ef5394ab04003837a03e400194ab29fe4cda137c27300e5074e31092a480d724741cb40158d263e82007ce97001e00547cc81d31f2a035421693c31f35003e00a8f9904b2074c7ca800f1f1601ac25c84b709663e847ce8f9703be076c1dd8f831f0a3a5c20492ef04ee4a1c7cf87491eca48747c9406b9d2e00547cc825900d601ec000800b1f0a075c0ec8f831f2222e4a0e406b802a) (ReplayFast.packedGroup 6 0x3e54218880c81f3088ca5040b19fba3e0c7c881c9001a036c74b82732c05003612c8f95001a02c426a88b91f3902c60588f9901f209647ca806902623e2c1638e9704e6003c09c874325da4b5412d82611f1a00143058085254a4eec06c8f971f260b743378fa0827302c47cc82591f2a3a5c0988f8b04e604e413b80751f2610749e2400d81623e6407c82591f2a04c47c582c71d2e09cc09c82891f2600fc216875d001a01fc3d64289851a3e3404280f904b23e5403481311f160b1c74b82730272017400783b305121fe403f8f97099e036416e8fa105fa182c006841d24f10bf612c8f9500fe3e5c26781311f1650142a7860f1f3d0a2612c8f9505124a2c0588f9904b23e5426b94b2851b02c47cc80f904b23e540988f8b058e3a5c139813900ba01f447787f90c161d1c13b8f9307660a24ac594b285133a5c0988f8b083a1de213bc03f085a52b2058c0f904b23e5403481311f160b1c74b82730272017400784c904ee02c40d280d905ba3e3403e82890ff223bc3a3860b286649747c9428984ee09647ca80690992003c05881a501b20b8c16e8f8d1d2e04c47c582730642107496a92df204509de17e82591f2a167c13b8f971f4209647ca84c9001e01a417e8523064252bc7c6866d02623e2c11080f9058e3a5c139802325e61e7c3d58809051a0cdc27e847308c214f40ad82888a4709dc7cb807f0a4609647ca82fd0b3f182c9b5452381f204c47c582c71d2e09cc09c92f086433e440e681bf1f3a499c7c342fd9f4209643bf8f9484ef3e8412c8f9507763ae207ccf9b1fba3e0c25882591f2a01a474b800f2af63e8413b8f9d096e12f47cc8f97087e4bfc07c8a6484ef55ec7d08fdd1f0602dc12c8f95027216647c982771f3210fc015900b299909de74b803f016e09647ca81311f1609cc259842d295a3e5c3a183212549096612c80b71fba09da12cc1311f1609647cc82fd1d2e09cc163852302721ca42118f931f361074b098f891f6a3e1c0a18f830396499c7ce452382623e2c12c8f9905fa0b1c74b82730272167a17ec6150c2202c47d0427784b23e640988f8b058e3a5c13981391f063e3c13b860b0c4e3e84058852305fa00aa313ce9702623e2c7c182591f320b1c13981391262130c3fe841d0a523e6c7ce85b98b46499213bc1311f160b1c74b8273027209dc7d086150986153c97842779f0609647cc81311f160b1c74b82730162133430884290a9e22f445988b11f2e3e7401585ab10a63e3497992ed0e8650cc7cd8f93088a121427d425987f204c47c582c71d2e09cc09c800f22fa096421384b51f4209dc7c6808505ba03640328f830b7222d402e87f90eba4c5431345b983923e440e59554860f15440bb427782623e2c1108e97084e04c47c582c704e604e4a7a41319d2e09dc16c8f8d05be3e44098830685fb05347cd427780ce04e474b805d001e0bf47cc92ff1f2e01fc3988f9504ee12ec1d8827f04f23e7c0588f891f1e3e84a72831706360b2c3058f911f0607243fc9309080e228c20e8f9d1f36540c2dc473185fa3e64033800f0992036401681a51f3e1894220940884ef0bf47cc8067001e09dc7ce84cb249a03647c681a501621e6a13bc2fd1f323a5c398842901623e8445482cb097601fc09c8e9700ba1fe498482771146503a13bc2cb02723a5c02e944f0e86182c13b4731897601fc17e8f9900ce04e474b87a501623e8416588a90e621d74305803d29ca3e223d2ce97001e069406c84cd1f42183416588b911650bf6a7082fd082b188ca5942fd882a3e54007869504d60bf4ab344158c4a10523cdcfa10cda24a23b0c427295919be26d842d141e0eb4a5686830e861fac22f4245848a1e6c3a54527807a5442291c4290e51106e16587f886df0dbc0ba4339896a107c9d642599f2a3e2c163806304b212c434a8fa109a613647cb8f9d00fe50dc45c8761100e4b5c3a187a51d2d0bf67d084d31f2e13647ce9437076201fc10b806304b212c46e58dcf04ae088c1158f891f1a0b1414f88a90ec21fe417e86970f5e4c24a4d8405080e19bc29385230a5221747c183392a5d105620a80128677135420d8033223e52ca098c2cf050201f4a9880e500ce0174011800f000609fc13c8f8f1f3e3e24a99822309620cec3ed806f02623e4c02b87d88fb712c40338023006e00fc7c987d9a1ca49ac7cb84bb1f290cee1c9874306761f641b7c33706dd04c620e842302623e547ce862527cd0cee011800f0e861d243ec8795272a2c3ca7f8f84800754c409c8023001e4e0c7c8839306761f6c7c7831b062a3e0ca71800329e10cee7c88f8d01063e14804833b11f11f6e09c8023066e0c041b787db0e8e538a448c31b02a91de61638747262a1de2190c4db04e60b1c09c805d0c160034403906709723e7c3108fa0852f188434740b181623a5c7cf8f8f11220a5c7c58273058e04e4190860b0c423e547cd844b0dca19ac455872908463e4c2fe8f8904320974976874325d122ae0158dae86433e7c7c794171f350a5e18d83211f0502c62668f9f001e24b41638f9f11563e3c4488f87027213347cd844b0dca140433485a30c1618847ce8f950162070414b85291b5f05147c148ab899a003c45592bb1f1524b67c588ab85c2188cab348919f361cce07a84cd220112a61d98f64860f3e1c7cd814d1f1d))) (q (ReplayFast.packedGroup 6 0x55ca479c42511e53ae603e93a29d63037c9554ea181ce4d220c9c5e503253a5e13994da9beb12ecaef45f788ea54d22f6c6b70bd90aa625a82a8845308a42fb4dcf81ba4b6a063c0c722f1373601c93729b97131c9444dbf830248e20fec32f03f91e6e38e879a839f06440e74daf80f24ac20bec1d702f935e6079942283cb08940f24d618712474235ac6cb0d691a6e378869a98e70d7c8d74c6d860a456a634c6ef1ac131763668fc292431b1c4904c518d963ea2622c0e71be930ee2b4917e985315ac88b4c178b1a3f4a209d279082612aa5d4c6c70d9a31920cac0f103290a362ac828c9717014c9624b7181be522a183c2a1264d066e0ed810703360c1a5a7c2dd28d909766df825d24252c86ae791f08bdb1afc2f644f18ada19e427883e50949243e1e98eb08a5b14b415145238a46243c614452d8cfa4962291c52318e614b44bc8e1e8a5b148c639871f0a5a31a419a86eb2542314429c86370d9630ec184c87109c62144a8783090b2927463608ef50aae2742507c5c90ba641da494c5e50cc5148e62e86d50a5a31a438f85231642305c77a83790ae6283c4944b0f8e3e56aa532c6c710e1283e0f185038a0649124ffc22526d91cbe1b1872e92fb099c11a497986624f92296c52d0e4231ca3d9c56d27251e660ac87b28a5b14b42c28798926f1424a8c8545125b045c89a452d8e3a14b2494c2ef07460d845d4490f85e62c82401c67d1181170e36895ba8a5b170c296856d18a2311429a8537187631cc8f48c5c8b8330fc1e6882d100648ea296c5c30a5a14dc639452d98ba243c26d85c10b861b5426d86d90a6a050c61d909718a2137c7838507188a2254449882910663b3c94f8c6d078a10b420f86d10cf21294257852d272649e49d395fb1dcd243eaad8c290e2e1c4c1b482e3071e1a0462e897912fa491444d889f0e7e1fa41ca81e30b8213bc84b86988b871c5c4be89790b864d342df85bb0e2623e626680228b87159c628909f0d9623e42e1890f18e61c5c26d897912fa0e341c7871309de1a0484b950e921f2c8417985ef185123e662886cb0ace427c0f1821118521bd43f488f921aa31ca47cc5670f33427c62886cb110e225c9228c5c8b9b0e3438a425d84ba48a217fc6592b79090e08e8520831304740c441198ad219e423383e30959010e136821900c20a9402180790f3e17343a887990e564e1412182ff02324202477c6c90d96345245cc5e1053522d62da9318916701541f948b186be05b481048ab9f8a5232454cfc513fd228e11f8fc511e92266193832905be4ca242ed2cd290e440a406c45b210619c23fec6cb13d51f7e1b487188fbb08fc3ec47db85e62be23ecc6cd111a1bd443287cb289617aa3dcc44b09f11ebe28386d50e811eb625a88988f4b06f40f7479b8b0e1a2c389417b82ea05ec0ed855c87370e6c3b98b5a8eff022415091a68ef30efc9454773a9de0e6c1e68b4c87370e6ca7740a981e202a2398c4af0ad211c4253472f865e53f2336c4230cd91ca625e94b8836306cc02681b08cdf014c02781b48cdb50ec920463980ba1cba313c0bd018e085230dc8870d5217a230ac10702ed073e08381cf02ed181602680a48bdb0efc20b459f8b3e18e43208b4c8b3f2d3c3248b8a86df08fc1b783108a471bcc80f44b989c21a621e1c3c308dd11861e985e88837176432d8604882b0d940d8436faa5a17b2190c32106dd0eee10e832c873f243c1a8436f8d42425219dc6d50da635e2190c6530daa2dc2187c08709a2533a17ec6f90e0e0e7a146c1db22390a2618094a884c31b04193425d9b7e10b47b5425b8cfa13f207cc06701f1096617d824106860a0c49b8185061d079e33d86068263141c1e9851a816f1bc436590bc816719f487640b18d7e0c92015c4b7039a201a011c2e329a10056075841a801f061c3dc400d8df646a2005c0ed2801001602890e48007000c1648f91058e4e0c7c54003800a002c7ca80b71fba3e0c00680db018a3a5c0018f8b001e12e42598fa11f2e0eec971827527a23e7a007cfdd1f06079c006400380163e540068e97001e3e2400a8f99297a3e1c13c800304564dd47cf8693245e3e8200ac00b1f2a12dc25c8f9d1f4218ac19d400f801a030c0058f952b123e7c111801504d5002e7ee8f83001a12d42618f99297a00ac7d04005800a3e2c9c1800a800b4aec0078005001a3f747c181bd1f0e52f40e58f9d0c36002a002d2bb1fba3e0c00680db018a3a5c02e88070ff2220c8618743262a001403a825d083a100c30584191f29003e7ee8f83001a036c74b80b325c5002e7ee8f831f22072400680db017e3a5c01180b11f1604c403e807f00163e347cb822b001e3e4c94680131f1104e62d3929a80274bdc97092e8801f04c403d8f8500fa3e340058fdd1f0607240068e970046003c00994bd1f0e0e4c97b932d0ee605fc3ef836e802704e43fa94e10456003406194f30026096209cce970e8650cc7cf841529e504c67ee8f830392003406d80c31d2e017440387f90e861e3c984876f027204c47c98277286609e47cf8f892b12539412ccf950c160ce209ccfdd1f06072400680db1d2e0174011800f297a3e1c97783930fba3e14a808b0e82633f747c181c91d2e017400680db100e1d0c06280bf017a008c6e684db01ee3e3c18a80f91f1200f413c94bf0eba) (q (ReplayFast.packedGroup 6 0xa4428a46738e2e1c4c1b48681067a1ac43394645a36606da30bc6f124a9004e07380128ba3099c31745b18b9e21fa272c3ab07b509c635086ab0e81082e4a384b9020b15cc3408f2881a309b46d94009a43e0022066c6f10db902fe3699458815b3c642f4402586be27da00cd2ed0e8609ba004c009004a0ccc056892b123e1b4c49286ef2391002600480190cb6568200cc019017e0bcc48c40bf80320bcc01283331256569c4cf914b0daa242a056c2f30031002600c800905e623f2033c3650142019633e82c080b70d9433d90aa804f02b40374025804a00640138a050daa019402d814f022e258486295a71321016e0f180bf12c1009e02d8025804a009c4bf802700ca019c0f1814f12ce045c76c406780ca019c1958369004e006443d8966804f00640328105022e053c0f18027017f019c032832b06520da417c83950f8a082c3f2823704e2225c922890a804f00640128027020a16c42728065022e053c0f180d10ae6033405f821500ce28b42ba8a3b0ad60cac45d95a706d2157c52589a481a3019c032859701a2216a2d8c1170a6a16c2299c1c103dd04160128efd145a3f44ad389a481a31fa4461839480b7009450d4027804e400408b80251e7a3ad477e89d4804f0194033832b06d2078c00c80251e7a002443d89da804b4d2c29c801900ca019c45d8913202a002438d86cf01a2009c4ad898b11fa1c84272959713b627542ba8fd10ae60bb44ee88d5126a41bc92d846a803326b402d80670032009408289cd2542197c47d8251223504164aa8533138a016c03388fb0c8a446c44a82370e7a4c6c08245338a66016c033890d11f514ce00c80250cb623ec128805b00ce446a067c5c918a9016e02d88fa80d31a0c34c405b80b627344db86d528b2272202dc9b7135a016cacb853321e2270437389c50dae01a42c289bb0de2142c4aa85c90d9223d442f873905f60412034c9ad2b2e14cc87880670032009412895b51e3e09cc8b6405b819e016c4e68573207e0344034868e820b569c4c24069935a016c82489cc80b726b402d89c5020a01a432d89c111f627244db95b5155901a602d89c5020a01a403380652b3618c44e085c7136e1b54773924904f223ea082c06900ce18dc323959b1381016e02d86831391016e30592350da618fc36d889b0e7e21ac44a8829135a002445b806500b626dc80c84e5097226cc965929f009243ac0a6810521de112c84c4105a53e14a408286170ba2283a875c06900ca43aa80cc069135a26dc369863f0db6226c39f8895105214d434c84db20321132875d2310a5243aa80cc3c5253e26ca797c2791e5d3e1610490189dd31b247744f7ba022509a4b7c6c3069e4c5a247c48f1ef625bc9154f6f8cd618c2479c2db1f09123e24788f31edd46bea7989049dcb0f94a3e4c5198a20c3435686b31dc9029e08a80a6a35317741118602a07711dc442501ba0364f5a7acd03b1eb2367275ec0831d7945fe2b38516880345fc3238400a2ff0fec200864b16a53f2614f8fc8a2330fcc1f786792c09445e1798b44a1eb0bcc5884ff98de654aa783c1cb0a523fe47834fb980f201fc7dc428985120e7c967508b8b26445a1a8c35d06a1415e3f783dc958f12cc23b84e92656024a560c3ab00c6130c9854aaf8a163362556c6d5298d2aae38e920e95531b0c28ac5150a2600d2551c6d52a492a8638e871490df2b1c36f8ac090cf2c2c1788b40909f15cc4a3483782161e5a402c5cf0d0644622ddc71d0f3a16fc47c85ba8a631e5c4b88606886b0ccc5528aa30a0e4d2c29c8a9f086a2ab429892a10c6e19645558867155d14c61e283d1079a2a8221ac3330e422aa45528aa3269614e454f84030a0e138c320843510de213c36b8573207e1a0430b85cf155d10d636b8507100a20bc41b8857259614c407d843495432aac82b8aa0886b1b5c950934b0c6e14e454f84e30806166c21a932d0a610b36027825085170884166828aa0fb36fc8db806ca0f341e40e181bd039243d283cd079037607148455079a0fa41e28bec5a309f145e60388dcd0076000a8adc6cd023a28c21cfc39f06b1451e4c78255064944d6269846a8ceb021433a512980f64d7288bc4b301da058c9d4490383b20d2c48151018186035ca4848bd884e22f2876c0c101aa1402850cf0d28ce428261dc2412a550f7e1ef8c3a80db00ec072806c9d53108c75450d580fa0b143fc4ea9a7e200fca1c4dd19ba23aa27afc0a10cfa3d7a866c36506c23f7455850c38b0a1e7285ec38d241d425e3bc86349497055c52550838dae494283bc64b0fb9304637886f31821419e3648ffc82f3076c0bc4eeb8d8e3baa811c64f1669191636986450db5408632d9604a01717640f34a4b94960e527eec2f314f13e2e0ac811d1f153f4e8da90cc9f8b05648a3931e9f87098416f88ba9f6b015c9d547bd81d60bdc3de81f29f534a744b84fa181ba544a7cfc11d206606227cec6f321293e6e06f8092902b191c40a4f998c8e3bda7cbc6cb0d9a30727cac6bf11313e4e17d8f91847e44a2790c11d1e413e3e36586cd16293e3635f830521992a3e6338a8f03d230927c5d1d303113e269918522859f0b4c16791929f0f55c42ae4f858d761b049ac4d058de2341472d4f8382f6158a7b5c4e309be35225b8c1bb16e123e607a88f89ecb06ec9344f078982) (ReplayFast.packedGroup 6 0x141c87b8d2c924b23bc2818d092a7634aa464d55b067d21ce19f87c502b5218ea0c8560867f218c492815b067e16142b988ef0a06221c415887110a2232409889471a390cfe19f8863a22e330a28ccd071ffa34b219fc8ef02b615dc153892507fa140c81f8681114a1f34443882b10c621c444088511ea20da419f8cc1135633241e984b9128e24247e08521262203ac32581c10d66146425e92af06790cfe0ad8577054e249447783fd126a340c281888d102e22943e6888710563d441b483d31f82148428286b3067e055c2b2855f08ae15ac9b1887303022ae249ac503110e20ac09888c8924b0f2c66543fd8a6e247a153c57702b623bc28183f7054e15a41fe8d19124a556c2b985851a5e348ca9c850703c627ac69d893517ae0a0c9d29126926b045c495949327f924ae33e928e924b33444928d2f12560bc45eb492b9a46140c68c888710564b2c94f8117078a4fe4a498a0d03c63f1a492c0090b0a33444fa850310e21f8c43f879d06d20b8c1c784ed1e6a470a48fc56711a90a9e1fb88ef0a060a9c7788d1891b33f04352901e854f0fdc47782a711de140c6868887105604c469148c38cfa3d5a42ec3d328ea2144440894721c612e216dc29b26da0b6c38a415d86ca028483981b508ae41620adc15b02ba07f62f7837d03fa450a40dc3610fcb0cd443d415b82b6175668a8c2f0a0641dc5a2415b82ba3dd40ae815b11de15dc2ea87df0fca140c5df8c1b04821f623f2c5030dea1f2c1788b992b962be23efcccb05e22f422eac6cf0e36140c92d85d518663c8455b45d58d9e1c6c92d85d508e623bc34281590a12140c452879925661f342b99455207e3d4434083692a1e27841a082c51836256484593628d0b1b3c92d86738a062a3483b8a688bab332c2468abb0e4234ac68f81e910b915de2818c89181641dc59242f58d0231a20aec15d1a2a3464617864f16890576477815d05ea34920aec40111de056c1fb83fd1a7643ec281850902ba27aa23ec67d01420afa1fec8ef054e0fde2008503212a34d21e5c2f316990bd669482a78a063bc20aec237187a0904461806717ad056e0ad8d0b1a122d0c32590fb047e30b20adc8ef02b6057468882a71a4e3ff43258b4882bb056c17a88ef02ba0f5422d8503114a3dcc9598681079640fa1ebc4e11a250f5622d83d30a1202ec416882710da4acc1fe90e30a8505760ad85031a2e3fdc7f6415b85ea0f5c4778d151a66349422d850913ce278c38d8503114a223483592570f9a213440b815902b605742b99553157640fc69886810ce6247c3388287050a34ac2ea93110aee51841ea80e10e590f5e6468c89190632141eb864b16490f5e1e9845b228a438c1fb42f585ea343468486470fca1b5468142f591de140c23e8d111906275c68b89d31a2a346422d82f5198622947b992b30d023ca41e5c5732062343a17ac45b114a3ef47558f7325661f341e583d7050e0a14340868505ea206c83585470d6615cc3ef833e9037056c0ae872c88fb23bc40d88d9124a0f4c23e8d291f7a349a23ec8ef1036236449283d30a0622944468887109a219440b889712563d6422d83fd0d2211f2495c3d32abe118469d86a32a462d42492cd331a4a116c2848503114a41ac4468887114e495c3e6884d02ae056440b882b10ae15cc55d891f1a5654644849461022e078c04481ac923f00244f4871d293e1e6c3ce867305c655bc14181fb25b213f40798e0317a123666468c89190a323c284864721ed206e46c83d3103634dc7de8d3891b334946998d351a62116c46c49199fce3bba464cb430a0641dc616487b86fa4f8a40dc5031dd1204636986dc8fcb140c36e47419c321572281c6ef1022206c3f28f510b0a34b42b991231362232468b8503199e1d0448c868f0cb2270c950852310f605340a595af15792466377881110363d442c28d2d0ae626c468b8503199e1d0416e852310f62af41af816d06a923263778d331a2e140c667881b0e361b3c40887410fca3d442b985851a5a148c43d8abd0a5a342c1f684f91fee2322489c569100523ee1af95a891931384734487b8d56047443d481b8dde34ec68b88110e822464368891f0c161764690881b0ae6161429d88fb0d561a8446448fb91f6244c73f48fb8dde1bc41d892dd09764dc240dc8110dde345c48c891f0bb2182c69d8d210fca1c5c3ce87190df234b429d86811d1615e440d92791cea249408b88fa924b17943558df7248a225444d88290e7e146c1e280490756180420386370fee12e482b481b8dde1d0440d8abd1f62148a48fc6ef1a76345c2818ccf10221d0469b8f0d0c7e22741388857022e247c2b985851a5a47042cb8abd03c656ba48fc6ef1a7634dc31f87e50f3a14ec3348e8e92331bbc69d87410d4234cc7ac86db04e2225408b8fe70a46342c826811d17aa29ec55e49138aaa404a2f1cd190bc634d2485c35f28c523f60f4890891f71bbc2918ec31a75235600485852a4e16ec43f48c3a7ee346245bc20f238521fe2c2949e90f7147496091c090231bc440847e5870e1d02281c6ef0de21f9428185851a4d20463778d268a071f9437785730e820de438f93e510221d041ad945f0a05204619a8d3a8a071bbc69685031a411f9677a87408f8b1614aad401186fa00423a0c6f30dde323239cd2c70b351b9e00488111c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28b2107c6f90e2e14142c689e71432407c4908fc10daa1f2c5b18c4917c2457464b4013804a18dc76996050cf217649d786d1034a42dc009838d071e0e1c14a8abd17161e6c06c820f051222462ec959b0766417a144c31706460c74908814e8027069401286372c0a1c1c2ec93af0cf23b4c85b86f9241e0a5438b9051157a2e2c2c287150d164a743828b5101b2083c14480130b8a4b9c079959b03663ea444840138c6e581433c87070e0a17649d78ed30da2511c8be959b01ee02aca9f897720f242cc8b7910500263cda5c5c6d90a7613e434b91da96a31b640dc858903be076c29d90b922163cfc8b980138206004a31fc6530c7d2c964ea8b250e292d3637986ef18fd2c96170832c95a319ec22a4abd8ca2194c57c8b5105062c9255dc6df16ed008e011832c8c7f18fc58f4ab98c7e2e3a55ac0c328892ace06180d709fd2ab611b8c5c89af17648d485d109ae566a448c89102a12aae09b832a842b031406a8214955323e40a84a8d871e162438b4a7b823a1ff2527d1c11a7e4af2127c0330042093a500c6f31401292e363953884c309849944a3ba03a2c62516c5e104690eee7db94951dfe0eea11ac2670ba2493c11a473195a2355c7d88c5687cf0f9c3984a1b871a03621c1c383070a0362507c3b320b918ce15c82cd0579103e2078632940b13243bc49f7824e21ca4ecc1e101b10096323802493a71e6c4d681fe92ab556c26c88e292370cbc0084917841e008a0ffc5350e3a07fc24689d2804b194c5ba80250ca6281436c8b691d96523a444c3052371009636c80251b3516ee38e85ba804b009436c81a5080226b419fc71d0ade14d419f81ff091900960128a0e8baf13644aa43af8d1a1a2c06c404786fa2762012c0250db2523c3298b750ca62cb417d86f31236245c31f9245211e225439e931b16d2011c922889510521b54363850702364a7ca2c8889075e087c2eb402593ee194c1af838720aa00940ab8b7f21d22dd2500c6ef197120c6283811d106127de4fb8a00941f194c5c14a058ca629ca500c65316d127de36c8653291e3ec453943d787ae34024fac36513d702842b881b293d31c94a9b415d8ae205724f3c30103be076c802832c93cb3bfc19649e38d92542a0ffc58903fd2776ab2854893b70cbc1ce49d9865e4f8a4ead1210e29217e42f884d2261274e9f780d88b7716ec38949cd8b8e17a24e4c4db277d2716270950e9387030c93142098dfa1c520fcc20903f249bc004816d290527064e089c308ee11d47f249c3a3ca11ec7f449c19fd647ec23c91e68c8b19140da49bb86be0c041c381651402450a4dbc23700cd26ce3408714935b0e3455549aba49e095438c447d86ca11f24d2c2e10e310f2e35e86c1212d0a9e4b381fb01b203cca16415b854e0f2c4bc815a8ceb0de438f8ef521c21c5219fc56f067d00260048674933f002475e499180122aa228ac0090a2916ee00485ba931700245c5498580123f4a4bfc0091f1923e600488f8861f00241874967801255ba1a2c0090689258600492fe800b0024002495b801252824acc0092519008e004802292ab00248314935801251aa492c00922d11e26004878891df0024856438180120e023d4c0090f5123560048c729193002479848c380124392276c00909d921ce004912a90bb002480644eb801213aa40ac00921251f7e0048a4e8fb70024aa747b580122792339c009289907ee00481fa8bab00249be44ef801249d206cc00901b1123600484ee806b002401a43d982ae37421ead2c122050f2e2ea88ef0a060f2c1ec83cb07aa332c153871b0d9e056c281852d19820f4c60d8ebb16650f2e1e583d5054e1c6c0ad88ef091a19cc3da81e90a0654e42b98fa68f6b140c61a9077169512361e5848c8d0b055c28cc35d20a90f5639082a687970a9c367815b0e360f5429683cb11de140c342871b0a3218dc865451990ba1462342cc2d20ee2d0a1eac2a702b60f2c4778503114e2104367856f0e360bd41af8503208615cc2c283d50a0e0e1c82a90511362055c14086810a8a449c69343d59a0634841ea8d1a87ef07a429f42a791de0a9c1fb45778482456a153c2a70a0615dc61e907716a515de36a85031f4a205436e42a78a060a9a19fc0090e3a2fe217ac80303250a9e7788d2284b3161494a8f790ac1062608e8fd082b717540ad82a7067e06243428569118615dc47785030fb64a8431b87df110e229437a92ad10561f343da887305ea2ad4690825918610bd696588c90a460bd447148c9823a441c55e487394fa2e647688bce8fbf1a1424647db854e0cc40c44685854e0624273c3630fc906263ef88ef0a0606241ecc8a7105e2a7c60d811d259633120c4c2f10fb621cc3ef833f08e623bc281829d091a1bd4453878d105e23243428ab5186227640f48e1d2a720474121818909ce13740e3818f07b20bac39d468591de0a9c38d833f0fbe123428188a7105e4b2c34290f49193140c61a8d1d157204747bf448d91de140c2468f7f1a3d1a1608e86848fbf0a9c38d833f0aee1f7c46486cf24b62efc2818c3b18352326153833f0e361b3c92d82f10fb51f7e38d86cf24b61f7a439c2a702b60cfc2b4853711a90cfe2ea8873067e0a9c4778503119215cc4928335254218dc49a8d030a0e255455989eb023a30b24aac71b06c64dea49ac85d1a3a) (ReplayFast.packedGroup 6 0x3edc10e8f7b065927a619786d9042214ec0098c3a93b70cbc4f4421186fa08444ed4ec387d20f8446a4ebd9c3e1b7275dc9d30db93a7e08e95171d3e1b6a75ac11d1dd53a3e57b85229d17196c76945898b1203623dec2c907261ef273fc1db01b139d632d853a8c7f18fc43849e593ca560a55ad5e3156a0a6a5e5d4f3205d219e5e588669cd336146c98d9d21e6354a70ec789132138660428081056d034e069838f13a9286e1c78a1a9c23168c276838d0f390a2e96a930505152f2e1798bca9c07354c6c9845b1b3937de57d84b91605103e345840e90bf217ca94460987c618226ebc2830e6a3c4c6184da98c962e4a6b0cb6f0c9635ba69dd4eb05b50dfe38f837f241d2f2e1778bca9a732cc43258cba901b173c0ac880c9a6f365c57681e919f534d617786009a670bc457a4a6794c20bc45334d318de21bcc5da4d2f8ae23d7a2f4c6490bd134b6a9388b717e134ae3418c309a4f3efc2564d258a12185a691d137110d343e8ff868e8bc7343c2f14d219b0a4b2c6b74d1f88b61a6a11ac5350469347637986ef197d346e92782550e29290e2c68a428ec300f43b0457d877215f2431c4d310c534160099094995313e437886f31a0a32a2230c3d31e36118210ac2151df1345e7b184ac9a2b54f428a855e9a2700840198087132211b2687cd0f1ade0f341e88d529a1f0f3c1e88d44928348f44a046518ca24252686c6f10de632ba655c6f10de632aa685c50721ed34269ac82b68f6b020404380bd01961ed2683c4cb09f9340e01883f296b3138c26f8b589a0313242804cd799ae3404215842d1f0134067bb842f246d250668684e11a5d18466808f228c1f25043ae80dd1fd51836306860f0c2247e2306d1990c1a4692680d199084e467266bd223243610c47b04ccf999e09b41398f1c999f3cbc8b54ccb8c565332129c5fd04a51eee07382c705ee1eec3a393151bad322618f814e800700ec01c800291b303940f9448f91b2123a590cb211912568c7a44cb9a7ce533481f42598ace0962646c6592a913226ae1841f1e8531fe1e890f91d9d17a6365888d10ca0f442f486af1f8131ce7878ee31e1531a62b585c298af3f2c36d4bf1951a159c5ee858510fe218c269846b04b200c40ba4bdd870e430a45bca8d0f3626b427688b701b12f5613c8882955f2f745f38bf1187e2f52543ca87023a2f9a44bc6db0a3f225444b88610c350576357851e8177546405d811702b924be4978aae8c1319e4afd860898ab0bbc5e14c3b8cd248225cbc44b0cd502ce50688c301652bde377909493cf2bdc47b823d172d01a6271806892cf108c7a7416faa4e259a014c02902dd0e161c289e690f31b3443c46e7aa7a1b9a17ac57105e92f861b08f84860f037418347df883a2f820f8c0ed03e11eb607287ac864f0c9c3ef490b8ad6242a546c71d15190c9e2ed8326986b01ec7dc48f3869223ca3ccc6f30f3130c637795048c371b2430d488380ba220a31cc0e70c7125960818964985b034c6b0466d807e19b2605c6ef224d1dce239877297f303aca7c400b8382002a5f0c431288124c607392fa85ab0b5449841f1838207c249ad485126916c636b85b097a347b48fb841f24092ece94f8bb29777004c84a82710e1d2e3e0098b8b94324252481c6c112064a525b1ce8f21291ed628084a687170e2c1c487b496a30e2c7f18716955f2abc66b4ac986f22752053c7050d864274053415d878a057255ec6f915731bf415c49678b0a1e6c38e949f0d1a259a516c68d0c5d23be2838a7a902b4ddc96e41dd83be077438b416f86ba00c400e88ef102a0a3c0b780d893a71bcc3778b2e930b35b47d88aea92ff1424a8d45bb8ace16ea481c58512061e7246cce111b523d6c2158f68906f236431fc6ab0a35180637986ef1775174693b87128b771af42c28f8710fd135e1b285c2864f0f8ca3e4289871e4fca07cd4f3057102ae94f8afe804b02642554013802608dc26b8637004a0c9c8da867b01560e1c0098237034a176430083c50512426c70f897f206e141407c4327802602ac1c3832689af317431f4327846e1a4c516420fa31a4b44125851724f502ae055820e826f084c1b083a28223044419340ab804a176400986d1034a16ec55c805707c2249405589d3135a1e7419f853522fe168441b914e815706940098ab900ae009436885d90b760f84492850510e617fc1e282370c6e02ac8da898513220454ac18a1901f3317480f8fc10daa3122055c1a500262ae402b80250da217642dd83e110e618dc2ff8f01046e463412580f90ba2135cacd8325065a1a0434692e7028204dc06c80f701560a8c5164ab9804a176400986370c021be4383867b0e2a483ca36868120a22ae255dc04f00a606da55cc013046e28b63638c5d0a46387c80f86a30daa54146078283173d25de46481b68e630d8402345bba1360a2655680138026083e107863e846b07fc2c385ba841f317413d8ab90dde3fbc55d40138c6e009436881a50bb2581476993af0e0a1c1c33c83c50026106c1f0892510e61414107836906fa0e1c11a87db0a2a427408a8a1921a2274c3638fc1110e225c9228cd70e623ebc564420f804a1b442ec81a50026106c31b8ed307c2249443983c52c0a1c1c37c93af0e2e0a2437c87150d161c5c38281a513a6083c2c74289834a18dc4c8855720aa)) (q (ReplayFast.packedGroup 6 0x19040344b178ae24e3a589c3e307d621ca57bc6cb0d9a3132569c64b14f12b2e578811d1ae52b1e08e8b6e958b2fa408e8a88954708fc63f49e39f821abc4f1487b86c221ea51dc523047e2a8a11eca3b203a08f45d04ac39a2e13e2555c61f12712a8e2918241161109863678261065523fe4aa88fe953317a41e880ac90970c041ae907b070e2752034c84b00d11aae93c8413095902b635486ab0a063fcc32480ac9097212c2d84a95a0ce4a04a0f85230482301a4f3c5e513cd2a3e04280810579299e5468e109497461c753832493d3006c01683f3237927361c78aaa938b43ec2914905870e24124c2c56f040e4dfa04ec571013a3b1a4bec14d0296524a2ebc71f06c60de40b2907b1dea175c38a49779242262a4a3c225288524b6093913a924300cc76d4909a63e24b44f040cd849a0332426c4a5078a27323edc09f07e51f0e5b68fb114ed1b6e08e8a76890308fc53b42fd85fa029c3e18ac30db6310a17ec7c3019a029c240801305fa1f6c36a86dd0dde261217ec01318ce2a3c17e47db814e1f0c5698c591f623562240c7db0026309c24047db8f86029c37987db1b21120600987c3014e1b1c6c186ef114a1b7442686a309011f6e00987c3014e2f743ed8c148f87242400986d912421f0c437cac50dde21ba3e1c64f0f8604745aa49218a461bbc36f8c4092131a94009864f112e0f4c5b686ef1a091a960098e8e89031a94363871d17e20c8422d848124ad225e36388970d461a84a8547c39dd61a8435687c2917b15ac68a483784e620da2f0c5e112f907e626c81f8913f421c4bb4837896a22f23f4c9552a422a3442e40cd8026246c39880cc897306e42c740cd814e12e44718681019a011c3f4864f209637dc57a873f12bd1fa6363837b203620dc58687e9162520de1bd86c7106e08f435089c5173503361be84b921860eec066889f20962bfc6988c26913f12e41be90c30776193c066cc1106f6227c58b86d50199227e11e8aa3173d0eee1be90c3077520de36e837b0de608f49c340cd819a2c623ccc6f1174112e605386c70f32238c340804709722e0c5968b5b0fd31bcc4e244b9814e1a0436387e9113e1a8441b888d1ff21cfc80d823b09722f6a44fc0a714021b723f4c2ef1749011e1ad80468f33029c36387e92ab62fc42b983bb113e2cb45398b7516fe142c3cc489f9b221b1c41b889f2a490eee1be83010775227e7fc86a506421e6405a483785de2ee23f4cba505de2c723edca991d3e326a36dcfb11a810bf6370889d10ae242209ac6470ca62c1207cc3632b51029e07c85d9014e079c1e2801305fa04d220dc36518d10bf607c85d9014e079c33d90210da20c041ae940b0153014416040a781f202a42ec801305fa3a2c32d841b20421be438287070db6346c4be80a701060204843939f2112051c90446db86020a8c1ab907b067d0bf607c80a90bb21b6c30386f90e0e004c17e83011aba1af483d8295a15e0a5236dc0f90152176400986d1078a4a7409a83011aba15f235ec35f20a10fa61798d32826b2eec56540a9802603e40548e8b0bb2181c37c87db1a5a2482054c3c5026a03e481086f90152004c37087db112a227444f8d2d1052215c3f48837212a1bbc4a38ce0826b03e400986d90dc21f6c44a8d2d105214ec41b90950dde38c45b6852304762f9a07cc6db0d7a0d9433d8a4b07d203e40f385dd0d7e19ec1b28e1914ce04d21f4cac707d20f8452586bd0cf61b6c1b28e1910e603e44f485dd026b1e2409a832d230e0ae24f4cac714961af433d86db06ca004c4f480f9199e2a52565ca4f21292a564e9909494971b6c35e8365158e25441c3905114960fa453346bd952a1b6c00986bc958f2a5436c80130cd21b6429d8b62955f4a440044a958db6004c54a4a9b8e3a1c4ca14955c952b2a3438e8207150e0e7c5c54a8790fe430c8e1838d2851299e04d812700b124fe0718ac6873f0c041c38715164a275409a82dd073d23f61ae8387235e414231fc8290c7d1b6e0548013127e2abc35086ef0e1e1b6c5658d4319c22fc444e8d6910ae23f2527c6f30dde327a4a3cd69149e2b2a49fca67002624fc54386d51d7a425474f86f30dde2a6a49fc35d070e414414789d50e3a2a5449f86e1113a215c44d873f0a463a7c5728ac5128e12e42b986811e552a5657b8a94950f3e745434bbb8dc222544148836952b148c74f8ad690f3141c43c4a87952a3a7c6074a678152004c55786a10d5a1bbc36d8523112a1f0c39e8a8720c22de45338ecb16d92abe36e86d50da6316c56a8eb51ab5248636c853b002602a437090951242225444e86ef1c621fa441488570a462abc11d8b87167e293c53b47db9776425437886ef213e3b7c38740a787c21b4443980a70fb52ad61b1832f26f5292e14888d51d86176c0f346bd85460bf637088950d8e3acc75d8d352a4902a61be80a881631af47ca40a981520cbc05882fd204102c6471871f065e448406482e105fa02c419288890c0e0c0c3ed49e983ce11249d747a1a13a14c2108cea726da18d2054c91b13d2176436880a90cf60d8415c82c103ce014485b83ef156a0edc7be40a993d2176461d832f0e3e0df4471955b1a361e841ce82fd0ae6078c05496050c0e188c94e9299065643647c1814314323f3452582111e962c0a4bec30312f930ee1808375292a) (q (ReplayFast.packedGroup 6 0x7d611491a51e4603d489680f31f9e036c06280c30e861d143a38751060e26940fa903d0f722a0c9739197085e0a5c8d14a83883a3c8c02e803900f24664aa68bdd085201545fc8c69234646548c98a8322ca36ac9c2847302fe060c94e94d521f92a0e75985fd08e60d1c14e80928f733c8c8cf80390b462a0c8cc954d085201548d187b908e636ac0499165053a0a842fe8b17868e464a541d19f083a16648cb8c7f085e468a183c307233d154e0bf818321fa041c2a944098bca056a183c229234a3c8c07a912d01e63f3c05e8e3b134a07d481e8409087e2a0c8cd8307234216648cb8c7f20ba36b423c890d0042056c7088b42950703cc7e780f5225a3c8c11491a5134a07d481e957508110c1e07a912d045246944d280db01e63f3c79181f5207a1d243ca874300ba03040b182c9058a46548c982eb03da05fc0c190fd020e534a0fac7450ea2061c0fa8a83060e459414e8a0d969e464a4d2c1c1037e468425fc711232910268cc87490f2a08a48d28f2300ba03d489680f31f9e036c20484bb17ba466c2d18711051a465487e8393280510263a1807917f2465438891a107e301ac09f90a684533c8c0798fcf0072036c11484bf2a9a01bc25f9199098610248d082cb1e4601740798fcf00f203d489680db0e860fc440381bb21f912fe8cf8409234208a48cb82cb1e4601740798fcf007203d489680c5018210fc94592c324f20ea429e919b097e11e4951845d21fa203c1f887571f420bbca18440981ea44b40e080f31f9e3c8c26280db0596467c114919700ba374c3a394332346112c506954d134a102493c919b285e0a749684a0d9b9e3c8a1f8c7450ea21d0c114919705963c8c02e80f31f9e00e403c80f5225a036c1f88bf9100e46540de90a7021a27ac23c919b0ab248cc0be817f060e27fe1a6919293d7024c04882a102fe53548c943f18182030c05e84c3097e46648cd95790ab213b49484229a33e4b9c8cc84c305961a04791805d01e63f3c01c807901ea44b406d844504521d6c3a889a51106093e02b80391d2e17f41f8824f053a024c2398eb2934b01e479180392236220a114c0f5225a03cc7e780c1018638ec0e081bf037606f48d0919521fa429c2d192c3051a15442ab93e9027e0e1ca138e55262e08a43bf954b22362c221f8c3f1116611cc511903c800f12d407484e910424c243a380068c8b37e438543e58d9e1c6c296434f8da22c5a193c1b505023ce20fbcb75236a197c85b416b848e092470e415380ce27fcaa841258b9e34aa08cd551024a524c1b289eb020e020c05086d100ce34c41f1811920e63efc1a78f1129510496050857106ca19ec0a98a0d2056343c1f18125036a019c698816902d63cecaa841258cf6054c50683e30ae2343c0928b9082a72d540fb8153040e15c44f980a106ca19ec0a381b500ce34c4322816b02d234bc1f28ef901ae08ccaa8415383ee2694103857113e602841b28327024a06d40b5810d1a5e054c1f2853a934b081c2b889f303ee019c322c0a10ae20d942fe8d31236234ba0fbc20303ee02842b8836507c604648398961098e191414786bc8c8b081c01886450276051c937838d134a0caa5c8cd3100cd02ce36686f3114a4d8c37a87cd03c602ca577caef172233f2761c3690e2e15cc1c992be97230bcc5c84ebd8df20d9404a82c09ae33fe411b82b898a31b2c62840b38f96242204ec67d09d60274059415d905e057265ec6cd110d31c60f1853e95df246c6388ebd197a2bbc37982fb29ae35c2618c6cd0dde30c435890809d7b5254a7990109d7712141f64eb581ca4f02759c5fd07d93a6e6888c33023a2ada70cc03901ba3862718c3ad08f238663948efb0121276626589d895ef1b2457b463b98460bc45d140cf8da6033c31d4e118f1251f26fbcac51755360e1268e351ab34da46a1934f20522eaa6a1cb8d269e3012304c6d90c12029a34fc69f142935061b186d10e3e2c5a69ac6f51fb61b72699cf27263d331614191ad263d2f3e82990a0978f1b34a764b47968e0bbc5e782f30e623312104d051070e08225dcc8eb02b52cee5dc8b3b05de2f1a4d6c79b151a26b406c4d318492091c01a4003800601ba68bcfab22e24112612c0e500e9279e031807f09761fe22dec2c70b7924a620f87530fe24c241d5833907ba182c49448f793ce23dc612823b178d345632c93ae8153015c0544d0f8102021c2554d039e8e3d342a08eec9887310c210842f1e09335e28390ce993719e47644c0f846e3fe2518c6d1181d27c63668a30856b013c4f8938d056a497a63fc621299931a607090d48caf10a432b4c67896611d4456434b869652a262cc7eb055901ae3b587f50a5213040354a11807e01bca0880e52265121e2438e9a940b335c5028a10989b313457f82f1166d31361798c54988745242148f0298833efc7d54c27803a340a234cfbf08d1304606193f4981f19e49234c07a7ce53343894be789b24e025eed1990982468254ac6c915292f6e366915e977719643744bb985e60bc458245e1852217825d2cd0f207d2e862b9953a973f1bcc1844b9ba302447c4d84b8b8e120acca124327a36a00d4124832696eb19ec2ee82470c0d2d8e38e8a8d17ba0e7a5adc6832a1d2d563678b54822304443614b558e36496a58ec6f10aea54ea28ac5cf1861099e133851480d3) (ReplayFast.packedGroup 6 0x2c8ce80c10306154c87e919b022605dc29e82ac87970f2c87e817f021e465c0058347225a207c12781e501b63c8c508803f0e861d244cc87770f2a24fe0f7859107264a448ca853d063e058408190a6879705fc087919700160d1c896881f0d7e1b0412781e5233a036c0618e3b1e4601745088a590e8e3f3c1e58095012e25bcabc9193233612cc86a410f821e3c8a40fc1bf037a1d868ca831f214d043e087919e8aa7061c2a941559eca43f2087c347225a043c85381bd00ba002c0f2919d01b616648cc84b5103e01443b0874721aa464c118815500fe01ec8cd90fd022600120aac00b068e44b42cc9199103e017408790a7037a07948ce84b501b601443b0874721aa464c0aa88f323291d8600581e5233a1d8439d8227294505561a3912d0b3246640f2919d096a01741278bf90e861d8449f873a821f01741a3912d0016093c0f2919d01b60c7c08791950606212481e81550076166403791990e8612d440f8005233601fc5fc4849827e467a1a3ca83232e031406180c10ce63f3c79181e5233a0d1c2398848868f093c1a34a83817a031406180c10ce63f3c791800b0d82093c0f2919d01b638ec23d8a8321fa29644c48185053a0a9481e91650212014c4c593b507521794ae44a838182030c06286731f9e07948ce847b1e4626bc442874f233e1fac2d39291051a283629e8a0c935f002c35f86c1018638ec14e82a1135d2836156919a935f25bc8c9473b9e46093c4868c24868f262414e82a5054245948c98057068e17f439d485f8966466a2a9c5532079002e005919e897f185487e429788120f72005c4bf1f9e07948ce82972332002c1278f23103e217c39d89af141a24fc8cb4a0d83ca467425a8573049e036c71e83ab1b9e00e43a2874d0fde20941ee922d09d126be8b28761266636aa49fc4490bfa056a42fc473097e3f3c0f2919d08f6465c005884988ee4a648cd481f83ca078c07b47b9a1fa4c4c8cd44e59b9e1d143f787430fea00e423d82a91446529427244bf852e466412781e5233a3c8c1e5919700a212fc3b08ea123461124759809904a512fe3a1800b052e03c41e59197225a07948ce9199096a018c12786950d2e46948d18449097e1a3e1b4839317f20e744d743cb9e4607948ce9199096a036c06280c32856182c34a868f23490a5e71d80c50795002e0628e3b0016467c14b919907971cec2218c7f08320f2c942473b83ca15ee8ce840b8d2e468a14bc1e5233a468427080c1018603140f2919d0b2644b43398fcf052e0a7415282a122ca464c5a784a8852f030406180c503ca46742c9912d0ce63f3c791803900ba467c25b824f01b622143a993090e8e217c6e6876105d21cec2bd82a90816465c30585fd08921992005c1e5233a468425b824f00163f3c7918039052e466c23b87b9127e0b9470642979e4600e414b81e5233a12dc12780db109213a4706881f22361d44442829d05422832424c1e5233a0314239847b109127ae09d90a68e6f11cc23d9197076a44d2183c24f03a71d1c6e7400b801646648d081e5233a074c18384a98d2a4692183d1a1233603c489681c11e4607948ce80c5018612a48c982c5060e1cda254d19b1e4607948ce80c309521d84155946c8ec33c8c88d876122c912a60f2919d018a030c3a187f526ca0c1e305868e83a707948ce84b7049e036c0e987430e9a1fd441284a909d21a541d48473226a46920e9c1e5233a12dc12780db018a38ec0e984e90d2a11cc18391a4909341a48cb44a9849e07948ce8695234a12dc06d84e908e655c4078912d03823c8c0628e3b111e182c42991931d7221242bf853d230a1b0a0e9c0f1225a3c8c0f2919d049e036c00080c51c760b2c8d281d3060f11acab88d1283a70b148c982cb234a3c8c0f2919d013212445a79197223609da005d1a100160c1c0e9919a860f07948ce84b7060e208440f87470fe2202416582c50951217e74b8dcc8953093c79184a91d42468a254d1a5049e07948ce86370952465c01f847504ee0eb42fb83dd04f2217a183c24f03ca467406d84e908ea465c1658a82801707948ce91a1060e3f3c0788f2300161a5434b81d3234a468c8cd84a918ce465a005cf23225a07948ce824f01b6000602e8821103a1d1c005800100dd074e0f2919d0d2a1a5c8d281d323450c1e0f2919d234212dc12780db018a01e44f590a700be072c403830693d701e40f2919d234212dc12780db1e46017401c8b91225200ac87e919513d6383423d91970d2a2a0e34b91a50952468a4f5c10d1e4600e412781e5233a036c74b8dcf0e8a1d444f5869515052e4601c824f03ca467406d8743103a01c427486951d2e2a0e23d91a50952465a3dccf230072017403c81e5233a12dc12780db018611dc49f84e91c1a0a74150881d2236464c894802b299243f41a69194885701747914307903a13a423d9197288e467a127d19f03ca4674062824f0f72468c21583068f73093c20e8c7f052f0a5c8d24307a88e465a14bc1e50d2a4672127c1e50c2108a60f2919d018a11cc23b9069233507d617581f283cb036c71d80f301ea3f3c8968f2300f200e402e8229234a07d4097806f1f42459420e89a51d2e3d2c14b91992a9a093c2fe81e50ea2464c75d82c5233612ec3ad42978452469479180f31f9e07d47d08e970072036c037841d18fd)))) (q (q (ReplayFast.packedGroup 6 0x7ce8d18f23020e107414681db233607cc175c747121a01d20f9c1a50016279c16180d909b2043a0cdc13f214e0524896919d1e461eb429491a1020e10740058e3d232e50443a187450ed61d442728fcf25de43f40cb819b051a40d493886048213002c239847b0c0a3f3a083d19f020e052489641078212002c8cf8f2301ca041c8cb803f24da04fc85381f327aa4664aa683ab00de2d1c3a285290fde4684127d12508e60a5a0f9d19f021204fc85381bd1f5a49b47918107232e467412794110e861dac0f9837312e907ce8cb919d28221d143a88e3d1f9e13948cc841720ba2ee2084cf23020e465c0bf8109233a07cc52c8fce83e7093c0bf819721fa01ec0dd80ed1e46017401f941113321d0c3a4879503de137417588068213002c79180e5069243f40f981090e861fac93284f90a02372c8d084c92336466423991ba8213041c8cb8f23007e042403741f3820e465c791803f02fe07ca1a4c107232e3c8c01f817f032e07ce7e781f301221d4c3a381091b9d07ce005847308f2439c60889612335042608391970016093caa68d012339041e8cf8107233207cc1a4848523360ec424d8fcf0932125c239813f214e3c8c29d810900aa38ec1d491a10a522d1c21491a30dc61c2c094817f0332386487e43a98692002c932434983e611cc0a4912d027e429c0de8f23020e46648ce86110f5a14a48d0815b2332039429d92a10bfa1964371916526861d0c3a287470fea1d4410f919b28f20a347e78eb121f9087e4f392dd05861a1c8d28711224107ce7918149225a039409f90a70a76041c8cc806300aa0f1408b8e3b1c7a47cc1d483b5233601fc25d84f9233a18443d685290a5614941eb8521104e4acc9508eb322ca502c01e934305f21d0c3a286b50fea1fac10f888f0e56173c081854508c5042e791849b1f9e12148cd81f30852468c25d83b102164f24206410b9e46037401c847300aa1fdc3a8809102fe060c75190fc8213309c71d919f0a7642742f992a0820f015471d9367020e25c496985d9213901060858109076638ec0204107a33e01549b3817f020e43f42cc813f0292468479190a7225a03944b283471f6a224496943478e920c1e0979164820f01549b383b307de19e404181070f1214c402a936707660fbc33c8571032e104a149d2792335093e2168f228497002c26384fe8453132c27f4227854a45820f9d4491b9d07969739198839f16d48cf41c78d0e4692087c691234903c621d919e8127541c4bb4041a50a105a015c143214d002e0208fcf1e46017408791a1012644b40e081e5233a164c01584b70016093c06d80c10226464c078829d0556446c61287bd0e861d248ca8795069607cc87e82eb2251044e02e81c10b2612dc75c90d50f2a1d1c0f982f3184903c6791805d021e4684049912d038207948ce8593096e002c35f86c101b6030c71d8231052625bc1a490fd232a01ec1c992e48083043c8d08093225a07040f2919d0b2612dc12780db01e213a4411879503de010481e8093225a00ac060817f030612fa078c1e5233a11ec1149196808307948ce810f2342024c8968593096e093c06d8041030e0f2c8cb822920720242049c10f2342002c06280c1018619cc7e780f1207a044c3bd8093053a0a844d7919321fa071c1188293030a03f49db409382261d4c06080c3018a19cc7e78f23007200ac0f2919d01b6506c81d8093232e466c23995848227030406180c50ce63f3c1838f2281e3030406180c50ce63f3c79180390056043c8d0800b0d82093c0f2919d017a38ec08481cf21fa071c0788113044e262c1d48347121a094412585e50bfa0a748cb847b28361fcc1ee43478016030406180c50ce63f3c03c8f23007207948ce810f234212dc127860f05920b140e6d19511e6464a089c0c1018603143398fcf00f23c8c01c81e5233a043c8d084b7049e036c88d91651b9a183c152874505961d448d2903b01261cdc8cd40f18182030c06286731f9e3c8c12781e5233a014c02a911b22ca465c6e682a52666506a015c10f00161b040f2919d0a7a00ac08990fd0abe1c14384856901e23f3c0c2903d039a014c02a911b22ca0b048cb82a508f62bea0e6c00b0a7a00ac08990fd01e23f3c0c2903d02124ef2078c00b0a7a044c87e802b02fe03c48968181207a04244ba4113805605fc00580c102260c040ba402b83ca467408791a1096e093c06d802b1f9e0d1c8968f23233e07340a190a70afe4c942a990fc8aff00e402e80790ef61dc43a387550ebe3734172808e8aa73c8c12789af1141073608791a10016072c0e68760879711ec81c8c36868f043c8d081c103ca46742c980db03de043c8d081c103ca46742c984b70f1e07c6422857e805707948ce810f234212dc005824f01b603c4791912d00ba164c1a3831f232a0e741c982c903e21e3c347802b284226fa1a3c1e5233a043c8d080f1225a164c791824f01b6031485387a50f261e3c3a3806b14221cec8cc8695232e501431091a4821f002c12781e501b60d1c896881f021e465c7918a11007e1d0c3a487770f2a283487e83cb127e26621e5c5531f9e0d1c8968a0d21fa060481e800b02120f2c4ba4a0d821e465c12781e5068e3c8c50887430fd60f2c005919d0182044c0bb8a371419154e0879197049e07941a38f2314221d0c3f583cb225a) (ReplayFast.packedGroup 6 0x1d0c0a190a700d604e48d04183a33e131c2228182821f06ac8cf9479089211148ce91a309a6043a0d5c49120d106862d584fe82ab001c81e81d103ae055489641918342064402b8f23039e24340d7829d0355073e79181a10322015c2fe81cf11420a741508b16839f3ed430841ab85424ce48c941a1a33a465c52c8f22825b04b48534197887649e20c8cf2322ca446c6314183890a03c445a912c8227001c81e90fd030a3c8c005919714b246748cf84c7021316d427f40f19e46131c003903d0016039407887490f2a04240bf81871f9e042e052802108d50426263800b09fe16442d181ef03824682078c0e5000e40f401d84c7001601bc20e84fc8123288c7e7403980720ecc07892d30f364a2a02ac47308ee0fbc0288fce809b001c81e81df03aa076c853912d21fa06043d24045a4f20106221857a8073467c8cb8591233a3c8c00a804d23350056a08935b18cd001e8cf8015000e01040848039232e01541d9936723e615b433c86aa8073005479180411f9e00e406e807900ba1644048919d0b6a168c89691a10382042c8cd84bd075a11e408990fd03222364022880b101e1d1c3ab81830ec501168cd804508ba14f430a81d9072646520c8c0dd007211e40e0805d0f261e443c787470ea253740c1cfa105ca3e6a089c1831c61042e003810924f1024608480071e46024425982928083002c00a80451e4638ec81a86050cfa042c8b2803d008246742da85a3091616a489691a123360abc07281c1097a01fc8c982c517a9010626d801500160114302856d206a001c0209271009b14d493c4041821601140268007076610ec4b892d300824462085c01500160114302856d206a19f40038f231c760aac15981972796464c2d491a10b6e3c248ce84b7225a0244089919708623ed48d14007801600540228f230b224664084810b233a184425a80e90122465c0c88473000e13a430588210e8e0bac6e793431f9e459481a84a30ada17f41598f330ccd065e2ce85a527950646048919701d2011400a8591001651148f98fcf076a373c8cd874d08ee09f2085c1092332005402285b50b4644b48d08191232e04fc29b90a70a52042c7d44191802a16d489685a323423c8c0729199084600fc03783f10e85042629a80148123011400a8591021250449ad88ac808b00542c8817f008a3f3c0d08197225a43f40dd8091232e06448ce80ed03de066e3c9874728223c8a0c8c091232e01147e781a1225a065c87e81bb035600540bf8591001638ec791803f01ca07bc3c9874700de1074aa6919f099213f424f85a8812301147e781a1225a065c87e81bb02fe005404892e71e46164407281ef0f261e543a3830722a6126c71d82ab056a464c5ee8eb8812301147e781a1225a065c87e81bb00f605fc00a8591233a03b40f787930e8e02448cc8063096a4f04791861105d23092048cf23008a3f3c0d0912d032e43f40dd80150b2205fc8ce80ed03de1e4c3a381ab0ade002c0488c25268645949af8f33121a10f49ff410388e6124442f84e8812301147e781a1225a065c87e81bb002a16440bf919d01da07bc3ca843123463ed41a34045802a15bc0bf8591011201148cb8f23032244b4048919d020610740e786110df20ecc20991f2820703746e7819b0e9246843ca85328123024487e8199032244b479180dd008a465c00a817f0b22002c71d919f088a168c2d491a10932070497383ed03de46642f285f90bfe1e4c27e91a30026244442c84cd0c1a195a048c191225a3c8c01c80dd008a465c04480150ade05fc2c8800b02ae2dc40d987930f221bf43a3876f0ea2373c048841d08e6073c0818d070b7d040e00a85a323e6468409f83b3214e46640818396839f15bc2e2955d0b3218420c8c17f002a064487e89eb039e4e5c8ce8f2301ba1d3c3a194bb1b9e466c20e92790c210116022810781ba3c8a022c015233e21248538045078a05fc2c8800b1e4629648ce85b5225a1e943c987910e8e1d446e79347012255348d1847309924c8200ac107083a00540f9919706e60f2c0bf824b08e6122c7e780451e460f5e6e780dd27f5092e00a824b06e50f2e1b9801500160f2c245860487973c8c0838fcf002a0dcc26383cb020e107400a8373098e002c27f847313120a749cc43cb883a3f3c6e787450ea2002c8b284ff075311cc6d543739092005408383730896467a1b9d0a72336467c0f99197002a041c21f8f23233212ec1b9890d1d510dce00a8107087e466402f852906e646820dec4cb007e46640d2805f001603940de930d268e50ac3a1860d0eee201c38882c3232a03641b581db296e43f21b9c015020e10fc8cc84bb03e6465c791803f234601fc20e83490e861fd496e860d0e2246540a48bf922590d26791890d00e507ce00a8107088a467a00ac015233d066e07680391b9e1d143a487510f2a0244a5d8b7108e61ee2000c1c101da208441180010e8e1e5403a82e711b100568ce8107029204fc8968f23214e00548cc843b232e50443a187eb069246840f9819b21f90d26a08874d104a1d243ca80ed0b2612dc3d288ad02fe04220f9c4d5051a076ca6f919a83374d54a084015829244b409f90a7037a3c8c02e919d01da041c20e84b50f5a14a48d0819b0892468c0d281f321fa01ec17587f90016005416491a509de4652175c2eb1e45)) (q (ReplayFast.packedGroup 6 0x2448cc84c927aa00b406c806d029d024605782c30002466c25e942b0c1650a40e3406d8002466c0eb927f02a9017e21f919e809b002c16482c5059646548c991a5010a4e42022c0030382001c81e8045009a429c02f92210ede4a1c3c98749012202bc0f68f2305ce01b2048c003009a429c02f8007207a03ec000919b097a01fc46b405f8a520792026c04d083a0114000919b000612f40e0807f1c763c8c02e80e500be43f40eb80912346467c97380e3233214f41d88eff02fa03c475a89e70b2215d4984840d0c1619a4371852d09f103c6041800b0586036426691a505ae0b444ff919481c74b9c8cc805f21fa038c000919b009a3c8c072805d083a011400184bd038201fc75a875b0b2220246fa847309f1038e0eb808300160b0c06c84cd01ab0b2c8d240918852079202fcf2301ca001c81e805d008a00048cd8003097a070403f854120fa36fc3b887770ebe1e3c17381ec809b011402690fd0106017c0eb8f230002466c00184bd0382001c81e800b00ba00ec072806f0e861d243fa87eb02c61e5416181ef01b2133426491a523320ec492092dd0aea1a24231405f8006001c81e90a71e4600ec072806f0e8601ac0f2404d800600048cd8007207a15040844045800e40f40bf81871af23f3a00ec17f02065112004c479143d000e8cf91a10006007430891a10012002c2dc401da3420024003903d00160074791803b01ca01bc3a28751008a132c2d184fb08e6126c0484045800e40f4791803b01ca01bc3a1876b025a468400e80391f9e01440408009168e000c8cc8001233612ec1d88007207a3c8c01d80e500de1d0c3fa84070dae018c03f800b1c7638e471e81df008a06ec40f81bf21fa465408684ef234a0ee43098035042e1c9c07f810127421432022c0810002466c25d83b10fea101c031807f0016201c16180d909b2071a01cc007207a061c0c8402b81ca3c8a00ec00b003a132c004802b0a010076000919b000646641d88009232e00ac00e874503c62844791401d8fde001c81e80490002466c005801d049e467200ec7ef08ea0a5a004c009003a0024015d1970002466c2c885a3233a00a600a8f2280131074000919b000646641d884bb00c6001c81e800b088a11248ce8f23234603b401d806f034a0bac3a187f50ed6101c30684ef232a06fca7b91930012076c0ef90fd214e03f497b401d883a00048cd8003233212ec031807f000e40f40059197003a132c2258f2323460394a159347034a18343a189a5100e0b0c06c81db03be43f48538181037900768cb841d0002466c0019199076212ec8ce80ed08ea3c8ca08942b0e861d1c30587f50fd60ab422f853d0d06469438684d90972087a001c00b0006467400e844308150076005800300724f9c0058003233a16648cb853b0e362eec791842d02b5000e26a85a326a10006003903d233e00ac89680011f9e061c0c8957500023f3c015912d000e40f40c381910006465c024919f01e211cc791954d07ad0006022848b233a00ac896801d2342164c25b80ed08e6017c000401d803a4664015912d000e40f493c90ff083a43f47918f650a7a4a5a00ec02b225a0114245919d08e6001c81e8003232e38e471e801d21fa01ec07e81bb030200a406a804d010e002c16180d903c20b248ca4029883e12d41d5806301da012440387f90e5a1d943f6930902420f7419c82391a45007606a8045092a124c8cf8e3b003a067438585a505190076026800b010e03540ed80d90ab228dc0bc801d01460e2401440d5808a122c8ce8003232e107c25a802b225a03b423991a10b26000627480011e450136022848b233a000c8cb841f096a00ac89680ed08e6001c81e84d108ca468407181c10b2607bc274817f0302207487e806b1dfe429a022c02b225a000c8cb8007207a002c022919d01da013406a84b109a2468407181c10b2607bc0bf8181014a43f4791801d282205dc3a1853d03e101360838045233a00ac8968007207a017c026919924c255e429e90fd02133d94791404d9e4601148ce84b50006465c1d5806300be041c2b9802b225a03b4003903d0092115c71c8e3d282250ac3a187f50eee0aa436b804d0b220a3487e807b01fa06ec0c0876702c24e2c39390310a160bec2e9888a809b01148ce8003232e50443a48795096a018c083802b225a03b40438007207a002c02680d90586042487e855908d9042603d81bb03023ad2083c02b225a01148ce80ed001646840e0859301c607bc0bf810a81c7000c0cd919680bf000c8cb841d083e49e48cc4045805644b4078919e8057467c005805f1f9e00ac263848b021100ae8cf919d005601148cc402ba33e00ac25a919f01c6000c8cb8f2328221d0c3b5874701d2017400583972342169c146830f21fa0b0c03d81c30ff1038e003903d01f600aa02fc00300be107493c954c80bf001c001903d00be43f40c28f23232e01241eb84730225017e03c919f000e40f40a190a701f604e48d081cb00be1ea416180e323322f7429481070265038eaba919e80bf467c0a190a7027246840e58007207a03ec02f80790006465c024800b233a038c0c184b72332133c93c899f083a110c161877d0691060e20f84b5021f0e5c29487750ffe4fc2001d19f000e40f40878fcf032e46640c1919d0322038c0c38185225a43f479186110006) (q (ReplayFast.packedGroup 6 0x1e6c06c406d83d603bc2cd406b8da22b42031c35b051e0ddc1aa405f85c20caa02cc5090175015600986e0809b15c41b280a1064e11f2024c6d318ae1862022c04516ce0bcc66d4045808a0cc4020887b17c901166b486ef1ad6004c36e86d51aad01061778b66805700e459d802b06f6219a01cc8f705e60bc459d886715fe1b54a2c8a3a8057004c433400d95a62bb2005c7d9138900265c48cf905da300a003c0090ae246f42568467000e16342ac80d9036606b437e90bd071a1c54170800b027a049c4398b24801727dc19240078ae200248de800703661bf438b871305c60e3c06c40079fea15c42568467095e002c00491bd02da059c2ad80d9000e271c4d58ac30dee1bf4006898b071a1c6417083af125a00d443990852306198c15d400b801215c41b2811901420b0455d8251044a5542004c571237a0024013802b00160d94050907300ce15542ad866f117a06d4111813b028e22ea015c571237a1ae438d81a9119212b42aa91fe804f001c0fd40098ae246f452180d9000e002437b86fd0e36002c08c80a120e6019c46e8093121606d42ac838d02a61c6200ecb41185641dc67d400b8546246c4338013212a2d3417989d28013246c5218571237a0364003800903460d940d389c7095a12bc2b9846724ce0e3438a920f05c24a94005801586664292005c1e3002a0c9419582f910e6050c02c8451046e18dc005401583c605040a6832d05760be4439863700b208dc005c8670dc2225444e873d10ae0c2c2cb863a801303641a795a90d9e1aec1c6920f0cc6366c72f81411649001e2c2887f05c61e72001c37d074500068cf8001000e10fc02040018002467400a8003225a002c9b0919e800300048cd8009232e0eb479180e9085a11d420495c8802b00248cb8f23000e00048cd84c909aa46748d0842d282200545a387430aea3162004c0070766417400392e709524672003c003225a001c0a1919e800f429c8cc80012336001c81e8f230076007400480272481002600e8007207a3c8c00490a701f600048cd9199076212ec001912d00fe10743088429233e468c39991a5005646840e583970eda1dd440487ff08be103434480e7026500ae00192672259007601c8f230012429c8cc8003225a14a48d0919f003a10749338610803b000c89685a703aa001c81e803b0002466c8cc83b1097600748ce80e900de1d0c3fa87eb25ba37d4015845e803b4664001912d0002466c3ac801d0a7a126c6fa8fcf03a6202a01cc007207a3c8c01d8009214e03ec000919b23320ec425d8003225a465caa6810f2342467c2d38039233a1d6429e8df510164c243a387f125ba01cc1ee863d0bca468c225815a8073000c89681d50002466c25d941101d21d0ca1587eb0bee0ab4015c6830a7a43848d2401d800644b42d3800b04510026003903d214e03ec000919b233212ec001912d001611cc004919d003a465caa6810f2342132c0d0402980262e32013c7fb0ffe4a1c3a68027231100768538009233a11cc001912d233e1114a06400988e600048cd8003225a11dc23a8fcf232e01440ca90fd001203a4791400989b6001c81e8f230c2200ec9aa806e8007002c00181c10012467401c80ed0b263f3c0149197005611cca22817f03de1e4c0248009233a00a48cb802b003a00048cd83b300a900ae2158003001246742c980ed0002466c25e81c100fe001c81e804521161fe43ad93c10ede1eac0bf818121fa18440048029232e46741d9804d214e00ac254404d8016002401c8fcf0052465c02880a3053a02040868eff284e00d449a8337069a085c9979192808b00a48cb801d008a012450780d4809300243088747001246740768007207a459c79140458012000c8ce859301da07043c981f48057001c81e80fb0052465c00e8003072e283c8cc401d8052465c00e919e805300048cd8003001246742c98028803b107400480391f9e000c8ce859301da0704005844905d61e4c410801d03dd002600181c10002466c003903d008a465c024804d233e002420e843f1e464664072806f0e8e279a004c04d008a465c00180012336001c81e80091f9e037c23c8a230e9e10ac0b14009808a00248cc954d00550026004805f233d00ae0268007207a01148cb804900060704000919b0056279c3a3806f1e45017e000800b1c764f541de80210062132402f94cb093a1f8437e819d02f62304051405f893e096ca3d4009801200048cd8045232e0eb40018007207a43f42a08dbf0f02203c39483cd02110026003903d008a465c02480030002466c00490fd01fa06042a0805f0245002607580630012429c8cf85af0b220134003903d008a465c02480012336000c25e81c10ae601fc791805d1d6a1fe40bf87471dfe01bc2ae954d0a264f52004d19f00c616bc2d98591009a001c81e8045232e0124000919b000612f40e0807f001638ec07d906d001204cc0bf8fcf0a5246649ea803100420ef40bd80a51006028a031c04d0002466c0229197075a001c81e8049000612f40e0807f001613e4280847309924664031802b0ff21fc4aa683da80bf10dc6df404d9e4602bc003903d008a465c024800300da1074037874300be4664035804d214d01b602291971c7601b4217954d2346132420c8621234a1de416b82d1039901b602282c3000e465c00181e30016) (ReplayFast.packedGroup 6 0x7ee50a898083e3515450e417982f207c40fd820f008e269a107c07f00f605e40f881fb147a2874a2a88430fae1ec44c042019c1e1ec20fdc6eb00f601e419a853903f625ac51089df1412141c9f289970f621f443ea882b0f163fcc61f8a15146a27e46a088e083f71bac29c83350e4607d442187d703f61ec49f2820083f707d441e8835105625a44ae89630a1615d47f992c903f625ca100c1f5107a20d44158993132a263428485751fe64b244cd81fb9776153a0fac07b00fe515491f8a0683e305e45268a33144a142c03d807f0a92023442187d70f6225e400841ed80f601f46d1418d80f601e474c417980f601e40f6818d130205e44d387b10faa1e2c0f888ed142a28720f8c98102f2269c3d887d310da07c452a945714b907c61b1871f0da207ba0bcc71f06f2274451781f111da382c38a8179161d07c64c0807b00f2287408e8f67142906360c6871f0dd60cd429c93e52a92258c4ae89530c6e1b2c5cf418d831a07c40fa41f98c46447a0fac1f900f601e44bc81f50f620bec3e887d5255a1e2c50a9061120d07d603d80791326047450a92b503e907e60fc897911a107e63d882fb0fa24ab483088c4831b062c367871f01f2063440d88ca831b01ec03c81fb031a07e43c341fb8d9a1bac38f811d066a14e49f2954913ae264c31b8b9e83f320ac956830d0d66147440d893a83eb0cd49f2899303e74b2c4ca41ed949a07b440d894283db02340f888e503da01ec03c8045023a28543b4878683e31b3c38f836303df062cad441ed847624520f5c6d90055079634c8a410b29077e009904b0d49075e99f82c083ab34ec1c3871483a74254356830b1d1d074611182cc839f030c9a0406587da0fcc0288064839b08fc31e88aa838f0d7482a838720a23e9c0ed8aaf0e29032606489d4838718849f0903e837b032c1a28be683772cfc53b81e9170d06ce0aa82ef21b906be37988a68357197c95041a9a63600420c0c9e103024c7a0d3c5390dd5068e55680a682bb047411f831106de05743e441a184763fe20cdc6cd1ff21bd411b87d723560ae20ccc56f09ad03be62180ee832f0edc1f941378e4a04da0cac5d91a2906460ec834a830b1b2c31f41838f8a1fa20bec6d11c3905e610681f881631adc058416f862a2f2a0b3c2730f75058e02b825282c3047428481591f8a34fc7d1415582b605840a4871b02aa2ccc1b1833526f505560aa8b4b168e2c44366816102c615c42b58b43163a2d220b1c1490e36058426b82f115f105865348503168a2d1c4778b1082ab1c840a441538d8e34d20a4cb530277140c6824019807a00642de41398d9a221c11d8ee082673a7c02241138b9e547a046c523011a044c09986c71a7904ce40d8c6a825b196486541238cb25742090d3b90a45044e85a8c22821f1c6c425408d811a2c6a085c3e12a8504265228894811b0bbc5d1408b88b605648ea8fa3263e06fc3e387c10f9221b495987cd0f1613dc2a39471031a1abc2878511050a0a1c046808b0ce2131439641078d9a229a081c6d12b7d04064de945c81e30dd40574027a0ea471c7c0900f241a458c0c391548023004401340a391461aa483b4011802231f40818013014601140788c91020208dc0538919196103c60788cb102320bc45db40f181e2304a051c0a3182500466098045065e040c08e8011152d040e00980450f5e328a080cc5d182503fe2838eac804f009c65b40a381462a5a078d04b0dc22edc44a886100ce08dca948cb4804f009c63e82f31655028e08e8044804f1bac65183350a72321c01380a3196620b443585b11969028e02285070a3a045c05140279826321c02280271655028e1be8ca30dd614e46438b2b066a011460980271966100c391872f152e047465c904e804f1c8c5dd9549196218dc5514007800e34b40784007800e03c42c2871d0e2e1e6ca93802701460c4c64440a381e2549c0b7891f14ce028c078816f000e21fc34685850e3a1c5c3cd952704b231040ec8703054d028e00380f12a4e1e6c013858507fa21fc346871d0e2e1f142b3856103b2036472a802b01e216141fe816f10fe1a34a93871d0e2e159c2b081d9091a001c3cd802701b2395427682a70e0e1f1426d8681014618dc75f8866800f0ff40788585123e1f14a938567271203fc003855d0206052c09f81270201040e2ec85310f2e19e433d82fd10cd001e07880ff0bb21b442b385852712247c0a491c3000e240c29884891881001e078891f0292470c8b8853525f203fc36883fd0f36040c620867909ea001a081c0f10f8a247c2b380ff0e3a135c2c295270a6a49e42ec86d107fa1c5c3609295033222dc18e870b0c6217ec053886681ff0ff4078887f0d1a161438e8717123e1f14a938567151a3e9c4d680ff09da03cc24685bb17e2052c09f81270202157493c8fab00660a6c7b78fab00660c740158ddb1881040613388ba81ff161438e80f10e2e1e6c43f9527122e470a078c0f1150d03f66e380fb9cee108c73640f1a18621fc2c2871d1f4e2a34a938567040e218c48b40dd81ba52c48bc40efa2b245442118f0e81db08fc5c040e98d920396378887081c715b440140bb8bb2581405d820e81ab047462840bba322180a057c30113c902962f686068147345c3a0409387064022048c35d05822af404f8291006901be109820106fe))))) (q (q (q (ReplayFast.packedGroup 6 0x194c74741f1802a07c40f9c2f302a907c66638b471a2230cc19a93e5190a3f4448d8e9a83db436c5808bc483c30a941508e2483ab0b749ed41918a4608fc6ce418d9b2a2bc465f920b1b11062e5638b22824b326c053409596ca358c0928095193104966b1823f0c96049477b8d66824b25e41798cd8812b1bcc83b407f9dea19d41ad8fe280fb132c73f407b800e365a03ccff904f6543a026c117009901de03c807700fa280c0928895102607b450b407780f2025400980770316515a03bc07b00fe01dc52380070e3a049451c88950f9e20ec0c88a2b031a3e9a03bc095002601dc03c85232096252c0ea88e91292516a0eac095002601e40cec9b71ded01f604a801300fa062e779887680fb1bbc04a86c700fe01f433b86a328c901e603c854f024a22543e7809500fa062c85081908317062c36880790a9e049444a88130f0a025403b807d05e242844a5893306ba07549c98a4728b651bc47481191405062e03c854f012a01f48508a5082f30c0482886bd06b21bf44de871682bf176436880d70d1a09a451686350cb61de203cc125112a1f3c03c838703c205e481b8505012a0e341c7838706d220a43e786d900f601f40ce8007031607c418b81f30a76057c12a918716ea0f1428d83411325057e03d807f00fa475c0af910a83e7176404a801300fe01f432d8ee5081e08cc78a91d883e3025400986d900fa07c429d865b0466473a0f8c07b00fe47f40af911282f3049444a87cf012a01e41c381e100261b6403e831311e606748e691cf000e39d203cc125112a01dc17881f100f205e44a541f182f2148a03cc83b0f9e1e1403d807f00f21ec40bc8a171342515450a958f147205b447441efa5a211c203bc09500ee01520f6c07f00f251ca0f0c9730f62266a0cec83b0f9e01ec03f819d03da1ec40f041ed90761f3c4c987b103390786a2a8996833b01ec03f819c83ab20ec409807f00f2078451c80070ad207520f0c07b00fe25ea0eaca4728c2280a0bcc6ef14ca025203bc179112a01dc43a9457012a148c3278926832307842914077912a064403b88950322148a03bc89503aa1f3c3d8807683c31ec44d0407793421b4403b835b060252547db83750e3e238caad907b2242249c17785d91296175c080419190ea06420eac87514a206469d2899c82f302544e586ef0dbe26e2092c055012b04940c88179024a02543c3882b12ae26d476889b8824b049417882f311e106764b5945512c5025604a817911a6049446582ed118906362b9854a824b0674092809502f201ec03f8079031a25ac4ab88cf011a258c28481e913b906360ea819d031a04940bc819f03c204745138201132d07865048045136a07d441c945a83ab06740c68125012a01ec03f88e111b6515442187d70f6223440cfc71b038d064604a817900f601e4469819112ad0676390818c824b04940c6809502f2001c4678957011a516c0f4878b0fce1b140cf4125824a06343678095000e1c6c0ce801106ba4154828838706023e9c2ab8101051e0754812862913a906760f0812502f206744c3899328b604743c3882b03e506760c5818d0e361b3c1ae819c83c304940c686cf012a234438d835d031606764608195a0aa15447d34125812a1bcc0ca88cf0d9a04920cac19500f601e4003808d033a01120cac195031a01ec03e945b0f061f341a08369033f516c3c6885b1ea215cc8e04195812a05e403d8079032a234a0cec69f0f6106564ab87b10faa1e2c0c8ca151369063652e818d02f2273c04a88ed0dde0644453878b28b6001c52641918d9a26020c6ca3d143a0254476807b00f207ec03d807f0f064acc0f84095812a06344a7817905e2273a0c6c18d000e025451e8191107e21b452e809502fe43340c6945714aa1b4433d94c28323025403d807f03e1063604a8981149a063451e86f10d9a494c03d9331145d063604a818d1aba269a0c6c09503da2602092d3c70f610256390809481371b0c1a98fbf022a145a04ac09b012a0a8a04dc09b012a01ec03e812506664412092c71b1a35026e38d80951a3607bc38d86cf033a067c0c6409580fe01e403e80950136065409281911fc230d47a891ff123a463a0c8d0a3024a026c04a86cf03c236bc5aa8f51032211a20f0c125032a026c42a903e824b065404d809500f601e403e812503b6078461a8fb310aa26c2092c09b032a025488e86cf186a4b3ca548399005e1b0c2c7807900fe01f47f080d709b2135445c81250a9d06561f2809500fe01e40ca83331fd1065604d819483df01e403e83331fbd06561e1846f07824052092cffb04d63f5204dc3650d9e1c6c0f7409586ca1b3c38d81ef012a026c03d807d032a04944cb8da312d5049603d807f0de20494a2a419580f601f44c98da312c5049642086c9114d026e04a807b00fe026c4cd8a3512e61ec43ea884128aa284a04dc095041e02840fb871b00f601fc03e90a905b6442204ac71b041e0284367807700f601fc03e8095215244247098e150556026c0ca854f024a280ca3f8a46813701dc367820f0e36025403d807f00fa084c51a869b14a1025604a809b06ca305c47d86e70562162c1aa838901b1084e05086c900f601fc03e90a91c2a229475592b3142e515451c420f8e36067c1b286cf031b062c385417982f217bc48d88ed14ba28744c086ef0319) (ReplayFast.packedGroup 6 0x39546e38e6d135a108c6038e76836f0d94a7d856f083a1c7426b81b71cbe482492d83ed03de0e1c7d383010472168c3bc8bd083df1c74546841d000e08cc4d68c0704b106de2b7871d09ae19aa0bbc0e50e3a001c02a8895105220ec0ff8fa706be41542b9815702ee055c02a88951076001c0c282f1125e151486d417782ee05245f18beb187e3b3c5ec834f17ed05de5d3854481cb06140bb8055112a001c36381b70092039486941b7836e07bc38e818502ee092c51883671f4e15cc0208055112620cc44a8013000e1b1c12782951d3e03940a48acf25922b7a14ac055112a061400386c710e20bc43788c20849f1b1c14a879910e107be38e818502ee092c5188367070e08e4003824f03de13c214ace9f150a29fc9648a7c836f015444a80070d8e0a5443886f1036e318214ac177002601540038185112a1b1c438851f0de205241e890d30091092e3528aad05f905de0bb81ff800e2e3a0bbca8d00261c74003824b06ba0e1c28c94970da21c04616871504724484057817703fe188c66588dd184e056c2478e8d14ce0bf2130c35f2985017e14a86eb0536050c1be88e300be098214dc6eb0dca56f214bcb5902a90a5614a95bd0c46238a14ac6eb06620df40a1832a84e3469c3bf8fc884731c5c26c871480cb3fc403242299b2221c20d4c37d12aa0cbc11441a38772349a09bc79b06fe0de477a9489026e16220c2c91b008e004c84a86f30dde293c7c4827082f31b5c43c40a78352023204dc09b19d60bcc5bb409b82f2316c5778d5b030a360404d8bef145201547d8889515aa1cf408c80a7046e4c6c11c8ca4830b2bbc62d8055112a21840098b77047e54a46c34179834e1bac0bc85371af905e65a386eb18b61b3438f95bd0c6e1b949f28b9f1949026e62e823b16ed01260a98ce302f2012466f8185013633720c2cc1d02a6408c6714049830a054c67180490b9e3382024c013009205e402a88950e7a307459a826d263631dc1ae8bcf19c106163418ce082f3437c5e041538e42054a0afc59102a756e429c804519861c6c7cb8b350caa0c243778ce0824b23d4a9682528213420435987fc80831a940d18109024a0a7435286d10bb20c0436185050cf20e1c0af817928da181c1e2829500aa225441480070a3602ec02041258d4a004c0928115014d0496084809b21621b442ec83010d86141402a8895105219e41c3815f02f251b430383c50a3602ac1798bc0822b08dc0a9409b8bb20a5c08489510da20c0408a899106ba19ec09282a70f66026a08ac2470bc1026e08c835d0cf61b4418086c3070e41540e3809b022a490c37d857d21da1292084c109030902ae0558afc830b1a9414d82a7023219e42ec8055112a20a415082370c0e0f14154823b030a2c9a154cbb317610a8602a88950e7a0a8435242a783461a9214dc6a500aa225439e829b014e08dc150c30b0d5a1a9c80f429b80aa225414d8a45054101ae2b6806a8543325c36a9459193d04260848054853719e42ec829b046e181c1f583c5024a18243528055112a20a40098e9f0bb21b4428d929f0a0a237c492429b8d4a015444a873d26360c2c18886a728b23e22092c6a50bb22ab4092429784923b1405340bb802602ec27186e105de0bc444d873f0d321a044718b3f0dde194205dc013053a2ab468286f10a0602ec0a9812504761afc2ee89d31162074e009829703a5054e0a986a10d5a4c3a14bc013212a3a3c377823b0f85022e36887a080ef01dc045429380ee2b02146c0770c710a1e03b8882850b01dc396427d80ee1d7213dc0770ebd09a603b87b684cf479c2fe917a83a71b8444a873d03a509668f6896723ed0956766826a80f31b34270807884a741dc11f89ee84533be41ce41db97761be495441d983b2076c7a840958bca08a404a8c4a84a30f4432486c90e3610740568308845305241e88649083a02b44f1421f85e62c62100d3ed161d07d617d8dd6836f358c7d88adc829307d405d821f040205240d14141827a05040db414982920d7408c82291e020e1c82894f3015d08a60fa8119045105260fa814902320944114414983ea1cc40f88ba904a6331c179814884a7029c11b8253256e225439e931b18f60bcc59442538cf61a8493e825284a319ec00986e1112a1cf412882538d4e0cec185823720410946a2c8ae11f623592127c71d0da2049405386bf0bb613c427985d084971c7454683870602146438a80af248648745b142018176080410f42338186031442e42018402004c6c890948403056c0fa820114324532100c6470402193c1198896847b191c8a686a11a9a243c387423396ae0f4c5b2420186ba414414782910a320c041c390910466193c10042299a223a6c77e421f83e208a410f8047195d08e618085d6843f07c40fa907f17521bd43e5891b043d08ce0b28169013908a60f88213842633da10fcae3240e359a109c2f3170102ee05d81ec841f41c47fc41f7a18e2fea05dc1f503e202ec2818d29008e321417d81f7156e535c68841f782b6350460780a6817702ec0fb420194de3ec45b240bb808e07ec05d8b2905de2ed205dd55b06fa255438f820111fe49bc1d1870701a61b4432d80ba84030c8495b88950e7a4c6c11b80a7024a3cb427841f783ee07ee5fd82ef170107de0fb823d1f3107de5bf82ef17ed07d60f88c651632)) (q (ReplayFast.packedGroup 6 0x3c63358e8481c3038407d40e9807e00f471440e581fa038607083c71b79038621084291b75035636886cf0801034e38087030dee1bfc6e38e211bce397c450814b030e1912061c6311b35003636886cf001902fe36886cf1b05027e3678d9a81233a146e3804128a64ec42168e6c808302440ad871b025a024404f81550082206c1798ccc813f056c0488155008206cc17f897918722f4c0d08c8a8127068c6974041808205540f9809305de2efa049c04103e60244305810f18ea306c36680910e36056c390815319922d1c7e8811d153e046420d8cc1163a0522020c0910dd614dc04884e70122206c0208709012501060aa804105de2e62020c09f01223b5c048815500822d1c1778baf031229f204fc7070df21c140ad85c3013e06ca05dc64b1f25027e38380938fca024609d809103e63342048c091187a024c55f86cd0a061bd43e5809f191e481c68c409f81260d840ad871f02060de436883011f6e238caad8195024226f490e80f08127024c04f8c8f0e620a8a04fcc3d02aa1cc40d08bd6812715bc0ad8103012305541778bd680d3173c0bc404f81c20a9417b4027804e00843908d6e804f00846b7871b004e056c29c912e804f009c3778d6c804f2da420e80211ade1c6c57b8655004d01060488723034e56f431b804115ee009a020c1a705fe01a4627804f1892100c02284e30e46301c0204069809e1c8cade8637008a1b34184404f80d2069c0aa804f185d01a60d382ff066a4f940228c83192e32740348c9e81230cd49f28a4e809f068440d8bcc80830cd40d491f0804f0114184815a804b009c2f2802502b601041e8852304a21924572815d170d01062f2815b07a200845788523172606447574025804a009c01085231596362476e80fe804b069c0124027804a00846b980450e3e17940d383352b7a056c9f28637149e1b241844025804a01241798b6c804b009c0108da90049009e7ba80258a46008401387e3004a366467f8af1159607a4291802101aa3c948198f9f072a0f141e98cbf031e055c1b48d550112415428c90090e0e1bf43818709095a3e9c38a93dd03a900962918041004a08fc4f787dc804b148c0128a7703761ab417d85771f3e2cbc3428b0880831c6c36785230d921f1c3e592ad10ca1bd430d86f10d521bcc1e980950bd608fc51d8b2f12262d7a013c5230d921cf443892150d5a08fc012c6db061900860098025004e02ec0108d050dde03a424085228043010401280210026009e7d88e8e804b0614024802500260bcc5b68b6b0dde2042010c0bb030a009c010804905e629aa013ca6305e62a2a010c0bb00aa225439e86c700423bf408b809f030a039405d86d1002600941c38301292e02fc0698fa70e2a08e44ea8b250b1e030c4e182e105ba024c48289bd021a051483286c3012205f42fa804f004d02fe180838700261bf4828821d23060454048c0bb199e074c530402181761b4402a8895004a19ec05f83870602525c1ae88fd0a3204841a8816f052202bc0b9816b02fa0bf4010809082430d74a3440bf8e7a1b1c04fc09f10e1010601280bb00822bac05f8ae880831a947d8818500920bcc5b44025808202ec363802502b6004c02a8895113a215c09086a502664ee45754133830a03940998fb11ea60122090c055112a1b1c090802502b605c402a889510522184009802502b602ec7678e9f0c9a2b5a0b8c18501ca01240228055113a215c44d873f112a004c05d84e3033a2f1c2cd838703d22a4a012c0bb004a092a074c6ef18ba148a012c0bb030a015444a873d1a0a027c01281ea813f1bcc35686ef1c3e3e2418640258176015444a883b0d8e0e1c18094970a320d4414781b701d2027c0ef8fa70df600940b88228813f02ec02a8895107606dc074838706020d441478519292e19f43638f2b0e2a0e144de86f70df613aca4e84ab013e24d411441b7870e0c041a88291051e14640ab9497083a115c0db8f2b0ae615642a38148836f0d7433e84d3036e13ac1d780991eba0f7c0b983e7006906de5a881710dee13ca074c38706020d441478519292e02ec02a8895083a06dc0ef8fa70df600940b880e90291009633e84eb004a0eba0efc38706020d441478519292e19f41c289bd09d60ebc04c84ab1eda1c0490e80ae836f0e1c1808351051e1464a4b867d00aa2254430801301763cac38a8385137a1bdc37d84eb109a1b0a0bbc08d27be004205dc1770176046415341778176015444a86c702ee35740db823d045106de07280bb02ee1af4148927306ca41540b4830102ca525c1c38055113a215c44d873f112a004c04e815b036e0676aab819d008906de05d8fd902ed067627181e482ef015444a86c702ee06dc8a68013033a387a0dbc055112a004c363817710e2225c37986ef149e0f4c6494177940221c205dc6c701ca015444a82a3017621c430081df140102ee36380e500aa225415181771a0a1bcc30080bb002105de70f887081cb03940bb836529f606dc02a889b0e7e004c2b7871d046a26144e485cc836f03940bb836529f62a34009856f0e3a135c00386d902b6081c0db866b03de496ca6183ed03fe42f43cd89ad10ba3954180814b140907fe2b782070e3a135c0ad8a8d000e0e7c6038233091e096c06b8587153507be1b294fb0ade081c38e84d702b63a344be814b07da) (q (ReplayFast.packedGroup 6 0x1ffc3a8874d283600e46f481d11c6d012e0738e871cce0b2c1498e59062e0c6c73081c91c0900ee38186ff00520b044b6803b1c5a39ec01e8815007100ee34a8e371d0600f401c801da6ee4d92007c6370c16003400786930d2e3a1c3158e7108520104227801d0053015c4f6401d84fe039c36887030d9e1bfc716803d287e39ec4b68de505820a9409a8d58801f003434b8dc0801b00746e1800d003a38bc007803b1cd6179c13f86d10d9e00a201dc01d22e239f4025801d1b860034717803d087239cc0078c450c1600ea025c0d5001d007600786d10d9e100400687030dfe10fc00e804b00e2133402e82c1057203cc35d87030dee1c5c1c58ea680bb10fc00e821d00e21334025843f001e069400686d10dee1b3c010871711f200ac6ac8391070236c47158e1b1c4a38cc06d80f3058a017413f81c1098209a40f08dd5053e3772038c43f001e18dc36886b70d9e01c2025c43f001e18dc36886b70d9e012c038c62d1b35012e21f801d001e069400686d10d761c0c37b86cf0dfe1c4417085d5074600ac16082b901e608ac03e8dc48077027c007401d801e18dc36886b70d9e030a007c01d083a00ec2258dc7001a11140098e3500721d0c3fa827901ce10fc73b800f0096168c38880c71d2a0b5472482df0baa276407980d3054a379a025c43f089639dc2228e6d0756107474984c1080a14a470481451cbd00ee00e800d0da21b3c7468e2f088201c4331403984f201ca011ce350da21c0c36786ff0582379c0158d590752033200ec6d10d9e008c020800f001a1c0436886cf0dfe007402e866b1c6a09e4073803901c239b41cd8773045a27a4097860b09921d0c3a292ed0ea250f46d58e491bce0b7c31580f325f23a5406c8e81059606e4a27403984f21b441f6849b08e6089c6f3401d8da21b3c3358dc6801f00740078dc7089621a2007c01d001e182c35b804b0072107421f8445089618c473b89451cda0b841d5827901ce50543a1874b0fea1efc20392dd09823a0474980870baa00ec7104039809600744348e5f1cc60b2436887030dee1b3c0a683a31c4200e41c9829d1261012e00e800d0da21b3c5cb8e34803b0034717804b003a003c038c41d0c163a346e18e73088e00f413c80e71cd601c41d587430fea4bb420384c31d22188c72382190171012e36886cf004719ac746401d9d1a1b4436784410cd5003e37b87170dee03242658573001a003c009801d1cda371c71a8e6301ce09e4164802301ea499c2d584ff083a11cc03887430e8a1d1c3fa87eb0ea236ac6f38dcb1d023a3421f8e7713ce19b496e8df50392071436b9040804700746e3800d1c6a09e40738e63001e004c36887030dee1b3c71083a30046012c3a587bf267a037614e802a809701c420e93e68077398c1c982c90d761c0c457933d009e393c14e8de705b2263c079807d06a5008e0df82c904f2039c73b80e100e209f43a584c309761efc74a8e81115e214c727401d8da21b3c331401381d236ec0258db0801f1b44367925d001e111c330400f801a371c71a8e631cee039c13c803d001e499c2ea85ab083a2acc038847309361d146f387511b55003e6e3803d04f20b2438086d10e061bdc37f8e21037e004c25d8e8112da0ed42428de72aee003c32240139b8e039c143400d81fe003406e8369003a008c31b80e5083a03ec36886b70d9e366c318843f0d9e1b446cd860b0d760cb401d8dc2801b007408b80230c6e039407d87010da21c0c36786ff044627b412681d1291e18cc16c80131ac204740068abb113e0534264845081bb007408b802301ca107407d86d10d9e043418b89ed049a07446dc8037053a378413f80dd0026062a086c01d0046039407d86d10d9e043408a8d9b028a1074305803a822b0c646dc410d8d760cb400e81170046069431b80e50d6e0434318862f087e2aa200ec0230da21b3c6cd80fb01ca008c00e843f1b8603ec072841d0046007421f81150256182c368827f1d421d0c976812d128e3932096d2f31c8d04ae3058da71be637bc01f80fc822b1b44315939d0d2637ea00ec6370da21adc36784510c62052c0a6831700260cbc6cf8ded1be20e4c00e410d8046027e368809e804703940118441087e3a32011c0e5083a03ec38087030dee1bfc086802308a2052c3228115028a3822090c63304990456297814d1c41008e072841d0da21b3c2258663022a04ac30586d1049a541c07d87030dfe04840a88023044618cc16c85d51ce63c1c74440238256054407a86b70d7618d4266802282431b4446e824d2a0e1c0435b86bb0e061bdc37f939d28861e5c0a3863503ae0894aa884cd01e613fca4884ef0659045636786d101f6198c305824d053a2374a8387010d6e1c0c37b86ff022a4e74a218797027a051c31a8dff03ae0894aa88dfd099a059c07984ff29220e4c2778e00822b1b3c36880fb0cc6182c072841d022a37cc6f5803f063603f46f741158d9e1b4407d86630c160394225841d1c0e00ee01d831b01fa391a086c0e51b8e112c6e140e5808221a407286d10992248494540fb81f6394407fc0570da21c0c37f824d124250d41fa849b03ad03ee11b86d10d9e09346db80fb1cbe19ac2258e5c81fb09cc16385ad04dd03ee6d0829d0da21b3c13f9433291e1d143a88013171a2dbc1e9915b16c2221453c80a11bbd) (ReplayFast.packedGroup 6 0x27e006925a812b00349f54093801a31b2048c00d213901f60068f7c80eb00344604073801a1152038c00d045d017600683be80af00343854055801a1b0a027c08d1522306451f8c5e8073003418082a30142357404940378ad2004a014cb210081004e0098037040a004c014803706621c8c1b183a6806f00dc59c8039012a33ca01cc03700521c846788c210d9a004c4dd8c7b034200e45e24037806e087a025c6ed008100de04a803680771904020403780521c8401b839103da00a40f88013024604647b586cd0072362c0228d4916fa35d432185c0807300a40098123021e046401481f1083a1c6c19990cb195218dc184403785e200a40098bf716aa1c6c0f88d4b038e35dc6558cd7004d00a60108c65006e364c07680291a9e00dc6c98149079e319432485f0806f00dc0238212806f2e046868ba905e633dc00681fb0cf6004c1b2814929861c7c32a83091b1d00a66b38149083a004c01481191532364a014c029006e0a8c00940378292359c0098d0d0bd2364c08c8d4103ed00a6006871d005232bc009925b17f6083c6324029801a004c17a905b1b25008e26f8040802700840118d7b15c6004c6b38fff023a29ec96586ad2a29004e01080130e423192011c7210025007e1e880408027008c00f8013005230845538c7b004233dc0af811d1fa23392014c21f003e008c01482f314dd00a60f4814909c6166c17988510e7a2ca49038b648047023400f801105f61bcc56d94d70089007e0068387003e0c040118d8f13623d445be82ef006e2fd2011c01f004600a401c8ba92772365201cc00d070e0c0400989b11ea207b401bc51906a202bc0878629020100a6428814909c60bcc49e8a6e8047004c67b819f03d9007e00986c700aa225400f8023277233d200fc6c700aa007c44a40238292015444e8857112a1b1c27193b90b3607a4570401fa772363200ec00d01c5004e0fe81850e6207ea007c2d3074a4de2006c6cf0052008c009860b001e003436887030dfe00741268633042e00e4073801f1c8a097c976874300ea10741fd80f0803f039c01d80410d2e1bfc38186d1049a18cc10b801f057a248446e860b00ea1d0c976825f006d00ee36886cf083a19ac3ef403980461bfc38186d1003a09343198217057a1b3c01480130c16003c0068dc11b661a5c34a825f1b8e37243d3866b0c421ffc20e803a8053008c009800f001a1b4438186cf0dfe00a412682bd007237046d98db504ea371c335841d0c16098c3d387ff0d2a3724310803a80731bfc38186d1049a18cc00f82bd1242237436780e704fe09cc7228e490cd600de20e8e490c1600dc71f94110e861fd419c8e410c421a5472540378da23ed44b689a31c82390c050936502521ffc6f7874d22cd008e011801d044a50d402b80370da2093414e933b0026003c00686cf007209fc1398e451bb238fc724941b08f619ac4948e410d2a18842218e908073003400e933b00460894a1a8057006e1b44126829d0026003c3678dc11b6636946dd82750071008e00e933b001a0894a1a8057006e1b44126829d0026003c36780231b8236946dd869700731a54a0d847b1b8e372449486211b79008e37f8701095e182c36880231c8a399c1cd841d01f9008e30586970d2a008c7368e3f1cde20dc3108e648047182c13b87430e8a1fd43a883392836379c6f486211bc50076367800f0052004c305800d0da21c0c37f8039004637046d986970d2a50f46e38dc90f4e19ac00e86210ffe1074160803b9b7a4b7419c8a0a8047004c367800f005200e4305800d0da21c0c37f80e70046391434b86951c92392c335801d0c4210741608e41282a1d0c3fa93650672390c4b68e3e8047004c367800f005200e401e860b001a1b44a1e879f25da1d443a1826f083a0fec025866b1d0a008c13b89231cd900e6305800f001a36c47118e2d106e1a5c34a8e2b1c6a188471b4029805236c41398e22805309e4068401d8026182c36886cf0cd6107400e800f0c161a540148db11c4638dc41b86211c5500a636886cf00310076007800d1b82391471680e704e6149ca1e401980423562009c00f001a1b4436786631b36371c7428e4904e61a5474a8091083a00644298e8100261b44126933b053a379c6e693332075006636786d11b36198c13982c701ce393c11094f48027006471a400f801a1b4438186cf0dfe095c00786631b3653cc6e38e850026007471a82b904f235645838b050d2a033a00ec6d10e061bfc111812080271b4414e824d1c6a0a7c727400f801e0034014800f0076012c00e800d0072004a025c00d0da21b3c20e866b28a500e601c8623004202fa01cc0410d9e1b440158391049a182c35b862d089200e434a8e9080733a1c7388e2d059609e401e80390e861d2c3fa87bf25ba013c73d896d1bc9004e36786d100760074126800f0c16003402e86230cd6004c20e804b1ce10176a29844f0081004e009860b0da21adc367862d0cd6107434a8e791cde38dc19c9377007100ee007800d0c4a18ac74286951d290076007800d003a00a66e38dc10c461a546e4401d801e003400e8e711cee188c34a8e78803b003c305800d0e061bfc01d86231d0a514c020844f00520b0471a896d007a00e400e8e8080770a74305800d0da21adc367862d0cd6107401d804b0d2a39bc01f83390fee)))) (q (q (ReplayFast.packedGroup 6 0x3282096c021135104ae0108ab0824b008454e412380422cc2090c02116c1046e0108bf2821f00845bd40c380422eaa060c021161501fe0108a9080f30084591406d80422b62033c02116dd016e0108acc809b221c45292ad0f9a0132015c0210326416c00e4007804200ac03c8cff00b632fc61d8021018201e467f810300b632fc1ad80070e3e0c040ca807e80b7008403640078042001c03c8cff0e3e00ac061806700b632fa061c02100f233fc0158067077632fa02dc05b026e2b22060c021172606440608d99004201e467f80c3008e32fa061c021000e004c03c8cff0e3e00ac5788523066e4c6c0ac87c110fa4acc69f818c8183008400e802b0b22009203cc02100f102be1c38aa1151a1c7400383012b06016c05792430186275203cc2f3172501b6291802b1ae62b2c7e88d8880cf008400380130e3a148c0158af102c235ca015c02100da33fc291811b197e0bec68e954700ce00aa036c0211726008403c8d9901823554291811b197e3474366806c8183008438f811b197e148c6a0809f003a30241208ff880f300840608cff06c601e438e80028183019c06040798042030410680788183008408d8cbf0a460304604801d04824c6c95680210a46046c68e8cbc8183008400380130e3a148c08d8cbf05f6347452f80c1033200744d68d8915de142c841407999fe019e03c80130236019a03cc0210a46357465f810f06d204940108cbf1a3a001c6cc85230d9a04646aa88a709c2215c09087190d0201e45c941218042001c8018d9880cf008409581191aaa0d9465f8d1d0242366429186cd114e13847928841022e019c09188a710320d940ab81b5082a02240f194610a82462a095c021197e148c092cc0903422e4a090c0210e3a06641788c08823700846ae907f00260d7c82a8157070e148c09092b302363664091d3311b11046e010879d25263622087c3370a46008465f8d1d0d9a0bc49b181210dea30240f187cd0f960d940cd870512110156180805481fb0bbc1798bc881f74ee45b640c1818208ca074c67d09561f6c25240dd81d2004a059c45700f715740094063879a010202cd0c9175500ae0c88b92803b00746a9802b1b2e043c6378cfb1ade1384031805915d9018e00e802b1b2e3d5403180130de22294959807a80cf1c1437d8ec30335016600b8d84805700740158aed0e3a001c00980dd19761bc47aa88a525663e9c2b98e688057295c6c282070ade001c00986f10e3a00746a98d6f005603ec33f8cd7024a01042b99101067d00ae0598cba803b016438e801d013e04aa00ec059000e004c38e810f15da037465d801d0055016602c806315da31bc6b7811d01fa367202ccf5500261bc4033811b05464ecc452882b25660164013411b8026043c6cb8c6f15da34dc6b7811d1b0a0f5469040678026043c6378cbb00ce2bb469b8f8b1add019e65d801318de046c033823726361f043e492b3105e01646b7411b8236365a087c731008e043a06ecc6f02c235ba03dce03204d01b603c868117423ca2031c07b0236357465d806319f6048c1b686f300f636146378f5502fe35bc7e88ff9114e045c11b885700ce01b46a98c7101b9048e6378d5d1976018c67d8f550ad60bec3798ff902421bd49b187cd0f96078c19e8909053e0d94602406380c604aa087c1231975018e031812d040a524c6378cbb021e3612096c16d040a27d2031c56b18de295c7aa8d53026604b465d816d1c16385c0318be109a2080406c412d8ad61bcc45286f50f9a1f2c3798205025a365c1b1871f171a01e47898908826708140968d971aa60d8c2b58a571ade36144e88cbb0de62f1ca9d94a510a222042b9811704163ca46148e55075e366a096c115025730141778b8c822b0d8c22980e3238a060a059cd6f0b2201ec3798f55016633ec44388a710562104009955b0ae608341b1856f126d02ce1c880b306d21e742b98115024b164403d80130e3a027c7018124816731bc67d856f02fe045486680b2824b35bc7aa8d24824731bc6a18ff882431b344524115822a301208dcc0518de16447aa811b15da0a8c65d86f305f6221c95690611719046e6b78c6f023a3d5408d88871056348208dcc050de632ec023811585e233ea088c15705021a6a06ecc6f1fa2047c08d85070ad633ec17d86f31eaa294c06e8c05219a524c20a8d5302ae54ec05995471f82368c2bc836b04360f24142410f822e3f446b740738cfa15b4039410da3d647942a0910c82033c9457940a384ba1134020405b86ba30b2025cc1f009633a402d86a9024a2cda02dcc1f009633a483b8b36809704046768c1f0d9a04346698b3700b6339c270810f0c6e1954025405b80922cdc60f810119da1bbc0518aa500b63132087c1010dde543c340868311d6026a086cc1f166e043c5528ced0dde0432087c11918a9043602480a3823a028a026d31b263e08dc0264101804233ba051c0a319d2314479283c518f2456c09c9081046e2f0c353900b2a4a043c67740ff800e004a07ec6ef0211003600681a281f7003413040f9801a121a078c00d022103b600689fc81d3003407c40e7801a34ea072c00d1a11038e00694c281c300343d940d5801a24aa069c00d27d10346006898a819f00349ac40cd801a200a064c00d1131031e006895a8187003490e40bf801a4f6205cc00d254d) (q (ReplayFast.packedGroup 6 0x1ea00cc61708fe15cc0e34003800600e400c404782aa0bb40904039808e063a00cc003026a0bbc09140038072000c0b782f30245000e01c812d0e3e0d840508003003102860038039026e028400884e106c21c7c0b980af026600740ce8d0a815f05cc00885c314b6075a050c1470dde04cc050810880731cc401c8007015e04440a9c1bb031a0622088c35d20a20a0428c8157070e00e40e486cd0dde03fc37a87cb114e215c41781532102058461886b11d3a1a0475b847908ea1c6474c80a6815f07243668039000e1bbc057811108b605040a9411186ba14640889050815f00e405741638e3a1c4c0c390be81d341dc09140a98472504a03ec0e907da19f44f488c7184e02a4816807d00a2058c31a86bf14960ada054c6e90c5a1bf4054834482c73a9c1f6867d205a058c55c86e882c73a9c816807d00a20ada074c3ed24f24b9c1d980e880fb1c841f983b707da19f446385df00fa08440da8c27118640b423e817b03ea1bc431b8af7078a058c340950f208e08040224163876e02fc4d840a38146340c107810ba3ea443c2a091ee81571c841f6849b09b62bdc1e283332542058c0b6911b120a274c08588a704e220bc055416da5422bdc311821d207e09c410481a90ae6180499a416982d2081410b8f4882d3089c7a7416582ca3d0c10791e282cb086c1058f4482c3016c0248dd10089053674581a28283059c08e886e824b477410991de822b0804046410ba28e08c414c4103a3ce3d2410991f081c74e940c740c18316051205bc1830291029e801814c8143049408e813280e701cc04ec04905e6019a039c1d70de2027476088a5256601cc4bf8006813b15c4089407980c6411a039c6fb0ae61c5c1b48ec10ade075c378870500b21c2403980790aea00440cd808c80f3075c378870500b21c240b8819b02e501ce37886f50f9622943e680730aea05dc053829f027101ce02582f1023501960af82ef024101760d8856f041a4c74a3d890080571be401c802a80b30d7c07182a300730d7c01c86bd050241540b68157000e01cc3408f2b0ae601e201cc6bd05220a3c1af905502d20c040b2835700ba19f4050857100b200e404e800d00c901e605b8d1f02cd01ce02e801d1816001a02ec35f03920304039807900ba0c047d386bd1e560594140810303463af41d741038d021b3428a8006814708a48fd405d86be19ec071805d24e6405a02ec249048e0d7c03c867b01c60464081830120aa0e1c0b488d5018e017408584f90a76028a081c247018201cc135835f06023e9c35e838711fa0cb437d82ab028101e633d8a8e80e70d7c33d8073078a15cc07181c90d9a001c08c8079208e059a03cc6ef08b652d4988804480e704640fd835f0cf6038c0e4800700e6040c22d867b09aa132c03c81a32a8606547b8921704264892089c15505e60482081c35f0cf6038c1c29412818305b428c40798d061bbc473811280e70464090811905e6011c0aa406b8dde001a00cc019020603fc03581a32ab615cc2d0818700e620140034073846603fc08a872510de059c5878161026d006603c8073003101e600e8d9b003201e40d1822f039a08ca03cc1a30b9208bc09080ff00ce14242304019845e00740d185c91b36006403c88a905de030a03cc01d01823b5403c4233822a3b04027422f845e17bc0a8823306c2276a119c2ef0349062e0318fc082a3062c0a8422f8e4a2ad20fdc4d103f508b60a2813b0476019a115c1b920cd08a690185412221089e1079204844b132ca0941c789b650840114183809e05660e380c2809f061411081c9028e013ca76885102ba556c037c0ff109e0232027c22102ba07240a3807f02b2013c0a2852306c21c7c0c1845b217620fc43695530346000e0378002809f07240a386f3114a4acc02742218392051c379807f114a4acc0c280d5006e05140ac94a7298901062198040843f0ffc020421b883e010210bc4250081084e2118040841f109c020420b885a0102102c42900810806271804083ff100c02041fd8a7a145a0fdc53d08d907de29e92ce8027158400941f58ac6004a0f9c565002507c62ad801283df155400941ed88ce004a0f5c58b002507962ac801283c3153400941df8aae004a0b6c16d0025075e2b58012838719740e1403d84f200f2095c435025507561db88b283a709b4a1e41d18e420f92078c30501e107260238184838f0bb403c41c585de01e20ddc18905e6062a0a9c15502a621bc1ec8518807b00f4097829f043609120dcc649008106de0bc815a816b406c47b8faf016906d638484a1205a0afa0d9d13f0dca455a077c0ef008106a6046801120363fe2070c1f50181016633e80e08043008402c401d80420072027c021009d062e010818a8013008400441a5804237da0d1c02115dd067e0108ac4833b008469c4195804225020c9c0210bc506460108d1c831f0084433418d80423f720c4c0211491061e0109006830b00847dd41838042260a0bfc021129905f60108d5e82e7008465341718042317a0b7c021190105ae0108cf882cf00846a2415f80422f7a0aec021188d056e0108d4682ab008466a4153804235420a8c02114f105360108ae6829700845444149804230aa0a3c021183105160108c52827b00845c4413b80422fa209cc021180504de0108c94826b00845de41338042) (ReplayFast.packedGroup 6 0x11e0238002809f000c8bd92010a6e013c80d8e571cb601642b9933480b3000c72b8e5b0e364a8438986370d02543a027d17b053a013c7f58f4904f20162027cf49025e09e43a1804f25da0174305805f00b6074c000405b80064804371867d0c46189408184a100b5017e950800280bb19942cf920480b701d403e4059809e11cc8b0404d800603bc31b86e5036631cc109913c802b0044024804d05e6000c00880490e4201140f486cd002a08042cd80fb10a1005600a8002809b004402482f31629010639080028023000c1988010800f001c0094025a2ee45d41098f16803f17cc0454011802221ec12693e5003e013402086f31c4e4e1c11d824116590046001881b0006016400881ab04024a8431b93e5004a1bbc02d82ef165d016e9f2860080b3000c00881ab04024a8431b86f3004901060018011254218dc1008025803e1b340204011800600441b0872300be0df41d0401180061c849f28011003e246c02292a1004a0164646805b150230045ff85cf240e1f040bc8bec80b7000c950891b0e424f94008801f004a016464682fb008a016c5728b87047620c46bf405b80061c849f28011003e246c02280030e420bbc5c28a710d06173c08e8cc480b32ff41778b82804b000c00f82fb0c6e1c840128f91220e2c0a01cc00321463f0482385050071013e1f6839b23cd011e0ff8cb923e1007e026801f009e016457b804680b30bfc001404f8e6201645ce80031892313c0ff87211972023410083351ca6013a02cc0030d961c84046833527ca016c02c8b950de6529c99a405b80061c8408a40598d96013e0018721066a4f94046955b0ae6165442b81af05de2c32023c0030e420cd4950863727ca023460a8201008d007e00181a7003d01360d38002803f000c36483350bde02340dc801f04024f9460680478de60106a8781052669007e00f80ad004500ae1078f16800f001c0864021a4ca4f9c014401d800619645dd88910b01006601b81f4800f340c109810a8007000c00380208007001c015800301aa3b042b88220800f00ac398806b000e1b34a3b801c800f001c1778066800f001c3778019020e20bc02082ef02a101064f8823b2596043a00ec01902760694965811a80331b3401580030e3e350404f801d000e172c00c80bb01c1006601580031a82006438f809f026a001c00e819d220d00ae020802b008e3b040c14047813a001c37780470d66141c840802b023a01b2011c01f0045011e0158153000e1bbc3fe404180560624024804b000e1bbca52402b80060064015814702de010408c801d01d200640c8404185e204d2015c1851d82063c379804c803300ac02c4009a53e2004020400380063b0402e804f0041000e02e806500b6002400186f3008e018c76088a50f9a221c95680190e3e54ec29f85730e2e0da40c040658012000c3798591008e017403184e105f63b044388851110e20ac00c871f0a0e04c453d801d014e1c4c38b868106d2001c03287350295018e0b381412949017648d8018808f006402e8ec100121c7c00186f302fa05c40ad84e1110e4ab4003804712be21b440b82fb0de64c6ca6b823700da018c06e810f0cf6094c00e40658012138433d801900061bcc76083610e3e0cdca878637236a0b6c6b8405d800605c408d81a1021d01060ff803b0081006600186f31d82221c415801900ba059c94f815a80bb000c3798ec1110e4ab40c28019263608dc0b3805d114a0f14032812120ee007474581e70346171c0db4019803200247608069163a05f2034c0030de63b040048887255a061498d82370032138402e888d10da205c0038063a22a116c1e283d32aa6053400e40198006061402e86f31d822294443882b255a018c024931b046e012c098929f003a0f1400c40638006061417d86f300c64204179815080c7002400186f31d82229c42b884f00e60024001818505f61bcc76088a50f9a223440b9081022e018c0ab89e1072614fa031c6f30026115ca30808918e206b202ec0030de6002476088a710ae01740ae80b7028a0304039807900c6141403780b326210176003805d003a064c115405d80063b040048591032a001c08980470de60124760853f07ee016c02e813b06ca19ec1c9819a80bb1bcc7608887255a4c6c14e822c808f1bcc45287cd110e20ac446881700f2018c29f953b2432090c9888483253e3f040e080df0ae6047c22b84590b06141442381f30ea2055c1a1808e804706e44f140199d16001c03481a28013002439880090032001c011801d1eaa000c02380ff08b61bcc4528f7325661a040b140478006057405d812080471c740018199004605740a08f2480471c740cc80ff0006001c02381a31d82013c2ec867b0de6223460788170c0e40841e280232229011e07f845b00061bcc341955310da257c446807f0d3a203200cc16b05e604f2004c05d0012000c0038077008e057c4af8f25102e045c07f845b0d9a061c0cf906b040e055c0d680890031011e03b80ff0e3a001c001828312be2f6c43683691366492c023407782b2052202ec05d02720bbc09e405d800e017400381c500060a0c11780ff263e34cc3e3836910da2a84340924b00c9017611780ff0006030c0af817f01c64c7c22d87c70f8201dc43692b3029619c41b1856f041a1abc2a185490ae6055c02e403983d6))) (q (ReplayFast.packedGroup 6 0x19c02d90d9028602a400c8ebb000a03da008c05f03f20c8c02c400b8096000c0ee800d0002309c46383ed000e010406389590d820c7c00c80a900b5000e00088c700be000c02c81f90655000e00783870002019ca23800b000202b4463805f00ba07e445d8011076a40b400680a3003a000a008c00f001a000402088b30f46028c77c814e801700040078067288e01041c3838f06d202c481680ad118e2bdc1f6804b0e22504c05f803703aa065c0058051029e0b6c03e926704e200243008011005602ba007c001184e019c032800f0b3213640f580ad002e02c405f83b703f9005e00080ad205a003c0f586f100ce01940068c2715ee0f140a18323037a446c8df801581420052007c05f22720172006c001184e231c1f683c50096026c0078037001a018c03281eb00f60e1c02e86c1032e05d4345936d01da014404f82710c02005c01c8026802f017c31b8a94801b026c0008c270096003400b8fa702e9005e006809b001601da006c00107da309c00781df0019003e04d81f700fe4bf2006c0010136309c02f800d015a002c30f890502e90036000809b184e017c02a92b90cca002e025800107da027c00390bd00060364464809701ed001e000801b005a0fcc0038081010a020c000805f008227cc33c85fd0ae24e6c00f827100d632b44664007805a006c1f78001808200040408087017a032c3da85010012270410089fa8003003c1c7838d00be001c0378625011610440258031077a18740698a1b00e624840058001022e31fc02e92790082446c0a79267094e02aa005c04101e619cc88d8009029e0a5c04b89748003012c003806f00be022c00780731242189400083bd0c3a034c63f9279001602dc1388017223645bc45f828a8017012c003806f00be022c007807312420ef41c6838701c9001e007838f008200a4005800d018a001c1128076800f001c014800d01e603d4062800b008213e4007838700be00dc03b8021004a029425640258096019c07c81ed03de079402981ad024e04fc0594021806e0e341c39425056e07bc0674007805200340798006801b002c014800f0082286c0108092800f003c005800700be02b42fa8041005213e4052838d29ca22241c3802525d60032012c38d29ca222403392d1004a04fc01f4007871a53944448029070e0e3c02080670286022410180b5000d00961c3804b029e034c0fe803700ae12b402981f10359003602f85f5008213e47628d3100f24e6c094800d01123222005c041005213e4007838d070e019c025807300c204fc0a18025046e09349758079284e010c1598cad00da0e1c179805f0c6e274c0058a72808719f402582bd093a015a012c00f00520184191800100ce050c026804b00e62bdc3058165071a0e1c02f8637004a446c10c89d304be543c0758043058e1a04b09805d1d4a03cc4ec4061809601cc020802909f205941c3836900c20244012801d203601a439c81e3029e045c17983e905e2040200ec05f1556010427c8079011202e40a7801d056d02460258073049a2e2c33e8057017212749cd406180be2aac0258073008200a427c84c71df2053c0488061049a01e43cb40618052131c0208ef9029e045c6e58025002f012c039838701720adc13880690c02023ca5290d6801f017c02c8c7f001e00a4020804b039e2752007c06700be016463f80650096182c85e8623000243644e689050656039c03080d90286036c026809d059e06fc0608017001e0dc405d93451e8a087c13d40c180ce017c02c8c7f013a0e4c02640b180be2aac0584093899a0172017c02f0126460407840af80ce013c057902d22ed02ee1398000800f00a493384f912c215c403d81f7000d02e6753832911e60caa05bc93911760cac02a80b8807b083c8bb803d239502d67e194e5117500fe05880d1007e22ea059c873019102be033804f0051028e05181f2815b199402f409d824a3d02023c09d160e0bc402340ab852e13e400440a18082012c7e0850701422dcc00b82011d85029e019802f03fa07840f784aa803f49b400f88b2814b19e433240a196e6005c7d78a6c800702ac001407d80fa000a008c0110169027600880fc81370764001408f80223132045c1c300050226008821480ff0744001407996aa000a03bcba5000501d65cd800280e72eec001406f9972000a036c011025501ae008862680d3004447b4067a696000a032d1230005018e851800280bb40fc001405b9ea2000a02cc9b10005014e0088366809f14e4001404b8e36000a024c0110091011e0088b3c808b00445d6403f8446014c0488254802b0054535403b8666000a00ec09112e9005e008804a8013000c004853924010026004804523e1002600180170002002400e84b109aa480c7a495d11f6a479c01f828d2402072c0e0803a808b00247a4823707f205a4109810304ce40b200ec0170012011400e841923e2040c2fe8168808b00248168921251600a201dd0c10286450200bc009002e000cae886590c4a40b4014401780065744a7280d7083219942fe8028801300248bd82791e910026001804f03b6395c72d8009013600ec5ad8b788013000c02781db00b219ec9008537002e01145c281ff001247c41e280a4802f004402c8e5b008e2c7c59e8b6b002e141c53a811903162d7202cc011189a011c58382f11679) (q (ReplayFast.packedGroup 3 0x4b4c7a2804703fe023a004c05f0002000c025800700e6001403a90b704ca53cc2fe80410012126c15b827113aa0c8c00585730baa053c08b800d011a42345ce400d8002017c001804b00e6001403a90b729e6002424d85fd056e09c413289d5070e003486b8048801b00041e28fd705f62bd41798044801701742668076800b2414020800100be001c001804b00e617cc01785fd078a446c7c789d301562c4c1f583e3006a421468d80790029000e00088c700060044482800b0096446c002831f012a014416d89d3056e09c4582802315f9001600088c70006004402581dd000e003c05690bd01b2003461383ed0082) (ReplayFast.packedGroup 2 0xec033804f0002017c0038003009601cc0028075216e09940388303006617cc01785f9051207f401b800909b6002c03c800f019a05d4006400f806e12ac053806300ed003601b84910132004c0f580d880170024025800300e6017c00294f300024b4c2fe85e5007a000c000804b00e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37413 : (runProg 6 (evenMask 217) (s37413,get4 s37413 0) p37413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37413 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,Z7020,(R u1 Z4 1)⟩,⟨Z794,Z4535,(R (R Z7759 u28 28) u44 44),Z794⟩,⟨Z1771,(R Z5294 u117 117),Z1771,Z1771⟩,⟨Z2607,Z6198,Z2607,Z2607⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3827,Z7181,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z4930,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z5519,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2825,Z6666,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z396 1),(R Z4147 u84 84),Z7327,(R u1 Z396 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5065 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2081 u120 120),(R Z5653 u106 106),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3205 126),(R Z6784 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z653,(R Z4307 u90 90),Z7532,Z653⟩,⟨(R u127 Z1589 127),(R Z5170 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2426 u63 63),(R Z5802 u107 107),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3449,(R (R Z6879 u44 44) u68 68),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3691,Z7051,(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R Z4591 u107 107),(R Z7812 u44 44),(R u1 Z823 1)⟩,⟨Z1821,(R Z5344 u90 90),Z1821,Z1821⟩,⟨Z2645,Z6342,Z2645,Z2645⟩⟩,⟨⟨Z293,Z3866,(R Z7211 u44 44),Z293⟩,⟨(R u24 Z1079 24),Z4980,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1968,(R Z5549 u106 106),Z1968,Z1968⟩,⟨(R u57 Z2938 57),(R Z6718 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4171 u84 84),Z7398,(R Z461 u12 12)⟩,⟨(R u91 Z1381 91),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5676 u107 107) u117 117),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3302 126),(R Z6806 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z689,(R Z4407 u117 117),(R Z7594 u28 28),Z689⟩,⟨Z1655,(R Z5200 u90 90),Z1655,Z1655⟩,⟨Z2484,(R Z5915 u28 28),Z2484,Z2484⟩,⟨Z3501,Z6900,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,Z7100,(R u1 Z40 1)⟩,⟨Z882,Z4654,Z882,Z882⟩,⟨Z1850,(R (R Z5364 u90 90) u107 107),Z1850,Z1850⟩,⟨(R u56 Z2672 56),Z6422,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z320 71),Z3955,(R Z7252 u28 28),(R u71 Z320 71)⟩,⟨(R Z1128 u88 88),(R Z5003 u107 107),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u7 Z1995 7),Z5587,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z6740 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4226,(R Z7448 u28 28),(R u76 Z578 76)⟩,⟨(R Z1471 u30 30),(R Z5125 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2310,(R Z5711 u106 106),Z2310,Z2310⟩,⟨Z3337,(R (R Z6839 u28 28) u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z714 7),Z4446,Z7624,(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z5237 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2504,(R Z6010 u68 68),Z2504,Z2504⟩,⟨Z3563,Z6941,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R Z7154 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u27 27),(R Z4904 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1895,(R Z5391 u90 90),Z1895,Z1895⟩,⟨(R Z2713 u120 120),Z6582,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z4091,Z7284,(R u24 (R u7 Z337 7) 24)⟩,⟨(R u71 Z1174 71),(R Z5032 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2044 56),(R (R Z5613 u106 106) u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6759 u68 68),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4274 u90 90) u106 106),(R Z7483 u44 44),Z621⟩,⟨(R u126 Z1541 126),(R Z5146 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2345 u125 125),(R Z5761 u106 106),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3388,(R (R Z6859 u44 44) u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),Z4486,(R Z7736 u28 28),(R u71 Z751 71)⟩,⟨Z1741,(R (R Z5268 u106 106) u107 107),Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z6066,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z6976,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3663,Z7029,(R u1 Z11 1)⟩,⟨Z798,(R Z4559 u106 106),(R (R Z7764 u28 28) u44 44),Z798⟩,⟨Z1789,(R Z5308 u117 117),Z1789,Z1789⟩,⟨Z2612,Z6226,Z2612,Z2612⟩⟩,⟨⟨Z247,Z3835,Z7189,Z247⟩,⟨Z1044,Z4935,Z1044,Z1044⟩,⟨Z1953,Z5526,Z1953,Z1953⟩,⟨Z2838,(R Z6690 u44 44),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4152 u84 84) u106 106),Z7337,(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5069 u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5657,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),(R Z6788 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4372,(R Z7548 u44 44),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1594 127),(R Z5176 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2437 127),(R (R Z5812 u107 107) u117 117),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3455,Z6887,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,Z7065,(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z4604 u107 107),(R Z7823 u44 44),(R u65 Z847 65)⟩,⟨Z1828,(R (R Z5348 u90 90) u117 117),Z1828,Z1828⟩,⟨Z2652,Z6370,Z2652,Z2652⟩⟩,⟨⟨Z297,Z3875,Z7219,Z297⟩,⟨Z1107,Z4984,Z1107,Z1107⟩,⟨Z1973,Z5559,Z1973,Z1973⟩,⟨(R u57 Z2942 57),(R Z6724 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4176 u84 84) u117 117),Z7406,(R (R Z491 u90 90) u106 106)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5107 u84 84),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2207,Z5685,Z2207,Z2207⟩,⟨Z3318,(R Z6811 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z693,Z4416,(R Z7601 u44 44),Z693⟩,⟨Z1659,(R (R Z5204 u90 90) u117 117),Z1659,Z1659⟩,⟨Z2488,(R Z5961 u68 68),Z2488,Z2488⟩,⟨Z3517,Z6910,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,Z7105,(R u1 Z44 1)⟩,⟨Z909,(R Z4660 u117 117),Z909,Z909⟩,⟨Z1858,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1858,Z1858⟩,⟨(R u56 Z2678 56),Z6442,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4054,Z7260,(R u71 Z325 71)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R (R Z5012 u106 106) u107 107),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u71 Z2010 71),Z5591,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6744 u44 44) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z585 76),Z4235,Z7461,(R u76 Z585 76)⟩,⟨Z1484,(R Z5130 u84 84),Z1484,Z1484⟩,⟨(R Z2320 u46 46),Z5725,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3355,(R (R Z6843 u28 28) u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),(R Z4454 u117 117),Z7630,(R u7 Z722 7)⟩,⟨Z1717,Z5242,Z1717,Z1717⟩,⟨(R u57 Z2509 57),(R Z6026 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,(R Z6949 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3783,Z7160,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z961 91),(R Z4909 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1919,(R (R Z5399 u90 90) u117 117),Z1919,Z1919⟩,⟨(R (R Z2717 u84 84) u120 120),Z6611,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4107 u117 117),(R Z7288 u44 44),(R u7 Z341 7)⟩,⟨(R u56 (R u24 Z1189 24) 56),Z5042,(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨Z2052,(R Z5619 u107 107),Z2052,Z2052⟩,⟨(R Z3119 u123 123),(R Z6764 u68 68),(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨Z631,(R (R Z4279 u90 90) u107 107),Z7496,Z631⟩,⟨Z1553,(R (R Z5151 u84 84) u106 106),Z1553,Z1553⟩,⟨(R u126 Z2382 126),(R (R Z5770 u106 106) u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3415,(R Z6864 u68 68),Z3415,Z3415⟩⟩,⟨⟨Z774,Z4492,(R (R Z7744 u28 28) u44 44),Z774⟩,⟨Z1754,(R Z5275 u106 106),Z1754,Z1754⟩,⟨(R Z2581 u54 54),Z6098,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3619,(R Z6995 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,Z7038,(R u1 Z15 1)⟩,⟨(R u76 Z803 76),(R Z4566 u106 106),Z7798,(R u76 Z803 76)⟩,⟨Z1803,(R Z5332 u90 90),Z1803,Z1803⟩,⟨Z2623,Z6266,Z2623,Z2623⟩⟩,⟨⟨Z269,Z3854,Z7197,Z269⟩,⟨Z1054,(R Z4950 u90 90),Z1054,Z1054⟩,⟨Z1957,Z5535,Z1957,Z1957⟩,⟨(R u56 Z2884 56),(R Z6698 u44 44),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4160 u84 84),(R Z7357 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5076 u84 84) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2102 57),(R Z5664 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 Z3257 127),(R Z6792 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z679,(R Z4382 u106 106),(R Z7561 u44 44),Z679⟩,⟨Z1606,(R Z5185 u84 84),Z1606,Z1606⟩,⟨Z2454,(R Z5824 u117 117),Z2454,Z2454⟩,⟨Z3470,Z6892,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,Z7079,(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4622,(R Z7829 u44 44),(R u65 Z854 65)⟩,⟨Z1837,(R (R Z5354 u90 90) u107 107),Z1837,Z1837⟩,⟨(R Z2663 u123 123),(R Z6387 u44 44),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z306 7),Z3879,Z7224,(R u7 Z306 7)⟩,⟨Z1112,Z4989,Z1112,Z1112⟩,⟨Z1977,Z5566,Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z6728 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4191 u90 90),Z7416,(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1427 91),(R Z5113 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2213 u44 44),Z5693,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3322,(R Z6815 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z701,Z4427,Z7609,Z701⟩,⟨(R u1 Z1672 1),(R Z5225 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,(R Z5974 u68 68),Z2495,Z2495⟩,⟨Z3530,Z6914,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R Z7132 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4679 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1868 u68 68),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u56 Z2683 56),(R Z6538 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4067,Z7269,(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z5022 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z5596,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6749 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4248,Z7466,(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1495 u125 125),(R (R Z5134 u84 84) u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2325,Z5736,Z2325,Z2325⟩,⟨Z3373,(R (R Z6847 u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),Z4470,(R Z7663 u44 44),(R u71 Z736 71)⟩,⟨Z1726,Z5252,Z1726,Z1726⟩,⟨(R u57 Z2521 57),Z6038,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3593,Z6963,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z164,Z3795,Z7165,Z164⟩,⟨Z974,(R Z4914 u84 84),Z974,Z974⟩,⟨(R Z1923 u117 117),(R Z5410 u90 90),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2740 u54 54),Z6634,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4123 u84 84),Z7293,(R u71 Z362 71)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z5052 u117 117),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨Z2067,Z5625,Z2067,Z2067⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6772 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z641,(R Z4288 u90 90),Z7505,Z641⟩,⟨(R (R Z1578 u27 27) u63 63),(R (R Z5157 u84 84) u107 107),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u126 Z2394 126),(R Z5781 u106 106),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3427,(R Z6869 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z782,(R Z4499 u117 117),(R Z7749 u28 28),Z782⟩,⟨Z1761,(R (R Z5281 u107 107) u117 117),Z1761,Z1761⟩,⟨(R Z2586 u54 54),Z6134,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3635,Z7002,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,Z7046,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z4576 u106 106) u117 117),(R Z7804 u44 44),(R u1 Z814 1)⟩,⟨(R Z1816 u107 107),(R Z5338 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2635,(R Z6278 u44 44),Z2635,Z2635⟩⟩,⟨⟨Z289,Z3861,Z7201,Z289⟩,⟨(R Z1074 u117 117),Z4973,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1962,(R Z5543 u106 106),Z1962,Z1962⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6714 u68 68),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z446,(R Z4166 u84 84),Z7372,Z446⟩,⟨(R u91 Z1373 91),(R (R Z5080 u84 84) u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2145,(R Z5670 u106 106),Z2145,Z2145⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z6798 u68 68),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z684,Z4394,(R Z7590 u28 28),Z684⟩,⟨Z1642,(R Z5196 u90 90),Z1642,Z1642⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5848 u117 117),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3489,Z6896,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R Z7091 u44 44),(R u1 Z36 1)⟩,⟨Z873,(R Z4635 u117 117),(R Z7849 u44 44),Z873⟩,⟨Z1845,(R Z5358 u90 90),Z1845,Z1845⟩,⟨(R u56 Z2667 56),(R Z6409 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z316 7),Z3931,(R Z7234 u44 44),(R u7 Z316 7)⟩,⟨(R Z1124 u88 88),Z4995,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u7 Z1987 7),(R Z5573 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z6734 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4214 u106 106),Z7427,(R u91 Z531 91)⟩,⟨Z1458,(R Z5119 u84 84),Z1458,Z1458⟩,⟨(R u76 Z2288 76),Z5700,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3327,(R Z6821 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z705,(R Z4435 u107 107),(R Z7614 u44 44),Z705⟩,⟨(R u65 Z1695 65),Z5229,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2500,(R Z5994 u68 68),Z2500,Z2500⟩,⟨Z3546,Z6926,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3763,(R Z7148 u44 44),(R Z87 u68 68)⟩,⟨Z924,(R Z4695 u117 117),Z924,Z924⟩,⟨Z1874,(R (R Z5384 u90 90) u107 107),Z1874,Z1874⟩,⟨Z2694,(R Z6550 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z333 71),(R Z4082 u106 106),Z7275,(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5027 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R Z5609 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,(R (R Z6754 u28 28) u68 68),Z3071,Z3071⟩⟩,⟨⟨Z609,(R Z4265 u90 90),Z7472,Z609⟩,⟨(R Z1499 u125 125),(R Z5141 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,(R (R Z5755 u106 106) u107 107),Z2336,Z2336⟩,⟨Z3382,(R (R Z6852 u44 44) u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),(R Z4477 u107 107),Z7676,(R u71 Z745 71)⟩,⟨Z1732,Z5260,Z1732,Z1732⟩,⟨(R u121 Z2535 121),Z6050,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3606,(R Z6967 u44 44),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3806,Z7173,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u24 Z982 24),(R Z4919 u84 84),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1931,(R Z5512 u107 107),Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z6650,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z387,(R Z4136 u84 84),Z7305,Z387⟩,⟨Z1235,(R Z5061 u84 84),Z1235,Z1235⟩,⟨(R Z2077 u120 120),Z5636,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3201 126),(R Z6779 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z649,(R (R Z4298 u90 90) u117 117),(R Z7525 u28 28),Z649⟩,⟨(R u127 Z1583 127),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2406,(R Z5791 u107 107),Z2406,Z2406⟩,⟨Z3443,(R Z6875 u68 68),Z3443,Z3443⟩⟩,⟨⟨Z787,Z4523,(R Z7753 u28 28),Z787⟩,⟨Z1765,(R Z5288 u117 117),Z1765,Z1765⟩,⟨Z2598,Z6162,Z2598,Z2598⟩,⟨Z3645,(R Z7012 u44 44),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R Z7023 u44 44),(R u1 Z5 1)⟩,⟨(R u76 Z795 76),(R Z4539 u117 117),(R Z7760 u28 28),(R u76 Z795 76)⟩,⟨Z1773,Z5296,Z1773,Z1773⟩,⟨Z2608,Z6202,Z2608,Z2608⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3829,Z7183,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z4931,Z1032,Z1032⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5522 u106 106),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u56 Z2826 56),Z6670,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4148 u84 84),(R Z7328 u44 44),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5066 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2082 u120 120),(R Z5654 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3206 126),(R Z6785 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z654,(R Z4308 u90 90),(R Z7535 u44 44),Z654⟩,⟨(R u91 Z1590 91),(R Z5172 u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2427 u63 63),(R (R Z5803 u107 107) u117 117),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3451,Z6884,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3692,(R Z7058 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z4594 u107 107),(R Z7813 u44 44),(R u65 Z840 65)⟩,⟨Z1822,(R Z5345 u90 90),Z1822,Z1822⟩,⟨Z2646,Z6350,Z2646,Z2646⟩⟩,⟨⟨Z294,Z3868,Z7212,Z294⟩,⟨Z1082,(R Z4981 u106 106),Z1082,Z1082⟩,⟨Z1969,(R Z5552 u107 107),Z1969,Z1969⟩,⟨(R u57 Z2939 57),(R Z6719 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4172 u84 84),Z7399,(R Z462 u12 12)⟩,⟨(R u91 Z1384 91),(R (R Z5086 u84 84) u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2200,(R Z5678 u107 107),Z2200,Z2200⟩,⟨(R u126 Z3303 126),(R (R Z6808 u28 28) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z690,(R Z4408 u117 117),(R Z7595 u28 28),Z690⟩,⟨(R Z1656 u88 88),(R Z5201 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2485,Z5931,Z2485,Z2485⟩,⟨Z3503,Z6902,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,Z7102,(R u1 Z41 1)⟩,⟨Z885,Z4655,Z885,Z885⟩,⟨Z1852,(R Z5367 u90 90),Z1852,Z1852⟩,⟨(R u56 Z2673 56),Z6426,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4050 u84 84),(R (R Z7253 u28 28) u44 44),(R u71 Z321 71)⟩,⟨Z1129,Z5006,Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R Z5588 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z6741 u68 68),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u76 Z579 76),Z4227,(R Z7450 u28 28),(R u76 Z579 76)⟩,⟨(R Z1472 u30 30),(R Z5127 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2316 u46 46),(R (R Z5713 u106 106) u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3351,(R (R Z6840 u28 28) u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),Z4447,Z7625,(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5238 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2505,(R (R Z6014 u44 44) u68 68),Z2505,Z2505⟩,⟨Z3564,(R Z6942 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,Z7155,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z943 u27 27),(R (R Z4905 u84 84) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1897,(R (R Z5393 u90 90) u117 117),Z1897,Z1897⟩,⟨(R (R Z2714 u84 84) u120 120),Z6594,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4094,Z7285,(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),Z5034,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2047 56),(R Z5615 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3114,(R (R Z6760 u44 44) u68 68),Z3114,Z3114⟩⟩,⟨⟨Z625,(R (R Z4275 u90 90) u106 106),(R Z7484 u44 44),Z625⟩,⟨(R u126 Z1542 126),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2346 u125 125),(R Z5762 u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3390,(R Z6860 u68 68),Z3390,Z3390⟩⟩,⟨⟨Z758,Z4489,(R Z7741 u28 28),Z758⟩,⟨Z1744,(R Z5269 u106 106),Z1744,Z1744⟩,⟨(R Z2556 u117 117),Z6074,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3615,(R Z6978 u44 44),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,Z7030,(R u1 Z12 1)⟩,⟨Z799,(R Z4560 u106 106),(R Z7778 u44 44),Z799⟩,⟨Z1790,(R Z5328 u90 90),Z1790,Z1790⟩,⟨Z2613,Z6246,Z2613,Z2613⟩⟩,⟨⟨Z262,Z3837,Z7193,Z262⟩,⟨Z1046,(R Z4939 u90 90),Z1046,Z1046⟩,⟨Z1954,Z5527,Z1954,Z1954⟩,⟨(R u127 Z2868 127),(R Z6691 u44 44),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4154 u84 84) u107 107),(R Z7339 u44 44),(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5071 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2095 57),(R Z5659 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z6789 u44 44) u68 68),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4374,Z7550,(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),(R Z5178 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2441 127),Z5818,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3456,Z6888,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R Z7072 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R (R Z4607 u107 107) u117 117),Z7825,(R u65 Z849 65)⟩,⟨Z1830,(R Z5350 u90 90),Z1830,Z1830⟩,⟨Z2658,Z6374,Z2658,Z2658⟩⟩,⟨⟨Z298,Z3876,Z7220,Z298⟩,⟨Z1108,Z4985,Z1108,Z1108⟩,⟨Z1974,Z5560,Z1974,Z1974⟩,⟨(R u57 Z2943 57),(R Z6725 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z493,(R Z4182 u84 84),(R Z7407 u44 44),Z493⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5108 u84 84),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2209,Z5687,Z2209,Z2209⟩,⟨Z3319,(R Z6812 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z695,Z4421,Z7605,Z695⟩,⟨(R u1 Z1663 1),(R Z5206 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2489,(R Z5962 u68 68),Z2489,Z2489⟩,⟨Z3519,Z6911,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z7111,(R u1 Z45 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4666,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1861,(R (R Z5374 u90 90) u106 106),Z1861,Z1861⟩,⟨(R u56 Z2679 56),Z6446,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4055,Z7265,(R u71 Z326 71)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R (R Z5017 u106 106) u117 117),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u71 Z2012 71),Z5592,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6745 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4239 u117 117),Z7463,(R u76 Z588 76)⟩,⟨Z1485,(R Z5131 u84 84),Z1485,Z1485⟩,⟨Z2321,Z5726,Z2321,Z2321⟩,⟨Z3357,(R (R (R Z6844 u28 28) u44 44) u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),(R Z4455 u117 117),(R Z7645 u28 28),(R u7 Z723 7)⟩,⟨Z1718,Z5245,Z1718,Z1718⟩,⟨(R u57 Z2512 57),Z6029,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z6954,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z160,Z3784,Z7161,Z160⟩,⟨(R Z966 u84 84),(R (R Z4911 u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1920 u117 117),(R Z5401 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6614 u44 44),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z4114,(R Z7289 u44 44),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z5043 u117 117),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2057,(R Z5620 u107 107),Z2057,Z2057⟩,⟨(R Z3120 u123 123),(R Z6766 u68 68),(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨Z632,(R Z4283 u90 90),(R Z7497 u44 44),Z632⟩,⟨Z1555,(R (R Z5152 u84 84) u106 106),Z1555,Z1555⟩,⟨(R u126 Z2384 126),(R Z5772 u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3422,(R (R Z6865 u44 44) u68 68),Z3422,Z3422⟩⟩,⟨⟨Z778,Z4495,(R Z7745 u28 28),Z778⟩,⟨Z1757,(R Z5277 u107 107),Z1757,Z1757⟩,⟨(R Z2582 u54 54),Z6102,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3620,(R Z6996 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,Z7039,(R u1 Z16 1)⟩,⟨Z804,(R Z4567 u106 106),(R Z7799 u44 44),Z804⟩,⟨(R Z1813 u107 107),(R Z5333 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2625,Z6269,Z2625,Z2625⟩⟩,⟨⟨Z270,Z3858,(R Z7198 u44 44),Z270⟩,⟨Z1070,(R Z4969 u106 106),Z1070,Z1070⟩,⟨Z1959,(R Z5538 u117 117),Z1959,Z1959⟩,⟨(R u56 (R u24 Z2885 24) 56),Z6702,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4162 u84 84),(R (R Z7358 u28 28) u44 44),(R u65 Z430 65)⟩,⟨(R u91 Z1368 91),(R (R Z5077 u84 84) u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2126 121),(R Z5665 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z6793 u68 68),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z680,(R Z4383 u106 106),(R Z7568 u28 28),Z680⟩,⟨(R u24 Z1614 24),(R (R Z5188 u84 84) u117 117),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2463,Z5826,Z2463,Z2463⟩,⟨Z3471,Z6893,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,Z7082,(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z4623,(R Z7837 u44 44),(R u65 Z856 65)⟩,⟨(R Z1839 u44 44),(R Z5355 u90 90),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2664 u123 123),Z6390,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u7 Z308 7),Z3881,(R Z7228 u28 28),(R u7 Z308 7)⟩,⟨Z1119,Z4991,Z1119,Z1119⟩,⟨(R u7 Z1981 7),Z5567,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z6729 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z519 u27 27),Z4198,Z7418,(R Z519 u27 27)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5115 u84 84),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2285,(R Z5694 u117 117),Z2285,Z2285⟩,⟨Z3324,(R Z6816 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z702,(R Z4430 u106 106),Z7610,Z702⟩,⟨(R u65 Z1689 65),(R Z5226 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2497,(R Z5978 u68 68),Z2497,Z2497⟩,⟨Z3531,Z6920,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,Z7138,(R u65 Z69 65)⟩,⟨(R Z915 u90 90),Z4685,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1869 u68 68),(R (R Z5380 u90 90) u106 106),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u56 Z2684 56),(R Z6541 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4071,Z7272,(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5023 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z5599 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z6750 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4259 u90 90),Z7468,(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1496 u125 125),(R Z5136 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2330,Z5741,Z2330,Z2330⟩,⟨Z3375,(R Z6848 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),(R Z4473 u106 106),Z7668,(R u71 Z739 71)⟩,⟨Z1729,Z5253,Z1729,Z1729⟩,⟨(R u57 Z2522 57),Z6039,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3594,Z6964,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3801,(R Z7167 u44 44),(R Z165 u12 12)⟩,⟨(R u24 Z976 24),(R Z4915 u84 84),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1924,(R (R Z5413 u90 90) u117 117),Z1924,Z1924⟩,⟨(R Z2741 u54 54),(R Z6638 u44 44),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4124 u84 84),(R Z7297 u28 28),(R u71 Z364 71)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R (R Z5057 u84 84) u90 90),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨Z2069,Z5626,Z2069,Z2069⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6773 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z644,(R Z4291 u90 90),(R Z7508 u44 44),Z644⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R Z5158 u84 84) u107 107),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2401,(R (R Z5784 u106 106) u117 117),Z2401,Z2401⟩,⟨Z3428,(R (R Z6870 u44 44) u68 68),Z3428,Z3428⟩⟩,⟨⟨(R Z783 u12 12),Z4506,(R (R Z7750 u28 28) u44 44),(R Z783 u12 12)⟩,⟨(R Z1762 u106 106),(R Z5283 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2589,Z6138,Z2589,Z2589⟩,⟨Z3641,Z7004,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3679,Z7048,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z4582 u106 106),(R Z7808 u44 44),(R u1 Z817 1)⟩,⟨(R Z1817 u107 107),(R Z5340 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2640,Z6294,Z2640,Z2640⟩⟩,⟨⟨Z290,Z3862,(R Z7205 u28 28),Z290⟩,⟨(R Z1075 u117 117),(R Z4975 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1963,(R Z5545 u106 106),Z1963,Z1963⟩,⟨(R u57 Z2935 57),(R Z6715 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z450,(R Z4167 u84 84),Z7377,Z450⟩,⟨(R u91 Z1375 91),(R (R Z5081 u84 84) u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5672 u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6800 u68 68),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z685,Z4399,(R Z7591 u28 28),Z685⟩,⟨Z1651,(R Z5197 u90 90),Z1651,Z1651⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5855,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3495,(R Z6897 u44 44),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z7092,(R u1 Z37 1)⟩,⟨Z875,Z4642,Z875,Z875⟩,⟨Z1846,(R (R Z5359 u90 90) u117 117),Z1846,Z1846⟩,⟨Z2668,(R Z6410 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z317 7),(R Z3935 u106 106),(R Z7249 u28 28),(R u7 Z317 7)⟩,⟨(R Z1125 u88 88),Z4996,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u7 Z1990 7),Z5575,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z6735 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4215 u106 106),Z7432,(R u76 Z573 76)⟩,⟨Z1461,(R Z5121 u84 84),Z1461,Z1461⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5703 u117 117),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3328,(R Z6823 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z707 7),Z4438,Z7616,(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z5231 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2501,(R Z5998 u68 68),Z2501,Z2501⟩,⟨Z3547,Z6933,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3764,Z7149,Z88⟩,⟨(R Z938 u27 27),Z4703,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1879,(R (R Z5385 u90 90) u107 107),Z1879,Z1879⟩,⟨Z2695,(R Z6551 u28 28),Z2695,Z2695⟩⟩,⟨⟨Z334,(R Z4083 u106 106),Z7276,Z334⟩,⟨(R u71 Z1169 71),Z5029,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z5610 u106 106),Z2030,Z2030⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6756 u68 68),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z615,(R Z4266 u90 90),Z7474,Z615⟩,⟨(R u126 Z1530 126),(R Z5142 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2339,(R (R Z5756 u106 106) u107 107),Z2339,Z2339⟩,⟨Z3384,(R Z6856 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),(R Z4478 u107 107),(R Z7678 u44 44),(R u71 Z746 71)⟩,⟨Z1734,Z5262,Z1734,Z1734⟩,⟨(R u121 Z2541 121),Z6051,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,Z6968,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3808,(R Z7178 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u24 Z983 24),(R Z4921 u90 90),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1937,Z5513,Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z6654,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4138 u84 84),Z7313,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5062 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z5641,Z2078,Z2078⟩,⟨(R u126 Z3202 126),(R Z6780 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z650,(R (R Z4299 u90 90) u117 117),(R Z7526 u28 28),Z650⟩,⟨(R u91 Z1585 91),(R (R Z5163 u84 84) u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2408,(R Z5794 u107 107),Z2408,Z2408⟩,⟨Z3445,(R Z6876 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z788,Z4528,(R Z7754 u28 28),Z788⟩,⟨Z1767,Z5290,Z1767,Z1767⟩,⟨Z2599,Z6166,Z2599,Z2599⟩,⟨Z3647,Z7016,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3658,Z7026,(R u1 Z6 1)⟩,⟨(R u76 Z796 76),(R (R Z4554 u106 106) u107 107),(R Z7761 u28 28),(R u76 Z796 76)⟩,⟨Z1787,Z5301,Z1787,Z1787⟩,⟨Z2610,Z6214,Z2610,Z2610⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,(R Z7184 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1038,Z4932,Z1038,Z1038⟩,⟨Z1951,Z5524,Z1951,Z1951⟩,⟨(R u56 Z2828 56),Z6682,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4150 u84 84) u106 106),(R Z7333 u28 28),(R u1 Z402 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5067 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2083,Z5655,Z2083,Z2083⟩,⟨(R u126 Z3207 126),(R Z6786 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z657,Z4370,Z7541,Z657⟩,⟨(R u91 Z1591 91),(R Z5173 u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u127 Z2430 127),(R Z5805 u107 107),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3452,Z6885,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,Z7061,(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z4595 u107 107),Z7818,(R u65 Z843 65)⟩,⟨Z1824,(R Z5346 u90 90),Z1824,Z1824⟩,⟨Z2649,Z6354,Z2649,Z2649⟩⟩,⟨⟨Z295,Z3873,Z7213,Z295⟩,⟨(R u24 Z1088 24),(R Z4982 u107 107),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z1971,(R Z5554 u107 107),Z1971,Z1971⟩,⟨(R u57 Z2940 57),(R (R Z6721 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4174 u84 84) u117 117),Z7402,(R u76 Z467 76)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5103 u84 84),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2204,Z5681,Z2204,Z2204⟩,⟨(R u126 Z3306 126),(R Z6809 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z691,Z4414,(R Z7596 u28 28),Z691⟩,⟨(R Z1657 u88 88),(R Z5202 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2486,(R Z5954 u68 68),Z2486,Z2486⟩,⟨Z3505,Z6904,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,(R Z7103 u44 44),(R u1 Z42 1)⟩,⟨Z887,(R Z4658 u117 117),Z887,Z887⟩,⟨Z1855,(R (R Z5369 u90 90) u117 117),Z1855,Z1855⟩,⟨Z2675,Z6430,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z322 71),(R Z4051 u84 84),(R Z7254 u28 28),(R u71 Z322 71)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5008 u117 117),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u7 Z1997 7),(R Z5589 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2965,(R Z6742 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z582 76),Z4230,Z7454,(R u76 Z582 76)⟩,⟨Z1476,(R (R Z5128 u84 84) u106 106),Z1476,Z1476⟩,⟨(R Z2318 u46 46),(R Z5715 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3352,(R (R Z6841 u28 28) u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),Z4450,(R Z7627 u44 44),(R u7 Z719 7)⟩,⟨Z1712,Z5239,Z1712,Z1712⟩,⟨Z2506,(R Z6018 u68 68),Z2506,Z2506⟩,⟨Z3566,Z6943,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,Z7156,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z954 91),(R Z4907 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1899,(R Z5395 u90 90),Z1899,Z1899⟩,⟨(R (R Z2715 u84 84) u120 120),Z6602,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4095,Z7286,(R u7 Z339 7)⟩,⟨(R u24 Z1183 24),(R Z5038 u117 117),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u56 Z2049 56),(R Z5617 u107 107),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3117,(R Z6761 u68 68),Z3117,Z3117⟩⟩,⟨⟨Z628,(R (R Z4276 u90 90) u106 106),(R Z7491 u28 28),Z628⟩,⟨(R u126 Z1546 126),(R (R Z5149 u84 84) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2347 u125 125),(R (R Z5764 u106 106) u117 117),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3412,(R Z6861 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z761,Z4490,(R Z7742 u28 28),Z761⟩,⟨Z1750,(R Z5270 u106 106),Z1750,Z1750⟩,⟨Z2560,Z6082,Z2560,Z2560⟩,⟨Z3616,(R Z6993 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3666,(R Z7031 u44 44),(R u1 Z13 1)⟩,⟨Z800,(R Z4562 u106 106),(R Z7792 u44 44),Z800⟩,⟨Z1791,(R (R Z5330 u90 90) u106 106),Z1791,Z1791⟩,⟨Z2619,Z6247,Z2619,Z2619⟩⟩,⟨⟨Z265,Z3839,Z7194,Z265⟩,⟨Z1049,(R Z4940 u90 90),Z1049,Z1049⟩,⟨Z1955,(R Z5528 u117 117),Z1955,Z1955⟩,⟨(R u127 Z2869 127),(R Z6694 u44 44),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4156 u84 84) u107 107),(R Z7354 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5074 u84 84) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2099 57),Z5661,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 Z3245 127),(R Z6790 u68 68),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4375,(R Z7557 u44 44),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z5181 u84 84),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R u127 Z2443 127),(R Z5819 u117 117),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3458,Z6889,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,Z7075,(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z4614 u107 107),(R Z7827 u44 44),(R u65 Z851 65)⟩,⟨Z1831,(R Z5352 u90 90),Z1831,Z1831⟩,⟨(R Z2660 u123 123),Z6382,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z304 7),Z3877,Z7222,(R u7 Z304 7)⟩,⟨Z1109,Z4986,Z1109,Z1109⟩,⟨Z1975,(R Z5562 u117 117),Z1975,Z1975⟩,⟨(R u57 Z2944 57),(R Z6726 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4184 u84 84),(R Z7413 u28 28),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5109 u84 84),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2210 u44 44),(R Z5689 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3320,(R Z6813 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z699,Z4422,Z7607,Z699⟩,⟨(R u1 Z1666 1),Z5222,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2490,(R Z5963 u68 68),Z2490,Z2490⟩,⟨Z3522,Z6912,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,Z7113,(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4667,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1866 u68 68),(R (R Z5376 u90 90) u106 106),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2680,(R Z6478 u44 44),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),Z4056,Z7267,(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5019 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z5593,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6746 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z591 76),Z4245,(R Z7464 u44 44),(R u76 Z591 76)⟩,⟨Z1487,(R Z5132 u84 84),Z1487,Z1487⟩,⟨Z2322,(R Z5728 u117 117),Z2322,Z2322⟩,⟨Z3359,(R (R Z6845 u28 28) u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),Z4462,(R (R Z7648 u28 28) u44 44),(R u7 Z725 7)⟩,⟨Z1723,(R Z5248 u106 106),Z1723,Z1723⟩,⟨(R u57 Z2515 57),Z6030,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,(R Z6955 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3789,(R Z7163 u44 44),(R Z162 u12 12)⟩,⟨(R u24 Z971 24),(R (R Z4912 u84 84) u107 107),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1921 u117 117),(R (R Z5404 u90 90) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2735,Z6622,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),Z4115,Z7290,(R u7 Z343 7)⟩,⟨(R u24 Z1193 24),Z5045,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2058,(R (R Z5621 u107 107) u117 117),Z2058,Z2058⟩,⟨(R Z3121 u123 123),(R (R Z6769 u28 28) u68 68),(R Z3121 u123 123),(R Z3121 u123 123)⟩⟩,⟨⟨Z635,(R Z4284 u90 90),Z7498,Z635⟩,⟨Z1556,(R (R (R Z5153 u84 84) u106 106) u117 117),Z1556,Z1556⟩,⟨(R u126 Z2388 126),(R (R Z5775 u106 106) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R Z6866 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R Z779 u12 12),Z4496,(R Z7746 u28 28),(R Z779 u12 12)⟩,⟨(R Z1759 u106 106),(R Z5278 u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2584,Z6110,Z2584,Z2584⟩,⟨Z3632,(R Z6998 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3674,Z7040,(R u1 Z17 1)⟩,⟨Z808,(R Z4571 u106 106),Z7801,Z808⟩,⟨Z1814,(R Z5334 u90 90),Z1814,Z1814⟩,⟨Z2632,Z6271,Z2632,Z2632⟩⟩,⟨⟨Z287,Z3859,Z7199,Z287⟩,⟨(R Z1072 u117 117),(R Z4970 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1960,Z5540,Z1960,Z1960⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6710,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4163 u84 84),(R Z7359 u28 28),(R u65 Z431 65)⟩,⟨(R u91 Z1369 91),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2128 121),(R Z5666 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z6794 u68 68),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z681,(R Z4387 u107 107),(R Z7588 u28 28),Z681⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5194 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5833 u117 117),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3472,Z6894,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7088,(R u65 Z34 65)⟩,⟨Z859,Z4627,(R Z7843 u44 44),Z859⟩,⟨(R Z1843 u44 44),(R Z5356 u90 90),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2665 u123 123),Z6394,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3903 u84 84),Z7231,(R u7 Z314 7)⟩,⟨Z1121,(R Z4993 u107 107),Z1121,Z1121⟩,⟨(R u7 Z1984 7),(R Z5568 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2948 57),(R Z6731 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4206,(R Z7419 u44 44),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u76 Z1439 76),(R (R Z5117 u84 84) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2286 76),Z5696,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3325,(R Z6817 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z703,(R Z4431 u106 106),Z7612,Z703⟩,⟨(R u65 Z1692 65),Z5227,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,(R Z5982 u68 68),Z2498,Z2498⟩,⟨Z3534,(R Z6922 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7145,(R u65 Z70 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4687,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1870 u68 68),(R (R Z5382 u90 90) u107 107),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u56 Z2685 56),(R Z6542 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4074,Z7273,(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5024 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z5606,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),(R Z6751 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4262 u90 90),Z7469,(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1497 u125 125),(R (R Z5138 u84 84) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2332,(R Z5748 u117 117),Z2332,Z2332⟩,⟨Z3376,(R Z6850 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z740 71),(R Z4474 u106 106),(R Z7669 u44 44),(R u71 Z740 71)⟩,⟨Z1730,(R Z5254 u117 117),Z1730,Z1730⟩,⟨(R u57 Z2524 57),Z6046,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3595,Z6965,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3803,(R Z7168 u44 44),(R Z166 u12 12)⟩,⟨(R u24 Z977 24),(R Z4916 u84 84),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1925,Z5509,Z1925,Z1925⟩,⟨(R Z2743 u54 54),(R Z6639 u44 44),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4127 u84 84) u90 90),Z7298,(R u71 Z369 71)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R Z5059 u84 84),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨Z2071,(R Z5628 u117 117),Z2071,Z2071⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z6774 u68 68),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z646,(R Z4292 u90 90),(R Z7523 u28 28),Z646⟩,⟨(R u91 Z1580 91),(R (R Z5159 u84 84) u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2402,(R Z5789 u107 107),Z2402,Z2402⟩,⟨Z3430,(R Z6871 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R Z784 u12 12),Z4508,(R Z7751 u28 28),(R Z784 u12 12)⟩,⟨(R Z1763 u106 106),Z5285,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2590,Z6142,Z2590,Z2590⟩,⟨Z3642,Z7009,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R Z7049 u44 44),(R u65 Z21 65)⟩,⟨(R u1 Z819 1),(R Z4583 u106 106),Z7809,(R u1 Z819 1)⟩,⟨Z1818,(R (R Z5342 u90 90) u106 106),Z1818,Z1818⟩,⟨Z2642,Z6321,Z2642,Z2642⟩⟩,⟨⟨Z291,Z3863,Z7208,Z291⟩,⟨Z1076,Z4977,Z1076,Z1076⟩,⟨Z1965,(R Z5546 u106 106),Z1965,Z1965⟩,⟨(R u57 Z2936 57),(R Z6716 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z459,(R Z4168 u84 84),Z7378,Z459⟩,⟨(R u91 Z1378 91),(R (R Z5082 u84 84) u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5673 u107 107),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z6802 u44 44) u68 68),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z686,Z4403,(R Z7592 u28 28),Z686⟩,⟨(R Z1653 u88 88),(R (R Z5198 u90 90) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2481,(R Z5858 u117 117),Z2481,Z2481⟩,⟨Z3498,Z6898,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R Z7097 u28 28),(R u1 Z38 1)⟩,⟨Z877,Z4643,Z877,Z877⟩,⟨Z1847,(R Z5361 u90 90),Z1847,Z1847⟩,⟨Z2670,(R Z6411 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z318 71),(R Z3939 u107 107),(R Z7250 u28 28),(R u71 Z318 71)⟩,⟨(R Z1126 u88 88),(R Z4998 u117 117),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u7 Z1992 7),Z5579,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4218 u107 107),(R Z7445 u28 28),(R u76 Z575 76)⟩,⟨(R Z1469 u30 30),(R Z5122 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2295,(R (R Z5708 u106 106) u107 107),Z2295,Z2295⟩,⟨Z3333,(R Z6824 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z710 7),Z4442,Z7618,(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z5233,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2502,(R Z6002 u68 68),Z2502,Z2502⟩,⟨Z3548,(R Z6936 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3773,Z7152,(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,(R Z4715 u117 117),Z940,Z940⟩,⟨Z1893,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1893,Z1893⟩,⟨Z2700,(R (R Z6554 u28 28) u44 44),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z335 7),(R Z4086 u107 107),Z7278,(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z5030,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2038 56),(R Z5611 u106 106),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6757 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z618,(R Z4267 u90 90),(R Z7479 u44 44),Z618⟩,⟨(R u126 Z1535 126),(R Z5143 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u125 125),(R (R (R Z5757 u106 106) u107 107) u117 117),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3385,(R Z6857 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),Z4482,(R Z7733 u28 28),(R u71 Z748 71)⟩,⟨Z1735,(R Z5264 u117 117),Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z6054,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,Z6969,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,Z7179,(R u7 (R u1 Z206 1) 7)⟩,⟨Z986,Z4925,Z986,Z986⟩,⟨(R (R Z1945 u46 46) u54 54),Z5514,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),(R Z6658 u44 44),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4142 u84 84),(R Z7322 u28 28),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R (R Z5063 u84 84) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u120 120),Z5645,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3203 126),(R Z6781 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z651,(R (R Z4300 u90 90) u117 117),(R Z7529 u28 28),Z651⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z5165 u84 84),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2423,(R Z5797 u107 107),Z2423,Z2423⟩,⟨Z3446,(R Z6877 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z790 76),Z4530,(R (R Z7755 u28 28) u44 44),(R u76 Z790 76)⟩,⟨Z1768,Z5292,Z1768,Z1768⟩,⟨Z2602,Z6174,Z2602,Z2602⟩,⟨Z3649,Z7017,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,Z7028,(R u1 Z7 1)⟩,⟨(R u76 Z797 76),(R (R Z4555 u106 106) u107 107),(R (R Z7763 u28 28) u44 44),(R u76 Z797 76)⟩,⟨Z1788,(R Z5303 u117 117),Z1788,Z1788⟩,⟨Z2611,(R Z6218 u44 44),Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,Z7188,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,(R Z4933 u117 117),Z1041,Z1041⟩,⟨Z1952,Z5525,Z1952,Z1952⟩,⟨(R u56 Z2832 56),Z6686,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4151 u84 84) u106 106),Z7336,(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5068 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z5656,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3208 126),(R Z6787 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z663,Z4371,Z7547,Z663⟩,⟨(R u127 (R u91 Z1592 91) 127),(R (R Z5174 u84 84) u117 117),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R u127 Z2435 127),(R (R Z5807 u107 107) u117 117),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3454,Z6886,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,Z7063,(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z4603 u107 107),(R Z7819 u44 44),(R u65 Z845 65)⟩,⟨Z1825,(R Z5347 u90 90),Z1825,Z1825⟩,⟨Z2651,(R Z6363 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z296,Z3874,(R Z7217 u28 28),Z296⟩,⟨(R (R Z1101 u30 30) u54 54),Z4983,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1972,(R Z5557 u107 107),Z1972,Z1972⟩,⟨(R u57 Z2941 57),(R Z6723 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4175 u84 84) u117 117),Z7404,(R u76 Z477 76)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5105 u84 84) u106 106),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2206,(R Z5683 u117 117),Z2206,Z2206⟩,⟨Z3317,(R Z6810 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z692,Z4415,Z7598,Z692⟩,⟨(R Z1658 u88 88),(R Z5203 u90 90),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2487,(R Z5958 u68 68),Z2487,Z2487⟩,⟨Z3506,Z6909,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3752,Z7104,(R u1 Z43 1)⟩,⟨Z897,(R Z4659 u117 117),Z897,Z897⟩,⟨Z1856,(R Z5371 u90 90),Z1856,Z1856⟩,⟨(R u56 Z2677 56),(R Z6434 u44 44),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4052 u84 84),(R Z7255 u28 28),(R u71 Z324 71)⟩,⟨(R u24 (R u7 Z1135 7) 24),Z5010,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u71 Z2007 71),Z5590,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6743 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z584 76),Z4231,Z7459,(R u76 Z584 76)⟩,⟨Z1481,(R (R Z5129 u84 84) u107 107),Z1481,Z1481⟩,⟨(R Z2319 u46 46),(R Z5723 u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3353,(R (R Z6842 u28 28) u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),Z4451,(R Z7628 u44 44),(R u7 Z720 7)⟩,⟨Z1714,Z5241,Z1714,Z1714⟩,⟨Z2507,(R Z6022 u68 68),Z2507,Z2507⟩,⟨Z3568,Z6946,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,Z7158,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z958 91),(R Z4908 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1902,(R Z5397 u90 90),Z1902,Z1902⟩,⟨(R Z2716 u84 84),Z6610,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z4103,(R Z7287 u44 44),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u24 Z1187 24),Z5040,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u56 Z2050 56),(R Z5618 u107 107),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3118 u123 123),(R Z6762 u68 68),(R Z3118 u123 123),(R Z3118 u123 123)⟩⟩,⟨⟨Z629,(R (R Z4278 u90 90) u107 107),Z7494,Z629⟩,⟨(R Z1547 u90 90),(R (R Z5150 u84 84) u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2377 126),(R Z5766 u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R Z6863 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z773,Z4491,(R Z7743 u28 28),Z773⟩,⟨Z1751,(R (R Z5273 u106 106) u117 117),Z1751,Z1751⟩,⟨Z2576,Z6094,Z2576,Z2576⟩,⟨Z3618,(R Z6994 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R Z7032 u44 44),(R u1 Z14 1)⟩,⟨(R u76 Z802 76),(R Z4564 u106 106),Z7797,(R u76 Z802 76)⟩,⟨Z1797,(R (R Z5331 u90 90) u107 107),Z1797,Z1797⟩,⟨Z2620,(R Z6254 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z268,Z3840,Z7195,Z268⟩,⟨Z1051,(R Z4946 u90 90),Z1051,Z1051⟩,⟨Z1956,Z5530,Z1956,Z1956⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6695 u44 44),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4158 u84 84),(R Z7355 u28 28),(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),(R (R Z5075 u84 84) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2100 57),(R (R Z5663 u106 106) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 Z3247 127),(R Z6791 u68 68),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4379,Z7559,(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 (R u91 Z1598 91) 127),(R (R Z5183 u84 84) u117 117),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R Z2449 u107 107),Z5821,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3469,(R Z6891 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,Z7077,(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z4615 u107 107),(R Z7828 u44 44),(R u65 Z853 65)⟩,⟨Z1834,(R (R Z5353 u90 90) u106 106),Z1834,Z1834⟩,⟨(R Z2661 u123 123),(R Z6386 u44 44),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 Z305 7),Z3878,(R Z7223 u44 44),(R u7 Z305 7)⟩,⟨Z1110,(R Z4987 u117 117),Z1110,Z1110⟩,⟨Z1976,Z5564,Z1976,Z1976⟩,⟨(R u57 Z2945 57),(R (R Z6727 u44 44) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4190 u90 90),Z7415,(R Z515 u12 12)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R Z5111 u84 84) u117 117),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R Z2212 u44 44),Z5691,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3321,(R (R Z6814 u44 44) u68 68),Z3321,Z3321⟩⟩,⟨⟨Z700,Z4423,(R Z7608 u44 44),Z700⟩,⟨(R u1 Z1669 1),Z5223,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2491,(R Z5970 u68 68),Z2491,Z2491⟩,⟨Z3524,(R Z6913 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R Z7130 u28 28),(R u65 Z67 65)⟩,⟨(R Z913 u84 84),Z4675,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1867 u68 68),(R (R Z5377 u90 90) u106 106),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2681,Z6486,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z328 71),(R Z4059 u90 90),(R Z7268 u44 44),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5021 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z5594 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6748 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4247,Z7465,(R u76 (R Z593 u68 68) 76)⟩,⟨Z1490,(R Z5133 u84 84),Z1490,Z1490⟩,⟨Z2323,Z5730,Z2323,Z2323⟩,⟨Z3372,(R (R Z6846 u28 28) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),Z4463,(R Z7650 u28 28),(R u71 Z733 71)⟩,⟨Z1724,(R Z5249 u107 107),Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6031,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,(R Z6961 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3791,Z7164,(R Z163 u12 12)⟩,⟨Z973,(R Z4913 u84 84),Z973,Z973⟩,⟨(R Z1922 u117 117),(R Z5406 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2738,Z6626,Z2738,Z2738⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z4122 u84 84),Z7292,(R u24 (R u7 Z344 7) 24)⟩,⟨(R u56 (R u24 Z1195 24) 56),Z5049,(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨Z2061,(R Z5623 u107 107),Z2061,Z2061⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6771 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z637,(R Z4286 u90 90),(R Z7502 u28 28),Z637⟩,⟨(R Z1574 u27 27),(R (R Z5155 u84 84) u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2390 126),(R Z5777 u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R Z6867 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R Z780 u12 12),(R Z4498 u117 117),(R Z7748 u28 28),(R Z780 u12 12)⟩,⟨(R Z1760 u106 106),(R Z5280 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2585 u54 54),Z6118,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3633,(R Z6999 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,Z7045,(R u1 Z18 1)⟩,⟨Z811,(R (R Z4575 u106 106) u117 117),Z7803,Z811⟩,⟨(R Z1815 u107 107),(R (R Z5336 u90 90) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2634,Z6275,Z2634,Z2634⟩⟩,⟨⟨Z288,Z3860,Z7200,Z288⟩,⟨(R Z1073 u117 117),Z4972,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1961,(R (R Z5542 u106 106) u107 107),Z1961,Z1961⟩,⟨(R u56 (R u24 Z2897 24) 56),(R Z6713 u68 68),(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩⟩,⟨⟨Z440,(R Z4165 u84 84),Z7370,Z440⟩,⟨(R u91 Z1372 91),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5668 u106 106) u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R (R Z6796 u28 28) u68 68),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z683,Z4391,(R Z7589 u28 28),Z683⟩,⟨Z1638,(R Z5195 u90 90),Z1638,Z1638⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5841,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3488,Z6895,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7090,Z35⟩,⟨Z864,Z4631,(R Z7844 u44 44),Z864⟩,⟨(R Z1844 u44 44),(R Z5357 u90 90),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2666,Z6398,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z315 7),Z3923,Z7233,(R u7 Z315 7)⟩,⟨(R Z1123 u88 88),Z4994,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u7 Z1986 7),Z5570,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R Z6733 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4211,Z7421,(R u91 (R u76 Z525 76) 91)⟩,⟨Z1447,(R (R Z5118 u84 84) u107 107),Z1447,Z1447⟩,⟨(R u76 Z2287 76),(R Z5698 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3326,(R (R Z6819 u28 28) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z704,(R Z4434 u107 107),Z7613,Z704⟩,⟨(R u65 Z1694 65),Z5228,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2499,(R (R Z5990 u28 28) u68 68),Z2499,Z2499⟩,⟨Z3545,Z6925,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,Z7147,(R u65 Z71 65)⟩,⟨Z917,Z4688,Z917,Z917⟩,⟨Z1871,(R (R Z5383 u90 90) u107 107),Z1871,Z1871⟩,⟨Z2690,(R Z6549 u28 28),Z2690,Z2690⟩⟩,⟨⟨(R u71 Z332 71),Z4078,(R Z7274 u44 44),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R (R Z5025 u107 107) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R (R Z5608 u106 106) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),(R Z6752 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,(R Z4263 u90 90),(R Z7470 u44 44),Z599⟩,⟨(R Z1498 u125 125),(R Z5140 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2334,(R (R Z5754 u106 106) u107 107),Z2334,Z2334⟩,⟨Z3380,(R Z6851 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z742 71),(R Z4475 u106 106),(R Z7674 u44 44),(R u71 Z742 71)⟩,⟨Z1731,Z5256,Z1731,Z1731⟩,⟨Z2530,Z6049,Z2530,Z2530⟩,⟨Z3596,Z6966,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z194,Z3805,Z7170,Z194⟩,⟨Z980,(R (R Z4917 u84 84) u117 117),Z980,Z980⟩,⟨Z1928,(R Z5511 u106 106),Z1928,Z1928⟩,⟨(R Z2744 u54 54),Z6646,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R Z4128 u84 84) u90 90),Z7300,(R (R Z386 u68 68) u88 88)⟩,⟨(R u24 Z1203 24),(R Z5060 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2074,Z5630,Z2074,Z2074⟩,⟨(R u126 Z3200 126),(R (R Z6775 u44 44) u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z647,(R Z4295 u90 90),(R Z7524 u28 28),Z647⟩,⟨Z1581,(R (R Z5160 u84 84) u107 107),Z1581,Z1581⟩,⟨Z2403,(R Z5790 u107 107),Z2403,Z2403⟩,⟨Z3441,(R (R Z6874 u44 44) u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z785 76),(R Z4514 u106 106),(R Z7752 u28 28),(R u76 Z785 76)⟩,⟨(R Z1764 u106 106),Z5286,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2596,(R Z6155 u44 44),Z2596,Z2596⟩,⟨Z3644,Z7011,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,Z7050,(R u65 Z22 65)⟩,⟨(R u1 Z821 1),(R Z4590 u107 107),Z7810,(R u1 Z821 1)⟩,⟨Z1819,(R (R Z5343 u90 90) u107 107),Z1819,Z1819⟩,⟨Z2643,Z6323,Z2643,Z2643⟩⟩,⟨⟨Z292,Z3864,Z7210,Z292⟩,⟨(R u24 Z1077 24),Z4979,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1966,(R (R Z5547 u106 106) u117 117),Z1966,Z1966⟩,⟨(R u57 Z2937 57),(R Z6717 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z460,(R Z4170 u84 84),(R Z7379 u44 44),Z460⟩,⟨(R u91 Z1379 91),(R (R Z5083 u84 84) u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2161 u46 46),(R Z5674 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6803 u68 68),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z687,(R Z4406 u117 117),(R (R Z7593 u28 28) u44 44),Z687⟩,⟨(R Z1654 u88 88),(R (R Z5199 u90 90) u107 107),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2482,Z5883,Z2482,Z2482⟩,⟨Z3500,Z6899,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,Z7099,(R u1 Z39 1)⟩,⟨Z879,Z4650,Z879,Z879⟩,⟨Z1849,(R (R Z5363 u90 90) u106 106),Z1849,Z1849⟩,⟨(R u56 Z2671 56),Z6418,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z319 71),Z3947,(R Z7251 u28 28),(R u71 Z319 71)⟩,⟨Z1127,Z5000,Z1127,Z1127⟩,⟨(R u7 Z1993 7),(R Z5582 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z6739 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4220 u107 107),(R Z7446 u28 28),(R u76 Z576 76)⟩,⟨(R Z1470 u30 30),(R (R Z5123 u84 84) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2306,(R Z5710 u106 106),Z2306,Z2306⟩,⟨Z3335,(R (R Z6825 u44 44) u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z713 7),Z4443,(R Z7623 u44 44),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z5235,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2503,(R Z6006 u68 68),Z2503,Z2503⟩,⟨Z3550,Z6939,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,Z7153,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u27 27),(R Z4716 u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1894,(R (R Z5388 u90 90) u107 107),Z1894,Z1894⟩,⟨Z2706,(R Z6562 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z336 7),(R Z4088 u107 107),(R Z7283 u44 44),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z5031,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2042 56),(R Z5612 u106 106),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6758 u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z620,(R Z4271 u90 90),Z7481,Z620⟩,⟨(R u126 Z1536 126),(R (R Z5144 u84 84) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2344 u125 125),(R (R Z5759 u106 106) u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3386,(R Z6858 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),Z4483,(R Z7734 u28 28),(R u71 Z749 71)⟩,⟨Z1739,Z5266,Z1739,Z1739⟩,⟨(R u121 Z2547 121),(R Z6062 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R Z6972 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3826,Z7180,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u24 Z989 24),(R Z4928 u107 107),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5517 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6659 u44 44),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4144 u84 84),Z7325,(R u1 Z395 1)⟩,⟨(R u57 Z1245 57),(R (R Z5064 u84 84) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2080 u120 120),(R Z5648 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3204 126),(R (R Z6783 u28 28) u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z652,(R Z4306 u90 90),(R Z7530 u28 28),Z652⟩,⟨(R u127 Z1588 127),(R Z5166 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2425 u63 63),(R (R Z5798 u107 107) u117 117),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3447,(R (R Z6878 u44 44) u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z791 76),Z4531,(R Z7757 u28 28),(R u76 Z791 76)⟩,⟨Z1770,Z5293,Z1770,Z1770⟩,⟨Z2605,Z6182,Z2605,Z2605⟩,⟨Z3651,(R Z7018 u44 44),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37413 ok37413)
