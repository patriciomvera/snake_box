import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s26308 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900825487650652224) (lf 155653) (lf 155653)) (node (lf 24741763391493) (lf 15033172020) (lf 24741763391493) (lf 24741763391493)) (node (lf 57730333745223) (lf 999900281473581064) (lf 57730333745223) (lf 57730333745223)) (node (lf 2039929) (lf 8560145025396877279270) (lf 2039929) (lf 2039929))) (node (node (lf 1663115) (lf 7527091322972686172188) (lf 1663115) (lf 1663115)) (node (lf 11068532857727317475340) (lf 126456320278586) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322158224) (lf 999913475881549836) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3227927) (lf 8781541996272953114686) (lf 3227927) (lf 3227927))) (node (node (lf 10182836931262867980292) (lf 1035927976698888232) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 125359358771296) (lf 30239992635415) (lf 30239992635415)) (node (lf 1859683) (lf 828759098526138390) (lf 1859683) (lf 1859683)) (lf 3457353)) (node (node (lf 103914386186389) (lf 102266124582956) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 8781316786604770230280) (lf 1581121) (lf 1581121)) (node (lf 1117020816129425608) (lf 891813892027105312) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 85770967089180))) (node (node (node (lf 1335431) (lf 125353386082390) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 864791191127326774) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668971721) (lf 999913475613114376) (lf 128107668971721) (lf 128107668971721)) (node (lf 1007723) (lf 114361558712362) (lf 1007723) (lf 1007723))) (node (node (lf 385041) (lf 8265042150715703230492) (lf 385041) (lf 385041)) (node (lf 8707655931444491223180) (lf 123158187999296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12691900407449987498056) (lf 936838892378947604) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195173) (lf 1044953874765250648) (lf 3195173) (lf 3195173))) (node (node (lf 10805764245) (lf 1026930672914726952) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651925158) (lf 891787501265010696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638241507) (lf 8560145016600784257046) (lf 15638241507) (lf 15638241507)) (lf 3408225)) (node (node (lf 6375596055) (lf 9150503889449974857772) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695665) (lf 6493947543058389352456) (lf 141300197695665) (lf 141300197695665)) (node (lf 892973) (lf 828753601907441700) (lf 892973) (lf 892973)) (lf 100064618266664))) (node (node (node (lf 10000343173) (lf 15435874315) (lf 10000343173) (lf 10000343173)) (node (lf 126456052375686) (lf 100062672371766) (lf 126456052375686) (lf 126456052375686)) (node (lf 15906480331) (lf 7969669056758351577100) (lf 15906480331) (lf 15906480331)) (node (lf 3195139) (lf 936857585955946544) (lf 3195139) (lf 3195139))) (node (node (lf 1187857) (lf 9150611967044938924060) (lf 1187857) (lf 1187857)) (node (lf 35737416622121) (lf 123158724870216) (lf 35737416622121) (lf 35737416622121)) (node (lf 1818826) (lf 1044949472692207636) (lf 1818826) (lf 1818826)) (lf 3178801)) (node (node (lf 14564139145) (lf 1035953265466703912) (lf 14564139145) (lf 14564139145)) (node (lf 105016045559963) (lf 1071953476190060592) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108608413863) (lf 7305658335394219212826) (lf 128108608413863) (lf 128108608413863)) (lf 3457387)) (node (node (lf 10625612834976808796176) (lf 11543593004) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1646787) (lf 6272631650169745866760) (lf 1646787) (lf 1646787)) (node (lf 16040902862) (lf 972878685588357156) (lf 16040902862) (lf 16040902862)) (lf 94561490010123))) (node (node (node (lf 1368199) (lf 6715389547731715719196) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 8486403096093294919738) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 7969741114352389636108) (lf 14966989007) (lf 14966989007)) (node (lf 3195149) (lf 999907981276201030) (lf 3195149) (lf 3195149))) (node (node (lf 14027202705) (lf 11543085096) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 9150611993433217990732) (lf 1466419) (lf 1466419)) (node (lf 1585320401457348640) (lf 6125057705276382412822) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3350935)) (node (node (lf 12550627475) (lf 1035922479140732972) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 7305541231908302716936) (lf 1564735) (lf 1564735)) (node (lf 7047274537) (lf 828752502127362080) (lf 7047274537) (lf 7047274537)) (lf 3539321)) (node (node (lf 2885984291) (lf 109956934729780) (lf 2885984291) (lf 2885984291)) (node (lf 47833655337027) (lf 828755799051681800) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023603) (lf 936845490656772134) (lf 2023603) (lf 2023603)) (lf 126452897726516)))) (node (node (node (node (lf 286731) (lf 105560230330375) (lf 286731) (lf 286731)) (node (lf 55528088969221) (lf 15301640244) (lf 55528088969221) (lf 55528088969221)) (node (lf 1477237858288345158) (lf 936853185225015304) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 1693419988130267224) (lf 8191246172719034187814) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 81000833945388945089052676) (lf 100066027552796) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 900825484362317888) (lf 97318390292621) (lf 97318390292621)) (node (lf 1769620) (lf 8781695091172493295628) (lf 1769620) (lf 1769620)) (node (lf 3162395) (lf 8191327250706466537534) (lf 3162395) (lf 3162395))) (node (node (lf 1286293) (lf 918836583665713192) (lf 1286293) (lf 1286293)) (node (lf 11437512784544503578646) (lf 1035953265735155812) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181492323) (lf 7969786155846221561878) (lf 7181492323) (lf 7181492323)) (lf 3260747)) (node (node (lf 846764701413228692) (lf 8412580083304722071596) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926222913568) (lf 6124994647185017716744) (lf 175926222913568) (lf 175926222913568)) (node (lf 136355080093896) (lf 1044936279357980704) (lf 136355080093896) (lf 136355080093896)) (lf 1026906486007955484))) (node (node (node (lf 1597579) (lf 704523) (lf 1597579) (lf 1597579)) (node (lf 30239321546787) (lf 8265042165009354391606) (lf 30239321546787) (lf 30239321546787)) (node (lf 1663051) (lf 8560262102494514708488) (lf 1663051) (lf 1663051)) (node (lf 893021) (lf 8560262121186212380714) (lf 893021) (lf 893021))) (node (node (lf 647215) (lf 109961632350236) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 12885770304) (lf 3288719403) (lf 3288719403)) (node (lf 1549304248956297288) (lf 7453277320681902964756) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3211559) (lf 8781695132953935151192) (lf 3211559) (lf 3211559))) (node (node (lf 12416458903) (lf 13422362664) (lf 12416458903) (lf 12416458903)) (node (lf 9076653868811560468630) (lf 693636813839089686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906676901) (lf 8560181045397803286550) (lf 15906676901) (lf 15906676901)) (lf 3539297)) (node (node (lf 10671579287) (lf 1116987273641639980) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595545776) (lf 7453178234893030866952) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676941) (lf 8560036937906308562980) (lf 15906676941) (lf 15906676941)) (lf 109960223064104))) (node (node (node (lf 11074117765) (lf 16643981323) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 1008906379203444790) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323533) (lf 7305631306099873546252) (lf 130306155323533) (lf 130306155323533)) (node (lf 3285391) (lf 8781541988576371720240) (lf 3285391) (lf 3285391))) (node (node (lf 2214731785) (lf 136349911810076) (lf 2214731785) (lf 2214731785)) (node (lf 3288703017) (lf 126457259802696) (lf 3288703017) (lf 3288703017)) (node (lf 6510321741) (lf 5903651740395191353366) (lf 6510321741) (lf 6510321741)) (lf 3391797)) (node (node (lf 972878684649324680) (lf 126450951569448) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 102816351084699) (lf 114362497851462) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076870068535266394278) (lf 855785094605422618) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441009)) (node (node (lf 106113677910173) (lf 918834384642424884) (lf 106113677910173) (lf 106113677910173)) (node (lf 1876163) (lf 7453223270889304653832) (lf 1876163) (lf 1876163)) (node (lf 1657385143260479536) (lf 7969885242734605287460) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 94567060389932))) (node (node (node (lf 9740061023700435124228) (lf 774704904928591900) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102266125508746) (lf 8412634134196832010298) (lf 102266125508746) (lf 102266125508746)) (node (lf 14966972615) (lf 828759097855049740) (lf 14966972615) (lf 14966972615)) (node (lf 3162383) (lf 118761215950936) (lf 3162383) (lf 3162383))) (node (node (lf 1812111379) (lf 112155286732840) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 13691076684) (lf 3959873587) (lf 3959873587)) (node (lf 141302345490649) (lf 936838892513165334) (lf 141302345490649) (lf 141302345490649)) (lf 3473729)) (node (node (lf 18143888236557) (lf 7379517379178834346028) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148511) (lf 8559919828922833928200) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258185) (lf 828753601639006240) (lf 7047258185) (lf 7047258185)) (lf 3391869)) (node (node (lf 11476967587) (lf 13422362676) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 7010555456314998652936) (lf 56630687899719) (lf 56630687899719)) (node (lf 958565) (lf 855785095410728998) (lf 958565) (lf 958565)) (lf 1138740)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109960223178824) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 7527109351664846848054) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 936857583271591944) (lf 15638012103) (lf 15638012103)) (node (lf 141303956185273) (lf 999913477626380326) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 95118293049477) (lf 8412553052910864777244) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511141) (lf 918839884214009920) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232641372183) (lf 6493929535256949604372) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375389) (lf 972891882009591878) (lf 3375389) (lf 3375389))) (node (node (lf 10256632915856606773254) (lf 1008911876090232872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091735) (lf 15301689444) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007363) (lf 891813891356016662) (lf 15504007363) (lf 15504007363)) (lf 3359063)) (node (node (lf 1302559) (lf 105564659515436) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 7305586267904576503816) (lf 141300197744825) (lf 141300197744825)) (node (lf 109412288167125515646877738) (lf 7969885240535582031904) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 10470088732))) (node (node (node (lf 7158066364012550996100) (lf 15033524320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 918834385313693750) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893214411) (lf 6124985642184786214924) (lf 13893214411) (lf 13893214411)) (node (lf 1941693) (lf 114361558761520) (lf 1941693) (lf 1941693))) (node (node (lf 1302673) (lf 112160655638556) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 8486421118188385828936) (lf 3154468903) (lf 3154468903)) (node (lf 16711885001) (lf 972878684514615316) (lf 16711885001) (lf 16711885001)) (lf 3162411)) (node (node (lf 14564139159) (lf 123151745466408) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 1044925281758674980) (lf 16711688377) (lf 16711688377)) (node (lf 61029942616103) (lf 1044949472826425366) (lf 61029942616103) (lf 61029942616103)) (lf 3457381)) (node (node (lf 14966579351) (lf 1008900881645305900) (lf 14966579351) (lf 14966579351)) (node (lf 9445602263833815416992) (lf 6051252706886319079432) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1957999) (lf 7305703376888051138596) (lf 1957999) (lf 1957999)) (lf 123154362794024))) (node (node (node (lf 1351813) (lf 819740897712603164) (lf 1351813) (lf 1351813)) (node (lf 57727649128485) (lf 126456051843126) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302214727) (lf 936838891842076684) (lf 5302214727) (lf 5302214727)) (node (lf 3547567) (lf 8191327243009885143088) (lf 3547567) (lf 3547567))) (node (node (lf 10805715085) (lf 900814488306286632) (lf 10805715085) (lf 10805715085)) (node (lf 4362477585) (lf 1026932871938097228) (lf 4362477585) (lf 4362477585)) (node (lf 1826911) (lf 7010456384819777716246) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 85231410240267290920763402) (lf 16643981352) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 846779546229620890) (lf 5534653800828964536328) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9076870067985174806694) (lf 7305766421785276301338) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359091)) (node (node (lf 15100813469) (lf 12214255668) (lf 15100813469) (lf 15100813469)) (node (lf 1646725) (lf 6272640657369000624136) (lf 1646725) (lf 1646725)) (node (lf 974947) (lf 1044949473765949476) (lf 974947) (lf 974947)) (lf 11543830572))) (node (node (node (lf 900799099506311300) (lf 900805692213329948) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131685) (lf 1026922976333447226) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573321) (lf 855785093665898508) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293455) (lf 999917876880851032) (lf 3293455) (lf 3293455))) (node (node (lf 12013707411) (lf 136347495333928) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 15033172054) (lf 12550824099) (lf 12550824099)) (node (lf 141302345490593) (lf 7010510428015306260502) (lf 141302345490593) (lf 141302345490593)) (lf 3162439)) (node (node (lf 18143888187405) (lf 8486322023603420708908) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405495) (lf 6493920521460625080328) (lf 106115691405495) (lf 106115691405495)) (node (lf 8121032777) (lf 8560036935707285307424) (lf 8121032777) (lf 8121032777)) (lf 3506557)) (node (node (lf 12013854883) (lf 112157300195380) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 7969786148149640167432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147479) (lf 972878685722574886) (lf 8121147479) (lf 8121147479)) (lf 100064618528822)))) (node (node (node (node (lf 1335429) (lf 1035940073541779532) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 9150422830154240180278) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564335817) (lf 936859782294880264) (lf 14564335817) (lf 14564335817)) (node (lf 1153058410315186360) (lf 828759099868315690) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7527046280383705464964) (lf 8412580074508629049372) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 105560230510656) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348809) (lf 8559964871516177481748) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211553) (lf 8781695123058330501190) (lf 3211553) (lf 3211553))) (node (node (lf 84023517546408279781031942) (lf 12885426216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 16643981418) (lf 105015642841239) (lf 105015642841239)) (node (lf 107598678076773038304280612) (lf 1044936278686892054) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277145)) (node (node (lf 6375612447) (lf 109962706092076) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 8559964864919107715080) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315742797) (lf 1044949473497514016) (lf 7315742797) (lf 7315742797)) (lf 3489988615))) (node (node (node (lf 1409392645) (lf 15301927012) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 112162400469046) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495254456089550922) (lf 6051207673089068548108) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 17248821441) (lf 1071957878195994672) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302663) (lf 1008892085552283676) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 109958277021768) (lf 7449468967) (lf 7449468967)) (node (lf 15101272265) (lf 8560181044298291658772) (lf 15101272265) (lf 15101272265)) (lf 3391789)) (node (node (lf 14564139157) (lf 1026943867054456872) (lf 14564139157) (lf 14564139157)) (node (lf 11585104751532957909034) (lf 114360618803242) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 108203214782563847118798886) (lf 7305631313796454940698) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457383)) (node (node (lf 53328528793629) (lf 9150611975841031946284) (lf 53328528793629) (lf 53328528793629)) (node (lf 1663171) (lf 936836692550352904) (lf 1663171) (lf 1663171)) (node (lf 7449927759) (lf 8191147092427720228900) (lf 7449927759) (lf 7449927759)) (lf 136348502523944))) (node (node (node (lf 319495) (lf 1026906483658653724) (lf 319495) (lf 319495)) (node (lf 10920940892388331929608) (lf 7527136375461634375738) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 7449731143) (lf 6494001588452941152268) (lf 7449731143) (lf 7449731143)) (node (lf 3260681) (lf 972881985465417790) (lf 3260681) (lf 3260681))) (node (node (lf 11879456905) (lf 1026915279751708712) (lf 11879456905) (lf 11879456905)) (node (lf 12886352044) (lf 1008918473831350348) (lf 12886352044) (lf 12886352044)) (node (lf 1843297) (lf 7010483406417541988374) (lf 1843297) (lf 1843297)) (lf 3440955)) (node (node (lf 102814874558611) (lf 918828887084269612) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559213) (lf 6124949611188743929864) (lf 12953559213) (lf 12953559213)) (node (lf 57731273498697) (lf 8560181047596826542106) (lf 57731273498697) (lf 57731273498697)) (lf 3424633)) (node (node (lf 15101075617) (lf 1008911876090232884) (lf 15101075617) (lf 15101075617)) (node (lf 15369609349) (lf 936839991085285384) (lf 15369609349) (lf 15369609349)) (node (lf 1007667) (lf 828755801064947750) (lf 1007667) (lf 1007667)) (lf 109960223064116))) (node (node (node (lf 614411) (lf 1026906483658752028) (lf 614411) (lf 614411)) (node (lf 59926672416805) (lf 1008908578226700346) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008921229322191048) (lf 8560145011103226118156) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3277077) (lf 936857586895470654) (lf 3277077) (lf 3277077))) (node (node (lf 801725406134829203) (lf 918834384642424872) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1387172460461703188) (lf 868438) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1153045214564909264) (lf 8560036930209727168534) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293511)) (node (node (lf 10478164982626875818004) (lf 7379535393577343860780) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105565935583414) (lf 936830095480487944) (lf 105565935583414) (lf 105565935583414)) (node (lf 136904835916005) (lf 936845490254118944) (lf 136904835916005) (lf 136904835916005)) (lf 94567060045835)) (node (node (lf 8338730055520019054755) (lf 125351037157428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035937878814244998) (lf 891813890416492552) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986667575) (lf 7305766428382346068006) (lf 7986667575) (lf 7986667575)) (lf 1116992772206690358))))) (node (node (node (node (node (lf 286725) (lf 105562176667712) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 1035953265466703924) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 1044936277747367944) (lf 48933166964745) (lf 48933166964745)) (node (lf 13872496543863466164312) (lf 8781505954281794551846) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1155085) (lf 819740899860201500) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786243596) (lf 12483117114) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1008921229187940496) (lf 1044949472155336716) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3277079) (lf 8560199081786545356862) (lf 3277079) (lf 3277079))) (node (node (lf 1243008891726479364) (lf 100062672109608) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 34638307581975) (lf 126458870415456) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 7305703369191469744150) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 88521223348365) (lf 7527136367765052981292) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 5682272789415183171592) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355080093924) (lf 114361558630432) (lf 136355080093924) (lf 136355080093924)) (lf 819740903148535836))) (node (node (node (lf 1597575) (lf 126452897726550) (lf 1597575) (lf 1597575)) (node (lf 125355869642884) (lf 105565330604086) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311039013001) (lf 1044949471886901256) (lf 119311039013001) (lf 119311039013001)) (node (lf 1007675) (lf 1044936280029069354) (lf 1007675) (lf 1007675))) (node (node (lf 647185) (lf 8412616103305648078876) (lf 647185) (lf 647185)) (node (lf 8707709976289488486540) (lf 1026926275271098432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1549291054346977352) (lf 6494001592850987663380) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3260709) (lf 1044957173300133982) (lf 3260709) (lf 3260709))) (node (node (lf 10134659209) (lf 1035937872303685672) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925142) (lf 114358337101832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906676963) (lf 7453376400973216923670) (lf 15906676963) (lf 15906676963)) (lf 3440993)) (node (node (lf 6375858207) (lf 112161729380396) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695649) (lf 828747002958528520) (lf 141300197695649) (lf 141300197695649)) (node (lf 7315693645) (lf 7305658340891777351716) (lf 7315693645) (lf 7315693645)) (lf 100059182333963))) (node (node (node (lf 11074084997) (lf 1106026) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 12214517814) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980237) (lf 6051225687487578062860) (lf 13758980237) (lf 13758980237)) (node (lf 3219847) (lf 7969885249331675054128) (lf 3219847) (lf 3219847))) (node (node (lf 1140957193) (lf 125354795368476) (lf 1140957193) (lf 1140957193)) (node (lf 3288719401) (lf 1026930673317609544) (lf 3288719401) (lf 3288719401)) (node (lf 1818778) (lf 1071971070456479764) (lf 1818778) (lf 1818778)) (lf 3244337)) (node (node (lf 828750302433935496) (lf 125351439925288) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 103916399583387) (lf 13960151157) (lf 103916399583387) (lf 103916399583387)) (node (lf 127008828350631) (lf 7969741122048971030554) (lf 127008828350631) (lf 127008828350631)) (lf 3285391)) (node (node (lf 10625756950164884652048) (lf 136350985551916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369576643) (lf 6493992579054663139336) (lf 15369576643) (lf 15369576643)) (node (lf 16040902862) (lf 1044936279626416164) (lf 16040902862) (lf 16040902862)) (lf 819749699241558060))) (node (node (node (lf 1630343) (lf 7527046286976412385308) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 109963645616186) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 8560036924712169029644) (lf 16040730831) (lf 16040730831)) (node (lf 3244301) (lf 1044943977549987910) (lf 3244301) (lf 3244301))) (node (node (lf 7674638256168252833928) (lf 100059182432296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691421747) (lf 125358016593996) (lf 3691421747) (lf 3691421747)) (node (lf 1585320401457315872) (lf 6272631657866327261206) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375425)) (node (node (lf 6862900449933387776138) (lf 94565113954348) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 7453115184498247565320) (lf 35738356244535) (lf 35738356244535)) (node (lf 66527500754985) (lf 7305649331493499338784) (lf 66527500754985) (lf 66527500754985)) (lf 3187075)) (node (node (lf 2886000675) (lf 1008916274136809524) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 7305676339897124077576) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859763) (lf 7969786164642314584102) (lf 1859763) (lf 1859763)) (lf 136348502523956)))) (node (node (node (node (lf 286739) (lf 105560230330379) (lf 286739) (lf 286739)) (node (lf 29140078338053) (lf 15435874356) (lf 29140078338053) (lf 29140078338053)) (node (lf 12101532535098123534344) (lf 7969849198544423469064) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 141303956299961) (lf 8560181054193896308774) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 81000834017446539126980612) (lf 7379535384781250838556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 8265042170506912530496) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232775721031) (lf 5903633724897170210836) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195163) (lf 8560262132181328658494) (lf 3195163) (lf 3195163))) (node (node (lf 1220741) (lf 102261695397928) (lf 1220741) (lf 1220741)) (node (lf 11437512780695877238806) (lf 9150621013826612281444) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504023779) (lf 8560081966206000955414) (lf 15504023779) (lf 15504023779)) (lf 3391821)) (node (node (lf 846764701413228684) (lf 8486367059599694495788) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421881) (lf 6493929528659879837704) (lf 106115691421881) (lf 106115691421881)) (node (lf 136355080077512) (lf 7305766425083811184672) (lf 136355080077512) (lf 136355080077512)) (lf 1026906483658555403))) (node (node (node (lf 1335443) (lf 1117015861950873696) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 8486403093894271664182) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175202411205714526218) (lf 8560289124092278980616) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1711434936395595868) (lf 855785096081817648) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 81605370723245044590002182) (lf 8412634117704157593628) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 136352327729216) (lf 3288719399) (lf 3288719399)) (node (lf 15101272265) (lf 936845489448812564) (lf 15101272265) (lf 15101272265)) (lf 3227943)) (node (node (lf 14563942551) (lf 1008918473160097832) (lf 14563942551) (lf 14563942551)) (node (lf 12953526455) (lf 693636814241742870) (lf 12953526455) (lf 12953526455)) (node (lf 1062977070778040484) (lf 936859783234404374) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3375461)) (node (node (lf 12819095707) (lf 11543429164) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545760) (lf 7969687068957837836296) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906676909) (lf 7969759141945038684196) (lf 15906676909) (lf 15906676909)) (lf 112159246352424))) (node (node (node (lf 1155205) (lf 16644137080) (lf 1155205) (lf 1155205)) (node (lf 57727649128487) (lf 123157516910646) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906480269) (lf 936836692818788364) (lf 15906480269) (lf 15906480269)) (node (lf 3318163) (lf 936859784979234864) (lf 3318163) (lf 3318163))) (node (node (lf 3288473609) (lf 94561490010152) (lf 3288473609) (lf 3288473609)) (node (lf 4362477613) (lf 13422641224) (lf 4362477613) (lf 4362477613)) (node (lf 6510321693) (lf 6272586621870053474326) (lf 6510321693) (lf 6510321693)) (lf 3424565)) (node (node (lf 972878685320429704) (lf 1117019159478976552) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 855787295844221098) (lf 118761215451224) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8781695141208057757862) (lf 891813891624452122) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457393)) (node (node (lf 12953329823) (lf 100061329932340) (lf 12953329823) (lf 12953329823)) (node (lf 1679561) (lf 936838891573641224) (lf 1679561) (lf 1679561)) (node (lf 202317522337840) (lf 8560181053094384680996) (lf 202317522337840) (lf 202317522337840)) (lf 1026915279751708683))) (node (node (node (lf 9740205138888510980100) (lf 94568469331996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837764100167843978) (lf 918836585679126586) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714439) (lf 7305703363693911605260) (lf 16040714439) (lf 16040714439)) (node (lf 3211535) (lf 122059750834270) (lf 3211535) (lf 3211535))) (node (node (lf 1812127763) (lf 5771788328) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 136353133035596) (lf 12550856883) (lf 12550856883)) (node (lf 123710025179297) (lf 7969732112650693017622) (lf 123710025179297) (lf 123710025179297)) (lf 3506497)) (node (node (lf 51129505521691) (lf 7527091331768779194412) (lf 51129505521691) (lf 51129505521691)) (node (lf 96111964126363120197550110) (lf 5534689829625983565832) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7047258153) (lf 7305658338692754096160) (lf 7047258153) (lf 7047258153)) (lf 3416479)) (node (node (lf 12013838499) (lf 112155958018100) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 7305703361494888349704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958517) (lf 891813892429758502) (lf 958517) (lf 958517)) (lf 864791193073483830)))) (node (node (node (node (lf 1106053) (lf 1117002667811340360) (lf 1106053) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 8264979114614571089974) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119311039013063) (lf 7969885227341442498568) (lf 119311039013063) (lf 119311039013063)) (node (lf 141303956054201) (lf 1044949473900167206) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 112711552966797) (lf 102265050841116) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 112163071557696) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151174) (lf 7305586274501646270484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3391773) (lf 999913479773864006) (lf 3391773) (lf 3391773))) (node (node (lf 10256777031044682629126) (lf 1026926274868150312) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505339063) (lf 136354743648356) (lf 135802505339063) (lf 135802505339063)) (node (lf 15504007331) (lf 114361558548502) (lf 15504007331) (lf 15504007331)) (lf 3490135)) (node (node (lf 2214846491) (lf 7527172396562072010796) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 936831194992132104) (lf 106115691323553) (lf 106115691323553)) (node (lf 1941613) (lf 8560181050895361425440) (lf 1941613) (lf 1941613)) (lf 10469212171))) (node (node (node (lf 872488965) (lf 1035953267681312868) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 8265060179407863906358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 6493920523659648335884) (lf 13758980291) (lf 13758980291)) (node (lf 17181802684) (lf 972878686393663536) (lf 17181802684) (lf 17181802684))) (node (node (lf 1695889) (lf 1026906483659030556) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 918844282260521032) (lf 4228243499) (lf 4228243499)) (node (lf 1777865) (lf 936857584076898324) (lf 1777865) (lf 1777865)) (lf 3195179)) (node (node (lf 10805747849) (lf 125351037157416) (lf 10805747849) (lf 10805747849)) (node (lf 136352328261814) (lf 792724802137096230) (lf 136352328261814) (lf 136352328261814)) (node (lf 57731273252903) (lf 8191327228716233981974) (lf 57731273252903) (lf 57731273252903)) (lf 3539301)) (node (node (lf 14966841503) (lf 123156845821996) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 6125039683181291503624) (lf 1597507) (lf 1597507)) (node (lf 7449960551) (lf 7453277329477995986980) (lf 7449960551) (lf 7449960551)) (lf 125353386082344))) (node (node (node (lf 1105927) (lf 900805692213231644) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 12214681654) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 7969732107153134878732) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 8560262124484747264048) (lf 3178761) (lf 3178761))) (node (node (lf 11879456909) (lf 918828887084204072) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 112157300277324) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332690001999) (lf 7305604289999667413014) (lf 53332690001999) (lf 53332690001999)) (lf 3522871)) (node (node (lf 10404098780955983101962) (lf 819749693805723692) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559227) (lf 5682227753418909384712) (lf 12953559227) (lf 12953559227)) (node (lf 1908841) (lf 7969849208440028119066) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 123708011454621) (lf 1026922976333217844) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369576581) (lf 6494001586253917896712) (lf 15369576581) (lf 15369576581)) (node (lf 974899) (lf 8191327236412815376420) (lf 974899) (lf 974899)) (lf 11543085067))) (node (node (node (lf 106507) (lf 918820090991247388) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 102261695627322) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556937) (lf 114361558466572) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178773) (lf 1044953873154637912) (lf 3178773) (lf 3178773))) (node (node (lf 10403111059) (lf 426024) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 15301640278) (lf 12550824083) (lf 12550824083)) (node (lf 141302345441489) (lf 7305658333195195957270) (lf 141302345441489) (lf 141302345441489)) (lf 3211591)) (node (node (lf 51129505521685) (lf 819749697295401004) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691405471) (lf 828743704423596040) (lf 106115691405471) (lf 106115691405471)) (node (lf 8121032745) (lf 7305676353091263610912) (lf 8121032745) (lf 8121032745)) (lf 3539325)) (node (node (lf 15235080355) (lf 1117004865827602484) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 8191147077034557440008) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121147447) (lf 999900283486847014) (lf 8121147447) (lf 8121147447)) (lf 1026920779659116598)))) (node (node (node (node (lf 1597573) (lf 112157300195339) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 102266795671606) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638077641) (lf 7969903241739952013320) (lf 15638077641) (lf 15638077641)) (node (lf 1153058410315055288) (lf 7305703380186586021930) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7527046286980976582794) (lf 864776897476165660) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 12885606464) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 828750302298767380) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 1044949476316086346) (lf 3244321) (lf 3244321))) (node (node (lf 12282159251) (lf 918844280247222312) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 693629117660348424) (lf 135802505322663) (lf 135802505322663)) (node (lf 13134604255219359170596) (lf 7305766419586253045782) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3342681)) (node (node (lf 2080595991) (lf 8265060173910305767468) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171361) (lf 5903651732698609958920) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315742765) (lf 8191327234213792120864) (lf 7315742765) (lf 7315742765)) (lf 9060122664))) (node (node (node (lf 2483134469) (lf 15301640203) (lf 2483134469) (lf 2483134469)) (node (lf 100066766635142) (lf 1008906378532274230) (lf 100066766635142) (lf 100066766635142)) (node (lf 12249124504285601153036) (lf 6272568601973985820684) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 141303889002688) (lf 7305766433879904206896) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1695879) (lf 9150593952646429409308) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 13422477384) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 936859783100186644) (lf 16711950553) (lf 16711950553)) (lf 3440941)) (node (node (lf 12416458889) (lf 1035951066443415592) (lf 12416458889) (lf 12416458889)) (node (lf 11585104751532957909018) (lf 114361021456432) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407277777095) (lf 7305649328194964455450) (lf 131407277777095) (lf 131407277777095)) (lf 3359083)) (node (node (lf 53328528777233) (lf 125355869110316) (lf 53328528777233) (lf 53328528777233)) (node (lf 1859779) (lf 7969714090555602108424) (lf 1859779) (lf 1859779)) (node (lf 61030076833839) (lf 8560081973902582349860) (lf 61030076833839) (lf 61030076833839)) (lf 1105960))) (node (node (node (lf 581639) (lf 85769020833820) (lf 581639) (lf 581639)) (node (lf 10920940892388331913224) (lf 8265006138411358617658) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449862223) (lf 828753600296828940) (lf 7449862223) (lf 7449862223)) (node (lf 3293449) (lf 1044939579503476798) (lf 3293449) (lf 3293449))) (node (node (lf 14026940553) (lf 1035922479140667432) (lf 14026940553) (lf 14026940553)) (node (lf 11879678096) (lf 123158993305676) (lf 11879678096) (lf 11879678096)) (node (lf 53332690018337) (lf 7305631311597431685142) (lf 53332690018337) (lf 53332690018337)) (lf 3244351)) (node (node (lf 10537361555) (lf 94563771777068) (lf 10537361555) (lf 10537361555)) (node (lf 12953559197) (lf 6272523563778688778248) (lf 12953559197) (lf 12953559197)) (node (lf 57731273498665) (lf 8560262112390119358490) (lf 57731273498665) (lf 57731273498665)) (lf 3449251)) (node (node (lf 8265006124671624773776) (lf 1026926274868150324) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1876101) (lf 7969741112153366380552) (lf 1876101) (lf 1876101)) (node (lf 811059) (lf 936842192121839654) (lf 811059) (lf 811059)) (lf 112155286732811))) (node (node (node (lf 1155211) (lf 1116978477548339228) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 123157785346106) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8265082710607389065360) (lf 936857583540027404) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293461) (lf 7969885257028256448574) (lf 3293461) (lf 3293461))) (node (node (lf 1220629) (lf 100061329932328) (lf 1220629) (lf 1220629)) (node (lf 11363716796102272647188) (lf 16643981398) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1013431976446263456) (lf 6494019608349008805910) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342663)) (node (node (lf 10478164982626875817996) (lf 7527109346167288709164) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 105565935583390) (lf 7969660047360073564168) (lf 105565935583390) (lf 105565935583390)) (node (lf 128108608659657) (lf 7969786161343779700768) (lf 128108608659657) (lf 128108608659657)) (lf 102263641554955)) (node (node (lf 1351717) (lf 136347495612468) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 909828288926007304) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16712130791) (lf 936853187238281254) (lf 16712130791) (lf 16712130791)) (lf 12214919222))))) (node (node (node (node (node (lf 548869) (lf 1008911878976176192) (lf 548869) (lf 548869)) (node (lf 29139809902597) (lf 125351439925300) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729259986953) (lf 1071957875511640072) (lf 57729259986953) (lf 57729259986953)) (node (lf 1693419988264583272) (lf 936857585284857894) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 42334217805837) (lf 8264961085922410414108) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 136351925076026) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 8191327223218675843084) (lf 5839151123) (lf 5839151123)) (node (lf 3293463) (lf 972891881472720958) (lf 3293463) (lf 3293463))) (node (node (lf 1220755) (lf 12214255656) (lf 1220755) (lf 1220755)) (node (lf 65425170161687) (lf 15033253984) (lf 65425170161687) (lf 65425170161687)) (node (lf 7181475939) (lf 7453277321781414592534) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 103914386137229) (lf 864785692227010604) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028272) (lf 5903633718300100444168) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108541542600) (lf 972878685319921696) (lf 128108541542600) (lf 128108541542600)) (lf 918820090991050763))) (node (node (node (lf 1204363) (lf 136348502523990) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 7527172402059630149686) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 1071971069651173384) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007725) (lf 936857585553293354) (lf 1007725) (lf 1007725))) (node (node (lf 385055) (lf 8486403079600620503068) (lf 385055) (lf 385055)) (node (lf 8707709974640019669132) (lf 125357211287616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1549304248956297302) (lf 828753600833699860) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3309861) (lf 1071984268622545000) (lf 3309861) (lf 3309861))) (node (node (lf 12416376981) (lf 109958276907048) (lf 12416376981) (lf 12416376981)) (node (lf 9076626847213796245654) (lf 1044912087619141644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15906709733) (lf 936857584211116054) (lf 15906709733) (lf 15906709733)) (lf 3490145)) (node (node (lf 10805829787) (lf 1026915279752052780) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 7010456377123196321800) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315693613) (lf 936839992964333604) (lf 7315693613) (lf 7315693613)) (lf 102263641554984))) (node (node (node (lf 1122437) (lf 868363) (lf 1122437) (lf 1122437)) (node (lf 22542605918217) (lf 8412724203990356328502) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906513101) (lf 7305604284502109274124) (lf 15906513101) (lf 15906513101)) (node (lf 3227907) (lf 8191246178216592326704) (lf 3227907) (lf 3227907))) (node (node (lf 2214731789) (lf 126454307012636) (lf 2214731789) (lf 2214731789)) (node (lf 4362477615) (lf 9150611991234194735176) (lf 4362477615) (lf 4362477615)) (node (lf 14899822746) (lf 8560262109091584475156) (lf 14899822746) (lf 14899822746)) (lf 3309873)) (node (node (lf 972865490509791368) (lf 1117018059967332392) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911276699) (lf 13960151163) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143297191) (lf 7305703371390492999706) (lf 131407143297191) (lf 131407143297191)) (lf 3375473)) (node (node (lf 10625756967207516225552) (lf 837769590141796404) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1679555) (lf 828752500516749320) (lf 1679555) (lf 1679555)) (node (lf 7449944113) (lf 936853187104063524) (lf 7449944113) (lf 7449944113)) (lf 819749693805658123))) (node (node (node (lf 1122313) (lf 8264916049926136627228) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 918836584336949306) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 7969759128750899150860) (lf 13893198023) (lf 13893198023)) (node (lf 3260685) (lf 114362766786634) (lf 3260685) (lf 3260685))) (node (node (lf 1204243) (lf 105557411659816) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 126457528238156) (lf 3959857203) (lf 3959857203)) (node (lf 1585320401323098144) (lf 6493992586751244533782) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3408193)) (node (node (lf 1286173) (lf 1116987273641361452) (lf 1286173) (lf 1286173)) (node (lf 35738356244511) (lf 936825697433911304) (lf 35738356244511) (lf 35738356244511)) (node (lf 57731273269289) (lf 936838893184253984) (lf 57731273269289) (lf 57731273269289)) (lf 3219847)) (node (node (lf 3422871587) (lf 1026930672914726964) (lf 3422871587) (lf 3422871587)) (node (lf 47834058006599) (lf 7969759126551875895304) (lf 47834058006599) (lf 47834058006599)) (node (lf 16510632114) (lf 8560081975002093977638) (lf 16510632114) (lf 16510632114)) (lf 1105972)))) (node (node (node (node (lf 548883) (lf 12886007872) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 868404) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477237858288345096) (lf 8191210127429340741640) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 136905775456441) (lf 936859784308146214) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 81000834017453136398098442) (lf 7527109337371195686940) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 109964048269376) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 6051207677487115059220) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244315) (lf 8560289153779092930622) (lf 3244315) (lf 3244315))) (node (node (lf 1237015) (lf 12482723880) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 126459138850916) (lf 105015777091763) (lf 105015777091763)) (node (lf 15369789635) (lf 8781442895090918227990) (lf 15369789635) (lf 15369789635)) (lf 3457357)) (node (node (lf 846763051944411276) (lf 864785693569187884) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421873) (lf 828744803935240200) (lf 106115691421873) (lf 106115691421873)) (node (lf 61030076604459) (lf 8560145022098342395936) (lf 61030076604459) (lf 61030076604459)) (lf 1035913685262712860))) (node (node (node (lf 1597587) (lf 15033491552) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 900819988146356278) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 8781695088973470040072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105581) (lf 891813893100847152) (lf 2105581) (lf 2105581))) (node (node (lf 1187979) (lf 8486421093999130017820) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 918844280918343752) (lf 4228259887) (lf 4228259887)) (node (lf 16711950553) (lf 8560081965106489327636) (lf 16711950553) (lf 16711950553)) (lf 3309863)) (node (node (lf 12416376969) (lf 112157300195368) (lf 12416376969) (lf 12416376969)) (node (lf 136902151184567) (lf 792723702222815268) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 972891878788366358) (lf 1892455) (lf 1892455)) (lf 3391845)) (node (node (lf 14966579355) (lf 8412724198492798189612) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595480224) (lf 8559982879317617229832) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906480301) (lf 8560054952304818077732) (lf 15906480301) (lf 15906480301)) (lf 112155286634507))) (node (node (node (lf 11074183301) (lf 774704900767809564) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 1026920777712959542) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062963875027697804) (lf 7969714092754625363980) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3449251) (lf 972891880533196848) (lf 3449251) (lf 3449251))) (node (node (lf 3288604689) (lf 819749693805658152) (lf 3288604689) (lf 3288604689)) (node (lf 3288702993) (lf 136352864600136) (lf 3288702993) (lf 3288702993)) (node (lf 6241755165) (lf 6493947550754970746902) (lf 6241755165) (lf 6241755165)) (lf 3473717)) (node (node (lf 972878685320413320) (lf 15435874344) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 855787295844221082) (lf 127557308473448) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076843046387410583718) (lf 114361558581274) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3482023)) (node (node (lf 10805813393) (lf 1008906378532012084) (lf 10805813393) (lf 10805813393)) (node (lf 15369609417) (lf 7969732104954111623176) (lf 15369609417) (lf 15369609417)) (node (lf 202317388120112) (lf 972891879727890468) (lf 202317388120112) (lf 202317388120112)) (lf 1035922481355735084))) (node (node (node (lf 79791760605864921497911300) (lf 819740897712701468) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102266058326154) (lf 112162668904506) (lf 102266058326154) (lf 102266058326154)) (node (lf 16040845519) (lf 7969786150348663422988) (lf 16040845519) (lf 16040845519)) (node (lf 3244303) (lf 127557308973160) (lf 3244303) (lf 3244303))) (node (node (lf 10134659219) (lf 123151745187880) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 1026943867054456918) (lf 12282388643) (lf 12282388643)) (node (lf 141302345490641) (lf 6494001593950499291158) (lf 141302345490641) (lf 141302345490641)) (lf 3522881)) (node (node (lf 15944730714125) (lf 8264961094718503436332) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893935505438) (lf 5903624711100845686792) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66527500738633) (lf 936839992695898144) (lf 66527500738633) (lf 66527500738633)) (lf 3441021)) (node (node (lf 15235063971) (lf 1008918473160097844) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 7453277314084833198088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023543) (lf 909828290939273254) (lf 2023543) (lf 2023543)) (lf 900819990092513334)))) (node (node (node (node (lf 1138821) (lf 13422878792) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 8412553067204515938358) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035271) (lf 8191246156226359771144) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835801273) (lf 8191327237512327004198) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6346382602072256233604) (lf 7527136358968959959068) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 1008911876090413120) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511405016791359471638) (lf 936831195797438484) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3490077) (lf 1044949476047650886) (lf 3490077) (lf 3490077))) (node (node (lf 10256777044238822162438) (lf 105560230330408) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107859607) (lf 15435907174) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876069) (lf 972878684648833046) (lf 1876069) (lf 1876069)) (lf 3178841)) (node (node (lf 2214846487) (lf 8486403088396713525292) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744817) (lf 7969669054559328321544) (lf 141300197744817) (lf 141300197744817)) (node (lf 893035) (lf 936859783905493024) (lf 893035) (lf 893035)) (lf 94567060045864))) (node (node (node (lf 1409359877) (lf 125351439925259) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 8412634131997808754742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 927853687049044106) (lf 7453151215494289850380) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17249018081) (lf 999900284157935664) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302667) (lf 10469687324) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 112163608428616) (lf 7449468971) (lf 7449468971)) (node (lf 2040025) (lf 7969885233938512265236) (lf 2040025) (lf 2040025)) (lf 3244331)) (node (node (lf 12416458901) (lf 126450683002920) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 114360350318630) (lf 1531963) (lf 1531963)) (node (lf 61029808136231) (lf 8560262110191096102934) (lf 61029808136231) (lf 61029808136231)) (lf 3359079)) (node (node (lf 1318945) (lf 8486529189186280128556) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 6493974564656153624584) (lf 5033746499) (lf 5033746499)) (node (lf 7449960527) (lf 936845490522554404) (lf 7449960527) (lf 7449960527)) (lf 126452897726504))) (node (node (node (lf 73735) (lf 918820090991149084) (lf 73735) (lf 73735)) (node (lf 57727649128457) (lf 136351656640566) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731147) (lf 8560027917512914272268) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 891817192172601406) (lf 3211529) (lf 3211529))) (node (node (lf 14026940557) (lf 94563771711528) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 13690912844) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101321423) (lf 7969687076654419230742) (lf 15101321423) (lf 15101321423)) (lf 3359035)) (node (node (lf 87421711769747) (lf 864785690750517292) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107373) (lf 5903588682303826657288) (lf 12685107373) (lf 12685107373)) (node (lf 7047274597) (lf 936857584479551514) (lf 7047274597) (lf 7047274597)) (lf 3375481)) (node (node (lf 12953329809) (lf 12482723892) (lf 12953329809) (lf 12953329809)) (node (lf 1876173) (lf 828753600028393480) (lf 1876173) (lf 1876173)) (node (lf 1007715) (lf 8560262117887677497380) (lf 1007715) (lf 1007715)) (lf 100064618266676))) (node (node (node (lf 221195) (lf 85767678754844) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 12482953274) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 972878683977744396) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195157) (lf 1071975470918910040) (lf 3195157) (lf 3195157))) (node (node (lf 12013723795) (lf 864791188308672552) (lf 12013723795) (lf 12013723795)) (node (lf 837769598262853778) (lf 126450951569494) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709622460577) (lf 936839992024809494) (lf 123709622460577) (lf 123709622460577)) (lf 3227975)) (node (node (lf 51129505521677) (lf 9150404810258172526636) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691372703) (lf 7305577260705321746440) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047028777) (lf 828759099197227040) (lf 7047028777) (lf 7047028777)) (lf 3383707)) (node (node (lf 12013887651) (lf 13690830900) (lf 12013887651) (lf 12013887651)) (node (lf 927851487757353094) (lf 8560081958509419560968) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7986798679) (lf 1044936279760633894) (lf 7986798679) (lf 7986798679)) (lf 1035927978913873974)))) (node (node (node (node (lf 1138823) (lf 13690830859) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 7379562420672666271798) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399305) (lf 8560199052099731406856) (lf 14027399305) (lf 14027399305)) (node (lf 1121531562716496056) (lf 7969786166841337839658) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 7527046286980775231620) (lf 105563585773596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 8412724209487914467392) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882121) (lf 6125057704176870785044) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277089) (lf 8560262138778398425162) (lf 3277089) (lf 3277089))) (node (node (lf 12282224791) (lf 109956934729768) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322647) (lf 765686711698407432) (lf 135802505322647) (lf 135802505322647)) (node (lf 13134604257418382426148) (lf 7969849206241004863510) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178845)) (node (node (lf 4228112411) (lf 8412634126500250615852) (lf 4228112411) (lf 4228112411)) (node (lf 106115557105825) (lf 6051225685288554807304) (lf 106115557105825) (lf 106115557105825)) (node (lf 893029) (lf 8560262115688654241824) (lf 893029) (lf 893029)) (lf 3489988619))) (node (node (node (lf 2483200005) (lf 15301959780) (lf 2483200005) (lf 2483200005)) (node (lf 126455045701766) (lf 1026920777310191670) (lf 126455045701766) (lf 126455045701766)) (node (lf 1495254456089550860) (lf 6493929530858903093260) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 3162371) (lf 936853187909369904) (lf 3162371) (lf 3162371))) (node (node (lf 1695903) (lf 123155772080156) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 8486511190180933402696) (lf 1450033) (lf 1450033)) (node (lf 16711885001) (lf 972891878654148628) (lf 16711885001) (lf 16711885001)) (lf 3457325)) (node (node (lf 14563942537) (lf 123152416636968) (lf 14563942537) (lf 14563942537)) (node (lf 11585104749883086422042) (lf 972874284790382640) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 131407277777063) (lf 7969732114849716273178) (lf 131407277777063) (lf 131407277777063)) (lf 3391851)) (node (node (lf 53330676293661) (lf 126455380754476) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 8560009900915381501960) (lf 13624729795) (lf 13624729795)) (node (lf 1958118) (lf 891813892295540772) (lf 1958118) (lf 1958118)) (lf 327691))) (node (node (node (lf 1122439) (lf 10469310492) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 7527172404258653405242) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 7453232280287582666764) (lf 14027448523) (lf 14027448523)) (node (lf 3326217) (lf 114362498351174) (lf 3326217) (lf 3326217))) (node (node (lf 11879587985) (lf 94565113888808) (lf 11879587985) (lf 11879587985)) (node (lf 105564995944592) (lf 8486529206778466173004) (lf 105564995944592) (lf 105564995944592)) (node (lf 1585320401457348696) (lf 936836693489877014) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277119)) (node (node (lf 12550643867) (lf 1008900880973856812) (lf 12550643867) (lf 12550643867)) (node (lf 12684992669) (lf 6493884492663606050824) (lf 12684992669) (lf 12684992669)) (node (lf 8121032807) (lf 6125057710773940551712) (lf 8121032807) (lf 8121032807)) (lf 3473785)) (node (node (lf 1335331) (lf 12885426228) (lf 1335331) (lf 1335331)) (node (lf 1026932878649868420) (lf 8560036922513145774088) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 111830139851395718072385586) (lf 828759099599880230) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9060401204))) (node (node (node (lf 1269899) (lf 10469408796) (lf 1269899) (lf 1269899)) (node (lf 11068532859376786292772) (lf 1026922976736215098) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 941365585509941392) (lf 8560181039900245147660) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3162391) (lf 8191246185913173721150) (lf 3162391) (lf 3162391))) (node (node (lf 29139004465171) (lf 1008906378532012072) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461588500) (lf 8486529217773582450784) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1153045214564909216) (lf 7305676347593705472022) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3408201)) (node (node (lf 88521223397525) (lf 8412553061706957799468) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565935550622) (lf 8191020976244990836744) (lf 105565935550622) (lf 105565935550622)) (node (lf 136904835915977) (lf 8560081971703559094304) (lf 136904835915977) (lf 136904835915977)) (lf 9060401163)) (node (node (lf 29139809902627) (lf 704564) (lf 29139809902627) (lf 29139809902627)) (node (lf 1035941177349128326) (lf 114361558433800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712130743) (lf 7969849215037097885734) (lf 16712130743) (lf 16712130743)) (lf 12483354682))))) (node (node (node (node (node (lf 548871) (lf 1026926274868150283) (lf 548871) (lf 548871)) (node (lf 55528894308389) (lf 1117018059967332404) (lf 55528894308389) (lf 55528894308389)) (node (lf 57730333745161) (lf 7305766411889671651336) (lf 57730333745161) (lf 57730333745161)) (node (lf 1693419988264583256) (lf 7969885243834116915238) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 80999653353768227677749252) (lf 8412535038512355262492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 7527172407557188288576) (lf 103915728511147) (lf 103915728511147)) (node (lf 1777813) (lf 8560262104693537964044) (lf 1777813) (lf 1777813)) (node (lf 3326231) (lf 1044949475510779966) (lf 3326231) (lf 3326231))) (node (node (lf 10537312403) (lf 900822184887795752) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 136354475212896) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6778806339) (lf 936845489583030294) (lf 6778806339) (lf 6778806339)) (lf 3244363)) (node (node (lf 720662262378037388) (lf 8265006130714777223212) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028256) (lf 6051207670890045292552) (lf 175926223028256) (lf 175926223028256)) (node (lf 1117020816129425608) (lf 999900283084193824) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 85770967367708))) (node (node (node (lf 1335435) (lf 1106006) (lf 1335435) (lf 1335435)) (node (lf 25841275035683) (lf 900819986804178998) (lf 25841275035683) (lf 25841275035683)) (node (lf 8560262142083443769480) (lf 8191327221019652587528) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1007709) (lf 7969885246033140170794) (lf 1007709) (lf 1007709))) (node (node (lf 647199) (lf 9150485866255372320796) (lf 647199) (lf 647199)) (node (lf 8707709976289488437388) (lf 126456722931776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1549304248486510664) (lf 936839991890591764) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3162407) (lf 8560289168072744091736) (lf 3162407) (lf 3162407))) (node (node (lf 14563860629) (lf 1117002666804314152) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651826838) (lf 972858891627593748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638241445) (lf 7969885235038023893014) (lf 15638241445) (lf 15638241445)) (lf 3514795)) (node (node (lf 14966595743) (lf 1035922479141011500) (lf 14966595743) (lf 14966595743)) (node (lf 7121298999747529801888) (lf 7305604282303086018568) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7315497005) (lf 7969741127546529169444) (lf 7315497005) (lf 7315497005)) (lf 105562176487464))) (node (node (node (lf 10000375941) (lf 16644104312) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 8486511180285328752694) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432077) (lf 828750301761896460) (lf 14027432077) (lf 14027432077)) (node (lf 3260675) (lf 8560181059691454447664) (lf 3260675) (lf 3260675))) (node (node (lf 3288473613) (lf 10469851164) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 125357748158536) (lf 35737416605737) (lf 35737416605737)) (node (lf 1654938) (lf 8560289130689348747284) (lf 1654938) (lf 1654938)) (lf 3375413)) (node (node (lf 972878685320429716) (lf 15301640232) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015911211163) (lf 118759604838488) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870068535266394310) (lf 7969786158045244817434) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408241)) (node (node (lf 10625756967207516209168) (lf 900819985864507444) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15369609411) (lf 7305649318299359805448) (lf 15369609411) (lf 15369609411)) (node (lf 202317522370664) (lf 936857585150640164) (lf 202317522370664) (lf 202317522370664)) (lf 864785695515344940))) (node (node (node (lf 40134925950981) (lf 8412490002516081475612) (lf 40134925950981) (lf 40134925950981)) (node (lf 94569476931722) (lf 8265060181606887161914) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966972619) (lf 8560054939110678544396) (lf 14966972619) (lf 14966972619)) (node (lf 3293453) (lf 1044946176573243466) (lf 3293453) (lf 3293453))) (node (node (lf 1543675923) (lf 109955995041832) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 1117004865827848268) (lf 3557187603) (lf 3557187603)) (node (lf 123710025179345) (lf 7305649325995941199894) (lf 123710025179345) (lf 123710025179345)) (lf 3440961)) (node (node (lf 18143888236565) (lf 11543150636) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211743) (lf 7969624018563054534664) (lf 35738356211743) (lf 35738356211743)) (node (lf 8121032805) (lf 6494001599448057430048) (lf 8121032805) (lf 8121032805)) (lf 3375485)) (node (node (lf 11208532131) (lf 1035937872303685684) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 828759097586614280) (lf 56630151028807) (lf 56630151028807)) (node (lf 991349) (lf 8781442903887011250214) (lf 991349) (lf 991349)) (lf 425995)))) (node (node (node (node (lf 548899) (lf 12885426187) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 16643981364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399367) (lf 8560145008904202862600) (lf 14027399367) (lf 14027399367)) (node (lf 141303956185305) (lf 972891879862108198) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 95118293082253) (lf 8264979100320919928860) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125925) (lf 8265060184905422045248) (lf 130303739125925) (lf 130303739125925)) (node (lf 48934106488855) (lf 6124994653782087483412) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277083) (lf 8781695118660283990078) (lf 3277083) (lf 3277083))) (node (node (lf 47832447049751) (lf 105558888153128) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091751) (lf 1117018059967381604) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789603) (lf 855785094336987158) (lf 15369789603) (lf 15369789603)) (lf 3490125)) (node (node (lf 846764701413179532) (lf 9150449846254446313516) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691389105) (lf 7010438362724686807048) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288176133265261609002) (lf 936857584882204704) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1116978478555529244))) (node (node (node (lf 1597603) (lf 15033171979) (lf 1597603) (lf 1597603)) (node (lf 30239724199971) (lf 109963377180726) (lf 30239724199971) (lf 30239724199971)) (node (lf 12175328513094792527882) (lf 5534689831825006821388) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2105533) (lf 909828291610361904) (lf 2105533) (lf 2105533))) (node (node (lf 1187975) (lf 918820093004709916) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 8265060189303468556360) (lf 7449485359) (lf 7449485359)) (node (lf 1843417) (lf 114361558532116) (lf 1843417) (lf 1843417)) (lf 3457321)) (node (node (lf 14563860617) (lf 13690830888) (lf 14563860617) (lf 14563860617)) (node (lf 16711622839) (lf 792723702625468452) (lf 16711622839) (lf 16711622839)) (node (lf 61029942616135) (lf 999913476552638486) (lf 61029942616135) (lf 61029942616135)) (lf 3424613)) (node (node (lf 12819095703) (lf 8486511174787770613804) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933327044768) (lf 8781343808202534502408) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307430383788) (lf 828759099465662500) (lf 130307430383788) (lf 130307430383788)) (lf 9060401192))) (node (node (node (lf 1220741) (lf 85765396955164) (lf 1220741) (lf 1220741)) (node (lf 26940786647049) (lf 125356540198966) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 6493992581253686394892) (lf 1695823) (lf 1695823)) (node (lf 3482023) (lf 1044949474571255856) (lf 3482023) (lf 3482023))) (node (node (lf 9731940489) (lf 864785690750451752) (lf 9731940489) (lf 9731940489)) (node (lf 4362477609) (lf 1008918473160179788) (lf 4362477609) (lf 4362477609)) (node (lf 1567305453124812828) (lf 828747003898052630) (lf 1567305453124812828) (lf 1567305453124812828)) (lf 3522869)) (node (node (lf 1269787) (lf 868392) (lf 1269787) (lf 1269787)) (node (lf 855787295844155546) (lf 5460866824533992112136) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9076870068535266164902) (lf 972878684917268506) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539313)) (node (node (lf 12953329821) (lf 1026920777309929524) (lf 12953329821) (lf 12953329821)) (node (lf 1876169) (lf 8560027915313891016712) (lf 1876169) (lf 1876169)) (node (lf 1007735) (lf 999913477492162596) (lf 1007735) (lf 1007735)) (lf 94565113888779))) (node (node (node (lf 9740205152083120300038) (lf 864776894657495068) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1417261) (lf 1008908577555529786) (lf 1417261) (lf 1417261)) (node (lf 123709085573325) (lf 8560081960708442816524) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260687) (lf 130855843856494) (lf 3260687) (lf 3260687))) (node (node (lf 10403094675) (lf 125351036878888) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 123152416637014) (lf 12282388627) (lf 12282388627)) (node (lf 123710025113761) (lf 828753600967917590) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)) (node (node (lf 51129237069845) (lf 8412535047308448284716) (lf 51129237069845) (lf 51129237069845)) (node (lf 11732412989545260630046) (lf 6124985639985762959368) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66527500738601) (lf 7969741125347505913888) (lf 66527500738601) (lf 66527500738601)) (lf 3473789)) (node (node (lf 11476983971) (lf 1026932871938015284) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 936845488643506184) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121147495) (lf 114361558679590) (lf 8121147495) (lf 8121147495)) (lf 918834388602028086)))) (node (node (node (node (lf 1204357) (lf 1026932874287022156) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 837769593363054646) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147913) (lf 8560181037701221892104) (lf 128106595147913) (lf 128106595147913)) (node (lf 1153058410315186392) (lf 8560262118987189125158) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 7526974222789667537028) (lf 8265006121918684200988) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511117) (lf 1026926274868330560) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777753) (lf 7969669061156398088212) (lf 1777753) (lf 1777753)) (node (lf 3178785) (lf 8560262136579375169606) (lf 3178785) (lf 3178785))) (node (node (lf 10256777044239291965446) (lf 1116998268757737512) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669479) (lf 136354877866086) (lf 135802102669479) (lf 135802102669479)) (node (lf 13134604257418583777378) (lf 999900282413105174) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3227993)) (node (node (lf 4228128799) (lf 900814490588217388) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744801) (lf 8191029983444245594120) (lf 141300197744801) (lf 141300197744801)) (node (lf 7315742821) (lf 972891879459455008) (lf 7315742821) (lf 7315742821)) (lf 94560953106443))) (node (node (node (lf 2483101701) (lf 1117018060974129252) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 918834386655871030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 936830095748923404) (lf 1679437) (lf 1679437)) (node (lf 17249018049) (lf 1044936280431722544) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695883) (lf 8412724189696705167388) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 1026930672914841672) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930377) (lf 8191246162823429537812) (lf 136904298930377) (lf 136904298930377)) (lf 3309867)) (node (node (lf 12416360585) (lf 704552) (lf 12416360585) (lf 12416360585)) (node (lf 34638576050203) (lf 114360350367782) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563847118798918) (lf 7010483408616565243930) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408231)) (node (node (lf 35736342749213) (lf 1026915280154820652) (lf 35736342749213) (lf 35736342749213)) (node (lf 1630403) (lf 7305631303900850290696) (lf 1630403) (lf 1630403)) (node (lf 7449960495) (lf 7969786163542802956324) (lf 7449960495) (lf 7449960495)) (lf 7113867275))) (node (node (node (lf 188423) (lf 1008892084880736284) (lf 188423) (lf 188423)) (node (lf 10920940892388331929636) (lf 7379562422871689527354) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989319) (lf 6272640659568023879692) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 114361961480254) (lf 3227913) (lf 3227913))) (node (node (lf 10805715081) (lf 1008900880973791272) (lf 10805715081) (lf 10805715081)) (node (lf 105564995944592) (lf 8412724216084984234060) (lf 105564995944592) (lf 105564995944592)) (node (lf 123160269275294) (lf 8559982887014198624278) (lf 123160269275294) (lf 123160269275294)) (lf 3391803)) (node (node (lf 10671595675) (lf 900814488306352172) (lf 10671595675) (lf 10671595675)) (node (lf 12685107357) (lf 6051162634893771505672) (lf 12685107357) (lf 12685107357)) (node (lf 66527500755045) (lf 7969885237237047148570) (lf 66527500755045) (lf 66527500755045)) (lf 3408249)) (node (node (lf 15100813457) (lf 918839882200645684) (lf 15100813457) (lf 15100813457)) (node (lf 1679493) (lf 7305658325498614562824) (lf 1679493) (lf 1679493)) (node (lf 1007699) (lf 8781695104366632828964) (lf 1007699) (lf 1007699)) (lf 105562176487476))) (node (node (node (lf 352267) (lf 1008892084880834588) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 8412724206189379584058) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 1044936278015803404) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227925) (lf 1071984267011932264) (lf 3227925) (lf 3227925))) (node (node (lf 12013756563) (lf 900819985864507432) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703204) (lf 15435874390) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 141302345375905) (lf 7969741119849947774998) (lf 141302345375905) (lf 141302345375905)) (lf 3260743)) (node (node (lf 51129237020685) (lf 100067101294636) (lf 51129237020685) (lf 51129237020685)) (node (lf 864796144299327646) (lf 7453151213295266594824) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 66527500509225) (lf 7305703374689027883040) (lf 66527500509225) (lf 66527500509225)) (lf 85770966892555)) (node (node (lf 15235113123) (lf 123151745466420) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 8781442887394336833544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798647) (lf 1071957877524906022) (lf 7986798647) (lf 7986798647)) (lf 100064618692662)))) (node (node (node (node (lf 1204359) (lf 123154362794070) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 8412580088802280210486) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638012041) (lf 972891877848842248) (lf 15638012041) (lf 15638012041)) (node (lf 1153058409375531192) (lf 8560081977201117233194) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 253969) (lf 7527172387765978988572) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 1008911876761583680) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769417) (lf 6493992585651732906004) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293473) (lf 999917878491463768) (lf 3293473) (lf 3293473))) (node (node (lf 819742003734659206) (lf 1008916274136809512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 792708309060026376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13134604257418583777316) (lf 8191210135125922136086) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3318163)) (node (node (lf 4228112407) (lf 918828889097732140) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 6272586614173472079880) (lf 106115288670369) (lf 106115288670369)) (node (lf 893005) (lf 6494001601647080685604) (lf 893005) (lf 893005)) (lf 100059182333959))) (node (node (node (lf 9463472261) (lf 15436144742) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1035927976699150390) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027432139) (lf 936831195260567564) (lf 14027432139) (lf 14027432139)) (node (lf 3187075) (lf 8560145030894435418160) (lf 3187075) (lf 3187075))) (node (node (lf 927828394321723526) (lf 1026906484061798428) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3288719405) (lf 1008916274808094792) (lf 3288719405) (lf 3288719405)) (node (lf 14966939803) (lf 999913476418420756) (lf 14966939803) (lf 14966939803)) (lf 3522861)) (node (node (lf 14564139169) (lf 15033172008) (lf 14564139169) (lf 14564139169)) (node (lf 105016045559979) (lf 1044931878828441648) (lf 105016045559979) (lf 105016045559979)) (node (lf 135805324288167) (lf 828753601236353050) (lf 135805324288167) (lf 135805324288167)) (lf 3441003)) (node (node (lf 53330676293649) (lf 1116987273641803820) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 6125057697579801018376) (lf 15235375299) (lf 15235375299)) (node (lf 1958094) (lf 114361558663204) (lf 1958094) (lf 1958094)) (lf 1138728))) (node (node (node (lf 1237127) (lf 774704901304713244) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 8265042167208377647162) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 936839991353720844) (lf 14027448519) (lf 14027448519)) (node (lf 3178765) (lf 972886383511928902) (lf 3178765) (lf 3178765))) (node (node (lf 14027071633) (lf 1116987273641295912) (lf 14027071633) (lf 14027071633)) (node (lf 12886352016) (lf 1026932872340865100) (lf 12886352016) (lf 12886352016)) (node (lf 12986944728738600517664) (lf 7969714098252183502870) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3309887)) (node (node (lf 12550660251) (lf 1026915279751774252) (lf 12550660251) (lf 12550660251)) (node (lf 864795044787617948) (lf 828739306377019400) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047274569) (lf 6493992592248802672672) (lf 7047274569) (lf 7047274569)) (lf 3506553)) (node (node (lf 2617548835) (lf 918844280247222324) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 6494019600652427411464) (lf 1630279) (lf 1630279)) (node (lf 2023651) (lf 7305703377987562766374) (lf 2023651) (lf 2023651)) (lf 125353386082356))) (node (node (node (lf 1400971) (lf 7379517370382741323804) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786292748) (lf 125356808634426) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1008921229322190992) (lf 7969903243938975268876) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211543) (lf 8560181067388035842110) (lf 3211543) (lf 3211543))) (node (node (lf 29139004465157) (lf 1026920777309929512) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 1026943867457142880) (lf 1499191) (lf 1499191)) (node (lf 1153045214162190496) (lf 7969759134248457289750) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3424585)) (node (node (lf 88521223397517) (lf 837764095804915756) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015844192414) (lf 8559955857719852957704) (lf 105015844192414) (lf 105015844192414)) (node (lf 136904835899593) (lf 855785095008075808) (lf 136904835899593) (lf 136904835899593)) (lf 85770966990876)) (node (node (lf 29140078370853) (lf 1026943867054456884) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 972878683709308936) (lf 1646665) (lf 1646665)) (node (lf 16577781943) (lf 8191210143922015158310) (lf 16577781943) (lf 16577781943)) (lf 12482723851))))))
set_option maxRecDepth 524288 in
private def p26308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32402a8f849e6b03ac02b8f349ebf17ac7af4f158bf63c527e4c0511d993b5606f8ed4813b01ec04e409980f6026211dc061047510d60408434847f018411f423d80c208f2120c061048109b603f826c84cf01fc133426b80fe09aa1fbc06307ed047e02f811e812f01ec04b409580f6025204dc07b013501c602e807082c701f40b143f980c60fe21fdc06307f53b8e1de8ee29d9f010c7674f4381b63d0a358c6b104c519d632a87650cea040a7c2cf8500d13f1e13782189f8b111c23e4fc38d9a1af63a686bc8ea3032c3a84fc188923b2a1d1c3a30c6616a410e4fbf855a03341c182d28dbf18e41ac8eb88db7149c1ee43fd80c60ff2355c71f0dbd0ebe35587530db50e9e1d7862f074d1a263b186889f7b01cc06382770076021a7ddc0e702213ee619582de9f6f079c10f454588d615127dac05d008601c2337c4690aa102ae33780aa9f6712e427f4fb18b66294a7d7c0e108c202fa325c64b011519e63a186789f5b073c1d84fab870607027d4c6f10ca53e9e3a786ef0dda0e227bbcf7703893e3e1da8f8e9f4b1bcc382c7650e093e8e03f80be9e7b02ac79e81129f43018405f4f4d833a01d47a64f9f81660b6a7cec3030d593d3607583031e993e6e019808a9f3302cc16f4f978cae1ad27cac4f509013e4e02a81129f2302c416d4f8f8b1a10ba7c6c2c905962462334c6690155088e11182329e8b07a41534f2d80aa091401b80688d87195c36145c38192092415586ac8a8b15142e146ad80aa3d1438f86ad0462002c0018f2c9e8b015432d86851e891b763a186dc9f1709bc16b4643802202ac32186408d6f1c7c35b4f8983d20a8a37dc6e10df5192e32580aa9f0f07a410c466b8cd602aa7c2cf4f03811a3e0f3868e9eab01347aa43378cae198a130c33704c13e0e0d5837a9f0301dc1304f7f858e0e227bec29f054a3dee06982de8daf1dac36b467d8cfa1d8c33981029ef301540648195038204447bbc6810d353dd605882de87eb018c22f83b707e93dce06e82de9e9301ec06982931e913dc60ec84fe9edf1d643734f6d8c0a3dae31587570ed61da27b4c6cd0d5f1d343574f67895e12227b2c5790a553d8e16783848eb31d6c3ac46718ce202aa77bc5eb05ca0be2358c6b11dee0b4a7b0c1d307593d7e17282f69ebb06ac1bf4f5b8aae3afa790c0d11e413d6623685be9eaf118c05f4f5583ce0862359c2630156190c3594f538ec61ac27a8c7530d553d3e34d86578ea6195a3a8c05904921d427a6c05701563cf408c46d58eea1b527a5c5eb05ee1c843024751806a01a2330c7650cc117762ee87510e553d2602480949e771d9435946f980b23d22353c19302d202ac044864b8cd21d8c32f463f8d4e1ab431f864b0ca61be479d466d8cda02aa79dcf3b00d91bd63a986f49e93078c1194f47876a12441f84f4580d200040884f4380863b5a7a0c08108ba02fa79fcf3d0155192632480aa8d031d4c3404f3d8d021d4c33646498c9219ba362c64b0d893cee00283ec9e4301ec0c18f2084131d8c33e4205840e259a100c201041208144af4f3980ae00dc0648f3780d23c8e0558f230ca51a3e030830f04751a0e3a1868e8c93192434181109e533ca43534f3583360442384c7630d4d1a2e3b2868a8de31d8c37846438eca19aa003c1530d161a3c32186490cd61c24055800708553cce34b81c29e6303340e08f2f81563c8c34b4f2d822201a4795c67d1e531d8c3294f278eca19d23a8c7750ea109a603f82689e4b192c356473d8ed61cf2111c6ad0156192c338421b8436006411146c185a602ac3608f238ec619a2790c04701293c7e058837e8e9701840f3823a8c9f193c3a54f1d80c60edc1fc4f1b803600bc10c4ec5808a3b123b3c7670c551c8e197861a8da7127c2b887228ca319443694f1983e207cc2f24f17845a33da78ac4b11e2715f430b4f1181f60512783cf070da91c863ab86c98ed61b22326c7590c9a1b9c1c244e18c56138439087689e1f17f431b832d0c353c3677280309e17125c24446e3870e0c2437186d18eea1b42390c76b0e413c260de83869dcf0be4365c62b1dce1b2a303c5e70c0d3c1e3ba87549e0b074c27f47118eea1c42781c34d069e0bc41334f018eb61b2a77fc4ad0c6a185a391c603090713743ac875b0e4511e623c80b3090507ae0f581e906a13bf603f81e904cd3be677c8c1e9df718d430f4ef9984610046084ef78ec61b0277ac35506a13bce1ac86329de3018c1fa4eef8e861a0a776c0b7017600c2775c59d0bd2147c774c62b0e5e3b9e3ad876c9dcb07ac0f685e49dc7018c23283f49dc3018c30b85fb07f93b7e23680be9dbb18dc30f4edb8bf6187276cc0af0172076a76bc05d084a01c276ac4ef1da711842404ed18b1616142fd85e49d9f017406c80709d9b017420f8070873f03741cf82de9d9713dc3194ec989da18ca763c45f00c6103c1db83f69d8b017406d841d00e13b0e1ae86329d830d6c3194ebf8bce181428c8ebd8eae1cb63b5872c9d7718ac35e874d0edd3ae62d6863288e311c423b80be9d6f18d41978eb58976186a2bbc5e70aee127c3044eb38bce17cc3034eb18b420b2c2e64eaf8c460ba41b18338952b167c264843895172a5424d849d15152a56544849f15293ab67568a27093e28ea756c49b093a28a2755c2cb0b4209f2301c5e70c05) (q (ReplayFast.packedGroup 6 0x38ae03d807d039e061a680cd011bba0c0c7154ff783263fda874c1d90761439e23984fea1cb1d5c3648ef6a1c70be436787610c0d43862d58632a1bf01ec03f82a3053a16ac86050dd8a32436e39886cca1b30b8c17c50d79e023d7a262c0b7016a020403e84d7098943563ab86c91ebd434e36787612199433e2f390cea1a3141428c50cf9ed643362b98604a19716ac10f50c98ad61462863c08100fa131a862c71d0e62145a861c2a3015a0b7a860c015004e087a39cc7390b1d42fe311871698e331c46a446518be6194285ec59f0ed935fe3678d7e8ca30c2430386510ec142ee05682daa173193c38e4d7f8ec21812638cc7102d235fa85bc1ef047942d6025809883eb07d40fb85e4a16701dc1548670a163079c11e5059a0b20d7404b50af89ae42b6058847ea157038423f50a980b2077c31e50a781d63cf2852c07908a619a2851c2551be9428606380cd16a9427e26d8c20a13b032c6da509b835642661a3816281bb03740d380bea12f11ac1fd50958b3a4192849c51f21233af4302508f8a0a1472818d0310b1d42362e4908b8c9e1d72370c6e10cb9315e15482ab18ad05460cd80eb02a14226392876ca10f190432a4f3d80ae3cf2842cf971f01420e139908183c63e0283fc0510a4e087a83ec051006141ee0f082751f0141e628890778bfe179283ac2a903c209c41315073835203cc08f4f3f832a3cfc08b50718532034c04c506f9e021b9a836c37105d60d2a835c093031d41a62b9856711dd419e25d8efa9ffb07647fe50658a061462831c6370c6541860778162a0bf12b42444ffd89fe13f41d88ffd075541762f5871ca0b71c7432785cca0b3035404c50578b2e40ca82ac5db0a2d414e2cf8646a0a3024c0ae818ca09f1b647808ef6a09b1a543b6504b8ebe181a824c59f08751436287850d006140b6265902ca08f057426150459ede0e1a821c4970c0d41060848488a07f0b2c13f503d86aa18ca39cc7390e3940ee31585cf0c0d1d9e3b382e50daa0cf281cc3530c6540de7b58602a06b0b9419e503380f201dc81550318eb21cfa817cf6b0c0d40b603a807302f706f40bd502b8a0a16427aec3471eb9002633680090465115603c84550cd140a600b8218a04f012c04b5025809a087a800c0df2001408e1f68fa900d9408601c8057018a407c3a182090cbd407e0b88086820300f4080501d835203cc0b1501b816616fa80cc0d91d9b01147665017833e0c0c088501581c20b6a809c46109ad404614c839ca01f13d423c43a585be0e761d2839d0c650a8614c82a0a01b077c7968f29046104060ff8100a017038416f500982d20702803c05f035e02fa802c3990c653ffe1bd837d06ae3ffa801c0e108f9400627781da9fff0bac1a8437386e602fa7fec1b31f5d3fee0d98ede9ff303b408f4ff7806605a47c24ff588da17027f9c46907f93fc61db8fef88d23bc27f6c68902a53fae17283389daf036c76b4fe9806601a27f3c16d02053f961ee802f043d3f8e22f8ef09fc30bdc7efc6c91fbb1b941c24fdb9dca087a008c1131dde00427ecc45f08f50c9e06883269faf02c41bd4391872218ca7eac3b71de13f4e01783dc8233124408c4f338cd23cca7e8c4e7090107ae0f582189f9f19dc3364fcd876e0ff27e5c02104313f0613780989f7705940814f9b8ea23e4e01a86748543112404c429d854218c414e4f8f8b3a1c5a7a6cee90a391dc63b886629e8f035422380989e7319d403446b180ee09c40f086b09e6b198c33bc67702053be631586ed070d1dd61dd85e48537012414d844b01311dce0348f2b1e691b1e18386d10d8d1dc632b80688edf1db439284dc8ed7037c23d47698e1e1db2193c4811f8211f218fc31f0bc20c9a003c079000d1ac615486b08c9701cc325422380b2088a353c0c50d4d18fe02d863e8ecb065479c426180ee09823b1c0791f1d1d6e15b8f4c8ea7114c7a3474d8aa63be23a1c1951f751d060ca8f928b8706542e1473b80e63e6a397c04d043101b602a806c80d30154034406b80aa01aa037c05500dd164631085908b1f18842c7451b8bd2146a28ec5e90a39054603a815084630164118408b80e6022a131c07704c5054e03a815287db016c1f6408780e6021a216c07908590fae02d83ea87e3016c1f843ef80b60fba11ac059046908de02c823684670164119411980ae0462089c0570225045602b8114822f015c08b411180ae0442215c079085502260398088811b01cc04642fb8bd60bea17cc5eb05f10bf62f582fc85ef17ac17b442f80f210ba302c5e70c090ce63118338867b188c19e433b8c460cea304c5e70c11147e2f4851e8a2f17a428b45198bd2146237fc75b0dfd1c9e3ad872e8e2f1dac3b4470b8ed61c2a35cc76b0d711a4e3b586928c8b1d4c32247038ea61c5a33bc7530ced19a63b186688c7b1d8c31e46ef8ec61c0a376c6ef0dd91b3e37786ce8d7f1bbc35f47258e4e1c92389c7270e251c3e393870e8d2b1c9c34a47398e9a1d0239ac74d0e711c363a6870c8e031d3438047318e9a1cc238fc7750e751c6e3ba87348dc31b8438d46a58e3e1a9238cc7430e311a763a1869c8c831d9432046a18eca1a82315c7730c551db63b8862a8ed31da4315471d8ede18aa323c76d0c55133e38e84ce8023191c00846458c8a0042320c641002118f631e80109f0b) (ReplayFast.packedGroup 6 0x1144360516980ba0084137826b22ce2d5c1388b5a867f00843d89161088a111c21f8823198a2e5c277806300be01748058ec9182a0d5419f87c7184e45a413b8bc7170e123c5e647c78f8e0b3c3ca516d9afe436219fc06300c2017c02e805317d62f4c5f88bb517162fb45ae8195091e01e422880c51e7e2fa41a0833f17422f7c15890a6982b1ec42228823198a2e5c21f8c151d9145ae02e8c2722ce45a6031805f00ba2d9c5b0848f16a1459e13982771781309e40182cb0f91305605c8181098d2fce13a8bde972f0ffc05d80af00c601740108c27180230545cb8401184230ac8b091650c5a18bc31c900b100611f45f9844705960a9c3e45165826a13f28b1c44508f9457e05782da9fa30574175834c998b12bc411c7b1090e208a415c2451b7d208e1ff80bb017220ac26b8822905702ec05c805d1056135c613482b86021fc4662882a998f0c0c73c4cc5893a207a65fc06300c2381265bce91080e3a523d8c0630f6232cc02e80630f6232dc02f8b7b09ce13bc0a24b7b87fe444a3d8c3ff017602bc5bd840508061ec46628cc11fa2331a3d8cb7b06020ffc65f91130f623cd465047b180c2329c12287b0997f0ffc5bd8403197e457c2578cbca2bf139c2444cbf997e2df48abc43f09812df605d80af08f92dee02e8b7d00be2dac5b9830122ae2db409f8b7b091e2de4277881ea2af017402f81b5028a12bc02e913516f90c061ff80bb015e017426c830122ae45662408b78a2af13643f8915706020ffc05d80af00ba45642408bfca2b304e4180805d017602bc1ff8481183d44c628285970a3134be285852a8d4f00ec353454fa2622f72271c0af0b1616ac16d448387ce08ca180c483060204e48ac43018a9e154c24183ff0042457c20191630c121d7c39284e309ba132c8b08d2e8427077c15580370192170c03483010ca6195417c87090d42084c11991398a06145a7c2c2b71f3934be05d80af00c2017c2408d2d1c1e37340ca8037048a3e141c08d2f00c2383c02f8d2d0b860bfc89c5163a2be100c2a7848307fe1fc405d80af00c200842408e0f22c2373412287b8a2c3149c812515f8fe2455c1ff80bb015e018c8b0454f890645641ff80bb015e018c2a7915f080e121c8b0c4811d21457e3f8915700c604e474b454f8806101424183ff017602bc24384811d41120e1ff80bb015e120c2a7840522bb120466047ab8d920bf22a7c3ff017602bc03187aa8a97153c2ef854a89070ffc05d80af00c6120c3d5c4811965120e1ff84032226120c3f8858a8907018465385530fe20f542938ca1048a1ee43d586090992120a8acc3ff017602bc8ac8481195d456624383ff017602bc8ac87f122ad456e8ad84070806398a8adce5f080a39ca8acc4811cd1448688f9120830b061404a4f358a4e445269cc1711e6931166228d3902da3122622c17102ce311279fc303056e3cfa8abc49f093220928aac3d50b15454e1da842aa2a302e48a7c38b06f945363ab914b8d920bda872c2071ebd2e6e872860896a72d4c5aa816d17352d4e0b8816716a5452610685a50a3d451e29283dc9e6b3cd40445023801e000c811456580c601742b283e9182d44b61ab912ca1db17f419690ec9fc30b8c7f05145859e0e22670c48f19c1450e031806100ba2f5c6d1cda3049e377a8a0c06100ba2f646d2824f1bc120ce3f9822d106544fe121824517e144f684a913ba1b60bda89cc0b900be34b4749c30306fa3a12697c2df1c991fc689a87f1066212d469780611c2a017c6998e9f104e2e5c3f880b9065e3a4c3d0830306fa3a22749c2491ca3402c7284d2f896a209c5cb805f1d2634bc41180bb015e0f2c23f4e938fe20cc40308063104e123c7048e93096a2e5c3f880b9065e44e43d0830306fa39f289cc06100c638241248e45a01639125cbc06300be01746138b97091e305289bc2cf10051fc625a91350fe1208e02f8063017602bc2408e9f1a5e3a4c201848f10211fc602f806300c239c47358e611a2e37cc24791370bf617f441187f1045a1eba89bce7100c6398402f8d17091e186c31b880320161ebc1678e34a26b02ec05c84d6a26702ec03180610bf616fc2a7513184862fd2897c013004216a42d68220a0d70d74835512d82ba0622895cbb304962ed2894c0af05bd449e12682551acd44961a983aca247018402e9123224a36941268bcaa24b018402e824704a62f62891c06100ba308c70982451ba14486030805d17aa37741278da0a23f09241228daea23b018c030911b8a16153288cc06300ba2fe488bc2491c5944560098021043d444e05d80af0901088e15582228c7f18fc11946e38336067437151119166126c45b510f83be0ae41194d7d88d60fda6b8cd7d049235c2886c0b30b81442e15780c70cd9442678c823aa20f0d5c3195105815e02b41dc9103809e00c2880c0cf00e143fe822860883030604830506d86a641b287ec05f00ba07640a250fb8eae1cb428b4ef38c723bca87cc5050a2d43de2b390f70e6214642e885db0c0a1c8417d50f78d9a1d7417d85d30c093d86318862d1ec143d63a385cca0ab169c0428a958e3a1c3421e47699e021c9c82a82f887a713243b48a9485470d742d6809305450f0e1e183d3006143ce025809ca1e337646f6858d1bed1d263938748a1df17ec876c6370c3143ae31b84b50c35))) (q (q (ReplayFast.packedGroup 6 0x84e2018212850f0ffc889805d071e0a44180833f0662138c143433f80ba307a180c45700c2017c02984031b2e383c6968e85019212443be8f3e85230ffc8898063052232dc19884e285231344031805f00ba2edc609909f1722123440f42878802100c6114213880a3a820c2c7b11046331419f84ed0426100c0c282871cd20e7c27f428787fe100c276805f00ba1f1c31984f70cca052a0c2c33f0426100c3d88823198a13b414387b11046331419f821308060a4427b840500c6018402f818522b6367470b8d351ca603240ca85c304920aac7ce82ff22a23a2a0c2c7b11046331419f821308060a4427b806100be00841808cdf1a1233dc8b08249055633ac1a08185188209dc3ca434180be100c0308cf703be032405c805306aa060466a807503263cb43298709090619a2180c7b11046331419f8213080613dc18083ff01720184011801300420d046f18d7b22c203240ca8db7006e09140ef8f2d0ca6195432c8f530d421a740e181c507020d0c13783550422060428a8d4707ba05a42238c6c868705940308de3030a0d7c636833502d2351c1a18e1d056241ea1a0c7b11046331419f8213080613dc18080610042032c2788d6f22c206546d38037049e01a432c869d038607141c083831bfa0ddc1aa8341030a350c0b48c6086ef02e4030818106ee350c17f877289ef13bc09a8e7089e30cfc1098403198a1ec42b28437087e1564223826f09ee13c403c8c7e8ab3331419f82130492159420187b107fe06142ac83d50eb61be463a82771b811d6e009802104411be63e687a68acb0ffc5be455984921e5227bc2ab0492100c0108437087e13c46268c7f22c211443b28c5289e3092406580330ee10a46276829107fe1f1c319429188060a1e3ad8e6884271ec44118cc5067e13b403182130eb63972109c7b11046331419f84f109da0ffc05c806300c2017c27784f71cbe349c7038d91019206541098e97049a1f1c31982871c860aac2e18f9d05fe453c73d428780c600841cc82911b9200dc03180611c0e093405780690ca6195438486a105ba077c13782870422389c2ac82b10df10a46148872e8427154c662805f00c613dc69388230f620cfc27884ef1b22065406480611c0e0c0401091610812372437e8037048a077c796872d0d92195432c86a10d3a07141c0900b1c86170c10990d904f2083a27bc8230f62331419f84f109de017c02e814b067e101c41187b1198a13c427784ed07fe02bc031805f002613dc6c98d29019206543d287c70c66159482c810918fa2d9c8a88e7e96cf017c0318d29032a03240308e0b056e0c0c7ce87ef0b861e0c1228e47010a372c14887c28acb017c0318d2900c2382c8a88e7f056e3e7412285651b951f1e05d80af22c51e9602f80631a52018470582ff0b86391c0578fb88ed3091480644f7815e0ffc05d847d086e208c3d88cc5067e13c427784ed0042458422284470c6613dc3d287688f4f0b2c3d3476987fe1ec43e6802122c20cfc20383d50ed11dc63b8873a8ed3162c19787688f4b0af412491428ed30af43cd87a70f661e84165859d0f8e1da41aa829d0db21e9412e8eae8f9b0cc48aa44f78c6602e4031806100be13dc81c838b0732060471d8ddf1a0635dc6358db11a8a0c0c0648033048a1dca27bc06300c244a46ef8d7718d636c406480331e5a1954330873b011209bc13a816502d2386c1af83431a8913c6276806322ca3982276c0630c7213c427b87cd09da39123e6c0632252390227bc639080613dc27691291c9913de7288e9e89e30ffc05d80af00c2017c029802101961f34202840316ce09242788e9f1a663a9c8b084f708fa374c6cd8437088e00dc0ca83e7190913c631c80b900be13c42768d971a5a170c17f8e9296cf38542768e0e8f9b018c03087cd1c1213b465f47cd84921eea19fccc510461ec419f86a700c601743a6806100422f64611916117961d6c31c912917de090c3dd475b826a13fa353c05d17f90cfe3d88823198a2e5c02f805d09de052c1ff80bb015e0cfc23e43e78556077c13b83e6830b02bc009818487cf192c04583e70cc63d4411946658732402a111c24304450cfe3d8833f0acb00841ea9024867f0c043d88823198a2e5c21b843f088e111419f8665015e159416f806300ba1d6a2b2c3010f62208c6628b97086e10fc2238445067e199476484ef0176018c0308c1506aa1a9c1a185bf22d61f242a587950aca1f32353c06100ba4284029810917a22f245ed8bbb18362d9c5e68bab055601e422886a697a3018c030805d17ae2edc5b08bc7174e090c0b4877e9793018402f805d08022e645ee8bbd183a2eb424782ab032a01e422890a68ccb13bc2769039179219940108ef30e5d2f26031805d1d920e643adcbf517d610045f8433f888a111c21f843710461ec46628b9709de13b418080b900c6018402f805d0042458419f90390cca3b241c5839903022fa45f58bd317e22ed45c58bed16ba2e842478451018a1d6a332c381057a19943bcc359054d19968b4805d2142018c02f8053004209ac3bc8c5717a219945e38b8717622f240ca916f08a23cba332c06100be017401d808b0cca199c34e86c505a6090c5d98b8922df06540e24bd180c2017415582a917a1315e02e90a100c6018402f805316c22d545ab8b6316b22d4462b81950486) (ReplayFast.packedGroup 6 0x18c1c7909b1ae63e2c158c06100c635ac0f182b101860ffc01180131f021ad435b86570cce01a4796873b049a358c21b86db1b251e9e0c2806300be1dcc66d80e700c235ac1d180b9003e1d4415586531ea6082480b8d8b0f4e05943e48c49188a426c0b18d73066a420a3e4c18507461dcc03187a702ca02bc0098097088e363a3d3c06300be336c07380611f3635aa3b9c7730f4e1f241d1818500c6018402f8e051a4a39043d887508f9b039c08147c98f4e1dcc1d1818500c6018402f8e5d1c0a3494073912907020e3c6638f788f63039c7c947a78ee60e8c0c280c9017202bc031806100be007c009816502e2059c7028d2518f635540ca809502c609bc19a87a71e920a246e38e251e5a077c15890848f4f007c05c8163066a017c0318d2500c2381472087a70ea209247ce86531cf23d4c84d90811c491e9e031801f05560adc1588e3b2136386a389c4af09fd124e2f884930e26412a3d2c18501f6017c02e81428ee70ffc05d80af0ee612023cac68101ce1d0c1148644866f0cdc3a84455855e11523bec2451b611dce0c280fb00be017425781448ee3004c7e54753815e0e8416b456582e21592356c0af00260a3404a46a780ee078c320466580721596062808889ef03ec78543a3830a0e8c27644f180723f9a276c0fb09110e8e25783a2889300e41f3c0c51a710e8e1ff80bb015e12041d1433f8606170a15cc27701150a4627a9112850f1d743044185850e06141ff80bb015e112415c8487067e0a442028cc106ef12bc23d429180ba0ffc24380bb015e017c5b58b7f09222de423d84ad05210cfe14383ff0046004c15c848707ba11240c280bb015e017429384af08f62de4030805f192a329c6508491067d0ae61438487030a11241bb828709a213dc1f384f1057210148ab8cc08573068422b80bb00c201740298b7916de13b45bf843f088e13d42998b77169e2db43a980c50dea19b415c85bf170113c60c28449050e0ddc27b83e70922125c2a9861509e21034380875d0c122092278c28706ee18540c2844909ee0f9c24881a108ae0ffc030875b0aca13c42238443194e32ac3b98cba89e301840298c37186230cc21f8c3500f213c22b2c3ff08ae10dc1f381a10c2a1d6c2b2843f018601cc24881a108ae0ffc2c585890a4e14b4332806100a613c464e824f0f5d19960308053194632a464f87531f523cb22b2c6ad19550f9e21b845707fe017c64a87c7088e13d42798c2f191618cc0cc83e70cca32421f3c05f00ba2dac0618033080a32640308c8f00a6004c010824905560f9c32586a7191913de22483ff030a017c27b84912226325227bc1850892115c1bb83ff050e018402f84f7080a15948898c95194e06843b88c370886112c65d86f919561dce03c805309e11dc61ff91130c2a10dc3568cab0eb7138c37cd12907430e8480246ad818600cc0308ca700a6004c010824905560f9c3258ca10d4f09bc293821c8acb02ec057915c89ef017405d80af22b113b60398079169e110c5bb444980c611246598487050d120e12f8eae88930a1c1cfc4af16f50e7636782fc86ef0ddc1ff8287017602bc243839d1f2a326a1cec05f00ba06d40a14377850e121c65743438be2181a19fc2450f5d0a1e0c2805d050e0ddc180833f073a307c1d184d100ba122c1cf881f026a0d0a1d1c06300ba30421cec06300be0e7465f83a31a4a390424684828747018c748439f826a13ea1cec06100be100c7078d2d09da39321bbc287030a13441ff80bb015e017c029802106ee11245bd83a3080a100c27b839d192e342469a839f019609243e391611d9633ac23e8cdf006e10dc223819907ce31021cec185073a0e8a27bc06100be0e7467b43a3830a018c030805f0746381c27b8cf287470614143837708922dec26883ff017602bc031805f00a600841d18d271926340c203839f019609241558d290f8e4584765847d19ce336c21f80370332348c03490a50ca50e8e0c2828700c60e8c72184f7891a209a1d1c2ab06ee09240658185034211245bd84d10d5a3e7417f83a309ed1566302872105f113de0318cb51cf6459405c863906f913c60658249055619a479e8653000201a2224c37700c60a1c0c2806100be112472f8d151be238cc276c491090709243d7444980c60614030805f080634446f59119074712343d74377850e06141ff80bb015e018c030805f00ba0ddc5f38bf917aa2e345ff845709160aac0d08b7b08fa111c5af814b086e1df402981d910060b2c168864b00023cf21bbcb7b030a018c02f805d06ee304c5ca839d8922209a1bbc18506ee0a1c268839f07fe02ec057806300be0174009802108fa120c5f58b91091a0e7431984fd0b5a11243e48c2704ce0e8c5b044838916209a1cec63907390e8e1d19166873f18bc8b24377850e061426883ff00c6017c02e8b7116ea2dcc5b584910f8e0ddc1ced1370f5d0dde05d80af090218e4319839b09f90a1e143833f07fe0d06057911320161f1c77982da867f018c19f8cb3080632f219fc05d16f10a1e0c28287067e0d04180434389b62ee21a0c39922510cfe317863109a20ffc05d80af090213f41ce900a850f0ffc05d80af00be0174143830109021f1c765814a8603018c3538e5d080639a2143c185050e0e8489442918ae22092143c4d10c6604d427e82872251)) (q (ReplayFast.packedGroup 6 0x2dec5c9422982e2199a111c24905563cda045c1df0445002614c818501121cec004839707fe04fc02e8023002608a41ee84af086e08bc148808b18322ee45b2844b0456033414b422b81ce017411582978df22fba115c195076a114403c8053052d022e1ff813f0452008c00984af045e0a441ee843701ce0174029808b16c608ac5aa429180c201745ec808b16b108be00983ff00460f7421b80e700c2017401c822f07ce2eca117c01307fe008c1ee8437017602bc02e8053052212045dc4229827e039c030805d00a60e7c0398039045230645ec8bb908a20ed40ca8171018a040c14d8673041218f4117874284530ffc1ea822887c342242724291807201cc0738195018a0a442b2439f827e039c1ff806100ba014c1cf808b04522d8c5aa8b59086e08ae03c8451076a06541158b5d019a0a5e15582970e0a10aa1cfc13f00ba2ee45b2839f17de004c1ea90710df10e7e02e8c1908a201e40308bd901ce0aac1bb8491184212bc89a439780460e5c05d8434872f022422086f9072d0a4633186610d020a5c08980a907c20a421cbc44307fe1cec1cb800900ba0e7c0398b64873f0ffc39d83970012022409f805d1772110c21b83ff0e760e5c004805d16ca0654004818501ce0a64030805d00a605c406286650cc20a5c5ec82ab17dd0e5e21f822886ef06540668f3c852f19fc14b866a86833e0435b90b28537039c7e7429787ca044a115c3ff045604fc05d80af08fa12048af84e709e612ec2d680b9015e017400f83a10c660b741ae829706aa058c5a9878f0f0e12442b88c2a8457185480584e3074108a605d80af06ed0026004839f0e75089e039807918b9002614c8405030a00d439d8089027e0ffc03084af072e032411480091c26185411380690eb63cd48a0422780c200d407386530caa08243778f270e821ad41f083e5086e110c2158e0c801303241ff8053001208ac113861505363cb4278429b80a6002401a80e70ca619541048f270e821ad41f0844b08861be47258db500f242a2113c0c9080a00d407383ff00a6448c6e8806903be194c32a82270412110c3a08e9b07c201e4320422b80a6002420280af1e6a0a6c72782930ea500260ca80c901ce1d4412482ab0ca6195c10487090e820fa41f28008845310141a082291e6a320a114c40500c208a479a8e12845305c403980c9006a014c009802107c601a4114867f0cc23f1c0434229832a032401a80e70e861d04115822907c20f9432143418192101401a80e700c2014c33a866d1c260d046e84675819202ec05c806118be3144796865304121dcc26b8c808cdb185406483ff006a039c0b8866d1e721d6c8a0466d8c2a03241ff803501ce014c1a083e30ea213c63ad8db487c705c43d8434180e60d021cbc3ff080a00d4073806100a635b46cc8397189601cc0618f351aca0d060ef83411e5a0f848434397872e3cd46b2439780c235b401a8053048a077c113844b08861be46ca8d7900f20ed484387508683077c122807301863cb432982090e1242a408983e3014a08ca193c48f104d0c061c484e50e4a1baa044c05d01121f245fe4291807201cc07381950aca0314331865f0d021914334822f0221022e05d80af1f89022604480c90196030c1ff808b1c6231a41938d748117022406480c30532100c1ff80bb015e022c23e8481088e311c27a8c74811702240618c730192022c6c14227815e008c00983dd01321ad428a826f0cf61a94108408b815e0b7c80882da81130a6420280610112022c6f78e6d1e5a3cd46df408b830a00d4044806907fe022c1a08f352241022e1ff8299080a02ec057808b1cce05b621f847c81170a642028089030a01846fa87511c6e3cb46e1805f1a32039c031915b006a01a41ff805300f211441da808b0cfe0a446c48743032a1e54115866c8117017c68c80611bea02bc02986410d4e08a41138e230c920a140ca819f05ae36241c98e5a81130a642028185006a0ffc05d80af00c6018402f805300421954330808922b637d468c8e6d0f4a13d4073847b086e10fc2238e6718ee0ed404586a704de099c71140898ca6082432a8299030a018402f87a50f920c046898def01ce405c72b86ad011213ac3b98e6a8113061402f8d1301ce0ffc7938661006a02e4011801f002602241ee86b50a4a31cc08184f102ca0e5a044c0b9003e10dc220844318e602240b2816d072f3b646a683970ce91ab60c2829900be344c07380611bde19547938653006a0ffc02980230026399403c83b521521a9c6df8e210a4e0f7408181650d5a44bc22647c98f4a0ffc05d80af1f2a01740c280fb0f4f017c0a44773834212440894675a072058a14cc77300c619d414c83ff052239723b9c18500be19d402e80fb029119d633a873b89da061236dc3d50b091ad605780131f76025a193c0bb015e004c193844720b119d609f82988ccf09dc04343a385960e22158c19f1f090a661d1818500c61dcc6c087a71aee0ac48af82990df10ac6031805f19b6039c0308d6b006a312406182b10cce198c043826f0ee2358c33a8f2c8ccf0ac4031805f19b6039c01a86768563018c62480c300be336c07380611ad600d405c80af003e05946228163066a199c6c5819f056e0c0c80b8f9d0d0a09143558d6306d60e0416b826f050a0ac46b94667803e02e40b18335015e) (ReplayFast.packedGroup 6 0x1b3c17b85d90ba640ba74fce9f0b32166c4cd4e9f95b2169c4d84e9b8bb20bda749d0310c09399e17185f3060d394616383849b0302d46c0401d80fa00747134e4d85e20d2a2a5cef10a95278624d89e08b1f14242d9858e9c97119c26b4e458ae215cc4734e3b8bce206a4f8c5a713e1389e1a6834f00fe0bc2712c07d00fe0d3a178c2f105e600c270dc50f03f1385615b87689c1b132426e4e098bd63b9a6fec7612075374e06a84809b4717c42f98a3a8edf13243b74d9b87aa1a9a6cbc4b50662187a6aac5951aa9365624d849f157536462bc861c9a8716546a14c8182123202646c3711919362e0ff82f69b1315342a48d8388d63bc26c0c1b31e0532fe12e8cbe9afb03ec8714d7b897a3b6a6bbc1ff189935d62b8863e9ae717cc6184d71a2921d247584d6f80620bc414b4d6b8c6e40e26b1c4cb099222ba6aac5a11381350e2cf85a1133d34e62f98a529a670abc360486790ce173c2ec90e28efb03ec3be4d2d9d7e1d5c2ed914a9a57174c89d4d27938216945884179899605e255cc49b093e2ae2692c20d040e235a691c5ff0a26179268cc20d040e237a674c28b0695219e2f3886699bf179c8174cdd9bde09245fe4ab7893e2ada663c5ef0be22bda662c5e7206d32fe1b0834e99771d648214b63837a2d8a28ec7270a3932de75e8602996b1224657c3b91953013c1ee4ca781f64362651c9b303fe24fa433cc310c8e174c4334ca1893a2bb264ec1ff1271326e24e89f69933437417e4c9589da4362547c4b30911022e066808a9157325426484cb1155225e44a8a8f099a225a44ac4c90996225264bc4cd10ad325656b84cd116d324e2ff8296916322c456d84cd117922c626484cb1161324658084c915c521de64889ed099a21da648c4c9099621ca647c2eb0bfa1792646c32b0d49193632686049917165c84890f898c30af46304c85840e3f82467c20d040e233a641cee921f132060e7818e98ff1b3c2e982f698f7081c4704c778a0617bc7ad4c6ba1b60bf2634c2eb0bfe0c9260ecc1d1d6531860da838898bf012404e4c5d83b213f262bc20d189b0b8c17b439d873a18aa623c597188d25662cd859912b1312e1a982eb06e20d32624cc490b4a168c4cf4c49936e169c56f4c478b3616644ce4c3385c630ca622c1bd1df1310686d82fa987f16642cb8ad695c316642cb8ae0986f035404b4c358e42180a619c1fb05ed30c62f5902e985f0bac83c4c2b8c4214142cb8c279dd2146260ec2e3229930662fd8550982b3bdc17c82e314292fa62f98a4297a302f41be4bc986b2418a5ddc5e70bd2281a5cbc1bd09c92bbe24f849d15dd2e361b189209703002440a48138012204a400c00910011ec62f887b096ff036c0384b7d829e40d25b6c59d16d92dee17182fa96ef18d43194b758be22bca5b9c597205507de0fb81e90a552dc62b8860296cb0b3c5b24b6f86c23c225b6c56710352dae3ab860896cf140c2aa859d2189151e282867a872f17ec2a3421384260e5a5b2d0d920de0e225b1c3891ede18125afc01b043d2d5631e814a96a70fa429b4b4f8be227f2562c5510a9215f47784a058d9e0be2490d0451d65219e78082f8909b0cac18f47d980121f62412c2cf20b505e60de8178904706940ed47678c461d9a40fc59d161d206e7b58608900717cc4e847c98c4228323d8c49b205d1e962ce859514091e5e0de83e08f2b155489e4667899a41522abc4070ccd008e2ab802284530334114478fa24e35c23c3c07322151df62ce90f68ec703240e1475b88c242ba33dc59d0cf50ae601d82b88ea700e480f475186ae4142130c2b304c11d3622887628acb00e42b247438b2e423a3a0c33121d51cee2aa90948e1b06cc1be46b781aa41620d3c1a720010a8606a82a08d6b015c3a146ad807e4402353c3b9086901d603a8077206910ee3f388450b261a9c31085eb00f201cc38e870d08751a9e35385a9103909fe75d827e8d4f20ec2c986ad0d4e16b440d90330a0a1cfc393867b0f591ab62c9807700e6083414086bb1e021afc2f582f70bb218aa353c5930f9e40cc282873f0e4e19ec3cb46a585d60c8233dc207219119d60da82bd076119b60158017043d199e2018e131d8e382a332c1e7047d190e2ce8516815302a41f7463f8b9a422c304463d9ff20532279c0d5013513c6811863e89c716542cf859d15bd0a6e2b4829a889717fc1fc44418ad2157c2b88b0a88572b242d98aca87cf17fc285854687c715742b989228427084c3a6439f81b20b7a1cbcc230427084c65b433785362b142b98920853715d42b88944853306b483042978bca1dd4148c51300610a3e29d8d7c851707bc133422f8a4e014410e858b05160a3c30786328457368c124877c830b0614115885f040e219a115c1ff040621e20c2c84d10b2083442740898b46145a011c5ef0a0643ec30240098e76002404484af00460ffc05d80af0902017c09f8cdc804712bc02f800901120a640c283ff00c208ac01a8405004610dc117911319ea34c461f86150eb6159419b8d06845f008c1ff80bb015e120421b805f00c233d422584430df234ac6838451076a1d4432986ef0855008e1ff80c9080a00d402f80bb015e0184011801308f633d469883dd0c2a1454293875b19d2341c12281df1e5a195433086a1045208447e08c3e84570174004805f095e)))) (q (q (q (ReplayFast.packedGroup 6 0xcac1948b6f101902364168741065e20343fd87bb037a2d92029c82d00c6017c24d88470fe204d4246848b09b6336a00fc827000620b402f805d003e126c423874102123b640a5401f904e02ec05c84d7011a018c02f8d171ce2123c730400380a63d4400f8ed900a6000c24b805f00ba052c306800922022052029c82d0006050c42340038006014c3f8884680a7209c0298003108d0236031805f1cbe124468a40538bfa17ec3fd8009102a12f441f806100be381c67b4003803e203441685c30fca007c00181bd09a217b430387570dae1b2400488150fd61e4482386f91f71000e2e184d1098620b43f285ed0c0e1d5c34986d70eee007c3e8882d0bda181c3b086ed07120b3c00184d30f5d000e41686070ec21bb41c482d1059e0e8c26484cb070e0ab40d187570d92002402980ab0cd61b74330808d00063bdc87182e306dd000e02981a30cd2194c3388f2501563bbc33c806100be017408c8001000600f401a8c4d0c9208c45c441198346018c030805f00ba01b43e68b85176e2ecc18180e702311f3641684cb017202bc02f805d03b605fc3e68b508fa317b441686070ebe1c942724777a05a1dda2e1c82d003e02ec05c87d709ae203417f85ed0c0e1d84376806100be01743f287d1070e0e140da82bd1b0e0c4c6ff8c0d0b86347a3e8c5ed0c0e1d7c39290950f221d5c36b86c900c2017c1b0831f0df31eec82387fd09863d7c811814f03f6081c3e8903510720d742d5825d0df20a7a3ebc7e50fae20b42f686070ebe1c9484a8009003e20543f5c05f00ba12cc8208ed90f0605141718d7c8faf007c2f6805f00ba1f5c3f5880105c612cc8208ed91e22438a1a6c357069920460048810803f20b4679801f0287126c413401f951e1f9467985ed003e2e043fd84b305c635f4244401f8172017c02e801f065621341b88163039e04240a14a8f817602e426b84c2909b018402f884c8ef7042454747778eee01d4823877a9e2f3d3c0354cf79e2e1eea679c06300c2017c00488470fe217f42fd87fb102a12c44138e07107e1eec1168cf319ed381e03180610922123441f87bb045a381a880c0bb015e018c02e83cb08fe109a87dc0b9003e40e4319835b02c543e60008112a1ef422c30250eb9bd6439e2488df2a1a3018402f85e30bbe0c92864cbd50a6a2fe2679c48b19e50c1e1748363060d4216031806100be17fc84285e3065142ce2ff8550845300e4114401d802a00726cbc6371b2d42be2cb90f88573031c15c4753818a1d4a840c5ab21012eee2f58bba9d6f17f475b422f883608ba79fc0591e7d192602b86488dc7064c3714ffd8c723ff21d2c0d5074942a60ca904aa14f0b5405f50a1895e13f2481cf031205427e356829ca08b41143024c5d895e317284ac1bd0996137a848c5950b3e2b9a7ffc26d054902d61ab807d00fe02d47ff801ca11f033c04c50898d1619520e9c35b03a6063a843c1b306f542162ff854ca10716643d8c4c90f61420628782150a5507de0fb826ca06f40dc555507784be09f2838c8e7093e23b2837c1091ecd418e1f48afaa0b309c41c250518c4618845414e1d8b4e166c5484dab80fa01fc1a84c6d81024142632c1b30699314e6298e1d18da09d46db4c5398a609c413b8c6498a7314c1398daaa0ab0d8c4e8433984be0ce2784c0b11e1140a60159028a0a30ee4018504b81ce044a821cbff1c6609246f8503b9b3a30a47298d350b86385a80fd01f138540de542836314a940c60ad9031206727c426350318982130c21a815b1dd903e60ac80f902560622817c5ff202e1792815c5a705052436482890d06c624627e2cfc5178a447c6d0502383fe3d7a80fcb1904be2a1280bc2ed202d3ee60308fb89e8f012c7a34fe78362052a7e2cfe71f89405e1778030a023118423d47a980121ea2806c4c909c9361e6f98c011c6a345c2e18d86a00b37c46e0824517fd40060bf80f302853f9e127824317a93f3e6018e37049237d27e5c031020e12227e3c09308991d9e2f587669f8b377488f8be69f830bd43ba40f181e217927ddc4bd0c2d3e9e7d38ddd049a2f9a7dcc05f01720dec18f47ab8f561d1a7d9c59f20b53e9e125825517a93e762cf90ce9933083464c4f9b88d2109a7c9cacb093a2be27c5c0b106f93c4e2f8864c96a716cc5a944b78bf618d425b8f129f0b18d425b90e69ef311cc7d9446f88ea11bc05f47b18bce1ec27b7c497208134ae6958518852314441484287850e14627b5c56719151d0e89d87429d7b1ae437249bf8b4a165c4df42878e620a1a674cce90c110d06154834096db17a45b64ce99d7a4342352c2eb19d21a9263dc20d18f6259a7adc7170dca0e8a7a8c109096a122279cc2071e71392e2d98a0a9b0305741ab9047098e36047254d278b2a349a7a4c1ff1281320e3108c8284ff0b2c13f4f39989a436c8684f35a2764342797cfa70b991d263a485cc9e5b08b470945f78a1217dc2d9822d0a7131260ae84c68f2b081c1718794988f311c6244c2b8bd230aa784c0bd08f53c0e2b982cf0c7d3be62b988f69dd30b242e44edd897a0cc476e4ee7865e1872651ce4b098d244616585c88e8b0b8c65182f68e371c6c3a248d79222261c16788d692230b2c16489109d97188458c49f188ce10d24b1c2e31c1125664ac89f112c52dae24f8b6a9d4f142c83b4dfd9bfa) (ReplayFast.packedGroup 6 0x52c0d8863d1d6e352c1df915508f9039631c81b521422b8427384890c7206d4570801d07fe05942308191075a0d4c14c8639036a2b8400e83ff103605a42308191075a013c1ac863109ce00240ba838109b20f9411083c9060a0e6423b90290a5603942858ec688ef04941ac863108ee143c2958f551de22e9c6698d451aa20cfc6a0439989b20e0440d816902ea007457084e70c720ffc2308191036a0eb41ac83e504420c140928ae1003a0ffc0b480c510360e0426c83990d3607148b786ab832e33421ccc5270792195c7f1838e860b03141ef83bf0a4e04941b58399032a00040e2869b0d321a7c32b86810e06198436284f10806123c58d8ba1173a2e9408b84a504ee0ab415c83051f3a0b4a278cbab1a8e0db469e40e581ca03b41cc4477a18e00c2110c04f00120ffc062838107ba00bc014802d076e0884198812506d606540e2869b0cae0e3c2c583be87cb2b8400e83ff103605a423084e7078a0f54198858b077e0f9423b84071de2355a23bcef11ab10f961ff8fe3174d0efe1df840308022eb21dfcbab080a356a1ccc0c500e60dac02b8195038a1a6c34e86570d02044c1c7848f07ca354c6a382ad01550e3e5d38d3b1a8a00cc1b6c24f00d10dae5c18cd50806334a0c8c399014f18cc2229002803b0efc318859315c218e40da8f67090e13f4230817102ea05a4062881b070213641b5801d075a0ec40d98125014e2e0c6668cd516522cac5c286590cb61a7438c86c5038a12a40528191079e106c23b8cd704aa0b4c323827304ee3c04665856705fa1f7c7d14191888a2dbc65a84c6814f06d431c83bf0c6200747b383ad090e13f40d9804f15c211140b2808300fa03bc84d80a708e22a3c2d58fe50539029e222808300421f1c1e78b9e803b13641c080c510363d9c027848706d62b841df84450c6218e40da84fd08c205a40b280e108fa0f0420d840f003a2e1432c869d038a064405280a7032e1aac3e8807d1f420db4092838f1a4233c4126853309e11f461c0869d038a065c3e8838f12f11f463e88cce8d570e0434e81c5032e06d43558d5119a60e3c3e846ab80fa0db41c781251a350db61b683aa803b18e40da84fd08c2038426c801d071e2e8c03e836da00e052a00ec1b507020eac355801d053204945c1401d866a00741b680b9035a389a355c125171d0db607084611f42065c0e2869f0d560db415b8faf00be2e221b5cae1077e111431c81b51ece121c27e846102ea0594062881b00e60e0426c8057021a06545b2807d035a03bc83084bf066a052c19581c50d361a7c34b86570e061aac3628b85144e0f3c23b840f176e0e3c7d0836b1642302c60d8bdb08a20adc334436b97ae301c15b830306d52ede077807d0c62020c1d68373213600845cfd025053a16ba513c63909fa12fc02b84450c62164c2308073070213641fa847d01c20eb484d8a2716422fc460d8be508a20aa43344b21891e128a513cc1316422fac5f184a904e60aa451390cf05a52dbe2d58a8e96cb06540868169018a2d940e2869b0cae1c0c5c284a3091e2e9c237c40f07e90efe5708639036a3d9c24384fd08c205a40b280c510360e0426c9039053218cc1df8477081e2dbc5b2846f22de1a6c32b8703170a128c2478ba696df059414c8169018a04943e88659176d1f461c0869d038a065c6a490c7200d11be1c08169018a2e0c5c286590d3a07140cb8b6f199d0efe31c80c5103605a40da8f67090e13f40b29039053218cc570838109b21f445c286590d3a07140c88197032a2dbc6a48639090e13f40b282990296017c7fc8319063a431c2f2846f077d1f360b287cc96df0e2c4bcc12519a11f463e88639018a206c0b481b51ece121c27e816520720a647798633009e05c41c084d917562dbc0cb81c50d361a7c38186c5094617c44bc8c75174209cc13b8b9f1f0e2e72606c3b508a20fb24bcc97912ae303463ac3a1174530365d08fbf21a63bda5b7cba507162e8a3e8c639103606d47b3848709fa40e431984d902ca0a640b48083036a0e045b787d1024a2d925b7c0c5036a0e0425487030e321a6c32c916f038a065c5b78125176f2e8c5c2c03300d52dbe0a5838b19a12d960628bab19aa00cc0ca8f170389289e2f985f1144d2d4605880bd08f92b9e22e86a695c306d431c8712951f26640428ab4925b005c496433b85d20cea4f8c1ad02c50886028803107920882496c02d07b9248e017802d1f8121360ca8f770221206e0da8639095e3b1427f481598824522400cdeb060639523fec63509fd1fc62858f6488cb07bc11d43bd88ca0ef41fe47eb9f3217023ebc3b913e1137622d84dc8fa331d46c287cd82e205a465882991a9d1ebe15e85cc8f231e442e88d2a8f2334b4302422180a208821dfc4c3098e0efc4f841cb83960dd41d3477784163d7a3a0c32b039e0e9a37cc5e7099a206a36ec9230b662492338c05f1c4e03cc01846498b2a167c49645c395c22c3c2d18ae6834b06940b145379e3208fa1e9c03501d2059c0648153211201aa168c451076a0faa118c40f1fe1068e074819302a5050e04b801b0869046621180db09ce4042029c71b0a6d007e103851e8007000c00484b31029000e24480030fca014c00f408d8b3e0f4a029c82700a603ec416806100be04243c8808d108e17c4871834305c20b8c3b087fb0dda)) (q (ReplayFast.packedGroup 6 0x1e5a594c16903850d3e03f807d06aa0d3a58ecb5b178209dc5ef4b1b85be0a72585c6210b32133438b4ae78b2e3ce2502d0af19161ccc2e98a0495c300b4547c4c713e21302513ccb7215d25e631484a58ade1292151c1cf021241aa0adc35d012616b40ad8157006225e47a282a2940f0d5450382651c99281e01881611c4d25e62d690a7086213047d7844c929710c426a84c0911f1324266888e91e30a94069809686930d242f248c18c42165466f48a785ce03f417c48a389961c5a191c12b0645222e8a585db0a350456073811483cb077c0f282f6846b077c122823490ff17cc6bf8c4c90b323b44ff820312b9214e6928c9d1359206e2ed82f68fa31bc438a47cd82ba312a3e3c59d0f2117767d482d08a9f16942a742ab8bba145a119c2ab04651de622390268e9b067c82547038b2e320a37ac5f32089033e06a80cf084d1b0e2ff83288d3f0b9412f833c8d3314242d9855d1d251a3e2d985c68d17131c14c84c08a9f08343c8452384ca3bd2283c0191fa513c6023809c894b081c3c844778b561de222ac5ab0a550f960d68c64877f405c649438f8abe2d4a1b9c3730a9e2f3a1b9c373049209146dd43739b52093c6f2436d819235e21a2c1e720490d06052824f071d0cd601f908e801f17cc866400584ee031c00780050d521984350808705720844266859d0a0e4312189c45f07f50c361868dc31c6e090c6fa430d861a09441238ddc861b36bc1258da0832313e406f84fc81cb064407289450aaa252a182c94511e2083446f422183fe080c50341c7a1ee17320c8c5730ace15744a0415182a2273c0ff896e82a3081c101895281cb15ac2b08b0a814f092463140a5806e0db2005c00b0c7206d47b38305061a121c27e9039077d002e186837306820d14182838109b2002c06281c70d3219843458191036a18e47b3848709fe13f4230881b0c62111405383b1075a0f9419a837108fa11541898fbd08ee05441108347014a039223bcd091716100c6814313888a013c19a868b090e0c4c7ae822102a233ac5c3840319cd115602785291fc90c4e041829d08aa0f74292831310d51156041829d079216ba1f2c639090e13f41dfc299098d0e6601980868627020c6298399179e100c6e5430d8c7206d47b3848709fa020c00e84ff068a11841ad80a70c663d84222804f061a16ac1ee802f06260a741a3826c862700bc865430d8c7206d47b3848709fa020c00e84ff068a11841ad81ad014e18cc7b083b1060a3124222837f0b5e0c4c18685230bc90e66200840722ce2faa1b9c345036a18e47b3848707ea13fa1b5c0eb02250d061a281b50c723d9c24384ff07ea03141c084d90016071c34d8657170a0d1438181911ece121c40d836b0a2a0dcc300810910a615bc2c5834086e7002c1a28191036a3d9c243881b06e50dae062838109b2002c0e3869b0cae2e141a28703032206d47b3848710360dac1b9c14b02120cc4453436b890e03ec0a5832b0212214c43f8871114617cc31c84d90ae643341a087570a4a1b2481c8ef711150d16182838109b2002c06281c70d361c0c32b86f5032206d431c8f67090e13fc40d83ff079e106c2078b850682042476e834510b215cc46043458ace15542548c13181a306a1a0cb9918522c8460b4305836a18e47b3848703c613fa161cee52049064631c81b51ece121c27f81250322078e21f8ae6832318e424384fd0362017c86384c71ffa0d4c0c040e580763ef45f98086803b0d6c0c5400b9ece039440d816502d200741ff8ae1036a18e41c084d9009e121c27e846103220dac19a835320720dc41d884450f8e0494110807d01de426c1a28373097e0fd405281e300162e442008b990a4a0f743ba860d0b15002e0ba80c5070206548b7869b0d321a7c37a86810e063cec38286c50586002c49b848f077e2f8a161cbed17be2fac22883b50e9a123c1f88bf70a5a3fd2005c5930016123c5f18273055241ec7c08bc703ba14a4812400b8226045c252800b0be62b5404282c3219e3e0458e41e3818a2e546098c1b17e22f9402b819508a209cc1a081dd03c608ec5ed40a5824a0ffc0628083073202940e28195060a14941f28d0904aa34d21f2c407080634a2052c033018a0f94201916f00d207146818cfd0cb6029413986c505a50f9601980c500d2071432d80a5032a1b146848cff04e60b4a1ccc033018a020c34d86990cae1c141cc8068877f09cc15482d287330ffc80d83050a4a14a41cc83bf080e391c1278dca877f3a5c12a8e428733100c2028e9d1c521d347544305809e0f742d7802f204a0a72110c12507fe1114230804f018a13641108057032a071434d86970cae0e647ea8304873311142308ba115ce16fc5d48455175d0dae31c8ae1003a206c0b2816901ca06d424384fd05320dac1c58231174605a43e684031a950e3e36182d286d718e40da848709fa059414c8ae1003a0ffc062881b02d203942308191009e0e0426c8633076211140928221032a071434d86570e060fd41828ba717560efc2478525094a18042c54305809e0ffc0198305077e100c29284f107ba00bc8b04305806601a46a2838f04921a3c6a0422187fe33545c1836b080e0edc8a38cd683230e3405340e5803a2b8440d81b50c7203941d583a706a63d9c24384fd02ca0a64230848701c20ffc0b481b507ea) (ReplayFast.packedGroup 6 0xf9a08bc48f1a6e045a29fc53f02250fbe22c83ee9afb0d541a54be98be22fa248bc9170922123473d49179cfa123c74443e783ce0f9c10f48df91be0b2c48b4d7b8086079c1e7821e9a6f116429f4ce78086087a34cc5ef0d31325e2648c9699b3188c5424cc982ce42246b346ab8166339a0cfcc230b8a2fba0cec19d033606540cf8d36833b1aac0c9819d19b11aae3558cc89af301fc76f4cf98196015415784591e6d227605880bd0901224e44e88928a37140c103851a80b34354301405780ae016467c420598f623cc10182049acf00d406480689abb01447db4d57970a3e94168425b9ed2096a0bcc1790996413214cc2990911354e245848d1a352c3e2f085e30a9126fe4df89b90b362c3a28dc55b0a3535462f4859d217d1c0e2f487028d830abc26e86c0990b0b3c6424d4f8be615622b1c5ef0ac618126a5c57b1a5d35266e08e33048637c26a3c333028d35162ca8a0c9a83165c2524d358b3a1c7244ecd35113934f60618fe894cf41544ea488d94ce132c446433b86c60cea69dc5670f2134d61b1888899ff0b941038cfe9a5b27fc43c81bd13b534ae5528597155134962f98a3889f70adc1598dd881eb03d40d741a58532069427d4d238bf22952684c10522052446303875d0e0215c420443bf82360efa1cac19307290ca62d0891085df0bbc19443d383260f4a5d5c1b317552b860ca8116886710cc5704cf78b3641da62ec02b19ed05ee265817a976b09248514b8588a2454a1b6c63918b90b5e07082d68397032c1b641a381862e120b3c167034500a619581ca802b00a400a418383062ed23bcc0d50ef108be0f4822e9a070d647ff4cff8b2e3cd267ec5eb1bf92b162fd8ac499f712bc7fe4cf7802e40c205ac0ef2001005600a80b4889b132482443f59dc60fd42264b29881e3f621ccc04d1e190e560628b2886d7066c1b5427384e60e620b6c45d02d90e361c683950c650c060de830099e733cc6c04723896a1c8a679c5ad220d33c6265864699d73f342134ce78162135a671c59f0b8d336e11c81f8996f12b475b89219ff21222354d08d0c091a862d6903c8c830d8c19d81671241083e2be8d7a81fb2c5c2d98b18800b090c0ef805904ee00ec03986a9000a198435086411f7a0ae410782e7099a167c07e8e08987702142668ebb05051dae2d388a28d6701dc35944f589ea1daa5d1ccb7174630ea2fbc5610bed31ae63590648e7731ac39d4cd7840e31ac33d4cd58a4a1612669c5f319a3179c7b64ccf89923eca666c1bd1e5d1c7610385eb0e3a18ac39886cf10361462665c195038532de0418ba319c609dc67d40d181a2026a658c63920711f4622b84db09160fac3e884a2993b0d8c5464c93817a42b20c5c18b008e0622641c04d00920632111c055044531d632385d50a2d314e2d18599162130de0238c36976b034402380969767081c62982fc97632ec45d98bb5048a359a5d9c24f04862eca5d8cd5f176209246ae4329989641b41b880f3216e0ca2633c4bd0bfa1872632c5d51d7d31561ae818898a7436c28d4149809a010c0a44275899a414a138c27518de31541388c66875318b431883a898371674580483186a60eaa416c5ad08f91d160308c1a84f709ec365cfc305ed163e2ca858e851b16cc2af85c682b30d740ac8351051a061a1ecc6cb1aed0f1e70b83031a690d0e20c848882b728041a18af118a617fc52585ed0c0e1d5c364815b0b561d120adc5ff14960b8c2f68af118a617ec1a186070eae1b2417b81fb0eba1c04418882d1a5e154c2bd893f158235dc4d9835d0c6618ec87180fb18ca2b6c1e3809307b2056c0c64c658b3e18fc62cc24f08190d0e5808a0115e2314c1a187570e5a16742b3851f040e24fa2b6c56d0a3d314e24e877b158131160d984d6987b16b47e343218bc6177c1904275987a387c13a8dba987b09dc1398dac9873034c14482da814b044479580a49837079c5d64c1388ba304a036c07700aa00dc127827103c201b4329865b1ea61b1483a8f8105a60d942da86689827106c0b64c0b845a2ede2d9894e846b08d401b8bb6980f3c6411e442181be118c210428f876e0a3a5f9c19921492fb60708f5697cb0bb46914be3819201aa5efc1f504d92f3e21f8f08978b032c052453f8d0e1bec1f7441388263b8a210c4211f2907ce0f981f10a7e17925e0c1e720fd06be0d7811e977f10fc21a4bb79e5201b25d7c197055a19a25d5c46317552eb63ba907c9757139c26b428f88220a3a047c35d011e063a5d4c489208241825d3caa715020d8c5284ba5949e2a941b18a7e97472e8c13a827118792e8e61c827319c91a8e0ca848f022d19e633c86a288d711ac1fe4b9fa16e42c4152430189960c025cec00d07d52d665ac8dc31bea09146014b5996b209341238bc496b336841298bd4814f029c5ce8b5d04962d625cec24d04aa3162053cc6f014e2da25adcfa71f9d1e3e3c7912b17790dce1b98b9f16b62e741b98b9f16b62f0a53aca7514860d8c54d4ba191ca233c4894b9f86e60944129824717a52e761258bbe972b0364022c04500e12e4626483e0971f3acc7838eae970701ec03e801c96df01ec03f862d0c5e0a925b2c4cb18892d6e126825504a6367a5abc5ab1de52d4e1758daa965701fc03e82eb1de92c7658e8b2b16ae09c45ae4b2b84e609d45e147978996))) (q (q (ReplayFast.packedGroup 6 0x122240dc04f091120660d980be8ff7159c3fd48178b4e30ea409c371106120461e08770901b07ec0d348018b3e2e423fdc573128d1fe63108b108fef0af40e347f5957e132455947f3959a1fbe56389e90b3a129449447ed944a132451447e594be132452e47e38c7243a23efc7dd143a1f7464e8a568fbb298c1b18a2e8fb3097c5b947d587ae00c23e1c7c3099a132c55747c39142132444f47bb8b3a165456147b98a06335a3daccb518911ece62690d90f5307ec07d87a08f4f27844f147a1a0d631840d3479b93c613244ef47839a7633a4506406386ba018a069c5f119a1026e069809a8a37436c28d4001800234da3bec0011af10e66000839881bb000406e4771800234221dfc001077d0a4600082908e5f00047a046e380022eb2328c00117d915ee0008a068a1b000481744cf80021432255c0011c9911c60008c6c878700047e5439b8002405a178c00105e10e3e0008d6e852f000414b438580020f0a14ac0011f4509ae0008cfa843300047fd40bf800202fa0e2c00108e100c6000803082f3053c0bc419d837a0e8a0b5c1bd2289054e2d387b0817715ac69a40af85d20cec1b186510dc60e1c075816b02a61a2426740a58b5a2f22044c36316c9018e2d68093054901863108aca80bf1624295405d81960292001cb710ae2422c67140018002022419880010f76000a010c509071d000600087b9004212ac3d440218112000c3d390fd06561ea407d879b0f4217cc17183cf0f66159c2ac40099cbe37c429a8e748003000400488128027165471d40098002204400085f1000602243da8f67065603ec00487d90fda0b8c2b985588003000c044800106560004044863900c20174009802100c60d6431985ab00be372a031c0af00c20174009802105b608647e2405fa1a202ec031806100ba0a542df8b592166160a000c7df0ff200043c1805f0fe61fe43ea87fb040e1df202fc08906b615cc31c80af0026008431985ab0b520b6c3e180990fee099c16481d3070a1cbc3fa857b04e100063ef800100be1fe404483590c721f540ec8f790fde167c25286330b561fca02fc7e30fb90006057806100ba0b6c3b88fc500c2017405782db0ee21f940098165012a1f7c044863909b20ffc02f80210c6640e487d839b071609ac5d8819d100202241c0805f00ba2c745d180c9109a07140008f169003022419587c28ff7200404447e58ff61f92400c4b921f91fee0ec80888fcb18c405782db0fbe022431c83b10ff61f8e19580888fc317cc0e347df8972022487e80fb108e003c3ab86c921b21f923eec4b90f4d1eee25d87a68f6b12bc3d3c08900be01740ec814a8f2b091467643298b660ca23c6c3571fa115762ae83848aa316ac76143279d1e380c2998e8083b70d8c82c8eae81131eec044880d059e15cc193883f070a210a044c08903b60cbc42343858bde1e32193cb8103b617fc193857b22390c9e04481db064e0cbc4068385106e1ecc2b982cf0c9a17c44104385901a1eec16787bb0112076c193832f101a15443f18207070a1b942d8c72d0d92206c33d455180c2017405782df0042004c10f87bb06e6154c40687bb064e16742528f130fb90c9e3dd880d059e01840ed85ff00c6017c1b086c30bc615442d88b81210a15ec2a98089065e0c9c3f187df0fba16743ca432783b6018c02f83610042004c5c090850af6087c05782df000612e441c82071b6233941938db68f2b17c435441db83b62e023c6c5950b661aa20edc3cf222a076a3c4c9171a3d076e1e781db1a0202241998f8500051dfe1718d4e83b70224057806100ba0b7c0ed855306e61ecc2aa83330f4e1ed20edc7fb1002340402e805f011212cc0a280fb06661e9c3bf80af05be01843c481db0fbe205c3d9883305c6209c2668b331c111dfe68088010ff6022402f805d0966051407d83330f4e1dfa3c0c50317651dfe41387e10f021e343ca877e8fc3343c28b91390baa20643da87e1099a1c72687c80d0e661cb4367874721b21734167879a9a030224634c135027e1222413c59d0b3e205a400c05f00ba12cc084814503a2000a3d3c57d2265076e40682cf0f65069e1ae80930b5a0a9a05cc09f00d502260448b81017202bc02f805d09661e9c0a5810903b5022641387e51a1e17c402e805f170212e40a581d1036a1e9c07d806118d20c7c044880100c6017c6888d150916345a044c5f100c601740d3842707960f3c2a985590c0a176c17187570fde1fcc39680889003017c030831f10021fea634c80d1702340405c806100be0d841be837b070e31a43738759079e03943024d0f9a02211a255c4ab00052006687806300c22004181848f1be1343e02f8d1b1a1e123c72c4d019a0243446478fb89a37018c030805f1a3537f62fd861a9a0302bc16f880d0172018402f837d0ff61eec1678d009a37200468d4dcb843e3f126d6c5950d1d2f6e1278bda9a3b245c68e4dab8a06155428b4b678bd22d9a6d4d01d191a41ca6cfc5ef0be624026c3c5e30bc244242a647a780ba1e9a59dcb3b20b51c8e2fe87228e3717dc38d85c89b0b16d42e34d7b81ae011269bc0f10731216628781e70a55214e42988589783163471740c798e6031c71849279cda0cde4938567066d249e14d83370ad6249a1f3c0431af601c40598fd5008635ec038901b008642c40f3823b1782) (ReplayFast.packedGroup 6 0x21fc01e82e30ec21bb43aa86d10eba193c38086d7186222cc0878367116e05cc05790ff11221e2e1b083d7069d0d9e467878b1aea10242e38cf90819043e1b3810f061120162f986050eae1b243b086ed0c421ecc2ca8c9118611ebe2f98c8b0d6f1adc55b8aec8d6f127456346738be618143ab890b0bce444462e8c3b15ae126c568459b940e24744ce41d18be6289a0c3c59b03a2061c0e985f30c0a1d5c2f386c91ece19cc07d8b0b21b221ba339cf6707aa03ec86c89d68b37166c0e842ab8c421414155459b83a629a42f986050eae1b246458942867b18842cd41d183a2061c0e9833d0be62a2c30187570c42179c1ea88970973165438b433d830e07440e98a8b0c422eb454e889905d3165446741d1830e07420c4c621031107460e983cb0be6188444b81898b2a33420c3d06f05d1005e0e884b91a8e41cc0c481870c5e3de427e84ff03621adc00b811e86173fb433942e985d21dec54542e98ef60c2c0e985f30c06201c1ea8595100a0f243ae864f0eae1b5c0e9802d15120f6c0a7815d0062296c174833d04ba097c4c3835d0b5608543d7829e900f0f5440383c903a62a240a7815d0b2a17cc30187570dae1b243ae862119be245c2648c4d14b22a1c34f8982951340cc2614a878c9e1c04137840d0b8e17342db8340900f18845449083150d0c2e3bd87ef03a6242c2ca81d30be6180c3ab86c913b6313486c803d05c6201c54b87550da21d7432787350e0230fc20689110b8e17345e2824f19f2194c0878709221e0c2a4bfc62116fd250e86c89da921717cc64541db989a074c0ed8c971aee25fa0edc8dd03b6242a436c59d12851fee1038c4c850f18243ac86210bce21b471d87fb050e23f44678850850f14142cb8207050d32760b990d8992f17cc626864d0486399a640c02f047d26161648984987b11c461e48cf899638ea430c8cf1742080c4aa47e583a6179c3f287170ff621842a7886c98eb1334636c0850879315e4d8900d133d29f662b8a7c98cb21dc66948b99b0222e44d94c6183a622ac2718cd298bb21e458589ee98ab21dc38b4a718992334a436c86d19e22732241c9a5090629c22cdc59b114531260b983a2987f008454b4c3b8bd62c2a60ec5f11a4509ce06182729477173c51d46998b2a1a625f6d0c7043920e631c8838863316746d5402d805a317207ac31901e91ce63108738975f17a463a42f380aa3cda111c0cb044501b6154806c82b30bcc0ac4a3b8c4a3192146c595051919c60668bae846b091411a434181960d022bdce250ce10d3e1a7857a8957389425540218bea0082518ca31099228ea53ec1db14f92f260e98a4d0a9e25ca5d8c59d0b2a29324bfc36312fd2eb630487570d171cb4857418b8d1610d405e906103152e8e51c84cd11112e462f986030eba193c758486190c2132c4b64b81946a13245224b7f97d233425b9cd6307c6133456c4b718bce191c66887270ba217c42f985171479137e89681b509be13448234a778212315250bc6230c42285a459caed099622ca448c891099629da5b2c8b3099a2b425accae3099a230a00ec0b100392cce316862f053d03b60a580ed035d2c762f988fa961f12e431c8f7095870f2c45548878be623023fdca450996221a0e9c7fb03a5297e4608b1081db0534076814a94bb17848848b0e93b33d7c6268a14924b30fc57f491f8c46188448548b9890629ea44fc9a3099226ca440ca7b099229b2303c6070996133451947ed992e24ac26588548fcb1f944b7859712e51f962cd85a514991e6e2cd8b108c0f2204264888487c7358c45c43258c42294a0e9c1d307c503e61ae80f883a7431c2b881d3123e154c840850b08aa0f241c281fb1c8a276460e85730649074e44f857103a6211c52f87ef07aa360456187e50f361fb47b785f30c0e30743ab87610dae1bb454681db1331074e0e9889fa0de297a0e9c5710fde0f540e98a5f1b021f9452e879b05c617cc1ad88470212073c0c4818f113e053c83986ad067a051465d86d883a715c44928061158618e452e85f314be337c24b810903a52b0e52e85f30ae224940308573064a337a52fc5710fde0f545148a5e94d303ec7b34a5f8ae229744cc857113d215c403085e7124a18ac3678d77125129762b889d894af1a2c244499794ae264c2cc899694af166c2d38ab2945322a42668ab4943b2ff42028e5c933b267426489ac940f29dc2648a6893b3211c77c41d39e0a3d1c0e949258b2a16844cb491f8c020cda48ec25f171d245e4ec84c913ad0136311862112fd0126024804d031d241e285911b11a30edc6c448a18c422c5244fc5710ae62344492825f120d0e461c88e328ff70f3c3fd4375805e0dd2423c7fb108e0f3c1f1484d8c42253a1bac02d06e90f8e2b883e290870f24421439184aa2ffa1c5c38b0721211e3fd83c90ff6431c421c50b07b6143241fc3cf10230f5423c43858ee23d9a1bad0c7070904761958375023a0c7a233c1bd20190c9648e849b123d038e2f185df01c60c9211ec50f0ee1038e42c823c813b0274071421d89662044244401b805e006c10e41c986b632020c5c4c308ce1a2a00ec1c906b6055c0c58099003901060208b7e907312bc7b8483795722afa419c28b191920c62648a00904f0edc6c1482189120f143b845118a2614420d6c4d7035a131a288c5110ee2)) (q (ReplayFast.packedGroup 6 0x97c0748feb02060d941854013802602bc00b81d304f20a1e1e58eac84f318a414382790c121d8437687570d9218a4084833b0f42322c0fd89cf0ea2276219dc5f102121e844018a3d03f61e4213cc6090eae076e39690af143d05ee1648cf68027005c057817b00260f34756417b802e18840e9817b03b629142cb8da319a1076e24d897f0b2e28f20bdc0170c42074c5d88e3a815f005c0e980af02f6181c1e783c91512053c0ae8ead146217c430187570dae1b24303862904f2273450990350d3e3d7c12e81db12d909e631484c91392284481a869f1ebe09744b581db83f616ac1ae829f033b0af431f401383a61884009417b83a6005c0578621079e3ab400940af802e074c0578607021228c42f88489092e289c5c040af802e02bc31081d316e102be2cb85991469005e00b8a0d05c6074c2f9855901f63d9c0bd8017015e28342f981d30c0a1d5c36487610dda1d5436886d703b626346bb891482f7005c057819d1b0205ec1ea8b7282f7005c057819d141a17cc0e986050eae1c2c3648c4d1b020cec3af872502f60d9c2d3827907aa074c74f8b63115d0d9e4d88869037a0f541e78997093e315a0bdc017141a074c2f980af033a18143ab86c9189a0f543af87251b021c2c19d83670d260f24544814f118e05ec6368ad882f72d8c13b817a86cf26c443483d5133e0f3c241433b931a2a7c44d84cb07aa2a4470e8c6c833b17cc0e98017141a0b8c2ac80fb1ece005c057833b141a0f8c0e985f30c0a1d8437683671b02134c45f89b7033a2bfa269c5f303a618143af87250a9e26c443484cb037a0f2c55c84e487c717cc0e986050eae1b2436b87550da21d8437681da86cf005c0578a0d0676311c1b38d8107c50d9e62381d310fe17cc30287610dda1d5c36b86c914fa074c4d8899f009a29c219dc0171546005c057898d03a6153c506421180fe01ec86140af815e0f5400b833b015e08442f981d3141a0b8c2ac80fb07960d9c7b38a0d05c617cc0e986050ebe1c943ab86d70ab2180426987f315de190426f8a7889a717cc0e986050ebe1c9450682e30ab213dc269859d15fe1adc5cb44f7878a074c0b9878b0de9134e2f981d30c0a1d7c3928cd300c22bbc2698b9715fd134e0e985f308cf18143ab872d0eb22eba1b3c1d30be618143ab86c9117e1fec42d4211941a2a8c2f981d30c0a1d5c36487fb122902be057836703a6005c2f9860508ce0f3c3af87250676134c4578ad90422137e2658b9689a70d9c0e980170be6181423383cf06761d7c39288c7160a120e0de8ab92019119e19d801706ce138c1f1c5f303a618143ab872d0eb20f8c4578ad915be132c5d743e388ce13341f144678be6074c30287590eae1b2450690d901f61d7c392872d19a617542418489092e145c2338afe89072ebc45f4367815e0cec00b8a0d0be6074c54f889b05c615645488a990936167c0e986050ebe1c943ab870b153e13348068171087902be00b85f3015e283219dc0170be6074c19d86050eae1d8436486ed06ce1ecc5064367a0de074400b8ae9002e283408485f30906314c785836689071324582436783a618143af87251862414426f8b048677005c54c833b20de2a7a19dc017101620240b285f303a6126c301875d0ebe193c392833b15220f5400b8aa30b3a074c2f986030eae1b2450681c7057a30cc0d3433ba01a38342cf8ce30332173426982af1e61073603f807b0549023e0e6808e811713246684017802e0f5419d808b002e17cc0e983670c0a1d5c2f3906f079e120c5858875093a21c2241c9eb093a277a1b3c367079e1e9a1b3c49f19350cee0e9808b0be60c2630287570d9213dc86c42118422127c24e8ace84232ab424d8aae830f2fec602858d17c1022e00b81d30116061c83783d50be618143ab85e710fa2c2c4fa41878116005c0c383d50c42074c2ca8c650be6074c30287570dae0f24544814f02ba0cec4ea40eb8b124202045c5f303a618143ab86c921b203ec7b380170116221c1ea88b08117061c0e9801707aa145430081650116221c10880eb1b020c1e2d5863b1d8508460c385f303a618143ab83d50a2a059404588870c521d7432786d70c4207446c082110f6222e2108ceb112f507461ae85ab0c0218ec31940eb94ca1324537408b90fe17cc30287570d92436401e82e30eaa1b4436b891d06c60cec5c78c97061203ac0f082110cf2040a00bc5f303a618143ab85e70116074400b8367060e31744fc849d07961fba057c1d3015d0d9e0e9890a802f17cc3008109002e1fbc24e8c8b15e507460e98f6f0ce60f2c3d7408b83a2022c504830783a6043e2f980af8c0a1d5c3648a6921b1022e2f9818703a618143b086ed0c4202bc6938cd303a2022c459810f12be34b41d1410f95861fbc2f986050ec21bb43aa86d10eba193c38087570d920b8c43f90d9021e00f47818367116e31244d6408b83a218840c380af1a4e074c66985f30c0a1d54368875d0c9e1cd43ab86d71b02120c2cd83cb0fde36145c880210f96257c4be82e310fe2e341838d75021e022a0e8c1d303a102be2f9818703a618143ac86210bce074405787a513fe27e44028cf110f1201631081090f6227bc8358751036a2e344e940af830e02bc2ca8f02815f061c0e981d10c42201463083cb0fde16542f986050eae1b2486c83c5086e) (ReplayFast.packedGroup 6 0xd9c43b8067139227344e38577093e1d5c38585ab03a606e62cf81b880cf0d9c436809b0b56004c1ac83db0d6e11941b384790376074c2f986050ebe1c943ae870110ee000c1a587db13be1b4c48884e5081a066422b80671a8a18fc111824f1b490d2e04d83670be621dc009859f0b56074c30287570e160d6407fc7f701fd06ee0e985f30c0a0d9c43b809b00260d644f687570e1616ac0e9854b037318fc15e80ff854e020c21e40038136000c1a5826f06ce004c1c081d308ee127c30480ff0eba1d7c47c87a310a21e7c32787250b3e40347068ce30b9a06e40dd845b1a6511de3f680611236167c35840ff83a617cc302875d0c9e03fc15e86490b9903fe0e985f30c0a1d7c392875d0c9e1d5c364800306ce11e404d834b0fda16ac0098359054e020c356864908ee21543d685cd0b8e436407f8d7309ca033426e82af164606e4179447783a617cc30287570e161fb421e434b86ce074c42b88fd125617cc3028757187624f2001c3670fda026c13780130702074c83888ed0f321e74473884f11c623a430485f30ebe1c9480681b9037618243af87250b3e18fc360800281370d9c3138709057a074c2f3809b093e01843e1834b1f6628921a5c49f0f8601841a58cd281370d9c23c84770c4e1c2404d82bd03a61b74390896d146622140ff808518a11c8624b85f30c0a1d5c3648d771d3e219a36ec54b0fc22732313c1d306ce350c39084770dba11e431387e48e43074c36e847706ce1684390476b8be630d46bb46dd86ce1b72390c6090e421daa384c47706ce074c3848d430f5e1f94402886790ce127c03087c319a625a2433c96d0be62196276916c900b0d9c23c82c903fe36d23f2c4790c121d5c364876b100a2d2c3f28e3a900b21944b6899b099a2d2c6b947af88f2074c2f388770dba2cec1648957093e2572384c36708f211dc0e984970c121d5c36487091a861dac313c7af092e18243ab86c90ed61d7432785cd100a189c3f2c6070be61f92402c4971c7633f45a2824f02822c8a3d7c36713651dae0ff8d770c0e33f2384c4970dbb074c4ac88770f9238ea2a5c59f13d911de23b83670f5e1fb40e9854b0d62173c2ec86d189da1562358ce3b19a623f424f88f68a97074c2f388ed11ce152c5b5447783a60d9c24b8477100a05040e986090eba193c3ab87af08f21fb400983810c02179c36885890a5a152c4338cfd1c76230401e85c71646173406580690d62194c59c870908ca443c59b46d183a61ebc23c87ed169a38ea2a5c8ed0f92152a23bc7af08ed152e465884f0ed623a223bc4790fda2d1471d43ad9b822ffc1278e3286cf0f3c009836d1072118423e80e101aa11dc009883906da118423e80e101aa076431c81d306ce1b747ac887106a632c41d68be906c218141e48525050e1d542a583470da208941388e6712ed21c600984af10722d443b4cba9050d1b766a18803038e259c2abc2c911e50d9e6a1801310720db4230847d01b603844438f6701f6035406081d903a618042c4824106e60d9c6cf8605038e1d5c3ae86c90e16193c43885c722da0bf415786dd0ed2155a443c01310720db4230847d01b612bc06a8b510702074c304875d0c9e350c31f85c7055e221c143852519622ea2443cdd5190e30a413b834090e323a44658c75109d0d2e2cf85a10696264a436c86d093e27823efca750fbe0fa45d3486f8d5a406414e486d93ee12744f14869a16e3df2431c2650d6d216e4d18a9315ca0ca4574481f911e2232403c80711bd20362ca886c9017133c2f244f380fe01ec0568b1a81a3034427984fe89ef13dc607480984562f5c1218bea900f0b3c403427d84fa3af472847cb8b421f2a403c2c9131d20162f88b1c8fe716842ce88d88fdf0b3c66647e5919e337c26488628f970b2435447b3817a058a3d8c5a10b3e26823d7c5a10b3e234a3d4c595103d1e9e8318acc8f4b3e6c67547a18bd23d323c7c183186e13fa3c5cf83210e130a3bbc5d10cf10d2e24f899a83573bf41a5837d069606ac1a845af888a16ba3a8cfe716a91bd6298852f1bf10d8e53d8aa106c6292a35bc8f1053d1a4e31a861a8cf317a461346738b662c32320cca30985061e0c390f08b4f344c72b83031bdd166e27f84fd0b330384230847c8b1b0214815456d985236746438ff71ab50f1e74583c7207513de5cc830317b90c2e1858e6889bf18dc6fe44d389a644fc5e682491b6d134e6f18bdb1b4d061e2698249030d134e70c8bc11c71120e07683aa87c7118427e40a78f1e002c05343cd833e30b21b3cbbd00162da21b2ca1d1cd90cee7378e650b1a3882185cbfd08063972143ca890772131a13cd079052214320edc5f10936331200bc59f146d004e00b801314a502be8378017002629040098017015e28dc5248a2103a617c424d86030eae1d74396864f03b618a41e58a2d07aa17347588a4d057a25cc406856c83b7005c00980af146e0f5400b80131492126c0e985f10c061d8437680af146e2ec400b8013144228345e488670f5233f2057c017002629245108a410b3e126c4814013815e005c009906f07aa2e8c0e98be9031102be0578017149d0256790809508ea13fa057cbe91ed5004e00983d5015d004e0578017050e004c00b862103a618243ab87590fca36040b281db0dae1b2434589cf12de285460a869f0eee))))) (q (q (q (ReplayFast.packedGroup 6 0xa2e1168a0284db16e429c426997ca2fb212fc4cd10f908f62f384670ba2173c86241f79aa21d5a0edcbe908cd038e28980e2834b167c3b7415b81de06920a9c2c9102d04760e9811d0006056c0a981db125e350457441db98a6129449f894f09921c0a0a9cae30ff22c046488c5302a5056e837815b023a06ee2ce84a5125e21744a784cd0e05056e001894720de000c5718c530ff22d645ba90ce82a7076c579411d8006282408dc8f3141a2d3c2b78c8a81ff0f9426b40f994761ddc66840eb906641b2063c2c90505005643e808513e9000e001801500db142c1ed83c900bb431c286401785d63a9a00ac3cf0c02005c02e80eb0c761544863860101d6005c0e9805d000600541e483f90b7a11e401683db151200c4267839b02ae179408e80b304d21e2c85a82dd03f216240388317079a396c1b28dc31c4638dc73b80c700d9005600a8d8081d741bc02e4015802a0f6c1e480eb01f103761f184fe8123179411e848880bb0f3c02e8091002e074c66386050eba193c24b80ff009a216c2d580dc81ff331c302875d0e6a1d5c2f38f930c422c2c6688a29116a00844624091879e167c2ca8ad3093a2aca02ec3cf03a618243ae873500ba2ba456a8ae500422ad202ec00303a618243ab875d0c9e0bfc2f3859f00ba2c2c34788c480bb167c66386090eaa1c443ae864f0e021d5c3648a0d15f2231c58a8acb01220fa426688a70bae102c24a849319fa17340d0805c81bb0d541ed83c9050e1adc1a3834e815f2bbc41b40918df2231a045c161050d01fe3108af880bf188c3108a72805316542cf8ad2803b08ac4048bc6802f0f3c00b84970006180400e805f06b600a407f83db0792046c03d8289078600ac048405f803a000c30080290b560d6416a902702a6046c5cf858906e211541958320809b295c24483b9031500a600b8029003a18e400b8497217640547cf84f901ba13fa00ec0030c0200742d58359053e0a9c045807f0a16097a014cd95009a2b0200ec003002e125c300801d00521da200ec32b05d63a9c02f4017815e000c300801d002d0246048803108aa038c2c4411b8b560a940a9858903ed00761e483db01fe00b486380910a1a056a00bc0af0236005c7cf801d023b0f2417640af802e000c08e80af05aa409c0a9c5ab06b20a9403f8842815f000c08e80af1a86074c82881bb0237046c00b411d802e000c300811d0b560d6416a8589204e0f6c22a9081054a177c136807f05de133a08ec003002e046c0e98d431162054c8368267051600bc08e8f9f05db135c21a84c082370db42cc8838802f000c00b811b021238ac421411b8006005c285811b0b560d6415390df04bf012c1e4850c8237000c00b81d3015e414408d8d43037722c471d411b8006005c05781bb06d9038e1768cda815f17fc175837120da312c1458da90d85005e00b80e30c02000c2c4825f0c5a14ac05785e30bbe0f6c084811b1c56202a12fc0e306b6005c7d640e38006180412f808b8b560d6414f80e30b560d6404582a684bf005c12f86011a86005c00181d300be22c40a9425f8fc60db41a981bb8fae06762578a568117022c2ef815b8b1211520a9d051198e331202fc35306e21a941d485df00bd038e2c4908104d902be071852a81170bbc1a98b5305d6012c405404d893a2bc200bc32b0007074c0268003015e0d6c00b815320de16ac192808b01fe0f3c1438a1b02b6053c3ab86c90dae3bdc81a80fb04ba122414f8497033903fe2d5835b01fd054e0268003037636040e98153079e360450b80171d5a182471d82870eae053c36b825f14221324509425f84be132451b869f12d5097e524869f12d9022e4e4880301162732111c4c920b5056e756860882a727244e28953139a272c311815281ff3b0c5b783c907b603e4132829f071a12aa07cc2f1078603e4018404d81fe000c01680af06ba43845b781bb031202441ed83c900620f3c22a804d02b507ce2ca822282b741440e985f30c0a1d5c2d586010bce1624324871702b6125c432907082b70d740ad84c9125d06260ae828681ff000c0dd804d03a617cc6a18d81123e334430287570dae0a1c0a788f3110240d44a7825f11c103e608380f8809b06242f981d30612431c00183db005a133c0dd80af06b606242f981d30c02180c3ab875d0e161c0402685ab08aa0f3c1e484790b1200c40ad80ff06ce2ad40f9834a86cf165457440ff8b3e132407f415b82b607d414f82bd15b6167c31f404d9a861dac6c0804d0be6227c86740918b56143c26780911a05088e2cf8a6a8313074c2f981bb13ea20c40c441bba0de000a0c4c1891419005e2ca8016837316542cf88ae80070f3c001409b8b3e1732033cb0b1419000e1b380031d5a074c2f986050eae1b240018497192a019a001c09b0b56004c1ac83db0d6e11941b384790006074c304875d0e0206e40dd8a250696165451b41bb8372074c304875d0e02026c2d5801306b20f6c35b846506ce11e403380030376088c1a5c40d0c7e093c1248da4837706ec2ca8ab28377074c30487570d9231343ae87010b5611e4206824f048a37bc1d08de08373074c30487570e16026c2d5801306b20d9c0dd8607037106ee2cf806706ce06ec111c0610f8635ca0ddc06703a618243ab859f0eba1c0436480030be6313462c81c680cf000c009809b06b2) (q (ReplayFast.packedGroup 6 0xec26c8b21094633bc24581211be612fc69f83951ad1060e2378dee82273b145ea400d8de208241f5800d022500ee6f7803b0036060c22e847e8307089c20e8bd507fe00ec00d8b291bd6121c6f88ded030637cc117c46108fd060e1da848b0fa2064c6b4818318b5089e23c803b845208bc6b484871be210fc6f683b50076048c5ea84030fa21c246f941938806064a01dc43f1bda1144223822718b608bc02d84871be210dc677848f063a10046fa8d6919de0654062801b020a04240a58fc9203236846ee803b057209dc331865f0c961a0433882a906d637a41798dd8863b123c6ab422f890e37c4223843f18b637b4099812117aa33bc0dbc403091e064e2ee81a2824f123c55d40f58cae068a00dcdef0182038406a80df01b6377462d8d6917aa01cc019805501ea37dc0938bc500d634f46d083ff03260a3c5da9043036e37ac00d8527045e19842c58dd902da0aa46f684510cd506de07a8df701c2377406d8bd501aa316c0938d3d176a00cc060806b07fe13fa093c0f51bee036c5ea80df1ad2035462d80e11bba049c1478df1036e1d7a179d09b1a7d0a3e20384031bea0a3c6f541938332064c6f98df108060b161188dea824f078c6f68127045311bc6f54127824e37c432986f101ea37dc1688c0d091614b47fa8df2824f049c6f682290e71049e0708ddd01aa316c06f8d6901b62f5407a8df7032606dc6528413024d08a606f8d6901ea37dc0c980c101c2377406a8c5b01b62f540db8ca50cb21a74329805501622fcc15682a91bd2376411481c102ca05a469f80ef213108a607082c51bb906de32a866102e208a43a982731b4209bc77e8dd8832706640cb8df3175637a2093cdeb0cb21a7407a8df701b62f5402a80df1ad2035462d80e11bba0304093845108b637b45d584bf1bd234fc1c19008824f194c03986711bd22eac6f98457024e33ba07ac0e11bba0abc06d8bd500aa035462d803300e6037c6b480c108de37ac22c82f31be2100c5f186530caa196c33886690cc21b146f48193032a34fc67780f51b423ef413b81b71f8a0b4a07ac0db01be053407980db01be02c4056863d01ea0c74371877503da0002179c46f1bd611640708ddd055e036c5ea805501aa316c019807301be35a406084190e9e19ac330875505e6006e0288bb50a4e1c8400d826f0ea61d7e2438ca48eab01cc5ea80331f8a0bca3a7c0df1ad2066439ccdf309ce1aaa390c3dd090e10dc2b28ca486a3216411d427d86ae0bac0ae878d06a20d8412e827c8e2333dc86b86ba831b063412e8b7c8e1306c4809444984360b646dd42c783fe0b1c31487470e9e1ae436486ed0506362c17e8f7f05ce112237cc5fb0c2d1b762ca87388db3167c3cb41c5838a2c3a063c5a11aee07fc36686bd018d1b4e85b8c8c8d8717ac85f416d887e05b423c8507125a441482f46c181923cca358c5950b3e2aca182ce85060a3022352c49509a5137626e8d1c8d27118440c468f9b32363c2028bb8860b100c73c4221860a1a3c1108d1912c91a3e4a28221137119be3cd89ba8c93074c2e646278bf6364230cc62b18fe3342303c5fb0b090c8e2fe8637065a0c8c78744558bf611522f1c50b0af217ec3a58d888aef0b1c2bb45d7859215da2b9c5730f9516660e9887e8aef07fc67b8fc32045159e7c582de887b10f42b3456f8bd217ac4f2456792260b244c4455181ae3b322a5c9e91ebe298a10bc217042a00c200ac01512cd08ce119854b182e092c5eb454b84aa092470542339c8e2fac1268dde800b077c002824304650c861908ba113b607fc4c44539873e0a9a13ccb5304f114765348e08843f014410f451b8aea1732289c51b21c90e762f5839c8a1f147436c44ff8a76425a27cc1fb0799115e10486f10922115c5ce8772892b125427c84ff048620242478b8889ff2f1c2478b8689f308ac127824919c1125624a848f19ca1e545c544dd9aa61e22255c4ab11aa0b2c48744ab859e261213ec2c704f912564048db0892717f434944779afe0bf2233c46d0cdd116e6f584571be511562bc8618887b0b3c16588d881c7099407141a589a20692219c3c90ee10d96772836488170f241c243e58bfa0e321f1c5090e710f361ea80028787168485c8ee88123206c1e4839b01210eae07285831b750ea616c83370b1636ea1c6c6351d690dfe1038c2a86cf18b431883b086470bac1b8832310250d960fa86b686971e9c58b4325960e1324575430986120f5c13cc2eb04f10c8628a8860862f16742e6408f8212023a184c43317ca1f52177c01303ef159c0fb42ed86fe0eaa0fbc0f905da0a8c0fb906f01f107de0fb87570e5a097e857825e83ef182430285f303ed0bb608e81fb05da0bbc184859d1a4a3afa184c5a317d23afa177c5d10bb63d2a176c11d03f61674401909285bb00bc5af41f79496126c52141db98c614d463e41bb9cfe14d470040f98026159c0ed859701f206ec2f98a4b1112132c11e41bb9916076a07cc0f90dbe06ec0ed88031915076e07c825f0b5a231c0fb8cb1160a167426581da83ef34e45418ef3160a181426581f684bf14545068d270a9e129446e41bb837631ec43f41bb8a9e25da07cc5150ace06ec07c825f01f227242f9811d03f618143ab82d58e5a44c4506425f8ade23a207cc11d03f6168c69d90690b4604740fd825f01f1) (ReplayFast.packedGroup 6 0x1dc159807b010e257c50185a1014317bc0e3408783c207fc4da85ef0ac615742ac875d0d66176c39a826c80f725043f987650bde16e4354405b80ca0dcc6f28941056217bc326404b85fe0c541888de51c2a38fa01ec43d003600ec693863e8077006c19b803984360f2c08e401b85b2086c40382211b5e0ea41998269075500462869108801b060c01d8489007235a40958deb007235a46778011001a123c09e8df0801b00340918ded1bd6006c33f87051709006e0918ded1bd633bc006807b05a20ffc1da8451002200ec65280e700b601e400d81150ee60dac3a682ff1be634fc6f48fb51b4200f4025842d0e0e19140f08f5d1bb1012e00d807d0432048c025407b8076329407381231bda0ed4228801b0de61bdc3828eef085a04543b9836b0e9a0bfc6f98d3f1bd201f410c804b9eba43c2008ccef1bd6048c6f6803b194a2f5401a807b0022012c168401180f600ec6528bd5006a003467780e7024637b46f583b508a2016c01c8d6900f20ffc6f78403080a37c46fa84211bee021c6f981a10ee6004433f868703ba1c1437d842d07e243c42dd8f3d0196030c6ee8c5b0512099a043c0391daa35a203dcbd5001a33bc6f580391ad212442478df31be201ec1ff8ed51bdd01ee6f78deb024637b403d8447170a316c07a870680f700e46b484eb003608ba025c6f70df63bbc32e80b9209500366778def086e37ac01c8d690036003462d804b17aa10740438df3034201ea043c4ef202101ee01c8d6900962f5409e8df1091e107401d8ca5024637b4228805b0036412c34386810df60b442008df52032377423e878708c637da025c1231bda012c0db8df0809700e403d8d68801b33bc6f78437024637b46f58451007235a401d8ca50ef205fc69f819b009637747628bd5006a032c0068df100f71064807400d8806123c035800d0ca5012e02582a1074900e66f78039033200ec652807b01e633bc08990a90d023bbc34d8659010e02840e083811d8a2f540748d66810f00e40798cef022600ec65280e7010e0ffc0918ded08a6066403c8f3d06ee03246ee8b9517a9044e248822881e711bc6f58ec5022634fc0da80f3024637b40438ec517aa032402a83ff00f600e4229819900f21b0433584d90e0a2e1421b847881e703cc0d4807d0076006c05f84631bee0abc15d82b51bba37a46ec900b21360d6c61c818e82272f54064803b194a015403d81231bda00e4229819900f233240b386830d1202ac34b81c1070203a6160900b1bb9021e0438df101d234fc03e8113035204640978bd48233048c6f6803908a600ec652801b00aa00d4064806b0ca61bc43778bf3017e118c22f8df71bd60ed460685bb085d044e01c803b194a33bc0898bd5006a0324035865308ae08a2089c0871be210640da812718b6111c08c8aba81d3021c6f880390076329407483d302ce2f543468681025e33bc3b98228810f01ec01c81990076329426d8113006a2f8c7a7876280f700ec652816502e21de462d4039824637b46f9803908a237ac1188dee807337bc01c8df7038637c403d828f022501ee0438de9032e048c6f680790076329403d8bd5006a03245f182270caa196415684fb0cc21a746ee81a318b60a247a38dee80f700e46fb80871bd2070c6f981b50076006c03d81b1036613ec0a3877c836337cc6f7805b058901ee6f981c3036a00ec06280cd1bde316c6ee807b0ca2051e0d881468367021c6f48197024637b403c801b0cd619a433086970346316c01f8071083a37ba0d1c197007632940b88def0ea604840e0826f1bba0e0416b4039810e37a40cb81231bda01e401d8ca5057606cc62d8039018a37bc0d18113044f015413b41a3838637c46f983ff03462f542018226834706cc62d8def0076329406280871bd20aec0cb81c31be237cc0918ded00f208c46f5805b080219ac6fa86611e86068c3a941b39be6006c13983ff1bde11847a38779088e06ca139c0871bd20aec0cb81231bda01e401d8ca504e62f5402a8035019209de7918be284e737cc00d8def08c23d1c3bc8447083a06ce1ae882d1d9211ea043cdef022637bc0e18df1010e100c1144087819200ec65280351be606cc00d8def08c20a546ec8be30caa198413b8c5b02e2021c139826f202a377213bc01b00f61a4a113cff11bd5070e6f9801b1bde11840e1848109ce37ba0e1c4191bdd048e6f781c308ba106409141c3807612220d1c26f1b4209dc6ee801b05b5050e21f8506824710fc09184f51ad1049e01d8ca502e200e467780e70cee049a08cccef007611bc0a38deb0232439a093c127007632940b880c50036198c34d8565199610dc26c841d165240448754127807632940738171007219f4854412388ba006c0918bd5084611f2091c45d0076329400d80c90246196434e812702ca05c40a18c5a824f117400d847f09b2139c0e181991be5048e064803b194a00d422e801b00d60ffc23e4121819a3eaa01dc4871be2042401d84d90036060c6f58def0ef2316c0908ded044e048c5ea81a303261964245848f0d3a37cc677846109de06c46b483951a7e01f405f4123844e060c6f58def090e37c420e8123024e33ba113c1831bd637bc2438df10806044a090cdef030637ac2438df11d8a2f542018def1d8a2f54084877918b6060c6f581a30cb21a7438c84871be2))) (q (q (ReplayFast.packedGroup 6 0x25340c38b0916e63baa0b3c435151d03e6164858c812318dc787813b0c3d01fe26f8a0a80bb40642a883b0809b0904006403ba0de20e40b3843f009900a602e81d3007601fc07c83cd03f60f54014809081f301740e98af90e062bca057c1d708ea1c4a01dc05d092e02bc2f881d30076176436887c8815f127405780f38f760f5435840af87960f3c2714091825227f2045c1ff13490176057906f00ba3e4c045849703a6122407d8a05169e3daa045c05d015e125c0e990c70912041404583cd07aa0f2420585290a4e0134514821703ce32c424e89ab09e222d456a808500260f24863806d0122112c2de80f315ed022e563849d15e5017624b81c30be2431c24483cb031e013c1e083cf023a022c1cc85df0c522d6407c8f6b00ba008c58a41c3892e431c24483cb031e013c1e083cf023a022c018839903da17b45b2862901f23dac02e802315e902be24b8f6f015e127c24d81c7157502be7b7849703a6431c24480fb038e02bc500877f1d5a28140e183cd012207ec2f68476838f122486383cb07820f3c0c78b73023a022c45583990bda3daa0e1cca1158d070605b829108cd05f60be88fc837f093c6de41b790562ff20d9cf5f14f506c605d89288353419c303838c804b00ac012882083470b8c36390d8834317a47c7419d908e181204dc2cf0135066e0e986048333140c3fd82070ab643720c7c3cb009900d62ca85610069049e09387f0831b1cb4103888a830717f477f417f8af23bfa0bec8f5037a21420abc5e902ad04860cb812082eb0dd416e4167a0de067204acb2b0a19011e023809482af165c1554151883e21ba0a6c5a1207d051e26490bc827b18d4097d06709763adc3fe812f09f904ee0ec883906da04be40d8ed70ea104b61958e72825701441ee41298bce1862093c3c90bc5048e2ce8924823304642d2820d05960a0c2f5812305fa05c40bb8f5a82471b3c364862b0dca05d41d14119841a16942f586bb0d7e1af478086e905fa0bdc1d185d902e618aa08bcf992005045616481ff04b6362a089c59d0ad6081c620851e8223158471b410d8b3e146a081c2cf0a35040672585c881eb0d6c0ab817d05d903ce0ed8c8881d314143d040e786ae2ddc6c040d38af21be2062c59d0bd2191a05cce831a42303c63c8e7f036e3a2a054c0a918fa100c5b440a98802101c5b040a39c8e382c6948d931cfe0cfc60b40a182a2238c466820d11fd027e1028947137607fc50440938442370a043c31b180d01ee7438e79080a3022031c35d0126063403140699f62294202dcc05049238e202ad0c91809012e2f583d88077074c06940358b660b3c38d401b8096015400d803b006a153c02d859d00d217443a4851880d316740e3405b85960b2447240558436006c01d80350b3a012c02a8c7700b60ccc3e3895512c20b3c13483a880b7086c00d8035009600ec2ce805505b236bc167879112a901563c888ca8097081401a403d91d6080c4ad4035803600ec10d82d9087a00f402585830b1614b402a806906660bfc02d8d5f026a04a409d8c9f19ca2f0c01a848f014100d6073803507fe0454777865900d6027c051909d0a7e10546d8405b803600ec01e8055087a016a034c43d04360b646d7805b86420e2437286e70d921d6430285d30be23c2c07d82f913f10156025858b07fe160c01e843d0076006c10d82d900aa016c034833300f6021a050c4111b61021e20d8db480f70c8403d820111b2082c477407b87fe01a40da852d092e01ec0a28315010e032411a841b1bc1021e20d8bee80f701ec06080c5019206fc5f78b5d10a6011c239809880f70ffc03481250a5a01ec04380a117162fdc5f5853d0d46123c5e986850d0e077c79286fb015208da050c52d17c608d43298209014214f472486a31a19028667686a31bbd021e296853b0a822fdc11a8de680f70ffc03481250a5a01ec5c58195022e2fac20a8bee80f70ffc5f1865307fe049420d84111c820824378852d181a1a8c682808107722f943b84069836a14b424b821b1b5e052c0a68be7006e03245f182350ca60034378853d0a8238e471683ef08b20fb4606848b076638bc71a808102160efc3a8405b836a125c10d82ff0be60ccc3028daf029a1d7419080fb0c9e1dfc758895e80ab012c20f858a809700f421e803b0036086c16c8dbb1c6e2cfc190833305fe015403d804b00d2342c043813700b632b2043c21b092e0dcc11c811d218e2082034c315025a0dca02dc201036a14b424b8bbb021a039c35a81450cfe1a140328f271e4a01a4043860500b61d744af86af03fa193412c82b7046d021e2f8905b0b422692025c2ff167e38dc10d8dbb092e236447787f30416012c5fa8137025a32b468580e70d6a19fc79389330be23344034c1730205012e0da82ff1c6e0194064804b00d20514685865301f606541048ae1022217c4173855880f700ec16c843d0036086c6dd832107121b9c3ac86050be21ba43278eb11349015610d8dbb00aa0e2437387590c0a17bc4da8f491405015617f805500f625043f980a080f7086c6dd807b136a07fc501407b9c6e2fd409b8cad025a342c35a867f1e4e039c10d8dbb167e17bc02d902118de1ab41e5833480b71684080817319a101560da8e37043636ec24b806500aa032402581451a1603ec0ca805b044a0c3c85b8e3f1c3e) (ReplayFast.packedGroup 6 0x7f608a85ad0a2a01840fe85fd159612b477f8553125233fc05d8a630f6a28a20fecacb145e0b8c10987428337066c56541c38ad633fa0cdc115066218b408a819b158e115456482230ac224a20cdc19b022a365c2a982691251066e0fe892904ce1584530826d038616ac0cd426d8b52066a0e1c995038628ac4f38d770d9a1af408a805d156203e445284ad1b01099e0fe81150aa60cc487741fd844607f2063c085018d088e2d486310c5a4384494811500ba164c03089e913322ad42f582c9044606820fec92903862b1c4f48ae7145d070e49482670b5615bc5638631022a16b48768553065a017424b862d0b2601840fe826d1566070c55f426d822a43b42a9832314c609a667f89e883fb07f408a42679252045419181e5959627a453185d7133106862568ac0822b2b342f3806103a6079413481150e2e334c3ab81d514a5045656681e5022a018417781d503421d5a0f2c9e9159a07941338ac683cb09cc56689e903a62b2c1368013151a0bfc0ea87570eba1d8449486c90d5e1bb416791451ec615740f2426d84da28bc0ea87570d9213e43e6854a84e70f54514426d89f221fa134c1d30bce01842ca807519a21d5c2f981d5145d099e4bc892884b707fc494425984ca085435b425785b236ba0ddc7170c4a18840dd8a0c83e735147af81f28473167c27040938436024a11bc293023904ae24484b3025504a62cf812882cf3c6c81481670f662a2211ac5291d81065e26e8af7032e0c9a118c6c90c463d7c62a41b3836628020e1c1c3100108be27c85988377211c09441978dea06ea090ce8d09b63632055c197055a048434e80aa8453074c0148ea081c70854071417b91e6259c0bd89d483ab211c0ea41298252173c2ec8f4a80e701cc79f40ab80e602aa113c5271b7d08667c68991059e2382109c2071251082e05d82071d35080617182cb1fc232fc100420588661222101cbd1188903e60ff80f884031b2c75541e5832e13e412b8f5f03ca0adc1b783af046d07861ab8b7683bf011406d8e6c833b061c673419b8ad62b1a0b3cf1b2052059a0a6c5fd1dcd018e07d806280f327cc43d808512c901ce0ef875703c201ca03bcbe5070901ce422814d03a601cc39f875903a901ce0a680730702004c03c80770b2a20ec2c885d10bb606743ab86c90fce13e417b40758c4212e2039c14d00e6066c0a685f1105101ce407807504021d5c1ac814d03ee1c2c03c80731076438431c882f089a0f5440e4201829a07dc3ab8203107616540a684f90d921ae410282010f89081603980770501080e0a681f70eae1ae40398077106a1f3c2d084f90501080662687c080eb1d5c03a81e18b3a1cf482b814d141a12943db40758eae20ec42286d7029a01dc34c88410fce01d400b87fe83bf05340e981d5805218220a6c1e1101e05340ea87d2829b1ef40a681ff0fcd053610287e70bd60b2c0398077029a1af437483890d763c0413d82fd0bb205cc10041d5840a21240f0880f03aa18d4417902d037a1a5437591450f7907560ef87ff06aa080c10581d5105d082e0ef87ff06aa08144248b770d4210ec266881c840b080c3c941d58c663ae40ea843a83bf080c3c98849040a20bc82f80fb03bd0816102902d0d221b5403a87e6840b078440742039ea22122100c07300ee168413f41df83be1f9a0fec4ad00b907860ed884883bf413c03a41db896a01720eac4cb09921e120e3c5150c02006a002c5350009070e33a8222831f0edc65441879f120a9a0a5c03105e2148a066c0c9019a2fd209dc7a907aa424207acc1d15f503b626d8dce812310447f7408b840e156c635403d811600f44fc408b840e022a046cf1d04250176198808d1e1e274402e808d11e608b478784df0099023602e86370c3e154c26f8f0f011a03b42bf8091128e0c643968747079624bc5db8ce281db03b431b861f20323c3c244813306ce0e9c6b58f1f1d9903b607a808d05c6017427680ed03aa073c09d863709be3c7430f830b1daa304c260413b80c222a456084cb1c122d9c08ac59f158e0f5455a40ed8c6e3c3c0768b5509060e9c1ac8f908227111423c4025804a24b2046c6370c3e3c3c09d805d0c6e3c3c521861f022615fc51783e9120a137c78e8527149612646e48e9103fe02344bb41139e1e293c02e8f0f09da1ee448240f583b204f2048c22d009901fe64083f880971684025405d80ba01fc27686370c3e154c26f8f0f012215fc20d821b01ea26d44b888db05c6044a07ac115120203d44a0411583fe36fa048c05d012201fc31b861f0aa6137c7878f1d0b0a149c0a58a4712762af408a89ae829718dc30f84df0b0a335431b84df1e3a017403f85eb09da187c2a98f0f030e01844ca8a2f1252168417182c91c12088c0a541878c6e187c293805d00fe154c26f8f0f030e12644a689bd03fe37020c3ca3f126a269c08ac2e303fe04546de84031b81052e2658ec107aa22b207ac2e3041a2052046c0a508f1017631b835921c218dc02e83591d721a9c04881ad0981017631b861b06b23ae430f805d1e1e137c120809100fe17ac27685530bbe178405e858507820f4424486410c662484077859311423bb407a906102960d3c1a3842903f207ec0c38afd011a2b720c3c51f0e661b3c5bd8a5081eb057407a414b8b7a2284830834f068e052c0fc839303f6)) (q (ReplayFast.packedGroup 6 0x2d5c00181fb00be179c3e4896713a228340a9800f10fa1d5c05386b902f500e60ea87570e7a1b2457489f515ca3d7c2ae858f14da0b3c12e906d1525008e2d9857280430f5400dc02300c6230c010805f004600e4087821b03aa04743ab86c90036019c4dd8a09098e07fc17e817702de110c6214067804200e408781d50eb2008c3fc85e70cde191a00dc021043604741e28039021e07543ab80210052074c01186010bce006c58889bb067a2c0200dc07d070a12bc5f28587025a006a01cc0390043018c0338023107a2824257809503a600a457985f10c061d5c364802104d60cac7b38ca7149d00860e9802900462bcc2f886030eba1cd43ab84af11862c4441e801318762b8c1e5882100c200ac01083091619025601181d306aa29fc01484ed1735019e01480231186074c5888b010ff20ba2031c02320de2c040118b110b2a282403384d9012a07543e6875714fe1b2436b80b50d86018c6484095821e0f2c01181d3023a07ec05440678c02006c033801303aa1d8437687570dae1b24011805f154a28248a28063036a29fc83581070b5a03ec02782fd03f602840d38265201630f2033c01303aa1d74327802303a6017c571809b1549017e4a7805f001607543ae864f00ce045400b8061051a253202fc94f03a6017c2f383cb005218243ab892f099201d2033c115079e0f5400181fb11e6017c00581d50eae1b247af8909099204a202fc11507aa025402f81d50eae179c05f806711d102fe08e81fb00be07543ab86c90eb2179c17b82fd0bb203ec13a8f671255025604a885c814f05741ab8c8303d5017e02f8095a0de24fa02fc05f11e602fc04a83cb014e047204ac061025615c404a405f8026017c5ab81158046251a05fc039021d029e0fd80a7045e05fc42840a791d208bc47c405f8046280402f8938812b07ec43f890480bf08bc47e402385de008c0ea87570e5a211c8578a0d040e253a011c0230b46211c014878280470bbc02f8ae905de211c0ea8757023606340118515101a08f2011c0a702360bbc423862912f202fc01181d50eae1cb41e283d70a2e44e428080951291029e177805f83aa1d5c423868a80470bbc0ea87570e5a211c85782ef03aa1d5c423872d00be18a401180a70bfe2c5202fc1150052017c5b64115a0a20f2c030849d16d9033686084f2817f071c0fb81d50eae1cb4423825e814f431c1e283d70736029c28b40b5941226ec2eb8946815701447f240a9822a293a053c5010bc902861aa8f7c813316ac1aa82eb042a099470d906d10d1023e08b805d0b15018e7af8ef703f6018a03dc39d12c6028202bca0f05ca2a12005c12b0016010c08781d300e2036c02b81410a4e08a202bc52703bd01261fa845f1ba5002e08783d500520124087812b0a4e002c00981d308f214a403086090eba1c042048ea107be04fc09883a107161a3c6988e4f00f60d44611833f1c250126087812b0a4e002c0e984791cd9002e00984af021e04ac29383c90a520124030838116ae18e40ec836d107232c47b38c5f01ba0a64863847d0816038478f81e70ae20e9c05381251de215b405180a90806002c5de404983a60184087812b009200a4304875d0c9e1c043ab86c903c2004c5ab84790b5605940fd808f039e04240e48fb5170629dc1e48237042e41cc2938159016a05540f9838b017e113c3a5805701320f7c20440998d1e01ec06680ab0b990126009835b03c204ac08781cf0212072402483c9091202640598235086a06820f0c3d5021d04ae1e6810f802607dc300810f03c20cdc527809f10fd043e09581f700c2043c24f8a4f118617cc2658a5e821f043c0fb8b0082570a8c08e82dd021204aa087c1e103ee074c0878a4e83c307dc50441a1898213a40d6410d821a01820cdc55f00c1060e10381a082ff1334094c1d30251049e106873a82330d54870411590fe2822079c5b31621039e3398b0880c3039c564817f03360454093811513d205fc49480f30c6a066c0308ac7145e12b402e8a8d190a1f740f0903d115204644cc417f82fe03cc1f2811482ff039c5648115065a24a44f4817f158e2a3410381830aa6167416785b121e9060e08a818301e505fe08a80f30bfa05fa0d8c4b5029906862ce82cf0b6215ac87a40f3822a076c54689e9158204540d880f30bd6018445186e502d624a2073c9e9159616540d08a2f01ce018482e87350bee24a20d0cacb0a120684073852d0336045403089e90bd624a421585610b2a01d436e862b0e8e097436785c9057a0b3c546835906460a7c0fd854a834306844cc82cb0702039c29680610b7a10ac494856107860b645a041a1951a076c08a40e781ce045431b805d03363b0445484cb0341039e07389e9033604540f2863516ee40f41ae8a6314520f5456385131251079608a8ac1099606c67a888a881cf2a340d88a6313d224a42b08999033604540738acb14520ca421b82c6836326644f489290aee2b2a0cdc9e903362a3431881b1158e18b4870899904b6079431881b1158e18b48708999059616a455a8acb0bd60184388881714c622a40ae820083cb18c40d88ac70c5a43844cc85a9156a17ac2c98061145e24a40ff81e502a609f445441b1836226640cd8a8d1ae215ac49441b180c216b40fe82130fea06c2109c9290b5a066c2b585470e5a1d1c546809b1569) (ReplayFast.packedGroup 6 0x1ccc03686cf03ca015c17b41a585f607ec03a4171896612241e0818a80a7014c6d640e780da1db439280fb03aa01b43b6870f01f6122424b8a95087205c421480e7034a13020eacf0b201906260ad83e0814b02942d685fb0c660844308860f104207d47728be502a22ccc7ba8f7316a90586108874503de3df2024c04908f1005e191807502c2005c8368265043d0586191906d04ca0dc41aa832b216e0c7c03a8051043e0f242bd40758046062408385eb00da00e408a859520ba1cc403a906d04ba02fc0fb85470bfe07840014075820e00e42ca85eb031201b408a862b0d9e01d43a386fd070209bc01681fd02c2075400185ab1a5e352c2a985c70b9a436417b85b7068203ec785806083ab06240368115017702ec05f4161807201d439b81d502b1041e0838189018b045400180c50e4e00e428280230cf602fa083c10703120d540b090e0818b01b406241fd85c600b2074c039022a03a20fccb79198206746594085810a2c920e0d109038107360e68365006107de0ac803901fa0f8a0ccc02d033202fa0f9c4c3098e135435341eba0de07966c08189a0de062467982a30c75077e1ea815901fa16f41e781de83c341b400b86d283bf11e4296858903363a92093cbe5043901e6098806d00f104765ab808b81161b7c093408b8006047405f815914d2022c011412782b2000c534812683ab17dc05f4127824e008a0e9c09505f1049e0938028839f05dc38140f78982131c07b89f080230f241ed83cf0bf6142c86385530022241a0e3c553036606ec2fd8eff107e073c0d981bb038e106420783c10686154c2fd90c7029a08742888d87058600440fa81f883a3227426b41cf8aa606ec0d985fb1dfe22740b690130981071e2a981bb036617ec77f83d107ae11e203cc39d00f106ee0dd83cf01c602fa0ddc0030ad602fa042c0a900ce021401441b98006081c01141b59f162f4424041b383660f3c0da8b0d0ac2251a0dac56b0aaa25320d9c19b01c62532035c3ff00d501be1ff806e82070ffc081410187fe040207cc3ff01f1018620680608343100c030419d880a01820c6c40100c105fe203806082f70fa4030415b89320182071c57500c10266071809881a311745df4087810e0902048c3b7012100460088c06808f011c0684133837a08e2094c505041a143c34f4077879601841ea829a80db067403683cb00c206340bd84af078a431c4a58f6714ae069c5f28ef1088610fc41c815b02fe0de40948137026631c4033406d80da0f54001406d80460f2c0308569007214140bd80670c5201dc03686df078a0f5c28b834f0e660d8437686cf016a00b464e838680db05ec03b83cb00c215a401c85050c523d9c07d85170e661b3c0d090d900d9069e257882080ef431c0c6817b185e01da0d0c629193106360c6819d80ce1334054418d87963c74030813f01fa16f41ea84410b023a620bfc37902520c120bdc09b0996019a0bbc56900c105be745848f1a410236046806082cf3b9410f409585ca0b8c04a41618c760d542d584af07aa081440d82588007000c58940578006015a049c003012501e6001807881eb000c07a415980062c5a0aac003044104fe001834a8277000c192413180061ec2096c003137d04ae0018cd881fb000c07e4129800640da08ec0030b85046e001901e822b000c765410f80061ea2083c0031095040e00184a08203000c25340f9800612a2079c00313f5039e00188ba817f000c4a840b580062aaa054c00315d5029e0018a848143000c57d409b80062c1a04ac003143101b6001897480cf000c4644063800626a202fc00321210166001813a8073000c58c402d80062952014c0031385008e0018a0e804303cc073401b859e288a009cb0d1e5a293a007c6ad1d9e0672005c2c9059e262a001c01b001601b4007801b00260f3400183d5079200b2001c01b00160f340fd800f03aa1d5c364800320a21d7432781d300be179c011802107aa3d7c44040038026000c00540138016004c00d802920da312c0b083cd218e01440f483c9006100a600581d50eae1b24007801b03a6017c2f3905107aa0f340318029198e07ec0d9803900b2228c40f80668017006c1e7800a805b00b4262821680cf179c0dc8716807307543ae864f03a6283401c8e4b19c5000e009800f00363604836837107aa1d0414280028047355438b40138c02003c009801b0c76008c03381d107aa16ac00181fb03aa1d5c2f38231037640f440f40678036167c2ca83d515d1018e00181fb03e5008e10c8d5500ce004a010cd5512ce28341648100801f008400d800f00da006c0118b57001e07543ae864f000607ec02f80390b3e0f3c030810315520a3455340239a86003c03180230432019e0ea875d0c9e1922031c05f0036003c03181d50eae1b2400181fb1382259c61d8f5f10d6029c4c0402380be006c0078063000607543ab86b903f6179c01187c9141a054c0bd87cd10f9008e00781d50eae1b2400d800303f6017c7af8d8b0ba601b403380a71506008c5404067801e006c001805102ce3e1c8364063800607ec0368038801f006c00181fb03a6003c51c887f13e9003e00d801316ae000c0fd81d300be003c031802917d2180c3ab86b90d92313444480f912ed018e00d801316ae000c0fd81d3014e00a45f4805910fe286a007c01b0026)))) (q (q (q (ReplayFast.packedGroup 6 0x86416c8053189e33945e180c3006601ac32c8719020203e424684d91b6a1d6c6dc40a1826e026e02e821904ad024e00180830912027c10d80931af6011409b8ec5027a35846e0802d0d5603b2049c00300ee020c0128489011643cc6548507031e32bc1dd8a8f098e323c0af8921003b01d411d801c8117022c02e821b013e020c2608ff104320b640298bc3034236c2045c43f00ba086c04f821905b236d2041c4b5000501d602e884d129e24dc48c88f30bd6012c49f859500ee217426581bd00ea06241e5892e80ef3d440014075828e1c9426481bd0266075426880770985018e02e821b013e086416c8b2e80a7017410d809f04320b646db404b80a6251c031892f0b4623cc837804a80a70f3c001863500da034c4a6819b126e17d40bd894f176e1424029406d895a000a031c00311e63adc48283d5128e3d9c07d90d9000618d405783cb0f7e069c00c807109761b343988063215e253a031c553038e008a025c04b0006125c42e84cd0c6a1c8c482848901f621344b1404b800618d4391890510ba29a400184cd095a43644b186cd0baa2d1c5938731026a145c0e387fc805b000c7a8805d00062a845008af10096018c374893f059e3d8c016857916063c740bd883f0006017472e8e410c220cbc16c811906c500b602e893f01c62a842f583d5005a22c456d8b4d00d9018e02e8aa1140222f4580893f0dd21b341059145040e05cc17e404b80c6012c49f4063927e193c167810d07aa2b6a025c0e3059e193c60d85cc806b01744ee8003006a018c2fd84b513fa1fa44798511009628040418075034e0f1400c802b0912179409a838f01ee03443fe407580ba000c01a84b500c627f4479804b140218d40698a090bd23adc1678081011627d45a8811708de02ac28384cd00ea32dc59e823b0929018e001805d079e12dc50089dd11e6018c504403580ba27744fe809314120f3c01a8a01099606f40ad84e50e521bb48a288f2806b000c02e8a0b006a2772049c00300ba282c4ee8093037a280401aceb713a223cc01a8a0c812b16cc50640938a06155404a8a0100063adc02e80030c6a16744ee851701261ccc26686ed13ea0e1c1d18a670d42259a04ac5550996024e3818a0c8117000c25686351af604bc09b8488810b3a6475481a11859020e1c680028103000c2fd838d096a1ff403cc1351ecd01de07d817880970b3c025407581c601b62cf882480cf038c3f740638b3a15ac3f7406185ca0b8c50d405f8862130202ec1db0005016639784c080230044001403d891e2bda00ec0030436017416c801d09a61a94255803d1b66313c0c98bc280af048c41289388077056c255402d879e11e2014c1370119008e00186170bf60232003c003098e0f540b640038076026c001805700da00a40038107014e008c1ea80a90b3e001c0148107025600b202bc03b20de026a01dc0290006001c26c830700060f3c001803b000e00a408380b50142019c095815b004617ac36c404b82b60c02014c04b00ae008c054802900ce17ac08a866680af012c02b802300b2053c8378131014e04ec08d876680b3012c143405783ca05740f9404b87aa000a01dc3d5015100e677184c0800700ec01180030072070c05f403b818a07ac053402d85ca1472003c02d06a6001c31c803b1d722d5c0258507043e01d2025c0070c7200b41a9803b1d7207cc03e815f038900ee003802d196218e4257883903b2111401d859b079e16ba01dc007005a20e425781e3098e32c40dd906f0c723d9c02381d9224a0d1c2d785290a4a09c4014402d800e12bc01d4007800e1dec003804b002f0f2c0b84007800e01b402f800700ae018a003c059027601640258057002e00e401183d5000610dc314816500ee03d404a81570a0a190c39586d50142121439687470e3e17342e38029005a029c16682bf0b6a0ce409487d906d2001a02cc05900bf0f5400181cf0071016603c80570262012c09580a9152a020c0e4405780ae01b4151813a80af01640258017004602542f5812b00ae18ac32386cf0dfe017c001850b0b5602fc0e982f701f607ec244852b092e154c030824f20b5017e011804b025602ea025c1e500da012c02f807503f60f54001810f01d1017e02f81150096008c00b809b015207f40f2806d0bd618ac36780e70349012e0f2806d002e008c014802d017e04540254063802e018a03cc5eb0045018e0548029004602fc01680c700cd005e02b85ff00c6005c07540638656018c02b85ff010a01e426081ad08da00e45ef833a80f3015c031832b010a01e404081270b16249a042cbe508f21d6c64983430982130c07791050e5d01e602b850b07920f6c262850c80c70f541e5858b066e018c195809280c7008c1e582a300da0cdc001803906fe02fa02bc05700c604740ef406380ae0f3c0ac8589033601e42de80fd1bae3c740ac819b0b1202fc74c817b01e607fc031407982b2066c2c480571e360fe41ea808b017e02140bd807901e502165348cb91cc63d5409b8233202a20e203ccf1b07f2015c2c4815903360f5405f808b14d207ec014813105920bf436686bd0506020c0e4808500f1022e0ac819b0b1211e409f8e9480af160c04580e502b2000c2818057004602fc33d81b90b3a1ccc3678f5f014e005c0cc40578006140c0aa821b025a008c59885190cf2) (ReplayFast.packedGroup 6 0x34e02e82de819701744ee40c58af2000a061c57d000502fe02e82d8817715fc00140958c2a000a047c61d0005020630d800280d3017455340658c26000a000c003204a0b7486081ed0c66182c000403780ba000c034803700ca018400284bd084e013c1db80810c5a18bc30582d907960f3c084810505860732040c00300ba3e64770406b80ba159a034c05d000601ac01b806900ca01840028e4f1bc2431c1268067097a049409a84271a0e072c02783b7056238f45e883791dc20bc4305804f020a0a5c7e6406b806e0184034806b00ce0202044c32f00050206001805d048208ec2fd802b03e23eec316862f02c20b62035c0651c9e019c035800300ba17ec86380051f7618b43178613084e013c1db854301e200c40f381f102c2216404f8db480d70894332808104a601d201bc00300c20014035832f000615fc002860d026a02246b680c9058600da044c0030afa0902040c2411b4901ae034807500d6000c122857d0afe154c03380810b3a173416a874681030a2c4e7406f80ba0b6410d8db480d701d412280690f56154c18b80030aa6172c2be857f004101a6034824900e901a6001805d0196018400284b1079e01a48128345043607740f48b37166a383c1378ddb055201ac037832f026a042432986590cb61ff46b68f530e321b147df817d04c63e0407c810105a617e42ca80890346213a035c003079e00141a2902503da0b7486082551c261834000406980ea09541278dd11b4a000c2be80050c1a301a01bc003000a04942be860d096214dc2088da51c1e381467a8037091e00ea033c003065e0012030c00300c212c424440618006018466080050c2a1222030c06700c232ac02e8f991fa9019e2a98005196607e40c681411979018641385c51985013602e8202807b017454d400f800a091c1228137184500160018005007a15fc2be800f1b7e01d40268e6f00c2081c0104061800601347378005007a15f404a8a0a809b000c002803d0afa16f201ece6d00ea01740078dbf04a2094c718839f17f9003e0018005041e003a01dc06b0dc20402007c003000a00ec736857f001e00f483985fd02cd00f60018005007639b42bf803d0cca003468982dd097a39a40308e6b1fe63974247804c80c30034689848d009b16f457b8e6f181601a201ec003000a17f425e81491fb500ee00180050aa6319c02e800502ea003c83986651a26003401d8e310fd63dd4737837d0a62169c528403b800600142e28e6f097a11ac7348e5d0a6600f2007c003000a12f4107800f1cda053401d8665001a0134718824b00e90136001805d000a083c25e800f029a00ec332800d0c3a178473682d90fd60a147ba8e6f1dea0dec2988ba71cad00ee0018005097a003c0a68e6d041e36fc03a82470099003e00180050afe003c6df809f001e001403a803b001a107c0db403b8006003c00284bd041e00ec019862f0c3617f4120403b8006001425e820f0c5a16b430d85fd047e00bc544403380ba21a2007c003000a15fc86082dd0cda086c028814b006207740f481e71c4200cc00780748067107c002400f80ba09bc0028d4d17fa33747188f7505260dec6398e57018600cc1308f9700d5001600184b50006017400285fb0c4e186c316862f00c21ab4007853900060174002862700c217ec30d862d0c5e003c6df838d1cd20b64429803b1c61003e007821a80c339a45fe81a100723972002cf1d1cd239740d08bfd0d5a39a40c681a117fa31cc022805d1cda40647188b43168a44342c28e6f044e149c002800d216e054410c401580ea005423c8060802b000c016815b1ea20052030cb4b0025005602e8a9b116a2b542cf80668027000c8638077002a02a4041848910360414057803900c20d5405f80130bf6144414b8167071e361c1e283b90982131c0e08349035a18d43c78081011e0a72009c00300ee005405480831036122408280af00c20d5405f80750b0a004c75c903d0c3e32a409b81350052090416e83730b36044a009c00300ee0054054806106aa02bc2c280831036122408280bf00ea038c05d90c70c6a090406280c7104211e427188b10e3a004a063c02f0155031602e81b51f1601c404640bf800606c413c858480c3000c03a8077002a02a404180af01c61224082881b151e11c403081b117ca1612030c07500ee00540548083091202bc0828a8f195e10fc05f80bb00c222244618ae7118d02fe00187fd026a06a2030c07500ee005405d80a90106122407d806105f21b2437280af005a01742658e0902d634aa05dc03510f902d602e806105f22ecc3648aa5174a3f72057c083079605c402e881b091204141e090c7043a0f2c1aa814b02be02ac1be80030bfa1c8c316836481570bc41328d7c80b302f4059846100b102a600184b5218e0814050c3c907aa206c24485ab042a062c1aa8862802b01740018077218e01d404983cf04320b6425a8489103604141e480310072005409b8ec51c61005600184b507aa0f3c0508125002900e67f88038802b43cc0548bf117d62c7c5ae8b8b091e00544d58ad5116a07fc0a940a9800602a40d0819d1ca6149c3068f1909a502a60018e4302fe391c293860d1e3208aa050c003079e2f9c3138e331e3a0684716409380ee024c04dc083079643cc244809f0436026c0508125014f017410d809f0796)) (q (ReplayFast.packedGroup 6 0x39a201bd0b7006e0f9c84f4037a1620eb2010c5bd00ea010c01b8391075a39cc33280bb01de02043168020806f002402190b700ea38cc00583e7053a2ccc01f803701f9010e7198075001a410c6a4824b008639cc01bced71cd100ce8218fb51a9100262de804f1cbe002473a804b1ce600dc010862d010203bc120402180a601d485b8e75006602042f080ef010e199472c8d7d004237041038024806f02ec0bd8036806718bc02990b10065013e73a804b1ce6017407780810c5a18bc02b83fb07fa013c05d82dd0066014a02ece75009639cc120804f00af117c734404f87f60ff405d841705ba40145db404b8aa6023c077804b0b7a39d429785311cbe003464083fc8097059471985c50b7a39d201ec0f509f900de2d98af880632274809848108ba1302013cc091cf20684742402594ce032a00fc02501b2036c00f80b3016200bc0158027003204c424484d72082130c0b1813705e200c40a6810d01fa04b4120862f0156057c1868074806300bc00c8027005602c401290410166036c00f813109ae130c0b182f10982366c0158027003216141488ed0804b00c401780270032013c178802502ba0d32012c019004e00ac01284cf006e013c018802f015600f4178801f00961794079813c80970f540254025804a161401b404f806e00942c2812d0032009c01584cf025200c2025c479013900f601280370062009c00c8585017e026409680c6806f00dc84080bf004a02cc2e0802f07ee007c06080b1007a023406a847901ea06440468479026603bc08b81c7028e021412080d1078e028c05c81a108b22ef45cc8bdd091e01ca01ec3d5006f009400f80b30162141c046803d087e135c2604031804a00c405985c1011a0384097802f07ee02c4015814d023e090401b84d7032e05840bc82328063009436d8019005e009c018839b01de00ac4058506807b11d40984031816202cc017802507ee007c01580370062047c26b814500ba03ec01e40318062204401bc0b1003e00bc098847517522a22018c585004b009c0158019052203ac059802f1e3216fc093401f805e02cc778801f01be035c05985bf0056009c00c808d0522047200fc01f07aa075c00a401f8b0a02cc0158027003203ac1488be5221216fc0914001800a018409a8001002303d4389400180ea01840028139000204dc00880230aa603cc01e8a010bd6013c0188593006e14940128067019a16b414b818f05c2042402582f90d9a1cc400f88ab00ae0392018c061009e00f40028001026e04e4008802301e601d40448031018a00940268067019a40f414b82f501ce053c78c8dfb181209146e2406790a6029403740318002001403081370272013c008802301e6161408481050a420f2431980310bc90176073814f09ba2bc2018d0c700620bc40508106807b0174000800500c204dc09c8011004600140798061026a000409b804d007a2f2c6b280ed03423fc46e3403d80c2000400280f300ea04d40448137007a02440d0824f00ce39042a0807e81232fbc121910917b100f6030800102b600f4084800501e601d409a8125011204dc15e910900ce2e4c5dc8bd9037a220c43a90d906063f7a033c1a1048a35b470284db0122384202ec0050002018409b81390022008c07980750112307c0268dcd048a4424707404d8a4e0b0a025cb23169606845a440378002001403081370c5a3354011401180220004030800500ca03dc0788005011204dc08581050052038c6118ea103423a541db8fd51b0602dc52e829680230004002806501ee018409b8125026a00a401b81770022251a01bc00501ee01946118d991a623a840d0805d1d2a3fc4751400180c2001409b803700c200040808b92800303a401b8c1f00020184002804b009a019c2a28c2501a6308402e81351771034e0c580c30d56034c0cf4067800a03a40338426809b012c0748c1f000a2f640c48bb9011204240b98303181201740268c2080bb123426d8930800300dc030805d02fe00020c5c4691f9900060808b93031200045dc4101824a0012000c0e917b20404000800f877a3f3423484c080032f641e7800501860454007862d0c5e00045e54101983e3044213848f0186040457b8715045a08243514189826a00120bfc061026e001202ec00500c204dc0308037079e00141a28bcb00ba2fbc1288c2300cf03cc06180670a6d05ae813829c80bb0f3c00283450112090423281150c5a18bc05f816b0549006e02e801a814b017446b4003814a000a0bec05d1ef9033602e80cc80170174005417980ba1f7a0a6c14d000505d602e84aa82e701740be417180ba086209ec13d000505b60b6800282d701747bd416780ba11220b2c05d1f31058602e890c82bf01740d541598c4e000a0abc4930005055602e821082a70174805415180ba2f420a7c05d06c5052e02e8a74829301744494147996e000a0a0c05d174904fe02e8ba6827701741cf41339dfe000a098c7fd000504be02e8fd6825b01747c5412b80ba2252094cc8f0005049e562800282473064001411d872e000a08dc05d1045045e02e870c822b3c54001410f9df6000a086cedb0005041e02e835e81fb187c00140f98c2e000a07bc611000503d631a800281e7183400140f18c16000a077c5fd000503ae2fd800281d312c400140e780ba0de2072c05d1539) (ReplayFast.packedGroup 5 0x18b43178155043a00bc00c83cb0016008405980bd02a205940558187175229dc04b4005801e18bc316800502aa0022002c00900520fcc0058033005a008428880050b7e1522014c00b0c5e00cc016862d004200240aa80290a2200fc00288d0805300a401980210006122201fc62d0c5e002c0048155006600b40108511000a1532014c62d0c5e00240aa80f502a611e40148447030d00a60418820800700a40014037824a000a01ac137000500ce07b8002806303cc001402d81e2000a011c095000500860328002803f04d4001401d98d2000a006c01d0005002e04480028013000c005800901ee020c04983d50792007c005800c803f006c00ec1350911006e041813101ba11f4863801f0709002e004841b0016006c05283cf10a601ba00dc0030106006c03c81308037106c004c003010600241e7801b01ea41bc7b38047024a04dc053401b8012002c05283cf10a6059c0e3806e8013020c24490c70072006c00e8479001200c200ec0030106042c08281370112008c01480f11b0e0a5a00dc003010600e42448109218e041409b8089024a04d407a80470262037400d847d003e102c882801c8037000c0418489026e0f54045400d805a002e03b80bf001a006c1e7821b188e002c07d8037006600d4427885f0aae21e40108185165a15ac667403780360f3c031403380061364044807b025622ac0c187ec804300d4439401b801a13640418014801b000c03b84d9010602241e58009001a046c03e907310420064038814501f60004769805f090100361e5800b01f6001c00040098796020c004400b81061222001c08300050016317862d08ca1d2c0be400380160014075810d0186020407a8002800b01d4006806900360b3c7198037034200147628be68037006c0068a0b00d201d405d81831619006e0068069141601d4087800303060f3c586400d801a008412090b101de055c04781711b5e027c05d8002801b01d4006822d0066023c077801b022100ce019803f084a001201fc075001a08b400181571486006c0bd80379e3a38b2019c5bd00ea2d6c0198037082a001201bc313000900ce006805b00aa14d488b4021a16e090485880ef16660202001c00308f20012001c003008a0026056801f1041000e001800500120c4c23c83d50366161473181a11805000e07580810c5a000c0248004800703ac040862f0c5a04340ac80090006001444e901300ea11e422382a700422fe40df8e2c804306846008be7091605d2001c2dd00a20f74001821a801300240ac800b000a3b1403a90431aba0eb2004c0090017054c0024009801201d4719800b004200dc019904301b6))) (q (q (ReplayFast.packedGroup 4 0x13045e78180800300c42a9800709b2052c012815b218e122449180fb006a01340b08109020a1dc478c800f00660002007c4d3057a122407d84c302c63e4405480130baa02d2003c00f029e007c0088007001e053c00f8011004201b401e846f000a03e40758179038e364c837877902920a6463e81691ab10086007814f003e004400283cf022a050409f8f6701f6071c012878102c1007e007814f003e3d9a007c01d0042039c014800f00da3d9c2378041038e001c6078e8b034239fa014c011001f003c5784021801e0084014801115e100a6074800c8043039c007841b01d20d0c01b801f038e10747458d21181e363408180c9032a1c5401d820921f1003e073800f00520084074802d006e1222016c3cb01d200b420a875b09b900b6074840f038e00ba010c00f01ce00b40418020806711840e84021800a03e407584891e3a071c010402f82de39fa016c0290226008c0188005124618cc863848900ee1dc40828107151e02840a1402981ce007423781c70052001e03680310836248c01e906f05320014003801a805301b47b380219cfe00dc0b7400f803a004453d8623002500160048021001a00a400283cb006603d4010800f005a42ac09d8426805b00a4316862f02aa087400c8005079600cc0108187019e01dc04b400f8052) (ReplayFast.packedGroup 3 0x2c07f85e1001b020c07c400b800e008c007800b0062000400983cb0012033410e80190056031c13281af001a3b9400a400d821200340a24015801604b4035816a8027003c000800500121a8400e801300360b74011800f0b0a00240668001000a12240848511003a1a84018859b0f1e07cc1a4829c8027008c0048001000a1a8400a400f8002001408c8008800f020c01a84888003002c00e800100ee005a001c0af013500060418005000203e407584890006001400080f901d63c7400384d901ce00cc0e3800f029605e40ad8e96801f048474540018002001c26c80e7000a122401c8035004e044c01986330986)) (q (ReplayFast.packedGroup 2 0x4cc0778037003a004403681c708de00f4120811706e6028c1e381a1173213dc24788fa801300740a98010800f001c005800909820ef400980e907820344213401380121304009883f02d9004e00580148013002c0048059002a002c07487a480130024009401581060232004c00106aa0022009c0050002) (ReplayFast.packedGroup 1 0xa002c00080eb0019000603b800f0006001c0078f6700020014004821b204a1a842834009800e00240058f67006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26308 : (runProg 6 (evenMask 217) (s26308,get4 s26308 0) p26308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [57] 0 0 (by decide))
  have Z6171 := (m.poolC false [10, 12] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h56 h63 h64 h76 h84 h87 h90 h98 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26308 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4422,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z876,(R (R (R Z5402 u63 63) u90 90) u127 127),Z876,Z876⟩,⟨Z1826,(R Z6845 u28 28),Z1826,Z1826⟩,⟨Z3071,Z7603,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4955,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5580 u63 63) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2081 u120 120),(R Z7028 u40 40),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3425,Z7781,Z3425,Z3425⟩⟩,⟨⟨(R Z461 u12 12),(R Z5097 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1355,(R (R Z5842 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2507,(R Z7238 u28 28),Z2507,Z2507⟩,Z3656⟩,⟨⟨Z684,(R (R Z5234 u63 63) u127 127),Z684,Z684⟩,⟨Z1606,Z6747,Z1606,Z1606⟩,⟨(R Z2713 u120 120),(R Z7446 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4598 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R Z5439 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1861,(R Z6875 u40 40),Z1861,Z1861⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7647 u28 28) u40 40),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4995,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1125,(R (R Z5637 u63 63) u127 127),Z1125,Z1125⟩,⟨(R Z2263 u42 42),(R Z7090 u40 40),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3489,(R Z7844 u40 40),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z573 76),(R Z5132 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1389,Z6003,Z1389,Z1389⟩,⟨(R u98 Z2589 98),Z7263,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3759⟩,⟨⟨(R u7 Z723 7),Z5266,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1650,Z6768,Z1650,Z1650⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7491 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4707 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5477 u107 107) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u98 Z1956 98),Z6913,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z3319,(R Z7713 u40 40),Z3319,Z3319⟩⟩,⟨⟨Z334,Z5045,Z334,Z334⟩,⟨Z1187,(R (R Z5692 u63 63) u127 127),Z1187,Z1187⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z7165 u40 40),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3545⟩,⟨⟨(R u76 Z592 76),(R Z5178 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1476,Z6529,Z1476,Z1476⟩,⟨Z2649,Z7325,Z2649,Z2649⟩,Z3806⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u106 (R u98 Z1740 98) 106),Z6794,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7527 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4922,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5527,Z1044,Z1044⟩,⟨(R u71 Z2012 71),Z6967,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3373,(R Z7751 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z5741,Z1235,Z1235⟩,⟨(R (R Z2478 u40 40) u64 64),Z7202,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3613⟩,⟨⟨(R u109 Z644 109),(R Z5203 u90 90),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1553,Z6724,Z1553,Z1553⟩,⟨(R u56 Z2673 56),(R Z7401 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3864⟩,⟨⟨(R u1 Z817 1),(R (R Z5354 u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1767,(R Z6819 u28 28),Z1767,Z1767⟩,⟨(R u121 Z2957 121),(R Z7583 u40 40),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4453 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z880,(R (R (R Z5407 u63 63) u90 90) u127 127),Z880,Z880⟩,⟨(R (R Z1839 u34 34) u40 40),(R Z6851 u40 40),(R (R Z1839 u34 34) u40 40),(R (R Z1839 u34 34) u40 40)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7615,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z269,(R (R Z4965 u63 63) u127 127),Z269,Z269⟩,⟨Z1105,(R Z5589 u107 107),Z1105,Z1105⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z7036,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,⟨Z3441,Z7791,Z3441,Z3441⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z5104 u84 84),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1364 u28 28),(R Z5853 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2518 57),Z7244,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3666⟩,⟨⟨(R Z701 u110 110),Z5241,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6751,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7451 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z919,Z5447,Z919,Z919⟩,⟨Z1871,Z6879,Z1871,Z1871⟩,⟨(R u62 Z3191 62),Z7683,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5001 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2268 u12 12) u42 42),Z7122,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3500,Z7851,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1393,Z6169,Z1393,Z1393⟩,⟨(R u98 Z2605 98),Z7276,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3764⟩,⟨⟨(R u71 Z742 71),(R Z5283 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1654,Z6773,Z1654,Z1654⟩,⟨(R u126 Z2815 126),Z7499,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4731 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,(R Z5490 u117 117),Z976,Z976⟩,⟨Z1966,Z6939,Z1966,Z1966⟩,⟨Z3324,Z7717,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5056 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1195 56),(R (R Z5701 u63 63) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u62 Z2362 62),Z7173,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3564⟩,⟨⟨(R u76 Z596 76),(R (R Z5183 u84 84) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1490,(R Z6635 u40 40),Z1490,Z1490⟩,⟨Z2661,(R Z7353 u28 28),Z2661,Z2661⟩,Z3828⟩,⟨⟨Z787,(R Z5316 u90 90),Z787,Z787⟩,⟨(R u106 (R u98 Z1746 98) 106),Z6800,(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7548,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4933 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5536,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u71 Z2021 71),(R Z6982 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3382,(R (R Z7759 u28 28) u40 40),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5077 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2486,(R Z7210 u40 40),Z2486,Z2486⟩,Z3617⟩,⟨⟨Z654,Z5210,Z654,Z654⟩,⟨Z1565,Z6729,Z1565,Z1565⟩,⟨(R u56 Z2678 56),(R Z7413 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3874⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z6830,Z1773,Z1773⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4312 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4478 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,Z5420,Z887,Z887⟩,⟨(R u98 Z1847 98),(R Z6864 u40 40),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z3115,(R Z7624 u40 40),Z3115,Z3115⟩⟩,⟨⟨Z290,Z4973,Z290,Z290⟩,⟨Z1113,(R Z5604 u117 117),Z1113,Z1113⟩,⟨Z2207,Z7042,Z2207,Z2207⟩,⟨Z3451,(R Z7823 u40 40),Z3451,Z3451⟩⟩,⟨⟨(R Z514 u12 12),(R Z5120 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1373,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1373,Z1373⟩,⟨(R u121 Z2547 121),(R Z7250 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3716⟩,⟨⟨Z705,(R (R Z5246 u63 63) u127 127),Z705,Z705⟩,⟨Z1639,Z6757,Z1639,Z1639⟩,⟨Z2744,Z7470,Z2744,Z2744⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4672 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,(R Z5455 u107 107),Z938,Z938⟩,⟨(R u109 Z1899 109),Z6888,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z3208 126),(R (R Z7692 u28 28) u40 40),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5011 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5658,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 Z2282 106),(R Z7133 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3517⟩,⟨⟨(R u76 Z582 76),(R (R Z5158 u84 84) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),Z6395,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2620,(R Z7285 u40 40),Z2620,Z2620⟩,Z3780⟩,⟨⟨(R u71 Z749 71),(R Z5294 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1658,Z6779,Z1658,Z1658⟩,⟨Z2825,Z7515,Z2825,Z2825⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4906 u84 84),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z983,(R (R Z5502 u63 63) u127 127),Z983,Z983⟩,⟨(R u7 Z1990 7),(R Z6954 u40 40),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3339,Z7727,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z362 71),(R Z5061 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1202 56),(R Z5719 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2401,Z7179,Z2401,Z2401⟩,Z3572⟩,⟨⟨Z620,(R (R (R Z5192 u63 63) u84 84) u127 127),Z620,Z620⟩,⟨(R Z1498 u125 125),Z6714,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2665,Z7363,Z2665,Z2665⟩,Z3833⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z6806,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u57 Z2939 57),(R Z7559 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4940 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1077,(R Z5553 u107 107),Z1077,Z1077⟩,⟨Z2061,(R Z6992 u28 28),Z2061,Z2061⟩,⟨Z3388,(R Z7763 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5086 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2490,Z7218,Z2490,Z2490⟩,Z3642⟩,⟨⟨Z663,Z5217,Z663,Z663⟩,⟨Z1580,Z6737,Z1580,Z1580⟩,⟨(R u56 Z2683 56),Z7421,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3878⟩,⟨⟨(R u65 Z851 65),(R (R Z5369 u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z6835,Z1791,Z1791⟩,⟨(R u57 Z3021 57),(R Z7593 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5429,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1855 98),(R Z6869 u40 40),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R Z3119 u122 122),(R Z7633 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z296,Z4985,Z296,Z296⟩,⟨Z1118,(R (R Z5621 u107 107) u117 117),Z1118,Z1118⟩,⟨Z2247,Z7051,Z2247,Z2247⟩,⟨Z3470,Z7832,Z3470,Z3470⟩⟩,⟨⟨Z519,(R (R (R Z5126 u63 63) u84 84) u127 127),Z519,Z519⟩,⟨Z1379,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1379,Z1379⟩,⟨Z2582,(R Z7255 u28 28),Z2582,Z2582⟩,Z3729⟩,⟨⟨(R u7 Z714 7),(R (R Z5257 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1643,Z6762,Z1643,Z1643⟩,⟨(R u62 Z2780 62),(R Z7481 u40 40),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4690 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,(R (R Z5463 u63 63) u127 127),Z958,Z958⟩,⟨(R (R Z1945 u34 34) u40 40),Z6903,(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨(R u126 Z3306 126),(R Z7696 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5038 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R (R Z5676 u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2286 76),Z7156,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3528⟩,⟨⟨(R u76 Z588 76),(R Z5172 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1469 u30 30),(R Z6475 u40 40),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2635,Z7300,Z2635,Z2635⟩,Z3789⟩,⟨⟨Z762,Z5301,Z762,Z762⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6788 u40 40),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u56 Z2831 56),Z7519,(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4915 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z995 u28 28),Z5510,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1996 7),Z6960,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3355,(R Z7737 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z366 71),(R Z5067 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5734 u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2454,Z7193,Z2454,Z2454⟩,Z3593⟩,⟨⟨Z631,(R Z5197 u90 90),Z631,Z631⟩,⟨(R u126 Z1541 126),Z6718,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2669,Z7381,Z2669,Z2669⟩,Z3860⟩,⟨⟨(R u76 Z803 76),(R Z5345 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u98 Z1757 98),(R Z6813 u40 40),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u57 Z2944 57),(R Z7568 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4946 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1089,(R Z5568 u117 117),Z1089,Z1089⟩,⟨(R Z2077 u120 120),Z7007,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3417,(R Z7777 u40 40),Z3417,Z3417⟩⟩,⟨⟨(R Z436 u105 105),(R Z5091 u84 84),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2501 u110 110),Z7225,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3649⟩,⟨⟨(R Z675 u30 30),Z5223,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z6743 u40 40),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2694,(R Z7439 u40 40),Z2694,Z2694⟩,Z3907⟩,⟨⟨Z859,(R (R Z5384 u90 90) u107 107),Z859,Z859⟩,⟨(R Z1815 u107 107),(R Z6841 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z3034 57),Z7598,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4434 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z877,(R Z5403 u90 90),Z877,Z877⟩,⟨Z1827,(R Z6846 u28 28),Z1827,Z1827⟩,⟨(R Z3092 u64 64),Z7604,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z247,(R Z4957 u107 107),Z247,Z247⟩,⟨(R Z1102 u30 30),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2082 u120 120),(R Z7029 u40 40),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3427,Z7785,Z3427,Z3427⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z5098 u84 84) u117 117),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1358,(R (R Z5846 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u57 Z2509 57),Z7241,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨Z689,Z5236,Z689,Z689⟩,⟨Z1614,Z6748,Z1614,Z1614⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7448 u28 28) u40 40),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4602 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5442 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1862,(R Z6876 u40 40),Z1862,Z1862⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7650 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4996,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1126,(R Z5639 u117 117),Z1126,Z1126⟩,⟨(R (R Z2264 u12 12) u42 42),Z7096,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3493,(R Z7846 u40 40),Z3493,Z3493⟩⟩,⟨⟨(R u76 Z574 76),(R Z5133 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1390,(R Z6011 u40 40),Z1390,Z1390⟩,⟨(R u98 Z2592 98),Z7272,(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3760⟩,⟨⟨(R u7 Z725 7),(R (R Z5267 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1651,(R Z6769 u28 28),Z1651,Z1651⟩,⟨(R u62 Z2789 62),Z7494,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,(R (R (R Z5480 u63 63) u107 107) u127 127),Z971,Z971⟩,⟨(R u98 Z1957 98),Z6918,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3320,Z7714,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5046 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1189 56),(R Z5694 u117 117),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z7166 u40 40),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3547⟩,⟨⟨(R u76 Z593 76),(R (R Z5179 u84 84) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1481,(R (R Z6549 u28 28) u40 40),Z1481,Z1481⟩,⟨Z2655,Z7328,Z2655,Z2655⟩,Z3823⟩,⟨⟨(R Z780 u12 12),(R (R Z5312 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 Z1741 98),Z6795,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7529 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4194⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4926,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R (R Z5531 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z6969,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3375,(R Z7752 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z386,(R (R Z5073 u84 84) u90 90),Z386,Z386⟩,⟨(R u57 Z1239 57),(R (R Z5742 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2479 u40 40) u64 64),Z7203,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3614⟩,⟨⟨Z646,(R (R Z5204 u90 90) u117 117),Z646,Z646⟩,⟨Z1554,Z6725,Z1554,Z1554⟩,⟨Z2675,Z7404,Z2675,Z2675⟩,Z3866⟩,⟨⟨(R u1 Z823 1),(R Z5356 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,Z6822,Z1768,Z1768⟩,⟨(R u121 Z2962 121),Z7584,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4455 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z881,(R (R (R Z5411 u63 63) u90 90) u127 127),Z881,Z881⟩,⟨(R Z1843 u40 40),Z6852,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z3104,Z7616,Z3104,Z3104⟩⟩,⟨⟨Z270,Z4967,Z270,Z270⟩,⟨Z1107,Z5591,Z1107,Z1107⟩,⟨Z2194,Z7038,Z2194,Z2194⟩,⟨Z3443,Z7792,Z3443,Z3443⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z5111 u84 84) u117 117),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1365 u28 28),Z5855,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2535 121),Z7246,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3672⟩,⟨⟨(R Z702 u110 110),Z5242,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1633,Z6753,Z1633,Z1633⟩,⟨(R (R Z2718 u84 84) u120 120),Z7454,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z5449,Z922,Z922⟩,⟨(R Z1893 u45 45),Z6881,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7688 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z5006,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2279 106),(R Z7123 u40 40),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3501⟩,⟨⟨(R u76 Z579 76),(R Z5141 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1426 76),Z6171,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2608 u122 122),(R Z7278 u40 40),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3775⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1655,Z6775,Z1655,Z1655⟩,⟨(R u126 Z2816 126),Z7508,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4732 u63 63) u127 127),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z977,(R (R Z5493 u63 63) u127 127),Z977,Z977⟩,⟨(R u98 Z1969 98),(R Z6941 u40 40),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z3326,(R Z7718 u40 40),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5057 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1197 56),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u62 Z2364 62),Z7176,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3566⟩,⟨⟨(R u76 Z597 76),(R Z5185 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1495 u125 125),(R Z6675 u40 40),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2662,(R Z7355 u28 28),Z2662,Z2662⟩,Z3829⟩,⟨⟨(R u76 Z790 76),(R (R Z5318 u90 90) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z6801 u40 40),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z7550,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,Z4231⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4936 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1074 u117 117),(R Z5538 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2022 71),Z6985,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3384,(R (R Z7760 u28 28) u40 40),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5752 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2487,Z7211,Z2487,Z2487⟩,Z3618⟩,⟨⟨Z656,Z5211,Z656,Z656⟩,⟨Z1574,Z6731,Z1574,Z1574⟩,⟨(R u56 Z2679 56),Z7416,(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3875⟩,⟨⟨(R u65 Z845 65),(R (R Z5364 u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z6832,Z1787,Z1787⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7590 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z888,Z5424,Z888,Z888⟩,⟨Z1849,Z6865,Z1849,Z1849⟩,⟨Z3116,(R Z7625 u40 40),Z3116,Z3116⟩⟩,⟨⟨Z293,(R (R Z4978 u63 63) u127 127),Z293,Z293⟩,⟨Z1114,(R (R Z5607 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2210,Z7046,Z2210,Z2210⟩,⟨Z3452,(R Z7824 u40 40),Z3452,Z3452⟩⟩,⟨⟨(R Z515 u12 12),(R Z5121 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1374,(R (R Z5862 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u121 Z2548 121),(R (R Z7252 u28 28) u40 40),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3722⟩,⟨⟨(R u7 Z707 7),Z5247,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,(R Z6759 u40 40),Z1640,Z1640⟩,⟨Z2772,Z7472,Z2772,Z2772⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4674,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,Z5457,Z940,Z940⟩,⟨(R u109 Z1902 109),Z6890,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7693 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5023 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5659 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z7153 u40 40),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3519⟩,⟨⟨(R u76 Z583 76),(R (R Z5159 u84 84) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6407,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2623,Z7287,Z2623,Z2623⟩,Z3783⟩,⟨⟨(R u71 Z751 71),(R (R Z5297 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,Z6780,Z1659,Z1659⟩,⟨(R u56 Z2826 56),Z7516,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4909 u84 84),Z88,Z88⟩,⟨Z986,(R (R (R Z5505 u63 63) u117 117) u127 127),Z986,Z986⟩,⟨(R u7 Z1992 7),Z6955,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,Z7728,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z363 71),(R Z5062 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,(R (R Z5721 u107 107) u117 117),Z1203,Z1203⟩,⟨Z2406,Z7181,Z2406,Z2406⟩,Z3579⟩,⟨⟨(R Z621 u45 45),(R Z5193 u90 90),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u126 Z1530 126),Z6715,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2666,Z7366,Z2666,Z2666⟩,Z3854⟩,⟨⟨Z800,(R Z5334 u90 90),Z800,Z800⟩,⟨(R u98 Z1754 98),Z6807,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u57 Z2941 57),Z7561,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4941 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R (R Z5555 u107 107) u117 117),Z1079,Z1079⟩,⟨Z2067,(R (R Z6996 u28 28) u40 40),Z2067,Z2067⟩,⟨Z3412,(R Z7764 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2497,Z7220,Z2497,Z2497⟩,Z3644⟩,⟨⟨Z665,(R Z5218 u117 117),Z665,Z665⟩,⟨Z1582,(R Z6738 u28 28),Z1582,Z1582⟩,⟨(R u56 Z2684 56),Z7427,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3879⟩,⟨⟨(R u65 Z853 65),(R Z5371 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,Z6836,Z1797,Z1797⟩,⟨(R u57 Z3022 57),(R Z7594 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4539 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5430 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u98 Z1856 98),Z6870,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z3120 u122 122),Z7636,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z297,(R Z4987 u117 117),Z297,Z297⟩,⟨Z1121,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1121,Z1121⟩,⟨Z2248,(R Z7072 u28 28),Z2248,Z2248⟩,⟨Z3471,(R Z7835 u40 40),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z522 76),(R Z5127 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1385,Z5967,Z1385,Z1385⟩,⟨(R Z2584 u34 34),Z7258,(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3732⟩,⟨⟨(R u7 Z716 7),Z5261,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1644,Z6764,Z1644,Z1644⟩,⟨(R u62 Z2781 62),Z7483,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4691 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5474 u107 107),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1948 u40 40),Z6905,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7698,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z5040,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2287 76),(R Z7158 u40 40),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3530⟩,⟨⟨(R u76 Z589 76),(R Z5173 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1470 u30 30),(R Z6515 u40 40),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2645,Z7313,Z2645,Z2645⟩,Z3801⟩,⟨⟨Z773,(R (R Z5302 u63 63) u127 127),Z773,Z773⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6789,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2838,Z7520,Z2838,Z2838⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4917 u84 84) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z996 u28 28),Z5514,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1997 7),(R Z6961 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3357,(R Z7739 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z367 71),(R Z5068 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5737 u63 63) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2461,Z7195,Z2461,Z2461⟩,Z3609⟩,⟨⟨(R u109 Z632 109),(R (R Z5199 u90 90) u107 107),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u126 Z1542 126),Z6719,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2670,Z7393,Z2670,Z2670⟩,Z3861⟩,⟨⟨Z808,(R Z5346 u90 90),Z808,Z808⟩,⟨(R u106 (R u98 Z1758 98) 106),Z6814,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R u57 Z2946 57),(R Z7573 u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4950 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5571 u63 63) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2078,(R Z7017 u40 40),Z2078,Z2078⟩,⟨Z3418,Z7778,Z3418,Z3418⟩⟩,⟨⟨Z440,(R (R Z5093 u84 84) u107 107),Z440,Z440⟩,⟨(R Z1312 u28 28),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2502 u110 110),Z7227,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3651⟩,⟨⟨(R Z676 u30 30),Z5224,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6744,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2695,Z7440,Z2695,Z2695⟩,Z3919⟩,⟨⟨Z864,(R (R Z5388 u90 90) u107 107),Z864,Z864⟩,⟨(R Z1816 u107 107),(R Z6842 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z3046 121),(R Z7600 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4444,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z878,(R (R Z5404 u90 90) u117 117),Z878,Z878⟩,⟨Z1828,(R Z6847 u28 28),Z1828,Z1828⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7613 u40 40),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z267,Z4959,Z267,Z267⟩,⟨Z1103,(R (R Z5586 u63 63) u127 127),Z1103,Z1103⟩,⟨(R u57 Z2099 57),Z7031,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3428,(R Z7787 u40 40),Z3428,Z3428⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1360,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1360,Z1360⟩,⟨(R u57 Z2512 57),Z7242,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨Z695,(R Z5238 u107 107),Z695,Z695⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6749,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7449 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4614 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z5443,Z917,Z917⟩,⟨Z1863,(R Z6877 u40 40),Z1863,Z1863⟩,⟨(R u62 Z3181 62),(R Z7668 u40 40),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4997,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1127,(R (R Z5642 u63 63) u127 127),Z1127,Z1127⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z7097 u28 28),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3495,(R Z7848 u40 40),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5134 u84 84) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1391,Z6095,Z1391,Z1391⟩,⟨(R u98 Z2598 98),(R Z7273 u40 40),(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3762⟩,⟨⟨(R u71 Z733 71),(R Z5279 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,Z6770,Z1652,Z1652⟩,⟨(R u62 Z2790 62),(R Z7496 u40 40),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4134 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z973,Z5488,Z973,Z973⟩,⟨(R u98 Z1962 98),Z6925,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z3321,Z7715,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5050 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1191 56),Z5696,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7168,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3550⟩,⟨⟨(R u76 Z594 76),(R Z5181 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1485,(R (R Z6551 u28 28) u40 40),Z1485,Z1485⟩,⟨Z2658,Z7346,Z2658,Z2658⟩,Z3826⟩,⟨⟨(R Z783 u12 12),(R Z5313 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u106 (R u98 Z1743 98) 106),(R Z6796 u28 28),(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨(R u56 Z2885 56),(R Z7534 u40 40),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4195⟩⟩,⟨⟨⟨Z141,Z4930,Z141,Z141⟩,⟨Z1054,(R Z5533 u107 107),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z6978,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3376,(R (R Z7754 u28 28) u40 40),Z3376,Z3376⟩⟩,⟨⟨Z387,(R (R Z5075 u84 84) u90 90),Z387,Z387⟩,⟨(R u57 Z1242 57),(R (R Z5746 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2480 u40 40) u64 64),Z7204,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3615⟩,⟨⟨Z652,(R Z5206 u90 90),Z652,Z652⟩,⟨Z1556,(R Z6726 u40 40),Z1556,Z1556⟩,⟨Z2676,(R Z7406 u40 40),Z2676,Z2676⟩,Z3868⟩,⟨⟨(R u1 Z825 1),(R Z5357 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1770,Z6825,Z1770,Z1770⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z7586,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4466 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z882,Z882⟩,⟨(R (R Z1844 u34 34) u40 40),Z6853,(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨Z3106,(R Z7618 u40 40),Z3106,Z3106⟩⟩,⟨⟨Z271,Z4968,Z271,Z271⟩,⟨Z1108,(R (R Z5597 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2196,Z7039,Z2196,Z2196⟩,⟨Z3445,Z7794,Z3445,Z3445⟩⟩,⟨⟨Z493,(R (R (R Z5114 u63 63) u84 84) u127 127),Z493,Z493⟩,⟨Z1368,(R (R Z5856 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u121 Z2541 121),Z7247,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3675⟩,⟨⟨(R Z703 u110 110),(R Z5243 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1634,(R Z6754 u28 28),Z1634,Z1634⟩,⟨Z2735,Z7459,Z2735,Z2735⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4670 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R Z5450 u117 117),Z926,Z926⟩,⟨Z1894,Z6883,Z1894,Z1894⟩,⟨(R u126 Z3201 126),(R Z7690 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z318 71),Z5007,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z5654 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2280 106),Z7126,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3505⟩,⟨⟨(R u76 Z580 76),(R (R Z5144 u84 84) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1427,Z6357,Z1427,Z1427⟩,⟨Z2613,(R Z7283 u40 40),Z2613,Z2613⟩,Z3776⟩,⟨⟨(R u71 Z746 71),Z5292,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1656,Z6777,Z1656,Z1656⟩,⟨(R u126 Z2818 126),Z7510,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4904 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,(R Z5495 u117 117),Z980,Z980⟩,⟨(R Z1974 u110 110),Z6942,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3333,(R Z7723 u40 40),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z342 7),(R Z5058 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1198 56),(R (R Z5707 u63 63) u127 127),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u62 Z2368 62),Z7177,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3568⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1496 u125 125),(R Z6683 u40 40),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2663,(R (R Z7357 u28 28) u40 40),Z2663,Z2663⟩,Z3830⟩,⟨⟨(R u76 Z795 76),(R Z5320 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u98 Z1750 98),Z6802,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z7557 u40 40),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,Z4234⟩⟩,⟨⟨⟨Z164,(R Z4937 u90 90),Z164,Z164⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5541 u63 63) u127 127),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u71 Z2023 71),Z6988,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3385,(R (R Z7761 u28 28) u40 40),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5081 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5796 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2488,Z7216,Z2488,Z2488⟩,Z3619⟩,⟨⟨Z657,Z5215,Z657,Z657⟩,⟨(R Z1577 u63 63),Z6733,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2680,(R Z7418 u40 40),Z2680,Z2680⟩,Z3876⟩,⟨⟨(R u65 Z847 65),(R Z5366 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z6833,Z1788,Z1788⟩,⟨Z3018,(R Z7591 u28 28),Z3018,Z3018⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4510 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,Z5425,Z897,Z897⟩,⟨Z1850,Z6866,Z1850,Z1850⟩,⟨Z3117,Z7627,Z3117,Z3117⟩⟩,⟨⟨Z294,Z4980,Z294,Z294⟩,⟨Z1115,(R Z5618 u107 107),Z1115,Z1115⟩,⟨Z2213,(R Z7048 u40 40),Z2213,Z2213⟩,⟨Z3456,(R Z7825 u40 40),Z3456,Z3456⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5123 u84 84) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1375,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1375,Z1375⟩,⟨Z2560,(R Z7253 u28 28),Z2560,Z2560⟩,Z3725⟩,⟨⟨(R u7 Z710 7),Z5253,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1641,Z6760,Z1641,Z1641⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7474 u40 40),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4679 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,Z5458,Z941,Z941⟩,⟨(R Z1920 u117 117),Z6895,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3302 126),(R Z7694 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R Z5662 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z7154,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3521⟩,⟨⟨(R u76 Z584 76),(R (R Z5160 u84 84) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1447,(R Z6429 u40 40),Z1447,Z1447⟩,⟨Z2632,Z7288,Z2632,Z2632⟩,Z3784⟩,⟨⟨Z758,Z5298,Z758,Z758⟩,⟨(R u1 Z1672 1),Z6782,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2828 56),(R Z7517 u40 40),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4910 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,(R (R Z5508 u63 63) u127 127),Z989,Z989⟩,⟨(R u7 Z1993 7),Z6957,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,(R Z7734 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5064 u84 84) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1222,Z1222⟩,⟨(R u109 Z2429 109),Z7184,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3589⟩,⟨⟨Z626,(R Z5195 u90 90),Z626,Z626⟩,⟨(R u126 Z1535 126),Z6716,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u56 Z2667 56),(R Z7378 u40 40),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3858⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z6808 u28 28),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u57 Z2942 57),Z7562,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4943 u90 90) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1082,Z1082⟩,⟨Z2071,(R Z6997 u28 28),Z2071,Z2071⟩,⟨Z3413,(R Z7765 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z427 65),(R Z5089 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u90 90),(R (R Z5807 u107 107) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2498,(R Z7222 u40 40),Z2498,Z2498⟩,Z3645⟩,⟨⟨Z667,Z5220,Z667,Z667⟩,⟨Z1585,Z6741,Z1585,Z1585⟩,⟨(R u56 Z2685 56),(R Z7434 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3881⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u107 107),Z6837,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z3032 57),(R Z7595 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4551 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),Z5431,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u98 Z1857 98),Z6872,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z3121 u122 122),Z7639,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z298,(R (R Z4990 u63 63) u127 127),Z298,Z298⟩,⟨Z1123,Z5632,Z1123,Z1123⟩,⟨Z2250,Z7082,Z2250,Z2250⟩,⟨Z3472,Z7838,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5129 u84 84) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1386,Z5983,Z1386,Z1386⟩,⟨(R Z2585 u34 34),Z7261,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3742⟩,⟨⟨(R u7 Z719 7),Z5262,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1646,Z6765,Z1646,Z1646⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7484,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4692 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5475 u107 107),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1950 u34 34) u40 40),Z6906,(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨Z3317,(R Z7700 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5041 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z5688,Z1182,Z1182⟩,⟨(R u76 Z2288 76),(R Z7163 u40 40),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3531⟩,⟨⟨(R u76 Z590 76),(R (R Z5174 u84 84) u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1472 u30 30),Z6519,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2646,Z7316,Z2646,Z2646⟩,Z3803⟩,⟨⟨Z774,(R (R Z5306 u63 63) u127 127),Z774,Z774⟩,⟨(R u65 Z1698 65),Z6791,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z7524 u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5521,Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z6965,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3359,(R (R Z7749 u28 28) u40 40),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5069 u84 84) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5738,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7197 u40 40),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3610⟩,⟨⟨(R u109 Z635 109),(R Z5201 u90 90),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u126 Z1546 126),Z6720,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u56 Z2671 56),Z7398,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3862⟩,⟨⟨Z811,(R (R (R Z5351 u63 63) u90 90) u127 127),Z811,Z811⟩,⟨(R u98 Z1761 98),Z6816,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u57 Z2948 57),(R Z7578 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5573 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2079 u120 120),Z7020,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3422,Z7779,Z3422,Z3422⟩⟩,⟨⟨Z446,(R Z5095 u84 84),Z446,Z446⟩,⟨(R (R Z1314 u28 28) u30 30),Z5838,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2503 u110 110),Z7231,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3653⟩,⟨⟨Z679,Z5229,Z679,Z679⟩,⟨(R (R Z1604 u87 87) u127 127),Z6745,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2700,Z7442,Z2700,Z2700⟩,(R Z3939 u107 107)⟩,⟨⟨Z866,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z866,Z866⟩,⟨(R Z1817 u107 107),(R (R Z6843 u28 28) u40 40),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z3048 121),Z7601,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4418 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4447,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z879,(R Z5406 u90 90),Z879,Z879⟩,⟨Z1838,Z6849,Z1838,Z1838⟩,⟨(R (R Z3094 u28 28) u64 64),Z7614,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z268,Z4960,Z268,Z268⟩,⟨Z1104,Z5587,Z1104,Z1104⟩,⟨(R u106 (R u98 Z2177 98) 106),Z7032,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3430,(R Z7789 u40 40),Z3430,Z3430⟩⟩,⟨⟨(R u106 Z473 106),(R Z5103 u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1363 u28 28),(R (R Z5852 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2515 57),(R Z7243 u40 40),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3665⟩,⟨⟨(R Z700 u110 110),Z5240,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6750,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2716 u84 84),(R Z7450 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z918,(R Z5445 u107 107),Z918,Z918⟩,⟨Z1869,Z6878,Z1869,Z1869⟩,⟨(R u62 Z3182 62),Z7669,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z315 7),Z5000,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1128,(R (R Z5646 u63 63) u127 127),Z1128,Z1128⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z7102 u40 40),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3498,Z7849,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z576 76),(R Z5136 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1392,Z6155,Z1392,Z1392⟩,⟨(R u98 Z2602 98),Z7274,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3763⟩,⟨⟨(R u71 Z740 71),(R Z5280 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1653,Z6772,Z1653,Z1653⟩,⟨(R u62 Z2792 62),Z7497,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4730 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,Z5489,Z974,Z974⟩,⟨(R u98 Z1963 98),(R Z6936 u28 28),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3323,Z7716,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R (R Z5697 u63 63) u127 127),Z1193,Z1193⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z7170,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3563⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1487,(R Z6555 u28 28),Z1487,Z1487⟩,⟨Z2660,Z7349,Z2660,Z2660⟩,Z3827⟩,⟨⟨(R Z784 u12 12),(R Z5315 u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u98 Z1744 98),Z6799,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z7547 u40 40),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,Z4202⟩⟩,⟨⟨⟨Z157,Z4931,Z157,Z157⟩,⟨(R (R Z1072 u87 87) u117 117),Z5535,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2018 71),Z6980,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3378,(R Z7757 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5076 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R Z5748 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2485,Z7208,Z2485,Z2485⟩,Z3616⟩,⟨⟨Z653,(R (R (R Z5207 u63 63) u90 90) u127 127),Z653,Z653⟩,⟨Z1559,Z6727,Z1559,Z1559⟩,⟨(R u56 Z2677 56),Z7412,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3873⟩,⟨⟨(R u65 Z840 65),(R Z5358 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,(R Z6829 u28 28),Z1771,Z1771⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7587,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4467 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,(R (R (R Z5417 u63 63) u90 90) u127 127),Z885,Z885⟩,⟨(R u98 Z1845 98),Z6854,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z3114,(R Z7623 u40 40),Z3114,Z3114⟩⟩,⟨⟨Z287,Z4972,Z287,Z287⟩,⟨Z1109,Z5601,Z1109,Z1109⟩,⟨Z2198,Z7040,Z2198,Z2198⟩,⟨Z3446,Z7796,Z3446,Z3446⟩⟩,⟨⟨Z512,(R (R Z5118 u84 84) u107 107),Z512,Z512⟩,⟨Z1372,(R Z5858 u117 117),Z1372,Z1372⟩,⟨(R u121 Z2542 121),(R Z7248 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3677⟩,⟨⟨(R Z704 u110 110),Z5245,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1637,Z6755,Z1637,Z1637⟩,⟨Z2741,(R Z7469 u40 40),Z2741,Z2741⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4671 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,(R (R Z5453 u63 63) u127 127),Z928,Z928⟩,⟨(R Z1897 u45 45),Z6884,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z3203 126),(R Z7691 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5008 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5656,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z7132 u28 28) u40 40),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3512⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1430 76),Z6359,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2619,(R Z7284 u40 40),Z2619,Z2619⟩,Z3778⟩,⟨⟨(R u71 Z748 71),Z5293,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1657,Z6778,Z1657,Z1657⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7512 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4905 u84 84) u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z982,(R (R Z5498 u63 63) u127 127),Z982,Z982⟩,⟨Z1977,Z6948,Z1977,Z1977⟩,⟨Z3335,(R Z7725 u40 40),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z361 71),(R Z5060 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1200 56),(R Z5718 u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2370 u42 42) u45 45),(R Z7178 u28 28),(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,Z3570⟩,⟨⟨Z599,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z599,Z599⟩,⟨(R Z1497 u125 125),Z6713,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2664,(R Z7358 u28 28),Z2664,Z2664⟩,Z3832⟩,⟨⟨(R u76 Z796 76),(R Z5321 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z6804,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u57 Z2938 57),(R Z7558 u40 40),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4939 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1076,(R Z5552 u107 107),Z1076,Z1076⟩,⟨Z2058,Z6990,Z2058,Z2058⟩,⟨Z3386,(R (R Z7762 u28 28) u40 40),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5082 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z5798 u107 107) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2489,(R Z7217 u28 28),Z2489,Z2489⟩,Z3620⟩,⟨⟨Z659,Z5216,Z659,Z659⟩,⟨(R Z1579 u63 63),Z6735,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2681,Z7419,Z2681,Z2681⟩,Z3877⟩,⟨⟨(R u65 Z849 65),(R Z5367 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z6834 u40 40),Z1790,Z1790⟩,⟨(R u57 Z3020 57),(R (R Z7592 u28 28) u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4530,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R Z5427 u117 117),Z909,Z909⟩,⟨Z1854,Z6867,Z1854,Z1854⟩,⟨(R Z3118 u122 122),Z7628,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z295,Z4984,Z295,Z295⟩,⟨Z1116,(R Z5619 u107 107),Z1116,Z1116⟩,⟨Z2242,Z7049,Z2242,Z2242⟩,⟨Z3469,Z7828,Z3469,Z3469⟩⟩,⟨⟨(R Z518 u12 12),(R Z5125 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1376,(R (R Z5868 u63 63) u127 127),Z1376,Z1376⟩,⟨(R Z2581 u34 34),(R Z7254 u28 28),(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3727⟩,⟨⟨(R u7 Z713 7),(R Z5254 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1642,Z6761,Z1642,Z1642⟩,⟨(R u62 Z2777 62),(R Z7479 u40 40),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4686,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R Z5460 u117 117),Z943,Z943⟩,⟨Z1924,(R Z6896 u40 40),Z1924,Z1924⟩,⟨(R u126 Z3303 126),(R Z7695 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z326 71),Z5036,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5674 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2285,Z7155,Z2285,Z2285⟩,Z3524⟩,⟨⟨(R u76 Z586 76),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1461,(R Z6431 u40 40),Z1461,Z1461⟩,⟨Z2634,Z7298,Z2634,Z2634⟩,Z3786⟩,⟨⟨Z761,(R Z5299 u117 117),Z761,Z761⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6786,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u56 Z2829 56),Z7518,(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R (R Z4175 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4914 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z992 u28 28),Z5509,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1995 7),Z6959,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,(R (R Z7736 u28 28) u40 40),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z365 71),(R Z5066 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5732,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7186,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3591⟩,⟨⟨(R u109 Z629 109),(R Z5196 u90 90),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u126 Z1536 126),Z6717,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2668,Z7379,Z2668,Z2668⟩,Z3859⟩,⟨⟨(R u76 Z802 76),(R Z5341 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z6811,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u57 Z2943 57),Z7566,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4945 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5566,Z1088,Z1088⟩,⟨Z2074,(R Z6999 u28 28),Z2074,Z2074⟩,⟨Z3415,(R Z7768 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z430 65),(R Z5090 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2500,Z7223,Z2500,Z2500⟩,Z3647⟩,⟨⟨Z670,(R (R Z5221 u63 63) u127 127),Z670,Z670⟩,⟨(R Z1600 u87 87),Z6742,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2686,Z7437,Z2686,Z2686⟩,Z3899⟩,⟨⟨(R u65 Z856 65),(R (R Z5383 u90 90) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,Z6838,Z1814,Z1814⟩,⟨(R u57 Z3033 57),(R Z7596 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4354 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4594 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5437,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u98 Z1860 98),(R Z6874 u40 40),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z3123 u122 122),Z7641,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z4991,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1124,(R Z5634 u117 117),Z1124,Z1124⟩,⟨Z2259,Z7084,Z2259,Z2259⟩,⟨Z3473,(R Z7843 u40 40),Z3473,Z3473⟩⟩,⟨⟨(R Z545 u107 107),(R Z5131 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1388,Z5985,Z1388,Z1388⟩,⟨(R Z2586 u34 34),Z7262,(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3756⟩,⟨⟨(R u7 Z722 7),(R Z5264 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z6767,Z1649,Z1649⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7490,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4129 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4706 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z5476 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u98 Z1951 98),(R Z6912 u40 40),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z3318,Z7703,Z3318,Z3318⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5043 u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u56 Z1186 56),(R Z5689 u117 117),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u109 Z2336 109),(R Z7164 u40 40),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3534⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1475,Z6527,Z1475,Z1475⟩,⟨Z2648,(R Z7322 u28 28),Z2648,Z2648⟩,Z3805⟩,⟨⟨Z778,(R Z5308 u117 117),Z778,Z778⟩,⟨(R u65 Z1704 65),Z6793,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z7526 u28 28) u40 40),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4921 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z5525,Z1032,Z1032⟩,⟨(R u71 Z2010 71),(R Z6966 u40 40),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3372,(R Z7750 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z369 71),(R Z5071 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5739 u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2477 u64 64),Z7198,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3611⟩,⟨⟨(R u109 Z641 109),(R Z5202 u90 90),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1547 u90 90),(R Z6721 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u56 Z2672 56),Z7400,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3863⟩,⟨⟨(R u1 Z814 1),(R Z5352 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6818,Z1765,Z1765⟩,⟨(R u121 Z2955 121),Z7581,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4954,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5576 u63 63) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2080 u120 120),Z7023,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3424,Z7780,Z3424,Z3424⟩⟩,⟨⟨Z457,(R Z5096 u84 84),Z457,Z457⟩,⟨Z1341,(R Z5839 u117 117),Z1341,Z1341⟩,⟨(R Z2506 u110 110),Z7234,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3654⟩,⟨⟨Z680,(R Z5231 u117 117),Z680,Z680⟩,⟨(R (R Z1605 u87 87) u127 127),Z6746,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2706,(R Z7444 u28 28),Z2706,Z2706⟩,(R Z4050 u84 84)⟩,⟨⟨Z875,(R Z5397 u90 90),Z875,Z875⟩,⟨Z1818,(R Z6844 u28 28),Z1818,Z1818⟩,⟨(R u121 Z3059 121),Z7602,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26308 ok26308)
