import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s31944 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 94567060111404) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 981884780365135924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852101) (lf 81373255860236) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941709) (lf 972886383511928902) (lf 1941709) (lf 1941709))) (node (node (lf 7527046286980775231620) (lf 15301927012) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 837769594705231926) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 108862657576996) (lf 16040714443) (lf 16040714443)) (lf 9445854497302812360920)) (node (node (lf 100066162565254) (lf 126450683002904) (lf 100066162565254) (lf 100066162565254)) (node (lf 12886417590) (lf 112163071557696) (lf 12886417590) (lf 12886417590)) (node (lf 122060489179290) (lf 6272586616372495335436) (lf 122060489179290) (lf 122060489179290)) (lf 3408169)) (node (node (lf 10671579287) (lf 1026906485403975708) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 136354475212896) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108474425541) (lf 7969876227838769135638) (lf 128108474425541) (lf 128108474425541)) (lf 3408241))) (node (node (node (lf 1597603) (lf 109955995041799) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 105558888153140) (lf 12550774955) (lf 12550774955)) (node (lf 1044953874766045380) (lf 90169885884436) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 24696717360) (lf 1044957172494745668) (lf 24696717360) (lf 24696717360))) (node (node (lf 7600842271574581133446) (lf 1026943869403299936) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477585) (lf 123157516910646) (lf 4362477585) (lf 4362477585)) (node (lf 114912724066449) (lf 108863060230186) (lf 114912724066449) (lf 114912724066449)) (lf 1720444884026638398)) (node (node (lf 102814874558611) (lf 837755296490618908) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 9150566950839874437184) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658228184424395685918) (lf 828759097855049740) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3522869)) (node (node (lf 106113677893777) (lf 819749695953223724) (lf 106113677893777) (lf 106113677893777)) (node (lf 6644342851) (lf 125352782102614) (lf 6644342851) (lf 6644342851)) (node (lf 61029808136231) (lf 7453277329477995986980) (lf 61029808136231) (lf 61029808136231)) (lf 3416479))) (node (node (node (lf 319495) (lf 12214951990) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1026932871938015284) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 91269531746326) (lf 42336231399437) (lf 42336231399437)) (lf 2040053)) (node (node (lf 1812127763) (lf 109955995041816) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 105565599039546) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 13960151120) (lf 47834326425623) (lf 47834326425623)) (lf 3547567)) (node (node (lf 18143888187405) (lf 8412535038512355262492) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 13422805064) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738332016672) (lf 7305586274501646270484) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3473729)) (node (node (lf 11476967587) (lf 9150449846254446313516) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512599404548) (lf 1117019159881777254) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 127008828350631) (lf 999900283486847014) (lf 127008828350631) (lf 127008828350631)) (lf 102263641554968))) (node (node (node (lf 80999653353768227677749252) (lf 105561572507659) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 1035947767908483124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 108861986488346) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 136356019617974)) (node (node (lf 85771907383428) (lf 105561572507672) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091763) (lf 125356808634426) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930377) (lf 118760544075846) (lf 136904298930377) (lf 136904298930377)) (lf 3227927)) (node (node (lf 846763051944411276) (lf 10469687324) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864796144299327646) (lf 8486529206778466173004) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859683) (lf 7969885233938512265236) (lf 1859683) (lf 1859683)) (lf 3277151)) (node (node (lf 125905692565637) (lf 11543756844) (lf 125905692565637) (lf 125905692565637)) (node (lf 47834058006599) (lf 16443441240) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541542600) (lf 1071957878195994672) (lf 128108541542600) (lf 128108541542600)) (lf 774704906874748956)))) (node (node (node (node (lf 1204357) (lf 900814492802809900) (lf 1204357) (lf 1204357)) (node (lf 162730942447652) (lf 900822184887795764) (lf 162730942447652) (lf 162730942447652)) (node (lf 114912455614661) (lf 90169349013516) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906480301) (lf 936859785516154954) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 8043645207327418089526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 15570599972) (lf 1712209) (lf 1712209)) (lf 9445854496202495295672)) (node (node (lf 48930482233367) (lf 1035947767908483096) (lf 48930482233367) (lf 48930482233367)) (node (lf 136352328261814) (lf 918839885556187200) (lf 136352328261814) (lf 136352328261814)) (node (lf 745501) (lf 7305604284502109274124) (lf 745501) (lf 745501)) (lf 3162411)) (node (node (lf 14966579351) (lf 900814488306352172) (lf 14966579351) (lf 14966579351)) (node (lf 106115557105825) (lf 15301853284) (lf 106115557105825) (lf 106115557105825)) (node (lf 125909316706469) (lf 1044925284241145888) (lf 125909316706469) (lf 125909316706469)) (lf 3539313))) (node (node (node (lf 2483134469) (lf 425995) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 1116998268757737524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 12349243412) (lf 13893214411) (lf 13893214411)) (node (lf 1666396739890462770) (lf 8781650092559614853200) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288604689) (lf 1117018060974129252) (lf 3288604689) (lf 3288604689)) (node (lf 105564995961004) (lf 12214845494) (lf 105564995961004) (lf 105564995961004)) (node (lf 941365585509941392) (lf 12349472816) (lf 941365585509941392) (lf 941365585509941392)) (lf 141303889002688)) (node (node (lf 120409073901723) (lf 10469408796) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221082) (lf 1035933475868033088) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1008928926708908190) (lf 909828289194442764) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522871)) (node (node (lf 864779649745649808) (lf 7084387488397454164012) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13356277955) (lf 8486511200076538052698) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238163494748198) (lf 882806693040783396) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3441023))) (node (node (node (lf 1630343) (lf 100064618856502) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 704564) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167947789) (lf 104463671476246) (lf 5167947789) (lf 5167947789)) (lf 8121147495)) (node (node (lf 10403094675) (lf 125351036878872) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856916) (lf 8486367067296275890234) (lf 169328347856916) (lf 169328347856916)) (node (lf 103367511432038939215151126) (lf 15973417070) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244301)) (node (node (lf 88521223397525) (lf 7527109337371195686940) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216672815) (lf 123158993305676) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345490641) (lf 6125057704176870785044) (lf 141302345490641) (lf 141302345490641)) (lf 3342661)) (node (node (lf 12013854883) (lf 9150485875051465343020) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 16442933274) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394310) (lf 1044953871946547238) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 109960223064088))) (node (node (node (lf 112709673787525) (lf 1008916276754251848) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485359) (lf 123153758814260) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 91270202834976) (lf 6376005711) (lf 6376005711)) (lf 206716307161176)) (node (node (lf 85771907383428) (lf 112155958018072) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091735) (lf 102263037804602) (lf 105015777091735) (lf 105015777091735)) (node (lf 16644776136) (lf 118760812511306) (lf 16644776136) (lf 16644776136)) (lf 3490073)) (node (node (lf 4228128799) (lf 126454307012636) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 15033172054) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 6493992586751244533782) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 125355399856260) (lf 8412697176895033917484) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217785703672605851654) (lf 1103472078591655956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960171) (lf 7969885249331675054128) (lf 16040960171) (lf 16040960171)) (lf 819740903148535836)))) (node (node (node (node (lf 1204359) (lf 1026915279751708679) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 981886979388424244) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 12349177868) (lf 119311039013061) (lf 119311039013061)) (node (lf 8523735087) (lf 1071975470918910040) (lf 8523735087) (lf 8523735087))) (node (node (lf 1433739) (lf 119855827861590) (lf 1433739) (lf 1433739)) (node (lf 4362477613) (lf 109963377180726) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 107763280150566) (lf 6510223437) (lf 6510223437)) (lf 2007277)) (node (node (lf 1269787) (lf 774704901304713244) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 125357211287616) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1567305452923486236) (lf 8781343810401557757964) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3440941)) (node (node (lf 35736342700049) (lf 1008900880973856812) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197630113) (lf 1026940568519524438) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307497435301) (lf 7305658340891777351716) (lf 130307497435301) (lf 130307497435301)) (lf 3408249))) (node (node (node (lf 10000375941) (lf 123154362794036) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 109956934729780) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 111060607123476) (lf 13893198019) (lf 13893198019)) (lf 2007219)) (node (node (lf 11879456909) (lf 1035913683047514136) (lf 11879456909) (lf 11879456909)) (node (lf 105564995944592) (lf 8412697182392592056374) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107619411) (lf 114361021104176) (lf 6107619411) (lf 6107619411)) (lf 3219847)) (node (node (lf 8043618172539944263818) (lf 1026906483658752028) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559227) (lf 9150503904843137646664) (lf 12953559227) (lf 12953559227)) (node (lf 122610177917086) (lf 7674755338759085572108) (lf 122610177917086) (lf 122610177917086)) (lf 3473723)) (node (node (lf 1008911880453079184) (lf 8412553061706957799468) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624729795) (lf 1026940570264436826) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 1044942876695887908) (lf 128108608643239) (lf 128108608643239)) (lf 94567060045835))) (node (node (node (lf 352267) (lf 12483387450) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 15435874356) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 114359276273686) (lf 130305886871749) (lf 130305886871749)) (lf 8523800663)) (node (node (lf 12013723795) (lf 100061329932312) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 8265042167208377647162) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348761) (lf 15570812990) (lf 53332287348761) (lf 53332287348761)) (lf 3244303)) (node (node (lf 103914386186389) (lf 8412553052910864777244) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691405487) (lf 13691240524) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709622460577) (lf 7969732111551181389844) (lf 123709622460577) (lf 123709622460577)) (lf 3457353)) (node (node (lf 8338730055520019054755) (lf 8043699245025388494892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878649893058) (lf 16443064362) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870068535266164902) (lf 1044931881982099498) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1138712))) (node (node (node (lf 95118293049477) (lf 13690830859) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 126452293746740) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 108862389141536) (lf 7449731143) (lf 7449731143)) (lf 141303956299961)) (node (node (lf 47832447000599) (lf 15033171992) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 8486529196882861523002) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087579) (lf 15570960464) (lf 6376087579) (lf 6376087579)) (lf 3293467)) (node (node (lf 6375596059) (lf 1026906483659030556) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 1032278) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 828759098526138390) (lf 15504007331) (lf 15504007331)) (lf 3457381)) (node (node (lf 3691372583) (lf 1026915281496997932) (lf 3691372583) (lf 3691372583)) (node (lf 8486430125394151096454) (lf 1103496267847827476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040681643) (lf 891817192172601406) (lf 16040681643) (lf 16040681643)) (lf 918820090991050763)))) (node (node (node (node (lf 1335435) (lf 94566456066059) (lf 1335435) (lf 1335435)) (node (lf 10994520702001000833034) (lf 102263037575220) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 972891882211819716) (lf 15570403340) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449747505) (lf 1044942878440718398) (lf 7449747505) (lf 7449747505))) (node (node (lf 1695879) (lf 136348502523990) (lf 1695879) (lf 1695879)) (node (lf 3288702993) (lf 918834385313693750) (lf 3288702993) (lf 3288702993)) (node (lf 114912858317001) (lf 122056931524646) (lf 114912858317001) (lf 114912858317001)) (lf 69826438225983)) (node (node (lf 85232590957989897410068490) (lf 8043555121041219354652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559979) (lf 1116998268757917760) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701911) (lf 1044925282898968588) (lf 69825498701911) (lf 69825498701911)) (lf 3391797)) (node (node (lf 87046201075363972919787536) (lf 94566456131628) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933595480224) (lf 1026943867054456918) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9003074083391570215076) (lf 1044928583044513828) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 864791193073483830) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458380) (lf 109959619084340) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1679437) (lf 15570468884) (lf 1679437) (lf 1679437)) (lf 1859795)) (node (node (lf 14027202705) (lf 11543085080) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 8486529194683838267446) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 12752191550) (lf 52232775721031) (lf 52232775721031)) (lf 3318163)) (node (node (lf 18143888236557) (lf 7084369465202851627036) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559197) (lf 123158724870216) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018385) (lf 6051207677487115059220) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 2886000675) (lf 864785692227010604) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 1026943868799320160) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 828759099599880230) (lf 135805324288199) (lf 135805324288199)) (lf 94567060045848))) (node (node (node (lf 1400971) (lf 12885426187) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486564) (lf 125351037157428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 87971265249306) (lf 130306155323533) (lf 130306155323533)) (lf 7986667575)) (node (node (lf 7748434236364146507923) (lf 12482723864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 8412634134196832010298) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 15570862148) (lf 66526963769417) (lf 66526963769417)) (lf 3195157)) (node (node (lf 103914386137229) (lf 8043645193033766928412) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911309487) (lf 8412697194487219961932) (lf 105015911309487) (lf 105015911309487)) (node (lf 1013431976446263456) (lf 1044931880505704468) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342673)) (node (node (lf 6778363941) (lf 123156845821996) (lf 6778363941) (lf 6778363941)) (node (lf 1026932878448541828) (lf 16443277380) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835915977) (lf 891813893100847152) (lf 136904835915977) (lf 136904835915977)) (lf 125353386082328))) (node (node (node (lf 6346382602072256233604) (lf 1138774) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 837769592020877366) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 91270471270436) (lf 14966989007) (lf 14966989007)) (lf 141303956185305)) (node (node (lf 84023517546408279781031942) (lf 1032216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 109964048269376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 15571075166) (lf 122610245001371) (lf 122610245001371)) (lf 3277089)) (node (node (lf 10805829787) (lf 8486484144393913319452) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 136354072559706) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848542276) (lf 891813891356016662) (lf 195719848542276) (lf 195719848542276)) (lf 3424615)) (node (node (lf 127005875298467) (lf 900819985864507444) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 134705745002532) (lf 1646665) (lf 1646665)) (node (lf 130857723052202) (lf 127556101013566) (lf 130857723052202) (lf 130857723052202)) (lf 85770967367708))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837764097751072812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 1026920777309929524) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12101460473106039095364) (lf 82472767504396) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1941677) (lf 999907981276201030) (lf 1941677) (lf 1941677))) (node (node (lf 81605370723245044590002182) (lf 15301640203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 7379562420672666271798) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 111061680865316) (lf 14966972615) (lf 14966972615)) (lf 9445854497302812360888)) (node (node (lf 819742003734659206) (lf 8456421400) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 918839882871832640) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410617757850) (lf 6493947545257412608012) (lf 120410617757850) (lf 120410617757850)) (lf 3424553)) (node (node (lf 12819095707) (lf 819749693805723692) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744801) (lf 15033417824) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474425509) (lf 1044957169407737878) (lf 128108474425509) (lf 128108474425509)) (lf 3441009))) (node (node (node (lf 7158066364012550996100) (lf 109960223064116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 981890277923356724) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 91269397528596) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 1071984267817238596) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 1035951068658057312) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 125356540198966) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556881) (lf 111062083518506) (lf 123709085556881) (lf 123709085556881)) (lf 17249018081)) (node (node (lf 120407060603027) (lf 864776894657495068) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 981890280339488832) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 7969786150348663422988) (lf 123710025195727) (lf 123710025195727)) (lf 3359031)) (node (node (lf 123705863938193) (lf 8043600165833586163756) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 126452293746774) (lf 5033746499) (lf 5033746499)) (node (lf 65427854647335) (lf 7969786163542802956324) (lf 65427854647335) (lf 65427854647335)) (lf 3359103))) (node (node (node (lf 581639) (lf 100064618528822) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 1035940071326974004) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448837) (lf 93468555034646) (lf 5436448837) (lf 5436448837)) (lf 2007269)) (node (node (lf 3422740499) (lf 426008) (lf 3422740499) (lf 3422740499)) (node (lf 12550824083) (lf 864793388808405050) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 14497022040) (lf 52232641372183) (lf 52232641372183)) (lf 3383707)) (node (node (lf 2214830101) (lf 819740902544556060) (lf 2214830101) (lf 2214830101)) (node (lf 69823350956091) (lf 9150593976835685220424) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025179345) (lf 6051252713483388846100) (lf 123710025179345) (lf 123710025179345)) (lf 3522881)) (node (node (lf 12013838499) (lf 864785694911365164) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342723) (lf 16442818572) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941351) (lf 127555698212902) (lf 135805726941351) (lf 135805726941351)) (lf 102258473893899))) (node (node (node (lf 81000833945388945089052676) (lf 13422878792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1117012562409111604) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 118757591285786) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2039929)) (node (node (lf 85771907383428) (lf 13422362648) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 126456320278586) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354476007624) (lf 122059079008326) (lf 136354476007624) (lf 136354476007624)) (lf 3277079)) (node (node (lf 846764701413179532) (lf 119857237147676) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 864796144299262110) (lf 1026932873683042380) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 7969903248337021779988) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 94569074278532) (lf 1026915279752052780) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630687899719) (lf 16443490398) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093896) (lf 7305766433879904206896) (lf 136355080093896) (lf 136355080093896)) (lf 85770967089180)))) (node (node (node (node (lf 1335429) (lf 918828891043889196) (lf 1335429) (lf 1335429)) (node (lf 19864535076) (lf 918836583665713204) (lf 19864535076) (lf 19864535076)) (node (lf 119310502125765) (lf 91268860657676) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 999913478834339920) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 16643981323) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 8412580088802280210486) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 130852890460196) (lf 5436465225) (lf 5436465225)) (lf 2105589)) (node (node (lf 48930482233365) (lf 119855223881752) (lf 48930482233365) (lf 48930482233365)) (node (lf 16644571321) (lf 12885606464) (lf 16644571321) (lf 16644571321)) (node (lf 794701) (lf 7453178237092054122508) (lf 794701) (lf 794701)) (lf 3195179)) (node (node (lf 14966841503) (lf 11543150636) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 136354877866086) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307766132933) (lf 882806692772347936) (lf 130307766132933) (lf 130307766132933)) (lf 3359091))) (node (node (node (lf 4630618117) (lf 1138740) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 105561572507700) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 104463537258516) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023669) (lf 8781650096957661364312) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 819740897712504856) (lf 5436088337) (lf 5436088337)) (node (lf 97318457409680) (lf 1026920777310191670) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322190992) (lf 107763951239216) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162371)) (node (node (lf 120409073868947) (lf 85767678754844) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844155546) (lf 1116998269160849472) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123160269373598) (lf 936849886958714892) (lf 123160269373598) (lf 123160269373598)) (lf 3359035)) (node (node (lf 1008894837821505680) (lf 7379535393577343860780) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624713411) (lf 9150593986731289870426) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012120989734) (lf 127555698196516) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3473791))) (node (node (node (lf 1138699) (lf 900822189115768890) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 14630469684) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 107762206408726) (lf 114912724082885) (lf 114912724082885)) (lf 8121147479)) (node (node (lf 12013707411) (lf 837769590141796376) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 7527172404258653405242) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 108864402407486) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 88521223397517) (lf 102265050841116) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 125358016593996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025113761) (lf 828752501322055700) (lf 123710025113761) (lf 123710025113761)) (lf 3227975)) (node (node (lf 15235080355) (lf 900814491930394668) (lf 15235080355) (lf 15235080355)) (node (lf 112713432342661) (lf 16442982432) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266394278) (lf 1044957170481479718) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 112159246352408))) (node (node (node (lf 95118293082253) (lf 1035937874518523976) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 1035953265466703924) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 96767761055776) (lf 7449747535) (lf 7449747535)) (lf 25233924184)) (node (node (lf 10470203524) (lf 1026932871938015256) (lf 10470203524) (lf 10470203524)) (node (lf 135802505339063) (lf 8412697184591615311930) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354476007624) (lf 15570911306) (lf 136354476007624) (lf 136354476007624)) (lf 3195163)) (node (node (lf 6375612447) (lf 136349911810076) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 15301640278) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 828752501456273430) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 1026915284114751620) (lf 9150566939844758159404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 134702523645972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906660523) (lf 8781541988576371720240) (lf 15906660523) (lf 15906660523)) (lf 819740903416971292)))) (node (node (node (node (lf 1335431) (lf 1026915282100977708) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 1026922976333217844) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 108861046964236) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911055) (lf 127558248497246) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695883) (lf 123154362794070) (lf 1695883) (lf 1695883)) (node (lf 401453) (lf 8486403093894271664182) (lf 401453) (lf 401453)) (node (lf 6510223433) (lf 108862791794726) (lf 6510223433) (lf 6510223433)) (lf 2007229)) (node (node (lf 50031738724379) (lf 6715389547731715719196) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 126456722931776) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 6493992581253686394892) (lf 1826911) (lf 1826911)) (lf 3457325)) (node (node (lf 53330676293657) (lf 1026915279751774252) (lf 53330676293657) (lf 53330676293657)) (node (lf 7121298999747529801888) (lf 1035947767908483158) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9003074085041039229124) (lf 7969741127546529169444) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424633))) (node (node (node (lf 11074117765) (lf 125353386082356) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1008916274136809524) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 114359142055956) (lf 14698537163) (lf 14698537163)) (lf 2023651)) (node (node (lf 14026940557) (lf 85770362912792) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 9150566945342316298294) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 118759067680816) (lf 14698569923) (lf 14698569923)) (lf 3227907)) (node (node (lf 8043618172539877081226) (lf 1035913683047710748) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107373) (lf 918844283602698312) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 7969903243938975268876) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 1008911880453062800) (lf 837764097147093036) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161600707) (lf 9150621008329054142554) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 1044946175230820388) (lf 135805726957799) (lf 135805726957799)) (lf 112159246352395))) (node (node (node (lf 614411) (lf 900825487650652224) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 16643981364) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 118757322850326) (lf 112713566560397) (lf 112713566560397)) (lf 8523800631)) (node (node (lf 14161207443) (lf 1008906378532012056) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 900822188511789114) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 108864805060676) (lf 66526426882121) (lf 66526426882121)) (lf 3260687)) (node (node (lf 103914386186381) (lf 837755301054070812) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405471) (lf 1026932871938097228) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345441441) (lf 1044925283435839508) (lf 141302345441441) (lf 141302345441441)) (lf 3490121)) (node (node (lf 1351717) (lf 9150503889449974857772) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 16443113520) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870067985174806694) (lf 972878685991010346) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060401176))) (node (node (node (lf 112710479093893) (lf 1008918475777507404) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 136347898544180) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 118757993938976) (lf 7449862223) (lf 7449862223)) (lf 136905775456473)) (node (node (lf 47832447049751) (lf 15301640216) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 1026922978078392378) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 122060286967896) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 4228112407) (lf 1035913683047989276) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421881) (lf 123159932829786) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859779) (lf 8781442895090918227990) (lf 1859779) (lf 1859779)) (lf 3539301)) (node (node (lf 6912663591) (lf 1116987274044571692) (lf 6912663591) (lf 6912663591)) (node (lf 1035937878814244998) (lf 1103503964429336596) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15235375275) (lf 936853188446388286) (lf 15235375275) (lf 15235375275)) (lf 10470088732)))) (node (node (node (node (lf 1597579) (lf 94567329153068) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 900825483422728244) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747652) (lf 82473304375316) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 24696963152) (lf 8191327250706466537534) (lf 24696963152) (lf 24696963152))) (node (node (lf 1433759) (lf 9060728918) (lf 1433759) (lf 1433759)) (node (lf 4362477585) (lf 8412634131997808754742) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573325) (lf 15570616358) (lf 123709085573325) (lf 123709085573325)) (lf 1720444884563640414)) (node (node (lf 87421711769747) (lf 8412490002516081475612) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559963) (lf 105561572687936) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 828755799320117260) (lf 69825364451415) (lf 69825364451415)) (lf 3424565)) (node (node (lf 106113677910173) (lf 6863008545114027376684) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933327044768) (lf 1035951066443415638) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9003074085041038983332) (lf 828759099465662500) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539321))) (node (node (node (lf 13221798021) (lf 900819990092513334) (lf 13221798021) (lf 13221798021)) (node (lf 1351104630041640972) (lf 13690830900) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921925) (lf 84672461881366) (lf 44535388921925) (lf 44535388921925)) (lf 1859763)) (node (node (lf 936845490254913676) (lf 94563771711512) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12550856883) (lf 1026920779055136822) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 13154844740) (lf 52232775720983) (lf 52232775720983)) (lf 3449251)) (node (node (lf 2214830107) (lf 100066027552796) (lf 2214830107) (lf 2214830107)) (node (lf 12684992669) (lf 125357748158536) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 6124994653782087483412) (lf 6510288977) (lf 6510288977)) (lf 3375425)) (node (node (lf 3422871587) (lf 8043645201829859950636) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 1035951068054077536) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 7969786164642314584102) (lf 135805324288167) (lf 135805324288167)) (lf 94560952975371))) (node (node (node (lf 1663115) (lf 12886040640) (lf 1663115) (lf 1663115)) (node (lf 8707655931444491223180) (lf 126450683002932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 91269800181786) (lf 130305886822541) (lf 130305886822541)) (lf 16712130791)) (node (node (lf 1220629) (lf 102263037575192) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 12482953274) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287234073) (lf 130855037943876) (lf 53332287234073) (lf 53332287234073)) (lf 3227925)) (node (node (lf 720662262378037388) (lf 864776898818342940) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309471) (lf 9150566957436944203852) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564909216) (lf 882806691967041556) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359063)) (node (node (lf 6778429477) (lf 125355869110316) (lf 6778429477) (lf 6778429477)) (node (lf 1026932878649892996) (lf 16443293766) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835899593) (lf 972878686393663536) (lf 136904835899593) (lf 136904835899593)) (lf 126452897726488))) (node (node (node (lf 7526974222789667537028) (lf 14630469639) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 8043618185729653817398) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 93469494558756) (lf 16040730831) (lf 16040730831)) (lf 141303956185273)) (node (node (lf 819742003734659206) (lf 119852807929880) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 8265042170506912530496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 15973810286) (lf 120410684874907) (lf 120410684874907)) (lf 3227943)) (node (node (lf 10805829783) (lf 9150566931048665137180) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 14630764634) (lf 106115691389089) (lf 106115691389089)) (node (lf 195719848542244) (lf 972878684648833046) (lf 195719848542244) (lf 195719848542244)) (lf 3457383)) (node (node (lf 127005875364007) (lf 918834384642424884) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 134704671424600) (lf 44535120453701) (lf 44535120453701)) (node (lf 129757540335786) (lf 1071961177267748926) (lf 129757540335786) (lf 129757540335786)) (lf 85767678558219))))) (node (node (node (node (node (lf 1106053) (lf 837764098019508268) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 100064014286900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477229061188665412) (lf 84671790792716) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15906676941) (lf 127556637884486) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187979) (lf 15436144742) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 105565330604086) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 114360215797796) (lf 16040714439) (lf 16040714439)) (lf 9445854497302812229816)) (node (node (lf 18143619768341) (lf 1008926169741606936) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261814) (lf 8412634137495366893632) (lf 136352328261814) (lf 136352328261814)) (node (lf 794715) (lf 7010456379322219577356) (lf 794715) (lf 794715)) (lf 3457321)) (node (node (lf 14966579355) (lf 837764092583641132) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 126459138850916) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307497681093) (lf 7231862351899992031258) (lf 130307497681093) (lf 130307497681093)) (lf 3457393))) (node (node (node (lf 1089541) (lf 112155286732811) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 1008911876090232884) (lf 12550791339) (lf 12550791339)) (node (lf 99739700883462732043010058) (lf 93468420816916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 1044957172628963398) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 1117015861950873696) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 126456051843126) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 118758665027626) (lf 123709085524113) (lf 123709085524113)) (lf 17249018049)) (node (node (lf 120409073885339) (lf 900805692213329948) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 8486529200181396406336) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195679) (lf 1044931879968833548) (lf 123710025195679) (lf 123710025195679)) (lf 3408183)) (node (node (lf 123708011454621) (lf 8412535047308448284716) (lf 123708011454621) (lf 123708011454621)) (node (lf 5570617411) (lf 136347898544214) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219142) (lf 1044931881579446308) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3383707))) (node (node (node (lf 1237127) (lf 1008906381149601846) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1117004865827602484) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 96767089967126) (lf 44535388872717) (lf 44535388872717)) (lf 2023543)) (node (node (lf 5570224147) (lf 5771788312) (lf 5570224147) (lf 5570224147)) (node (lf 837769598262853778) (lf 8043645209526441345082) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65427317907479) (lf 14899675230) (lf 65427317907479) (lf 65427317907479)) (lf 3178765)) (node (node (lf 2214830093) (lf 7084387479601361141788) (lf 2214830093) (lf 2214830093)) (node (lf 69823350956087) (lf 13690912844) (lf 69823350956087) (lf 69823350956087)) (node (lf 141302345490649) (lf 6125039689778361270292) (lf 141302345490649) (lf 141302345490649)) (lf 3547567)) (node (node (lf 15235063971) (lf 7527172396562072010796) (lf 15235063971) (lf 15235063971)) (node (lf 125907571876035) (lf 16442884116) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 1071957877524906022) (lf 131407143297191) (lf 131407143297191)) (lf 105562176487448))) (node (node (node (lf 81000834017446539126980612) (lf 13422362635) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 119855223881780) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027648652) (lf 15570518042) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 206716307161176)) (node (node (lf 10470203538) (lf 109956934729752) (lf 10470203538) (lf 10470203538)) (node (lf 101717107957911) (lf 136351925076026) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034163400) (lf 15570878534) (lf 15034163400) (lf 15034163400)) (lf 3326231)) (node (node (lf 2214846491) (lf 123155772080156) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 1117004866230616140) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504023779) (lf 8191327227616722354196) (lf 15504023779) (lf 15504023779)) (lf 3342687)) (node (node (lf 125355869642914) (lf 1035922479141011500) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630687883331) (lf 2007272) (lf 56630687883331) (lf 56630687883331)) (node (lf 136355080077512) (lf 1044939578966261808) (lf 136355080077512) (lf 136355080077512)) (lf 85765396856843)))) (node (node (node (node (lf 1597573) (lf 11543085067) (lf 1597573) (lf 1597573)) (node (lf 19864616998) (lf 12482723892) (lf 19864616998) (lf 19864616998)) (node (lf 128106595147973) (lf 93467883945996) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735143) (lf 999917876880851032) (lf 8523735143) (lf 8523735143))) (node (node (lf 1695889) (lf 1106046) (lf 1695889) (lf 1695889)) (node (lf 4362477615) (lf 8486367065097252634678) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 96768163708966) (lf 5436448841) (lf 5436448841)) (lf 2105581)) (node (node (lf 1261056275853262868) (lf 123153758814232) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1531963) (lf 119859653066816) (lf 1531963) (lf 1531963)) (node (lf 794653) (lf 8191048000041778364428) (lf 794653) (lf 794653)) (lf 3309867)) (node (node (lf 1318945) (lf 94563771777068) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 15436071014) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132901) (lf 972878685319921696) (lf 130307766132901) (lf 130307766132901)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 9060401204) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 918844280247222324) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980291) (lf 107762072190996) (lf 13758980291) (lf 13758980291)) (node (lf 2007267) (lf 1071984269562069086) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 10469212184) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 1035927976699150390) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322158224) (lf 108863462883376) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3187075)) (node (node (lf 6862900449933387776138) (lf 981870486713958428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 846779546229620890) (lf 112163608428616) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008928926708908190) (lf 1071957875780075532) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391803)) (node (node (lf 1008911880453079196) (lf 102266124582956) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14161584323) (lf 8486529214475047567450) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 1071957877390688292) (lf 131407277777123) (lf 131407277777123)) (lf 3539327))) (node (node (node (lf 106507) (lf 12483354682) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 15033172020) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 108861718052886) (lf 130306155323595) (lf 130306155323595)) (lf 8121147447)) (node (node (lf 14161191059) (lf 864791188308672536) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 109963645616186) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287348809) (lf 118760007204926) (lf 53332287348809) (lf 53332287348809)) (lf 3162383)) (node (node (lf 103914654638235) (lf 837755298369716252) (lf 103914654638235) (lf 103914654638235)) (node (lf 96114251522628260181950494) (lf 126457528238156) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 141302345490593) (lf 7010501419716539875348) (lf 141302345490593) (lf 141302345490593)) (lf 3260743)) (node (node (lf 12013887651) (lf 112161729380396) (lf 12013887651) (lf 12013887651)) (node (lf 125907571875973) (lf 16443015204) (lf 125907571875973) (lf 125907571875973)) (node (lf 8781695141208057757862) (lf 828759099868315690) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1105944))) (node (node (node (lf 112710479126669) (lf 1117002667811340360) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 1117018059967332404) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 12349341728) (lf 5302214727) (lf 5302214727)) (lf 141303956300009)) (node (node (lf 1237015) (lf 704536) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 9150566947541339553850) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354476007624) (lf 118761215164496) (lf 136354476007624) (lf 136354476007624)) (lf 3244315)) (node (node (lf 2080595991) (lf 10470015004) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 15435874390) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892579) (lf 1044925283570057238) (lf 1892579) (lf 1892579)) (lf 3391845)) (node (node (lf 125355869642884) (lf 8412724198492798189612) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217821735768159698950) (lf 1103486372243030036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906463915) (lf 8781623053369664536624) (lf 15906463915) (lf 15906463915)) (lf 837755296490422283)))) (node (node (node (node (lf 1597575) (lf 1035922481355735084) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 1035930175722176564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668906181) (lf 111060070252556) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911023) (lf 1071978769453793374) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302663) (lf 125353386082390) (lf 1302663) (lf 1302663)) (node (lf 35737416605713) (lf 900819989488533558) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 114360350015526) (lf 53331750363153) (lf 53331750363153)) (lf 1941693)) (node (node (lf 85231410240267290920763402) (lf 7084324429206577840156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814563866) (lf 136352327729216) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034775) (lf 828752500785184780) (lf 53332690034775) (lf 53332690034775)) (lf 3522861)) (node (node (lf 87046200935750735069642768) (lf 1035922479140732972) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9445602264933595545776) (lf 1117012562409111638) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041039229092) (lf 828755800930730020) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 136348502523956) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458404) (lf 1026930672914726964) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698504387) (lf 118757188632596) (lf 14698504387) (lf 14698504387)) (lf 2023635)) (node (node (lf 11879587985) (lf 94561490010136) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 981884782781349942) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 15570698288) (lf 14698569875) (lf 14698569875)) (lf 3252619)) (node (node (lf 1286173) (lf 85770363109404) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 13422477384) (lf 12685107357) (lf 12685107357)) (node (lf 6510338129) (lf 1044946173620207628) (lf 6510338129) (lf 6510338129)) (lf 3277119)) (node (node (lf 1335331) (lf 7379562415175108132908) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1035947769519194202) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 1044949473765752868) (lf 131407277777095) (lf 131407277777095)) (lf 9060401163))) (node (node (node (lf 1155211) (lf 12885426183) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 1032244) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 122055857782806) (lf 130306155323589) (lf 130306155323589)) (lf 7986798679)) (node (node (lf 12013756563) (lf 100064014286872) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 112162668904506) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106505241) (lf 114362363281476) (lf 48934106505241) (lf 48934106505241)) (lf 3293455)) (node (node (lf 88521223348365) (lf 7379562406379015110684) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691372719) (lf 1035940071327055948) (lf 106115691372719) (lf 106115691372719)) (node (lf 141302345375905) (lf 7969741118750436147220) (lf 141302345375905) (lf 141302345375905)) (lf 3260747)) (node (node (lf 55528894275619) (lf 11543429164) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 2007224) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835916005) (lf 855785096081817648) (lf 136904835916005) (lf 136904835916005)) (lf 119855827861528))) (node (node (node (lf 112711552835717) (lf 1008918473160097803) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 7379535399074901999670) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 122056528871456) (lf 14027448523) (lf 14027448523)) (lf 136905775456441)) (node (node (lf 84022336846697872777953286) (lf 15435874328) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 1035930177333149754) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287405265141786) (lf 15571026008) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211553)) (node (node (lf 6375596055) (lf 85770363387932) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421873) (lf 125358956118106) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859747) (lf 855785094336987158) (lf 1859747) (lf 1859747)) (lf 3359079)) (node (node (lf 88859811120685952352403462) (lf 837769590141796404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177416278150) (lf 134705744871444) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130857723248842) (lf 972881985465417790) (lf 130857723248842) (lf 130857723248842)) (lf 10469212171)))) (node (node (node (node (lf 1335443) (lf 102263909990452) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 918839882200645684) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044953874296258756) (lf 84672327663636) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 24696963120) (lf 1071984267414585406) (lf 24696963120) (lf 24696963120))) (node (node (lf 1695903) (lf 8456421387) (lf 1695903) (lf 1695903)) (node (lf 532529) (lf 12214517814) (lf 532529) (lf 532529)) (node (lf 123709085573321) (lf 96768432144426) (lf 123709085573321) (lf 123709085573321)) (lf 1720444884563640382)) (node (node (lf 102815008792731) (lf 774704906270769180) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399648939) (lf 8412697187890150195264) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825364418639) (lf 7969759128750899150860) (lf 69825364418639) (lf 69825364418639)) (lf 3473717)) (node (node (lf 123705863954589) (lf 7084369473998944649260) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602263833815416992) (lf 1117015860944044118) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 7231916400593078714404) (lf 1892455) (lf 1892455)) (lf 3187075))) (node (node (node (lf 1105927) (lf 12214919222) (lf 1105927) (lf 1105927)) (node (lf 1351106279510409228) (lf 981896874993221684) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436448843) (lf 87970996813846) (lf 5436448843) (lf 5436448843)) (lf 1728691)) (node (node (lf 1543675923) (lf 1026915279751708696) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 1035927978309894198) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 13289062470) (lf 48934106488855) (lf 48934106488855)) (lf 3482023)) (node (node (lf 15944730714125) (lf 819740899860201500) (lf 15944730714125) (lf 15944730714125)) (node (lf 864795044787617948) (lf 126457259802696) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6510288929) (lf 6272568606372032331796) (lf 6510288929) (lf 6510288929)) (lf 3408193)) (node (node (lf 6644097059) (lf 8412580083304722071596) (lf 6644097059) (lf 6644097059)) (node (lf 55530505183301) (lf 1117015861346893920) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 855785095410728998) (lf 128108608413863) (lf 128108608413863)) (lf 9060122648))) (node (node (node (lf 1155085) (lf 105562176667712) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 8456421428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697860) (lf 96767358402586) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16712130743)) (node (node (lf 29139004497941) (lf 12885426200) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512780695877238806) (lf 119859250413626) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769369) (lf 111063962566726) (lf 66526963769369) (lf 66526963769369)) (lf 3162391)) (node (node (lf 846764701413228692) (lf 109961632350236) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 7084410014100092207262) (lf 8412724216084984234060) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1153045214564843680) (lf 891813891221798932) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3391835)) (node (node (lf 55528894341157) (lf 126455380754476) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 16443326538) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 999900284157935664) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 136348502523928))) (node (node (node (lf 7527046280383705464964) (lf 14630469643) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 8412553067204515938358) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 96768029491236) (lf 13893198023) (lf 13893198023)) (lf 141303956054201)) (node (node (lf 86871553228934) (lf 123151745466392) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076653868811560468630) (lf 9150485886046581620800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244874) (lf 7453160222693544607756) (lf 122060489244874) (lf 122060489244874)) (lf 3309863)) (node (node (lf 12819112095) (lf 8412724189696705167388) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744825) (lf 125359358771296) (lf 141300197744825) (lf 141300197744825)) (node (lf 1603336999258325028) (lf 999900282413105174) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 819750800901554310) (lf 12214255668) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 16443572408) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857051963562) (lf 909834889216999492) (lf 130857051963562) (lf 130857051963562)) (lf 1008892084880637963))))) (node (node (node (node (node (lf 1138821) (lf 864785695783780396) (lf 1138821) (lf 1138821)) (node (lf 3288653861) (lf 864793387331960884) (lf 3288653861) (lf 3288653861)) (node (lf 1477229061658452036) (lf 87970325725196) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 15906676909) (lf 1071965575314260038) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 15435874315) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 864791189785149494) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 118758262374436) (lf 16040845519) (lf 16040845519)) (lf 9187586568371679461560)) (node (node (lf 48929945346069) (lf 1026940568519524376) (lf 48929945346069) (lf 48929945346069)) (node (lf 16644513974) (lf 9150503900445091135552) (lf 16644513974) (lf 16644513974)) (node (lf 745549) (lf 7231817308207136849932) (lf 745549) (lf 745549)) (lf 3522857)) (node (node (lf 12819095703) (lf 864785690750517292) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171361) (lf 136354743648356) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307497681061) (lf 828752502127362080) (lf 130307497681061) (lf 130307497681061)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 1105972) (lf 1409392645) (lf 1409392645)) (node (lf 12550758563) (lf 1026926274868150324) (lf 12550758563) (lf 12550758563)) (node (lf 120410416455883) (lf 96766955749396) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 8191327260602071187536) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 123154363039840) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 136351656640566) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322191048) (lf 15570649130) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17248821441)) (node (node (lf 120407194820755) (lf 918820090991247388) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221098) (lf 1026926276613275712) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123160269373646) (lf 882806691430170636) (lf 123160269373646) (lf 123160269373646)) (lf 3424567)) (node (node (lf 123708011454609) (lf 819749698637578284) (lf 123708011454609) (lf 123708011454609)) (node (lf 6644359235) (lf 8412724223781565628506) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219110) (lf 855785095276511268) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408255))) (node (node (node (lf 1368199) (lf 1035927978913873974) (lf 1368199) (lf 1368199)) (node (lf 130303739125925) (lf 112158642372660) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448781) (lf 12349259798) (lf 5436448781) (lf 5436448781)) (lf 8523817079)) (node (node (lf 10134659219) (lf 123151745187864) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856932) (lf 8412580091001303466042) (lf 169328347856932) (lf 169328347856932)) (node (lf 65426780905495) (lf 1900728) (lf 65426780905495) (lf 65426780905495)) (lf 3195149)) (node (node (lf 1946329101) (lf 7379535384781250838556) (lf 1946329101) (lf 1946329101)) (node (lf 69823216705591) (lf 119860458373196) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 7969714097152671875092) (lf 123710025179297) (lf 123710025179297)) (lf 3227973)) (node (node (lf 11476983971) (lf 109962706092076) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 16442900502) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 1044943976341749798) (lf 135805189808295) (lf 135805189808295)) (lf 105557411430411))) (node (node (node (lf 86321394720901) (lf 109960223178824) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228259887) (lf 1026943867054456884) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 90170691190816) (lf 5436465223) (lf 5436465223)) (lf 25233924214)) (node (node (lf 10000416900) (lf 13690830872) (lf 10000416900) (lf 10000416900)) (node (lf 105015777091751) (lf 12483280954) (lf 105015777091751) (lf 105015777091751)) (node (lf 16644833497) (lf 130855172161606) (lf 16644833497) (lf 16644833497)) (lf 3424537)) (node (node (lf 2214846487) (lf 125354795368476) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 14630469718) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876195) (lf 6125057705276382412822) (lf 1876195) (lf 1876195)) (lf 3408225)) (node (node (lf 1026915284114751620) (lf 94566456410156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 16443621486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960227) (lf 1044942877501194288) (lf 16040960227) (lf 16040960227)) (lf 819740897712504839)))) (node (node (node (node (lf 1138823) (lf 11543863340) (lf 1138823) (lf 1138823)) (node (lf 19864616996) (lf 102260353220660) (lf 19864616996) (lf 19864616996)) (node (lf 128107132035271) (lf 96766418878476) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523735119) (lf 127557845844056) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302667) (lf 1032203) (lf 1302667) (lf 1302667)) (node (lf 4362477615) (lf 864791192469504054) (lf 4362477615) (lf 4362477615)) (node (lf 44535388905489) (lf 12349390886) (lf 44535388905489) (lf 44535388905489)) (lf 2105533)) (node (node (lf 1261056276323049492) (lf 1035953265466703896) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 34638576050203) (lf 123158187999296) (lf 34638576050203) (lf 34638576050203)) (node (lf 630813) (lf 1044919785340747788) (lf 630813) (lf 630813)) (lf 3391789)) (node (node (lf 35736342732825) (lf 981879282806980652) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197695649) (lf 16644030584) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108474179749) (lf 7010510435711887654948) (lf 128108474179749) (lf 128108474179749)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 5771788299) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 13422362676) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698520779) (lf 108861583835156) (lf 14698520779) (lf 14698520779)) (lf 2007251)) (node (node (lf 10805715085) (lf 85767678558232) (lf 10805715085) (lf 10805715085)) (node (lf 105564995960976) (lf 100064014549046) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229187940496) (lf 111062486171696) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3195139)) (node (node (lf 8043492070650799079562) (lf 1008892084880834588) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 8486421118188385828936) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123160269275294) (lf 7453367388276404027404) (lf 123160269275294) (lf 123160269275294)) (lf 3440955)) (node (node (lf 8265006124671624773776) (lf 837764094462738476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235326147) (lf 9150612001129799385178) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 1044939578160955428) (lf 128108608643271) (lf 128108608643271)) (lf 9059893259))) (node (node (node (lf 221195) (lf 12482723851) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 15301640244) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 111060741341206) (lf 114912724082829) (lf 114912724082829)) (lf 8523800679)) (node (node (lf 10403111059) (lf 12214255640) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 8043681238323460374586) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 122058542137406) (lf 66526963769431) (lf 66526963769431)) (lf 3211535)) (node (node (lf 86322065875085) (lf 8043618171436002656284) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405495) (lf 136353133035596) (lf 106115691405495) (lf 106115691405495)) (node (lf 141302345441489) (lf 7305649324896429572116) (lf 141302345441489) (lf 141302345441489)) (lf 3342663)) (node (node (lf 15235113123) (lf 918828887755554860) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 16443031590) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076843046387410583718) (lf 7969786166841337839658) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 196619))) (node (node (node (lf 112711552868493) (lf 109960223506504) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 125352782102580) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 104464342564896) (lf 6375989319) (lf 6375989319)) (lf 141303956299993)) (node (node (lf 47830836387863) (lf 14630469656) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841255) (lf 9150593969139103825978) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 122059750096976) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 4228112411) (lf 981870486714236956) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 16643981398) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 1044926383081701398) (lf 15504007363) (lf 15504007363)) (lf 3424613)) (node (node (lf 1368103) (lf 9150611975841031946284) (lf 1368103) (lf 1368103)) (node (lf 927851487757353094) (lf 1103492969312894996) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040878251) (lf 1044957171152568368) (lf 16040878251) (lf 16040878251)) (lf 864776894657298443)))) (node (node (node (node (lf 1204363) (lf 1116987274648551468) (lf 1204363) (lf 1204363)) (node (lf 10994466657705893576714) (lf 1116994970222805044) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128107668971721) (lf 118756651761676) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407076245678) (lf 130857454469230) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 126452897726550) (lf 1433735) (lf 1433735)) (node (lf 4362477613) (lf 112162400469046) (lf 4362477613) (lf 4362477613)) (node (lf 101553310987325458780586000) (lf 118758396592166) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140753864851644)) (node (node (lf 85232590831888008332066826) (lf 94568469331996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 12885934144) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 7969732107153134878732) (lf 69825498701915) (lf 69825498701915)) (lf 3375413)) (node (node (lf 87046201075363972919820304) (lf 1116987273641361452) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602264933595545760) (lf 119855223881814) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9003056068993060733092) (lf 7969759141945038684196) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473785))) (node (node (node (lf 11074183301) (lf 9329164340) (lf 11074183301) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 1117002666804314164) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8043708269824413548682) (lf 122055723565076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023603)) (node (node (lf 14027071633) (lf 864785690750451736) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 8412724203990356328502) (lf 3959857203) (lf 3959857203)) (node (lf 119860928987282) (lf 130853695766576) (lf 119860928987282) (lf 119860928987282)) (lf 3293443)) (node (node (lf 18143888236565) (lf 6863008536317934354460) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 119860189937736) (lf 12953559213) (lf 12953559213)) (node (lf 6510338081) (lf 5682272796012252938260) (lf 6510338081) (lf 6510338081)) (lf 3309887)) (node (node (lf 2617548835) (lf 105564659515436) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1117012562812010586) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 1044957170347261988) (lf 131407277777063) (lf 131407277777063)) (lf 85770966892568))) (node (node (node (lf 1269899) (lf 12886007872) (lf 1269899) (lf 1269899)) (node (lf 6936768500368374268044) (lf 123151745466420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 15570485270) (lf 114912724033677) (lf 114912724033677)) (lf 7986798647)) (node (node (lf 14161240211) (lf 864793387331960856) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 8043699252721969889338) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426882073) (lf 118760409858116) (lf 66526426882073) (lf 66526426882073)) (lf 3326223)) (node (node (lf 103914654638221) (lf 105563585773596) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691372703) (lf 112158642454604) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564909264) (lf 7969786154746709934100) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3178833)) (node (node (lf 3557138469) (lf 119858310889516) (lf 3557138469) (lf 3557138469)) (node (lf 1026930679425286276) (lf 16443228222) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608659657) (lf 882806693846089776) (lf 128108608659657) (lf 128108608659657)) (lf 123154362794008))) (node (node (node (lf 112711552966797) (lf 1106006) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 102266795671606) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 15570567200) (lf 14027448519) (lf 14027448519)) (lf 136905775325369)) (node (node (lf 84023517438318590189256710) (lf 16643981336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 7527172407557188288576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 130856380121176) (lf 122610245066907) (lf 122610245066907)) (lf 3244321)) (node (node (lf 6375858207) (lf 8412697168098940895260) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421857) (lf 126458467762266) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 882806692101259286) (lf 1876069) (lf 1876069)) (lf 3408231)) (node (node (lf 100617059360931) (lf 864791188308672564) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035941177349128326) (lf 1103512760522489876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857723248810) (lf 999903583229689918) (lf 130857723248810) (lf 130857723248810)) (lf 10470121500)))) (node (node (node (node (lf 1597587) (lf 105562444922932) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 12885426228) (lf 11611234467) (lf 11611234467)) (node (lf 1044953874766045382) (lf 87970862596116) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 202317522141232) (lf 1044949475913236548) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1695919) (lf 1117012563684425818) (lf 1695919) (lf 1695919)) (node (lf 401425) (lf 119858981978166) (lf 401425) (lf 401425)) (node (lf 123709085556937) (lf 12349423658) (lf 123709085556937) (lf 123709085556937)) (lf 1720444884563509310)) (node (node (lf 120407194837147) (lf 819740897712701468) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399583387) (lf 8486484164185122619456) (lf 103916399583387) (lf 103916399583387)) (node (lf 105784551419033653416149022) (lf 1044928581433901068) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506485)) (node (node (lf 123708011454623) (lf 100067101294636) (lf 123708011454623) (lf 123708011454623)) (node (lf 4765294659) (lf 1035953265466703958) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 7305703376888051138596) (lf 56631493189671) (lf 56631493189671)) (lf 3219847))) (node (node (node (lf 188423) (lf 12214255627) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 1008918473160097844) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 90170020102166) (lf 44535388921869) (lf 44535388921869)) (lf 1108019663920054450)) (node (node (lf 1812111379) (lf 102258474123288) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 7379562422871689527354) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470487) (lf 13557497930) (lf 52232641470487) (lf 52232641470487)) (lf 3514795)) (node (node (lf 1946378261) (lf 8043600157037493141532) (lf 1946378261) (lf 1946378261)) (node (lf 1564735) (lf 136352864600136) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 6493929535256949604372) (lf 6510223393) (lf 6510223393)) (lf 3440961)) (node (node (lf 11208532131) (lf 8486367059599694495788) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 1035953267077333092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 972878685722574886) (lf 131407143526567) (lf 131407143526567)) (lf 100064618266648))) (node (node (node (lf 42334217805837) (lf 1008911878707740736) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 1026940568519524404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936861435992506508) (lf 12349292570) (lf 936861435992506508) (lf 936861435992506508)) (lf 16577781943)) (node (node (lf 10182728842672787832836) (lf 1008911876090232856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512784544503480342) (lf 123157785346106) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426767385) (lf 114362497499206) (lf 66526426767385) (lf 66526426767385)) (lf 3211543)) (node (node (lf 846764701413228684) (lf 112160655638556) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 864796144299327662) (lf 9150593979034708475980) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1153045214162190496) (lf 7969849205141493235732) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3342685)) (node (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 56629748359235) (lf 16443375696) (lf 56629748359235) (lf 56629748359235)) (node (lf 136355080093924) (lf 127555698294832) (lf 136355080093924) (lf 136355080093924)) (lf 9060728856))) (node (node (node (lf 7527046286980976582794) (lf 15033491552) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 8486340043499488362550) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 12349374500) (lf 14966972619) (lf 14966972619)) (lf 136904835801273)) (node (node (lf 100065692762246) (lf 125351037157400) (lf 100065692762246) (lf 100065692762246)) (node (lf 136902151184567) (lf 900825487046672448) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489244826) (lf 6125012663782550487052) (lf 122060489244826) (lf 122060489244826)) (lf 3326247)) (node (node (lf 14966595743) (lf 9150593952646429409308) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 126458870415456) (lf 106115691323553) (lf 106115691323553)) (node (lf 195719848296484) (lf 127555698081814) (lf 195719848296484) (lf 195719848296484)) (lf 3375473)) (node (node (lf 1035923583015338118) (lf 100061329932340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 134705745428568) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941733) (lf 936856486981271620) (lf 1941733) (lf 1941733)) (lf 1026906483658555403))))))
set_option maxRecDepth 524288 in
private def p31944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee02a807a80f3015403c407f80aa01fa07ec04501f9164e32185928b37190c2cd45978c86165a2ccc6430b311a0e32086828d0f190434346858c821a1271ec0571c7904be02b812e825b015c09643f380920fca1fac04907e939f61d88e7c9c67011c7194f818c0a1a5a7bfc04f017e04dc08a4f7d8ae6008a7bdc45709513de635486968e271e1c3894f77871e1a5c30281e69eeb182419b82589ee705ec0804e4d8d4e0cdc7264f718c1211727b7c55103593db60aa803101d53dae0bf854703550fde02483f68ec705fc2984737816e12a21cdc7630e6d0e4e1cd868f07253da602680a5046600a40304f67817a041407a4f6584be3d8e05882ae9ec3015c0c28f589ebf05ec0504f5d80420f627adc089011a14c2369c4830ba5020e36980829eb302e423c80a09e87000c7a186c89dbb3b740324945926e0d144a24f5784f60aba7aac7890e8a1d0c1b84f119e220b1a071c03901c53d4e02c827501413b5e0418ed701ed3d460588f4f808e09dc0504f4782de013c7a34f4d811a027c1554f4b88f214c27a4c4870a613d1e06082d31dd53d1604682ae8daf1b5c0414f438f1a1aca1a6c69906993d06044809b05551b3636680829e7f0ea41e94f3d806e038239ac77d0e693cee04d82ae9e7308ac15340ff808a03fa79bc045031203f279ac0dd14191bc60b7804f0de11d1e3c687469e6707a40e0825c81f7031c07d4f31808a05ec07e474f8e721d3a797c379055d1bc61a581150e6e1d8c3784f2d9dfa3b0477a4edd9dba020a795c033048a3ca60e081e28d9f1b3c0414755861e020c3aa81149cd3020c24b8e690d993c9e1bc82fc9dd300dc7744215861e0852792c51517713b460238ed09e4709e41b14f1781363c5a790c2090e0a1e5a38cc7a10e313c7e14883709e3b0d0c1b64f1b8e8619ac3a2879a9e331e9c396c7a10e593c5e04482ae9e2b0adc7614f13856e0b24788c7210e8a1e6c77e4f0f8cfe0c2a786c0b5055d3c2e3ac87390d950fbe024847707520fba784c03701cd3c1e058824b054d3c163c9873e8e1b0d0c38546b78e1a000c3b186b69e0709dc0fe4f018e3a1c163c387049dff011406380fe9da309dc7684efd8c8e199a3aec7a10eb93bee20784a89df30a741b647938f2a1e4a36ac6d501053ade15b82c88e570db475b872a9def194428c869e9deb0adc1634ef383060d9a778c2b9068e0c4a3d1c7a50f463b12361c2b70d853bbe23d80a09dd306fc0f140fb808a061c07d470b856e3ba237ec21701061bf438547098f3a1c2237dc78d0df53bb60c382e9020301140804eeb807e020c76b80f89dd30b1c75583129dcf1e943954ee5858e3b0433347198e320b1a363c79f0d8d3b8e720876a9dc31e7c3854edf834a0e7276ec6cd0f3a1b12368c6d101051d2e3c6874a9db7016c76cc47501411b8e37180828dc31e343704ed78dc21e3436846e38da61b8c07a46dd8f3a1b72356c03f0d591bbe3be86ee8dd71e7c3754ed588fe14c23aac6eb0dfb1e7c36746b58dde1df43aa413180ae04c2358c36704f20e72356c0c101061b3436786d10d5a1ac435a86f30dd61b840ca81170a2a03da36cc79f0db11ae635c86fc81f70ba407d41ed84f202c415541e583ca002c0f64ed38112022c1b34ed1837e07f2767c7ab0f0b187435ec6bd0f093b363238ebd0d393b2e02483a907e5390e006802103c504ce02b813286c3191c721435f86c2026c1af4729813a0d8a360c6c10e511b0e189872b0d861e3c3334eab9d561caa764c1c9039618fa74ec3391d393af675e87a29d8f01b42324ec58c8e1a7a752cea50e553b0e1648ec18f223afe3d087188d771e4c35d873f06d93af6361878f0cd13aee145836c9d73197432086a505fe1a1273fce7f00453ade361873a9d6b0704759c03303cd3ac6329869e9d5f0dbc16d873b0e471e94391471b8e360dbc35d873e9d5b1e8c755c7a50e2d3aa607882da8dd30ad40f982d88d7f1afc3744ea789aa314a752c7a50f1d3a8e0d2855e8eb71e943ad4ea18f2a1c6a74fc06d0346057a74ec1a100da057a74dc62d1cad0a8613f822883230a840c883709d33180474bc42f08b93a5634d861b095f1e8c3d2877e894f129c04684ae9d27194c1a282d89d23002400f83d29d1f070c0e0832c9ccb0ec473246898d461a22746c0e1003a07a2745c33306593a2619b86969d0f0ffc6724e8580920fba741c74d0dc71df437145b98b5e16e431f4e81812602640114e7f8386071431f4e7d809211f41f74e7b80921a0432d83f69cf319fc2764e77890e028273ac0cd096d14a60bf85288367007c07441ad836602240d64e7389c21a22738c6410d1139be2a58479095939b605a82ac9cd702d41c582ae9cd31e743ab4e6784f6185a732c05b08fa10da731c5550d2d398635386969cbf016c1d58e5e8a5711dc024840907520fc2293c52b013a149a72fc44b08ea10da72ec6090c5e396e19d86969cb318bc72bc3390d2d39560e382289ca7199c2bd8e518f221db63d0876c9c9f18bc726c6090d2d392e039868f0d1a128c0d184651c9300e40b14e47893a12940504e458c8e174c3058e438cce1a743c78e418f4a1e8a71fc64b09ae19a271ec0d7025d38ee32686689c7319a431282c69c6f0a5c3104e3585720d041884e33838e09f41024e31852e08d2717c48d09262d7a201c3e30805) (ReplayFast.packedGroup 6 0x428e02d80570a01428613586cca13f03c46be509d893e157a84bc05b00b23e7c02a801b000e180484b509b8c2e17f284cc60b0d39425e2318461093e0f5a84ac3372127190c848c6070d2d423e02a805904ba095c303907ca11b15ec845c7610e39422615a80dd0591420e15a82c890f30ce402a805710f13b960eb8d3d856a3b9269bc34706c121e60d2815e85b70b6c19c884180aa005c003805701ce058216dc7f705b621023fbc7f70fa2037441542db802e001c070908300b2015c3e8885110560ae416487170e4621e432c80f105b634f41878d36a10f19647545085800e00640f15083811e005c08145ad8b5a18fa840cfed04bd41fe0488085055d41f6003801903d141ee2568460a0f3024404282aaa0ef09f40e381fea0eb00d403e41cd839a073c31f5073837e07fa838d035067601ea355c041036e1aaa837c38b054d0fae2d083eaa0db00c4058824100f941ae0c18323025941a6327869ca0cf02d40be80a0a0cb114434b506387160aa2830c17f0141417e2a884e4a0bb09d4155505b84ea08fc6f1c1c104511b3e1c5837b1bc50f96060816d007e1b3c3688eeb0d5e1bec1f281f49c730dbc39e873f1d7e1e4c71c47a38f461e3a82cc57f1ca2199a82bc03b1f4d415630e90538d7a1e5a16fc5fd0c0210da16bc2d70c4a0b7a08ac16d01820452828c05904fe0282827c6010bed413614181fc9daf00fc76b504b8076008a2b7c56f2093197c31f5047854a0cdc304806f04b941160c080cf02050f6e23e83da85630944058807c85530ac404582a8a0873a8439f5041869e0aec193503f80ee058a81ec27906cd3ed67da839ca077183430e4fb59f6a157a81cc5630af537163068dc4a06f1ce43b540eb8d4a1a5a072c0eb001203921f8c27f06c90f6e1d883f087a30f4400683daa06b02cc03e5033806a114c818c3ab07a513d628d84f4a05f0d0c18a502d80ee40ae0928160a04f191c2b3842f09fa409c2fa50298d4e155a813c60b204b144c34d5023856a0d1416d472f8e5e3a8475b502184423a2a80fc5670be940760d28396a03710bc27e5019824a13fa80bc56b004540563238668a02709fc1b150118c863e02807c56b0ad2008a806c2930471402e1998696a0133c141b75007834606740505005852e08e2801c33f06dd400611085f69fff08841934ffd856e0c5a7fdc1d904753fe613f83231de53fde02a80af01413fd600481e29fe70ea42058e849fe300d403d4fef806e07a2030c027007e028c03087750dbb1b743624061828201827f6c64303d13fae2b685f49fd3099c1b586d507360d2a7f3c181019e04b27f2c60908c53f8e27b8e3c9fc309e41554fa980c23ea40ca40f582e60b4c07a4fdf814e00ac22280649f3f17fc7cf4131825a04c406b84fc9fbb0aac7edc09f09513f6601880e69faf02241554fd581720aaa7bec5751ef93f4e23c852e9e773cec0d44fd1876a0ecc31f475580a209b43aa4fcf84f20de47e54fcd875e0f4a1c4c39107121a5a746c2511d193f2e05c82ae9f9300dc07487709f8f0e1434b4fc58c0217ea7e1c5670b253eee1b18365066a3eea7afc0451ebd3f0604d81a89f7f02e42544fbd82fa06a27ddc2bb06593ee613c82ae9f6f0d4c0504fb584f2062c7ac4e77831639da7d9c6171f6315b42fd4faf80760f4a7d6c0fd003e3a127d5c19500c63ea636386f49f4f0ebc1eb4fa5890e3e227d1c48307ed39de1438e769f43120c1fa4f9f8ace17ea7cec4831d093e6e00e80e69f330adc1884f97888a018a7cac2cf06b93e4e01081e89f2311dc7424f8f858e3afc39e836c84ab140c298425384aa094c34b437d86fa1a5a7c6c3a91d093e2e33f84e89f130a1c30b4f879d1e078a7c2c3a907ed3e0e00981e29ecf0ea41f84f47873e0fa276ec47707ed3a3622c807c84b7180c12c425784b61a5412b4e7b806602bc1298e7382ae01e23d2c6010d2d1e862c783d68f3f061c08040e9803a03a23cec60304b91e563a1836e875f0ebc1d6863e8f1b00cc12a845b00f91e2e14383648d5b0b6417dc7230e2d0bce179863705f505c60b886ac836700340d94787809a3b72361c64d0d85085602882148efb09bc7a3477b8c8239ea3bcc0371d191dd60b38f668ee300dc0f1476f8c8239ca08ac04f022901960268064842f014410b4117809e045a08cc04f02310fa602183e880c3013403043e780860f9a1f6c04307d90fae02183ea83eb01040fa40f9807e03e207bc03f01ed03d601f80f4884b014c2124063809a018a10cc05104311da63ca87788e4f1e5439347038f2a1c0a373c7950dcd1d163ca876e8e1f1e8438740038f1a000a36dc78d0db51b363ce86cc8d571e7435547438e8a1d0a399c7450e651c863a287208e2b1d1438a47078e8a1c1a3a9c7690ea51d963c3877a8ea31e1c3a847618f0e1dc2314c7a50c511ce63d287748a231ce4288475f8e721d923acc7390eb11d2639c87488df31df43b046b38efa1be2357c79f0d5d18a63c586288a231d7c28840038d66000a357c6af00051aae35580029eff05947bf4f03808e3c0a150c05905411a2632086889cdf02dc737443780b610da040c055010101f602a807c8b2b190c2ca41fd808e07f2102c04704090806023820083ff011c0ff4203808e080a114c0590451395602c8e548d03190434043f180920fc2081c0450205)) (q (ReplayFast.packedGroup 6 0x163c157910a9b73124c42247c590ba30b4893912b225a218c33f8097010e011c2ec87c5055e210c14e8db8a25b44ac42e91270ce619fc023804505f20acc43185db0bb21ef43ec909f0fb544ae42e91270cfe30b404a8087002200140d880e71b0544a638d8eb6a24f011462b8095185a021c0d88c770f9a0044002810501ce30e288dc04518ad38b602483e319c9384e19a911a985b209c3e6488587c63572440c049185e0fec61648279c5a011442e8e130cfe19cc02382f9056613942ed85d9104e220484f88849c5b384c716885d09ca17642a04e2d90ba384c33f8047191d384e856885d1c2619dc0228c571c5a011c64d4e2d8022001407380131c5a44240f48c39191204141038c77071632d2716ce2d01e220f2709ce291c2542b632e82ff215938960248ce49bbb42440f4485d90ba38a46794869853a32ca42ecddd03261224024885d10ce107c33a8e2490bb3ae4352868110ce21744344ddd8326122402480050026219c894841f224e176c0f48ddca2531ef441884d11059449e2448049083e176c4404ddd83b6021c04b82af18fa01240228c3f1bba32027c7c2b51f1d449675f91178e7a440614e83709bbb12f46ee4c95808e325284fc1db1c1520e614e8838a033081c6594e0ba072364e84582c69afb0cfc17e4c799842041c61f4c75988a041c61348a38f7a011c002801303d21f640ed8d929143011c0228c41008e041c6114895808e31e2434c049008e0114002801310ce176c0f48869112a1ef43ec81db1ace12f46c84895800a004c0f48047008a13444228831114203c40ed8d6690d3001400981e9008e20b444a81db18f121762ec885d1c59219e45188691126136c433486989a2135443448a38fae1f2426687d28a8322140f9883c832738a42a087b70325217642184d1108a07cc4514843a22e1efa3dbc049008a33cc62a84bd19c5064e2a08d7d1126382c67987b710ba1f4c04a8087032606c463a47b7808a315417f87d3108604243db837b18e9382e0238c989bbb0a7442e4d7d8a8238a46be4dc1897a219a6bec0450092011c7068e0b1c0635f46e084bd1bba196c32e8e2d912e07cc4214ddd9c1a012470180451afa12f404b86850d4a21747e5829d1bb938a604c80950a5d389604c80950a5e331270accc30212311a2a0c099012a14bc2a04d8398da30a40228cef820a311a667c011000a039a2a0c54121fe33ba3eac095010e06c419c81aa8f6f011462a82d3199d15062a08095013214bc3ea80451c2a360c89287b7108e427c44b4d83812a026429787d5008a360c2a08e2505fe20f407888769c4b025404c852f010e004400281b118ea04140738c369c2b026404b8049008e167430b8dcb1c4a168471647d58cfe105c70545418132025c04a85410faa167470a84170c2e14bc3ef860d1c5138562a08095013214bc33f91009bef380c2d08e148fab150433f8099012a021c3ed85d9095a14bc70547b78092011c32d856d0b9d150604c8097012a1f5c3ef8541224a1efc89386a5215a18d431b852f1bee0d9c282850d0faa40643db4df78fae02540438df7068e1f041988329072e06ac09285050fa9449e3df87df0132025c04a87c506ca0d142978df6a24b025c04a8047008a0bcc32e82f9215a0aec1b1503f8c1a1a6a2a0c7df0fae19dc33e84cb0a8244943e282ff070a0e2c3df87bd0ca60ad4893903f0d35449e02480470c16174430687daa07f1e9c75f82c9058e036c0eb850b0a1a1ee43e5903f0f6d44961b49114a2470d14758912186da447e3a187ac8a831f5c32087bd223e1f1417f87bf056a194c2a08eb10f4e1ea475f8727058e0b643b3c2071969150615a833f068e1f041988399031a15043b38ebf058e075c0ed87b90fb2181c868511f808e01141b48301223e0cfc1a182fd05761f0288fc049008e0a741b6873b1c821a7c350864f0c1617443ed511d867640fa88dc12502b9446688483d6a22f07cc3ed5115812e021c157511386620e62888c7f30f99443e0eb81db102544363ed87c907c61f4a885cc7f040e32a2884c049008e441e2b285cea20b012465e5103800a004c0f451019c1643fe04c80870959420634990809d5f17c42f985c882df05b40b78eaea1fb0354065815ca1f70aec87cc333065143de0c080fca1eb0e7c1fe83e6a1e7184c2b685c8a1e3114c877c3ab086d13de27b8132a1db3b240fe50eb80f20d3619a8696823313cc08c427382ee09cc1a650e9815e052c03c43b9877218fa873c087010a0eac01c8022a1cb13e473250e384d607d2870c03907b1437e0d384a30ab9437619d815f21b7058c0648132a1b3401c2ae50d781fa0bf2820c33120814356527896701ba23ca3f9c7f321a70374413483383b2075c4194d4f9a9e354425e8d38a1a30cc434b4e898d4e3a2276ec41d1dba1082760d0d10ec215ec31186270cce3b0416550d18e3a1e5c16590cf8c4a199a866c17d20a1432e3c08620a1931a54863c15f02ba00c403e50c5885e118a854c565215140c62ca8593007640c2861c68d08521182860c33b0c1201dc12e50bf878a0f3401150bd852208f285dc34506dd42e601a80809f63016c02c8fb0a16f0e5485ac28b0c3942ce3a28782a16307cc6e150af8cb642b63528682a15735c46dc82d31ba942a62eb85929a3708cc68d50a783b215fa852c48d0c35) (ReplayFast.packedGroup 6 0x1bdc372875f17b602540438011000a02ac0ca84c7026a050409b8c1318c201ec03c812f0c1213bc34b854519c611a428f40ef828203ba09ec05103721aba077c0a300c5037e02480c319c2011462680bd07f203bc06f90ff19bd037e8998049008a31341bd8ccb02e6011c649838b195a099416980df015a122c775877d009a31840a58c1281df01240618ce10aa20114626854719c605d420280bd01be069418540df808e01246498045189a02540438f6b035206ac671838b06f615440ba8cad1996337c13280ad05a611a43da8eea818701240228c4d020e1f4a001c0010092011462680bd008e324c65e8bdb07f202540438015002200143a9886719be000c67081071d0e12ec269840119c6334c061855f01de1a540fa8ccb01ea1b7c36c827301be3184761812d09f20ccc875846107a5037e0248045189a02f40238c9301ea1b7c36c82731dc209bc043800501be304c73d8079049232041158ca1036e085206fc027027a037a139c049008a313405e813502ae037c0138c1283eb0e1c0248097012a046463083630d2a01240228c4d017a2f6c0438005061a0ccc8758c13004e04f408a80df0db61bb208cc0950022053418d812c81df01245ed86ea818719ec3ee40038092219c66f87530002011462680bd197a2f6c1fc8015000a000c078810501de31c42a9854719c6101406186970232182430383d50bca458208cc469008e01246498097010e12fc08c826504de32b436782ac8233131402380491926025c01e801301061b4437787350df607d46508229061a17b42f48cdd19ce04641398c610646332a262c04900a2014c65085ed19b912fe04b8087009202b48378cac83eb06e413583f903ea16742f18e2c880b012466f854719c611a42a9804719262f6c1fc8097012a021c01e8015000a004c33f916104e20f4c34b8439070e06a409a8157066a0cec6098229009a009c053806319420e8685086c48007132c024886719be1d4c0228c4d197a1bd42a38ce302ea131425f846900060b4633f8ce48007000c3ee40c3870e0c2a001c7af080a012466f8001008a313405e8047192632f404b803d005e1994735878f195a030c13280ad0da21b8c00182d1074218a237ac04910ce337c3a98533197a000463880ab098e1bd23e5c48d0f951bd60248bdb07f213a433f86a322c21bae1388696898f01240228c4d02ce02f40238c93012e025401e84c7032a1bdc37a86e10dd61dd407a82cf19960dcc1ae830d06363dfc63044c7809205046098095010e01240088005026a04dc26380789c4b05047d54867800201240228c4d0ea6219c63881050f99219e0248045189a152c2a88ce3097633823a9c04910ce32f2202c6650ea61012433c04907f2219c67084eb0cfe38928b1ccbd19760fec66051618092457e672915d99b20fec678506ba0d6317a000c0490002333c617515b8a9e1a5c8acc099010e455e22c84a8800300040228ccf183645562618876a2a7011462583fb18a106f61fc8045178e312c1fd8c5118ae153c33f86970132021c0de51518aa243fa8a7c5650b25453626187d2a29701140b58175187945263a1836ca26f44dc8a3d1151f8f0e347e351418cfe44f61fc84e8a2170de488a45a58c1a1692797c60d068a41a2761c095002204cc19a812e912314042798890986f3b0c3334c33812e0254353836498631a9c34b83870ab530762568e89055522a667a83ff19e122060ee82cd0d73422c2bf43a58132021c1d245a38f463bf22cfc0490afb32f466183ff1981131e63084c1866604b222acce507fa33621f6c097002608ac11483ed181208b460643ed845e08cc63d43a7802a001432183d6874b115425442d5824a0aec1944001999e0002138c015000a0f5c30283d2837b12a430285e4800300040248c2e83770fe4062c015000a0f4a000cc3722160fe4000819310ce13ac61a4001808e308c0228c1b1852026401e9141183e059c8a28c350a8630cc4408c3908ce0fec055867f00020f8c26084c7037606f4062804d00a6013c6008c31183a13e487841bd808e308c04b808704de09946158f2f184d03160b380830daa1acc35c80c4837730d4614867f008e308c0db81bd018630843b5878f0b1e15f433288a8818b059c0fa82cf01e20c241b48198818706f40dd86288003011c6118045183600f43da889904e244f413782d30da23bac3a58001018603141f685a30b3e451a138c5a104e21b443a583ed00020e9c1d28eeb05aa0b448a3c6650c521e3a8a2c109228712f43e951418a8e152c61a83ff186544f61b0889aa21714cc0c9910b227944fe38e8705041544f60c9849307f2026404384ad09d633b289dc5650b291d9e3b38c9a8ea71d4c3cc51398bca178c2b28598a26f025c04385e50c0e0aaa89ac5630af1174675f82cc8b9b174431985cca267025404381b08f43005400287a0a263163c881512f8b1e092c0f3512d8c8e1a6a895c42f0be9449e12782a6a21713642668898a20b182403b84649e2b0d0c7624835902e20d40ee88a898b31c643c84c079e2a19aa09ccc07183e300409c8c1c980f4414603813d18b144160a08137180930b60ee857e90bb025404381b11b051ece02680530f6630442298cbe8f8b1ed476b41938326217461691270cfe1f1488283f9012e021c0238015000a0fec6478cbb07ae))) (q (q (ReplayFast.packedGroup 6 0x21c023803d002631dc64d85530a8e419467c838702ea06a409a833b066a018c11486c52142329a0b9c3f909da19fc33e8c770faa1a5a09ec48907f2005400283d304e21182079c0ab02ce02f401e80f30233050c0ca41158d7619aa07bc4f9025d03d62a7869681e71bdc37986e10d9a0f8407b40c5896e18fa017c001005e000c0839142805f000c07a802f07c21f4a017c0f5000203143d78c73008e325c032800307f200bc16782d3199a03cc67684930fae30cc2af40f382ce011c64b8099010e00f47e78cb304ca02a404186b3095a025c04a8533033100be3d78167008e325c05e83f9012e021c01e87750dbe03cc37180ab014602a46768c171966131466b839f005e04f46528241055503ce0238c9704ca09bc659910b1999031607a8065000600041fc831b19da0fec2338cd7097e045408c80c502e603cc66640c5817a00f4371804d00a6305c67484530189046604b80ad092903ce1fc8003063633b41fd8cd701e605b4631811903e10456001831b19da019400080bd01ea119c2288047192e025416782d3199a1e2c0d78115196506be1568064822b186467b40f380ca000c18d84bf000202f407a8ced08ce11441fd8cd70132025c04a8087007a06bc09a848b0742333424784c7059e0d7418680f301063b5c37784c30f6e0454294812518c503ce18d8ced098e03cc2498892898f0194001831b115233b41fd8cd7000202f407a846708a2123c1d08095010e06bc24584bf031a2f840238c9707f200f437181750926064c42f88a5226e20c465982071c7112fe0238c97012e099424ace6b1965123e5f08495091e029c0568873182e32cc22d9146874302540438451035e122c5f08047192e00f413782d302e60e8437180ad228e32ca245c04d009e305c0a58c6288a3011c64b803d07160dec6598ccd04ca02b416981730f5e1b8a18dc0f500060fe404c8087095a152c8a68cf281eb000c00083f9012a021c0828c7301ea335c1fd8ced063606c42a5915519e50c6e18d90fe81eb00040828c7317c2019404a808701ea06c43ea838f0d2e0e861fc8270835718d431e82fc81eb0fe40008065020a31cc5f080f5071e0e1c37540f587f2000c0008065020a31cc07a8ced012a021c0d481ab03e309c40018ced08ce22a45f08047192e000405e80650d2e451c33d854d196633cc13280ad02ea130c3da88991136186477582d306c106ae09a8467008e325c05e8097012a00f40098157029a0cec19a8c1718c608a40268027014e05b4652826b03721d541f28f95199903d65f08095010e122c1d28ce921fe152c7318cf31862130c0d4814d1122318a032c00100ca03d40d58107198506ae0228c4681eb0114623800101b601946c1800307f2025404381ab01ea130c66285470362209c27541ab8002036c0328d8300060fe465d83fb22a2330207ac1f100ca00045ea80db1b06000c1fc8095010e4544660846701ea21740d485530a8e33140ba80c508721ecc3758135008e323c04b803d0026055c19d8335182208a405380630742327a07ac04700ca000464783f901b6360c8a88cc1097e31fc0db81f1002a00140d580f507a506ae032800101b6360c0d287f901ba20b207ac065000210e43d980bd01b6360c0018095010e00f40d5813501ea116c2288c11197e029c03183a31e8512fe1fc87a1198d03d602380650002323c5ea80db1b0601143ea80f50d2d07c602380650002323c5ea80db1b060fe404a8087008a009c017802d182232ec63f8e7b098a1e3434b8cc10aa606c407ac38305e632e41698db880cb000c0008045000a004c62380bd098e33041fd8467198e32ec25f81750986167c6548065004e00b4608912f18fd019636784390c520fe40008045188e02f42638cc10006119c1fd8cbb097e05d4261859f195203d436f86c703e2331c0238c8f17aa025c043803d04e21e8463f81b70d5e0e8c65f8453071230440538f3900c91b3e1fc84c71982000c1fd80c5197518a600184c719820fec65d83f90f6610e4062459f808a311c0238c8f04ca02b43e244bf83e2131c660859f008e011466285470926064c45284bf108a0bcc19f8628897f064c4528045188e011c64782d30c5103d60f88003098e33042cf8001008a311c05e8047191e03d425f8cc50a8e124c0c988a50c53168c45341f1898e330400184670002011462380bd008e323c04b8095007a31b43d781670156124c31486e101ea1dd465c82cf03e2020c359819983320da41b241f1808e07c46474629808a311c0b38047191e00f400886f70da20654137826b026a04dc65c906b193d131e1fc8099010e12b426380030aa2152c6618cc509721f4a263c045188e000c63691450fa6330c26185431989131604c80871ef513061d283a70132025c0438c1d1f9512fe0ba84c301ed122e00a800508960f4a202c095010e00140d481ab00f201ec22d8e888637069488842ad87164452139c095010e44cc0d485530493055c34b41f5812a021c008800502a6130403c40df800a3e0a061cfc7054d000e024800107f2025c043804517b632f462680bd0006030c67080df18e204140b380f70dc21bdc3a981f519be092405180a9182632b48ad91591f8e449a124c533009201146268167020a2f6c0ca84c70282456c60941f58a6601240228c4d02ce02f408280f70dc2) (ReplayFast.packedGroup 6 0x3e5e5b9850d12c51aee35d86669f2b07747c5c3451f1d3bae1458eea9f07076c7c74f7f80760f5a5ccc51b17313dee32e82ff05e93dde39c878e9ed706348014f438ac619247294f398b3616541e790169d770cfc75d4f1ba1160b32783c2bb0cbe0be2373c73f0dce043a71dc4fb0c7d339e6738e3a98b30ad462c86689d670cd40928eb29dd706341b84ed78c92199a761c1dd1d830ad416344c7866a131a1dcc3b707713af619880ea9d6713fc31786969d570cc415d834f06513a9e000883a9d1f3a3c4af850b12c93a3e286850f16913a36019807a9d0f25ac2878b4e9cf72c0428789569cf30ad472a491b868a246a739c0b300f539560e982c69c7312d409584fe9c5b076c81c4e25857615ba6dcc09f06c91e563ca87ac99d33a2c1938183025d339e15a8c5899c7196c2e94cdd813a0d92665c519172132be19b80ea994f0004437486d800221b2650d1390b35327e13f8c9b83060d8a641c1111ff931c600f800d01cd31862828b0e98ab12840504c4f867e1a7a625c6410d461a5a619c653068a1a7260ec0db0222058260bc11d02bd304e244861a980b3aac7cc4c0386863bf47528f9897ef226c3bec77d0f512fce756869c97db0f2485441818302033c0974bc1816e12b25cdcc590cd5246e38d9082915317542b28872914f17548a748a58cfe31b244dc64f207d226681c861d1127081c2d3489186b60bda439c65b0b91219e75082cc90bf286c1a289f890bb03c475348459e360dc2418c5d10f2120b628d8b9a904f00ec0f44823a0860dc23fcc00d03d11fce31586968faf05e41cc47d583b63b023e5c2a504c103ae32080ea8f8b3ff47558ef48f471e8c33447b58ba6172c2ec8e848f67127c27085568f630f242cc47af807611923d0c4a1079611923c6c3cf03c216623bec7931df91bde32983450ded1dd65f98bed0d322fda3b7c60d20d11d7e0bc80a08eab0f3c23247538002208a39ac275055d1bee00088628def07cc03246f5899e23b2377cf190d391bb63068d368dd7191c3268a048dc70c0c5fd46e18c02409a36dc6912101169632785a48187180c06143eb88e20faa36cc0a71f2d1b3e13c906689eb12c427a46c7866a40b210ac26d04290e860e483a081ef061407b40ef804e03ba35ac0cf21ed1ace1a28eb08d5f02cc74646ab807e1dd232ac6a30edd18a62ff901e82e706140b9459f830a3f8a2a7c27d1ca914a67478eb289ef049428044c7824a131627f863d0659130602780511ff912fe243849585020282247cc83040e32ba245c1a50ab911462ea86830d02172c2e4828305ce120c7f98597084b06fc0fe440585760bd21f6c1db0af50f960ec903887c309dc101420b841640e43b68700874f007400481e8874b02bc73943a185c608021aec1bf04010c6e21b8f9e85bf18ec2e742ad8ace17fc2ca427385be17da138c62120a619aa132c63d05f107d6059807e83e306e487141bd8caa192c3288bc0837723bc28488ac836f311c0848c6c835f02e405a8558833333c47438cf4832b15fc0bad0b30c3905ce06b84f682cf07040f3413d814e11ac3c341198c8e046208bc6010ae610b42fa40f581ea24440ed891a81eb075c0ec89308187088412c40658c1a1a743d487270ed20b6431385a6805f00d403c400389a2135c5c04001800200bc001804507f2011c6298c4107fe0ff46288c4b18ae1304622913101450006017806507f2000473c911a8147081c61f4001827a150c2a88045005e0194001800107f22f1c61e8c552296059c07a80c30146300a061c46f008a021c00284c520e207d46258439089e30ec1cf8c4f017e04dc27984250d6a045a051c045005e04f45e3800300ca059c07a85510a8631548a58c3d0a66000401380a30282030c115833b0fe63ea2061c02f008a011c6208bc700ca025c04380df187e081c0618c4482cf0fe434a83a5037904f601780452236000c8a9813d226230fa09ec045005e0fe4032800322a60e9c88d867f226e311402380f3840e3102017c0f3005e00040328003027a041489e83f90cfe05cc8ae413d805e000c1fc813d02ce13aa09ec0f3005e0194001813d0fba19fc8ae87d30a86130c67c413d805e0fe433184e881e700bc032914101e60fe4017813d19e205ce8a88c7682cf45340c9413d80020414017806500060fe400a8005027a19dc88c910c827b0fe4274802e82333af434d40f3800204f408287cb07f2000409e810509261ebc055816700060e9c0328097008e10e40ba81731832326c229845b19d603cc65a81191f8e00b47838c8881e7041413280f28233000c1d180471936000408281670156124c0ba8c190f5e02f40328097196a3f1c7838c890d561bcc08c4175804e38920b9c02f2282019209ec3f9005e019409e817302ea39e463b4175802a001489987d502ea0f4c1c583a7008e0014009869708b618246058c0f1eee081c6044173827a000c1fc83a7005e019400081950aa606ec0b98c19080a116c0d2827282e70e9c33f913102e6162c2f241738cfe119c04a8087008e1a5c0b98387035209cc19d8335029a302c6048c0f060a0fb4602802d036e02b413282cf0f620f920cac3f91f1631da09ec003005e000409e806482eb0e3c89941739f8e0c2a09ec02707f23e2c1fc83a704e2005402e813d000a0f4c0b98439014e01342338097012a)) (q (ReplayFast.packedGroup 6 0x18fc16290fd0022401a131c48100b6185c04b8023024613fc2a6866121fa18fa10cc4810ace190c21b801f076e0b1431f85b30cc1065e0f989f4802b0cec2b38603044217dc7148015024a1314195828703163eea00ac015032e2dca00ac197002a180c19d8c4b0eb506de14e8b18835f0a7451441979c52159c30182210bf6016c2fb833b00ee1e34860842d04be09ec0ef82af010e02d4011812102bd005671485670c0608842fb85fb0902016c211860b0676190c21b801507560edc2cc81d323ca3edc37982b3032e0a2c125827b055e401c0b1815f01b604440d784cb0cd61e4475f875d059606dc8e284f51d9a28841a289fe836f46e40db41af835e144c3be9002832f08842b386030bee38a432185fb090210dc1db83ab0b26479419d8fb70de60acc2cc86630606074c00f801500b6108c115825d00d6065c110833b04c60862379c33b1d160c9c08e878a84c7132c30586f306560cfc1b082628de7132c33587910eba044408e80a10c2a450c13184f51492316454e42639736295210cc4cb0c16088419d821901420474745832b05660cfc1b081b68433132c33587911d7e0a1c19382b3058e292a0dbcb9b14c9065e299860b1b1a0cac08e814b0142098c30a91430cce1e3c7208197020606dc8ec91db1866233a0cbc30d1bb6374c0cb82190e121bca6c6c2871cee3e2480385590bae12a20cbc135065637d40a58d8d06d602a40b48196a3cb088419d82bb0ade3e241934fb78cc638a430186430d52402a714c5670c0608842fb85fb00b6190c8f38e2923d2190c8f382210ace180c2fd85f70902478c8f2863700b60cec03b878d218210b412f91271cce44242eb858f095a11921a8c3511f6d38a68f1833b024a13141958e291ced47a63218b7323cf180c74451e580b60cec7458327023a04941a880a1002a10dc84683812181478e19d806b054a09728f0cb7111f213545a051df852e38dc1b88489031a157a8eec483083d476e47c84d716e1476658584d711b9475e51c84d314b947561a28360a3a7137c47651d189be22ea8e7c9d509ae22e28e6c9d509a6271a8e5caf909a62c2a226c44d0d2d472608e8530a38f2dbc47b84d5167d274635c82c6939f274428d89cea38b291c2838a64a387049428151c1811602241b251bf83b2274a076c65101d946f613c8364a3770d141b651b9a0aa40528dbc1d91c6136c633f8db0a36b127c27451b3a23e1a728d8c65b0d4613846c9c5d90d0135f635184e121391d6e5bc8507169d1bc6251849b0141132602e8162817f02fc37844b19b2615ea076c75b1c8212c428d84c90d3e03b46be47a38c8e1e8a8d7c2971c6e14fc1b84f0b8526083a28fcf0b092d08d610882348107020c37c851ea35b01cc0b151ab83ba469a8d4c11102b9469e0ed8998a34b042c1664ead8d6623ee7568ec090cf145c28c88fa84770774433823a985b0774616823b0e2a1dca8d1c50516e946868c586209eab3d54310519f852e38dc8ced18b06d9466e8598620a333410c164519783e6169a62ac49918a946560ed82b51c150436078810ca3273f441fb51918526187a8c7c15d1fb2057a8c6c28521d913462c9803b03c513362668b3509a2238a8c5c6bd0e8111462b28450a313034c07f5187853a26d28c2c60d22a5460e149861ca3030a4c138517f949a141452544cd899a136c4764f9b80163e6a8bed16122f700d40b051798a0a2dea8bbc2e7064d44f689e850287e30cb41f88328a2eb0a7430e5173852e18728b8c01d004212da8b7c08d0a5d45b62858a3aa2d745ac5c0477d8efa44b28b5c50b169d45a63cb87650b4d459e346859aa2cb15942cb516182ba0584057807ca2bb002c01083d296e72dcc2858505168d412632185652091456e596850b16711aee14b86baa2b30f1c2cc47558c0a01cc3aa51558ca61a7226ccb8309b22d028a9c29321ed3ea61498fa8a2a30a4c11a40658ca6019283dc05500b60214049907a8f9300043e4400f80ae003c899514f8242039a8a3d127064d23968a388e511ee45360018b6ea29714145bc514796d22e042698b388b9b3a142e65145816e3b1a8a1c6470c9a192455e514181fa0bca89ec47f0a5d28c62688a30918b13344624a57a27a231c26b8a56a27b137426788c4a26f05f40ae513386520cac02c9126a263015c02c832a91cb137426784d911c944be0469074a24f0b041618022a237118c05984aca2330a5c1b646878baa1a1a886c1a10731442e890869ca1af0d3c15d90d6a1ff075c16350f7a0aa3bf2875c60d0c35438e2e785cb214312147424bed8c0a2fb2846c6430c0a0d32845cc33068a44825b9cb730a0e2d22433c8670e21420671887130e820db2838c1d71d8141ae0ee864720d541be14b81dd1f1d41ae77e87199ca61e4431387189b2718946c95067806201e2665c51719952e76285850516b1246e06e818f12352d6e5ad85070a0a2d7a5adcbab0a162d6a4bfc51b0a2e2e724bdc97b175614244bf497b8a0a14344bd4b5d96ba141c5d34b978c8e192c5cb50658c92192c5d1503f813a04ba816c63b064d409e06d9082a03f42341664a3f85760d64193492fa03e28fc287892ea03f142c2868926a02f2ddc2838b4ca0072dec2838b509fc7190415d865d0c7d3f3e54f850515413eae4eb850513b13ea60eb82349f2f3e5c282850912c9) (q (ReplayFast.packedGroup 6 0xf9a0e7c229039e17d21bbc38306ee1a5a077c0ef0dba1aaa920c5670bed48e691c873c8f6f36fc1698df483271edc0c9866309cd48d62b69000832721dc444887f246a064a919c2cf060d223691981928f6f026404a852f10fe223443b85190f6d48fe6fd85a11be148f6092923b866a0ca291cc72d246f0adc18952358a322232919c7df0a321f4a918c0950022434434b83390259414e8298666a45f041463b522d808e0114915c63b0c660be2914cc8f0b4232f2913c2b906820b627ffc3331ffd22662b187a70f521eac3b687690d7a2262904d001044240b2800c60320013f9603b8fe489171a9c245478d8c121e32061c3330185431630090c482df181c904416582ca05ba7f4c1691fd105c6027817088a3196c228482390463ada912c2a505460282911ce9111f5468614e91a106d94886305861aa43f00e41e9521d816e3bba804d0090ccd46668cc91ec8f9701ac3e5521b8bee153c2e95219a3ea0aaa90bc05500b6118a90ac05700b6140a7ddc2eb0c7d003e19a805700b2023c0488fbb001d48069008b0ca4270d0c5045211820a3112907c63b0c660bda2e1c5c30c7d483619c81a502c5232e1a188caa417197c2e752098ad6077c2ca520782f204ca902c16302be0324784475d8046048489941bd837a1d725f9c34317e63bd25a4c4dd1691480e5258507147548062838b0099df31b46778c28a3f70adc8fd51eb83ae47aa8ffc22d06d947be02b80590659374e1a191ea9b9f075c5314dcd8d1e058a6cac3432231346e6e68d1b1b29365e6e98b829a47016c8f74d1d83160ca268bcd171b9e348c1188da29a2f345c11682331a39345e68b822f1b2d47f61a28343133547ee1a18312a3f30d045024f5782463d5a8fbc52f0a0147d613a827b0bed3ede2b385951f6e47ce01d85928db30a44107402b80561b62268c63b038613428f8c18302653fd600e8ff4a3df0eac0114b95986a314c4bfc10518e50ede1db8436835f159c0d7471b92fe2e5428c8baa84db1c6c16340bf84da02fa08dc28303fd02fe18780be81b3046c0ae817b01b147b61a1836ea3d744648218ef4a3d310ac22e4e0d9bea383434c8e10a0473b0417d9022a3cb047c27f51d98c6a438a8e2c65f1e2218fa53ac34314e936366c68c7ea373140425b517983ae08228a1c1d71de944268bc8b82a1bb0be4832c0d30c7d3ede2b385fb1e521652788c2bd1e2106de0238097036d3de627e81329d4b3a943354d8d9b1a32a20d7c1af0bed3c4615f80229c530a140ff4dd38a162d426c6c207191d2cae8ec8b149647144c3be44d989b22e3a53ccae71dea2952485c07708c1241631e82f48ddf0d0c377831491fb0d0c1a28a788807123420148db8682236a433c867120a146c47e4903921614544814a17858a0eba47dc03901cd21be5608347150921b608f850290a72b6c28d8adc90971c9c3d447858cba1312065c0cb019a18fa3a9c3010d051c262a986a88a93023404e81b0898b0afc17a442382fa0d8a131c8fb186506be3018567084616540ef8593007617ec1d581af0902016c19d8643098a098c34b86a90a92159c321865b0c2a442431f8023019643f406a816109fe05fc7fb4549835e180c2b385fb0846164c2ca803b03be13141d582630902016c30b80970136008c09185488c3f0a7489144c58756120402d833b086e43c4860827b055e021c05a8023223a03240af44238c06108c0d786030676190c2c784c5114e3de2262c5670c0617ec240861703c2077c0d785670c0617ec240805b012e026c13d84c5086a008c09184b50a9314bc27f44c5a1822dca10cc3430edd06be2b386030bf6120402d80150676190c34b842303be07842628219035e164c1d584370a92197c30a91090ea515262c983ab090210dc131805b0c2e025c011812309fe15142a483f7083e40c20d7c6030ace17ec240864308460054262821903c2077c0e9860b0b1e1c2430b90a9035d06de022809506c60bca0d7c6030676312c02d81af0c3e21b40db84350ea506de21b83b70ade0acc3c281b7053a2c1c57e8b2b091a19446c6461f80b6187c50b84350ea60004437885309ea212a3a9c33b200e008c3a98123161301ac0af4a17886e0edc2b782b30f0b0b1c3c2871c8c3f180c19d805b05160974035861f086a1d4c000829d10a51d4e7db80a08c3f10dc1db856f05660a747888b090a0e2c8a0d7c6030676312c3a98a17035e28a45228a73146e0d0c246836d2316187a3a9c75300b60cec3018e2920aa0a2c12e806b0142374c21a8fb7823e14940118f57896a13fa714c66b1dfa475a6e9c29d145628843be47098c06159c2fd84810c860cec34b84230b1e0054262821903c2077c62580970136185414282870bc61c246e94a219446146c51045d18ba21e026c6cd8d1641374e21b801f18b1363628d8e9498b30c2c8a04b198cce3bf4832475d8c922e8a384c05b086a008c09184b509fe15142a486f387ee106227ac34306c1131603b90c1085e09ec157808903464372211c33b04be09640358f5685970d047c742638902016c31a84b50046025c884861684330cec30185670bf6005462586430d2e077c0f082190606331a10cc48100b6159c10c843504c618d425a8023008e012404b80010c2e175c436886f1076212c1a38e4484c710d4240805b0ace190c13186150b66) (ReplayFast.packedGroup 6 0x452614e9148a65b17fc11390bf1f854cae1a29118a16b180c95a82590c1642d2994c603044217ea993c42f1f894c9603c80b31d312e064b5850d17014c8e0439145016e492c230514ba2962e02990c68d08ba118c98fc0b300f1242e304890aa63b18ec31982f491af11a40bb86cc91ab03946774269815209a2465c8cb11aa0d141a388d69ba30ce41cc4d999b3237441188da49b3308cc1178d98a637185c24085faa633015419a9318a0bb02c4120905c889f113c03f531980e61d7298bc429262b18047f55313837e412a7a3c4cf16153b460fe8ed104bd3b262bb85e08da33b240ff426984d21b42777c46707f63d1a741c5670b311be605c86f88b8f035406b85c08b8713bc29845c18b82171c31f438381f23a0c1c145bf8b7e170a3a6c40f1f211be613d8eee8d571d6424b452189721aac29086f90e993d7e05a8f5ea0cb0344832504b875e412a988c0cf01f947f639792368b5b16cc2d64ced867601ac0b14cd7a232410c87f4c4399ae0fec6764af589ba2df255ecb1106862b82546ca8d15ea0d0455e4a7f95762c9c1a08af2936726cc5458347158d26ce1a2834314f923865468345068629fa46dc8db133a26a41a389c291b747f44d383411365235646588db11c1232e46588d4919b0ccc4664c25984a041c621530fa4aa277a986c8b9122e03744c543d997b20f645ee4bfb89ce2fea95ec00b00f50f6601a864307560f62371c6410dc534f696086411a7a4af42678a529a7b4af43218641099e34f2985c64106062f52984c64106162f52983c64106062ff2745c3ab07ad23367458183064d232e46588cca60b15b4671452d8a5a47dc050530381aa04b253ac34514e92c6e5548ae706822c5a574cae9155e0d0458d5031a0620f4292ec3d700424972980c50f169910262048592a5ff016c02c8057065e18f42815287a50e1aca97ec01b002e12da8fbc093011e016c02b91f6a5f70cc48f752f98c063ec272dc6091cb5172631b863b0b913ece7d985f8a3330adc8cc52f7831e03746a152f58c864bce3038e88a5e3181483d83c9242d31ee15d91ee981f016402b82bb1d15302663d92f1181208b460752f1845e08c463e42df8c6e0b7a84dc0930122016c02c909aa5df016402b833306554bb6198832a98f7303463d823319394bae15782569e73181479c483183b620c477e42c58042007c16252e98c0a164a973c94b0a1a2b7a972c01f09664b8e281926b09f936e6354852f0cba36e2970cb0f0a1a255a96fc333048209e4196818301414b762868966a5b72b74284894a843b0ccc96c821d228d4b66011812b2265109e213852309f94b5e30482a3244a1bc42138460a5ab159c00f8221058640047cf8e8b090204ac21b52d380b2016c7cf52d184420ccc061825f259f02c403d51b3868646cc8f652cd868648e48f652c78c864b1a965c2870bed4b262408f889a7b076c5c34a678c9a34f24c8ca6703b226427c9c03b1f260f5a4f6c1db03ae27b2963c24b03c94b1631382c6a5834b0496252bf83ae190c95f52c59492190c5b5864109622dba961c6430c821792960c64316d6076c52452bf83b6276a95ec64316fa076c52652bb824a3aaa938c44f016649c295cc1a50ab54ade110904087b3114c1ec4903883a107c48184571fe1240e059841e90cf219c481890ca56b180c959c56d0bed465e0ed8f2c9bf3195c8cb4d7f9b8635fc1698df8a5633c048bc52af85ea0be40c390dd01f94ab60ee84b0a557087474552a985060b9c87652a783b612c2952c1d31ca54a8e3038594a5431234310519ba33615fa94fc42f09ed4a76243847f1fd534760c28d1c8ecf1d9c644529b93861dbc4df5299807e010c62652978d2a057a94ac0210032004c0058335228d4a4e0199034a52326c40ed89849bdf177c6f74311868e0ae41884e3b9c760cb290ec64d0ccd166e302859a9d2b18343278e9495930164140921c920b18d44824a8d96522b241a38a8ca51f05a405586d6a51b11dc1fa528b9c6a0d0439552899b56377c1038dc2a50f447c85d52858aae02dc2ad4a6d83ae07645365053a0a61882941d2831406075c4d2528383b607644c15281988a0424659527f990e042461f42ed840607fc1768ec88447185411185f6a4fb0ce40af41cd839a08a293dc47f09f243ba93cc183064604c293bc4ef025d49d62c7925ca4e70734150527188ea12a21f7c40907dd0e8e1d1846d07d149be044809d09510c4e15c8312a4db3d4c8208306a4d70614096418983120402908d211184d285e010801f142d1d263a486caa4d3181c2c952678676180c62552658d46157a13ec5650baa16520fec1c704fa07f2931c20301360402930c47d07620fda890c76f053a448292fc27b1e8a399a920c5ff24813d7621785028e330a1410144b18e32188c25847198e32199a0f5c03b1eba07aa92ec03b03d5496e0fc81e2a4b308442fc525788fe10da92ac8b909ba2762929d1cf13bd494630080eaa16f183481c8ee30eda0cfc3c090b6a49f12341de90b38c3642cc2bc524d886a13f2771c76f1dc640e2925c03b1a45492635184e10d01408e32990229c0b16847025247866a0ca431892458c020d3276cc17900ae02dc76c5243871206a28c9c179025943d630482a88dbb0e841fb919300420bb410046ab88de43d21f3c05904fa02821c1c46d0746))))) (q (q (q (ReplayFast.packedGroup 6 0x35ce6b98deb097a37b241dc29d1ba9195632a8097012a0d9400093f91075195632a8192a7f7011c6c651698ac645a29fcc047008a35fa8c6d12b0c72406a584c1a1161145ee113832c8b9f00e48bd432584424084195863b0576062c3c59000839b18fc19281cc8b9318ec31b863d0b9e46342e453f79b3619fc6d153f59cfa18a28b3c3c925d1165e2ed91670bb61a04319859685f70bec16e49ed8ad606fc2ca499193da26423afc0570ebd34561168d14a2770f5c1e986052275342e02680531a154d0e1998326976f192c5db400380064d0a9f9c4b91af14fc631f93ef896a12cc01153ed8c122ea27f4c0531fd135c66ec84bd1ae14f2e2ed93caa7d7157c0bf8556a7d3159c9f3d2e523a5038e79e80e30b314f967d18418a7c74ca42409000a7c300cc0f44217837209ac10b53038c0615d410f85f697730ccc110879c897f016425f495b83060c849814953811202742564945928a256c4a94b9997322ee29efc331064d469e0ec91a6a7bb143c4ae51d189a64742702c50f11cd370e70b8e051b850fc61af912707e13eee7888fbaa7b7024c21985010a0639dc31c85fca7b30f0c8f44f019e02083a9ebc22124811e563ca876ea7ab18dc31d85ca805f1184017845ca7a70f2499253d183b6274234fc5130ca21a7a91cc42f2629231e0889238918b087c2ba81d091830ab41e485e289b7230426d8a4c9183230446288c6862b084418a4a319446248c0898a0689b7136c51853cfa3ea3f2a7c1c29d1f054f363268c36a7970f247e153c994ea2b4a9e3c5d722753c161a18f04a47348e41b753c587923a0a9e1c481086d4f060858c1b8212306a9dfc05504ad3c161b78f051df94d7647c896d01ba2952942d12114a105ee2ad817b25094b9630a8fea8813103c2044f35a6820a0c1324945928a256e9ae895b068e24e245fcf3525ca22fa942d2850352156a9dec8f712d6037452951f9a3f228629ddca071de227da189c34106254ee64b6850d17054d761a18341128537ee970834325cd37ce6f98dd50c3237ea9adce2905f94cee1a19120a5cb252c06e88d8a5730b841af470d83a61c3253fc13723d926ce4d98a7e976f19343238aae8deb1c6c5db44dd89ba1bd2215c42b25c9443619c910c8f970ce43e550df8c72437a8ecc6a725713ad61228eb49ea301547a842238ae2088a1f3c04707cd003e00d800e837b198c0de47b38d461eca8e3c15526b544ce0a4935c9f8717fc7e1475d866a1d7286ec2bf21b91ed632d87b49fd302a47f450df896647624bfc10712fd003e003800e837b191c0de4b399672471a3d0c6a721bd01a603487a0892b17d42fd848509293fc619891329cff02bc7f84cdf806e39fa1eac0350756114c1ea4cd3830641421c0c37507021a5a132c63504c9310e6698c4307fe0ff466a4cd3a676334c2008cdea76f0a0c10153b585161224310415382a611829d0c34127414ece39382d8a76318241a653af8aee177a9d6c65b1152441c89d828508493e162108f85083d4eae83b8326a75307e40e853a781e2315a9d2c2ff20394e8e306889911354e8615c9086a73f19441a18f1d223e1a7a9cec5610af13ed635383391f6a40729cdc49f08b9415682a8666a353036c8d453998c1a0d829cac6470cce4e543cd5397853a3d529cac74323754e4e304900aa723158c6fc538f8baa42b29c6c1c50b063fba9c5c03b24b94e261e883d7006a11829a6c2932699474e2fd85f50502185a859c60d21652ce659c84d323a52ce647184d7166913362668b3911e213545b446fd80a21bf29c3c03907ad4e1605a81b0a7070b147e84f1b9e3640e280fc1db203d4e0617b82f905061b429bfc29d1bbd4df628689169d0717fc74150998c421af438e47498e92018a77bc1dd1d9f1db475f8db5a58a15ea6d9c5610c4642642fb4d89a64e35b631c8f5c9a330d0c77b40ef9aa6362468c8d6d1b6636d421f80ee8d433b3c350537b8a6204941b3537988ca10da9bbc0dd12ad274615b89d0a48702d492153258ace4c9c3028e83218a00cc1229324a6eb16dc38c5373807231c41eb422f80ba08bc68d53719fa23a12074c00b01d13f060458fc0a6df0074010915d1e720f5a9b6c96911ea0374528536b815e01fa9b4c6a721a111d6732847508314d9e1a0834715fd11d623a8436a6cb057c018815ca6c700dc019816099d30ccc11092d5002a33a29b0c603195d4d7e064812e9ce700c4739535d819205e4097535b815e4d66018807aa6af3f441f953558ba6182c08c4a8791fa2a1a878c5fb04be12048784bbd8e362ef29a9c48d1ea9479629291e4a25718048954e4d8c5639329a8c02104520a0408b534f8aea4c9a635cc6718d6081c634534d8c1a05d41f2534b8c060884199825ea33b297c4c783e514c1224615d88909047063c06e8822a29b0cec0ae5061a33a18726ccc6bd22e934964b180dd1495000e001914d09ba2da223fc05b08fe418268fcd991a4a34641168d1e9a8300fc0218d40a6931a3434a83949753127c2324b93972614645d45343a68623da9a3c18502654d166618c47020e30a29a1c6f511e14d0631a863d05ed4cfe71485f6a67b0f8c2d5501d8d4e0ce480e533b9886338299cc65d266f1ad417b53358c1212a2859c56321654c4e02393129c2b385463653338c0e1662998c60b24814cbe1a28efd0f36) (ReplayFast.packedGroup 6 0x1bee3048cae874b00d41d246e58c1201dc12f46df866e0e72192c33306491b36110902d26511b162f9832c8ceb4e2474c45418a5e0c8c7ae452f8c0210bc99385f90ada3e92233d01b253e18e423344f7890e14ba18ec0010bfe0d3496985670f4a0c74992448f8f0245ca233c42f264e49e4280431da64e0f3c113831d27e10fae00093ef249a008a1c1c4f71d6617b426342f9866a40aa0c9c63f018300047be40a39e3e462c8b9409984224cc204bc42f0c02406c2808e59096a04b2024d20702c5011e0bc81490351011617381fc807b02d439a401181723d3a002d06501f900060c98005002200f40238045012e0bfc00087bd0fa61f248d888430092026425e8d6703b61f642ed8d6e813300f4008809705fe00040c987c92362210c17c80471146176c6e44049800a004402480471b22076c3ec85db1b8d000604c8097000200f400882ff01821764431409985f200f4008809705fe1a94340865b0181025e17c80970146064a04bc011007a1a94342865b012e026430b8eb9008e1f7c3ed88431b890be600888390df5001601e80110d4a0012153ce011b7e168470842178d4e0ce476f41b78876111469a401180221bea0b6c51323b103e61038bce81c30c1c1c9401383e60192002c0050026085c0f140df8c0617da008c0110325021e6108c23040e309a008c097010e001400981b70556078c00887b90f7a0a4c0eb8c7c802303e406f81b71112004488880db008e004c00281e3012e021c155803d0d4e0ce40d28dd102ba31ac0b6833f069e0444085884d1d4a48da008c013000a078c04b8087055600f400880e1034a039c0b68047007a069463583390d4e021c002920d18420574153807d221e181491840e1802600140f180110fc203843f181d7184106de07c803d036e1a9c0248047008a085c3018e890c6218ac3168643199e0bf419f837b06f231ac3b385df054e1f7472287de854f01145e381051789085e01e8337000a004c7f68ddc836f03e401e86a7036e085c14dc337051b180c34b4217812e021c023800500260aac0f18d8c836f011c02286310c560be207cc0f901be1fa401e81a5060e1efc6678d8281bf06dc18380df051a085c3ec87dd254e1ef210bc0df036e085c8698005007a004409a80e1010e0a6c03d8609178a3a2214dc603007a0cdc02380451d120984318862b1e4d0a3697a803c836f06dc10bc0df002600147f6803d25e607a20dbc13501f220f49fd8047007a0114008800505e60dfc1a780e119de1f743e087bd0fbe444478940df81be06dc10b8097010e0aac40b88350519085e04b80870556085c419828d852631f210bc801254e204a0dbc097010e0aac06f81b7000a04d403c803d0d4e004c32193c721a208a46048817100220544018649056e1ee406e8c36836f04d400880050026078c07081b7222230820dbc1b703ae443c302850f101505b604b80870556011c022800500261ef40f1816d242231aa0dbc135222204d404b808705560044002816d01c2309a0b6c29310010556145905281f348cc3e680450f6e21da051c03d000a01149a2801101463852060c54110ee20f4023804501e23102051c1a501c100f60db82a71e1e21fc01e8c871ae64454659403d812e223443f8f0d008e011401e8c45012b028c620403d812e223404a887f0cea3c3404381a902aa052409a819310ae0124023803d018232346498c5b1816225414d828d009e05b47b486c50d9a119c64c854b1929030604b888d012a21fc33a8f0d010e06a40aa814910d20a9c0db80491142081c6568c5d097a030416781f30612176444b40c1818205b40248cad000203e41c186df0dca123c770874f07d632dc2f88c09042e3272450c097111a21fc7868857053a31f233ac675012e01144508f0d1b82081c63c4dc1808a31d243fc01310d200140f482a710fe06da446c869054e19d40db80450026370444693c11bd5370688a8675008e0114079cc6b25020424079927e911b3fbc43fc5db061521a688a800110ae01240228869053a31146e08cac90d321a442b48478bfe312a153c013000a211c0238087012e0a9c0f18766828331dc0a08c18908f025c04382af0cea06dc42b8045053a211c185887f18ee333c908487f812a021c0d888490351211e0238097010e0abc88187668ceb38743e4887f0cea49240db87c91c3a1f4c42b867f0bb244543ed829d108e1f7a33ac1b70f9238748d887db0cba19d46f6487f911a21fa16ac33505a938fe19f923c993301240238c9908de324a70ec30b036d37b604b809506ca167404c861710ae1f7c3df860d068a38726f5c045187a041c60f4d99868247fc71a4d7b8cc60c2a6b9c047040e325a653c2b5279921ae19d80770c120982424c33b0c0e312a423c099012e0124022860d0c2e35ca0dbc7cd10ae011c0228011000a06dc0738cef031a21dc71f879b0e860dbc19f82f3107a1ede0788c46836f06dc44446558f6e35ea132c4e9268906de02380450caa09949168fe3036d1956423865510ae2124000886b186636643d5486b8092011c305860d260a21aa424c655194d211e32a8ea69077196c342483989c2064a32ac097010e0abc42b8095008e01141b288490caa176404b80990c2e021c157883b108e183441c8de09077215c04b809506ca021c157834510752126424829d2155)) (q (ReplayFast.packedGroup 6 0x14245bd5377922e143c4e64a3d8fd24d92493c9270a1e28f2532c9350a1229929b7c9290a12292a9b3c9570a122c3299fcb750a12259a596cf1f0522075c59651fb857610ac41c4a7fa3f629fc75b5339853a43da998cbb70ccd4cb602c805504bd2c3e580850b161d0fc63ae83f100454c8e1a08ef892fb2e9c284897ca63b28bc2698a48a6332b342698adaa273198c2f151378a162b52493c9270a0e24b2883d1071675117e89b845e9dab13e40c28ed48b37181489c859a9dcb193477248f18a1a23c2982c29d1e394c060ed8ec0821f037408749b9852626e297fd11d25e721ac01e86e4a5df4ddc46e43f18242333c1f852df83b607644c34d679ace21aa96ecfc11001036607f810101a2036296cc1431e3d2c2619b8b08a5af193c9d14c37803230da40bd0cd102d3a8e3538ea28d9b0ccc36650cd8ad24332685c04f1a1543c687885f6a5a30bfc99c528180da4c8a3a9c6a30ea5225602a8894a4ff17549d64c5580b23152117c28b045d30de0058c368a4311bc2904db9831636e243fd2ff10fd49e630192d0a4db3ed45c54fb78bfe3eda0d7c603035d0876977821c90af44c442b4a3d8a1228f25cec6050b29135e46c84d715b52d765ce8b5ca49b1fa40ae524b877a239a919cb4109a62dc2918c9610a122d9a916c5050a1a25da912ca9f0a1224ea8d1cadd0a0a2b7a5bed1a316f9486e0d2920d019249f2507c347141d484640583269ec302247b04aa18d1a1a3c12c44cf9542133c54e520996fe14344b452079252143c51d49419536143c4a051ff8c96193455551c583061e2a665c63d0c6e43b49ea4b9999962e625c9c12100452a360948a8d0a0218f468e4a8d8252140a470c8e11519172631885c8905b2d2c2838b748a2f2e4c28b882c9cef39dc5be4f6b9ed6259a8b6d30112d128c651893ba95eb2bd44794a4da2da29328c5caa10a162a5a8b7c96d0a1e2d428a3caa10a1a24ea89bc00d00f138461988e10a2532a5c287893aa24f4b745be442183ea10827f8cff104b144567ad855ca2230c1c80e510f993a049c281510789be23ca881cdc10ab143ce28389d6a1b30cec84950d381924a5a866c3c725d142fe06982f6a17300cc01b8162a157159488383a921c54196494850d149941463538e56a097327427e4f7d9efa2dfa807d31b248112ae06688fa830f18cc31d86390c864e0406380fd0136061c807437d8116027c255437386e60df2821c3890ab940b683b933ea05702347c2500f8ad607fc98e50078d1e4eaa7fbcadb099e2b7a5c1cb83099e2dc27a3cf47161d3fc6746825c89a318ec26885949f7709dc1764ed99db22daa210d0b908413ed65b684d711e93e962828b769efb142c5a64edf9dbe0b520f3c021001a079a7b5c50f16953da6004807c9ecb4d043684b9997322e9a7b0c19b0672047c7acd36500fa49f27a9c19b072d073e0e785f89e730ce40b14f27811245ba1adc35906b60282788c25927c20972787c8c309ae2922775c47726e13b8628d8f149dbf3dac7094edb8786117276cc4d711e53ace77a90431e393a9e291843309f93a9635a82fc9d1707e49054e778a162d2a72cc3570141391e19992089c3b242c882803b1d152cb60a2823c82db4f745964155834a1a9c323816d0abe0cfc24481551bd938461a888569c1310d42fa4dff86762b4603b815e95972b442858aca9bfb036c088914c9bdb1a9c0d28dd098b7069443c8c5b23b105b60b685a29bbb37744ae4deb966e141c5964ddd8a122cda6e4c6130c2a028253aca75150629d49b38abe88fb184c879847d1fd529d69e4834114ea2a523ecc7d91fd5371e0c082fc95f70a2c0614823853a208a567c9550a1a2bea4a3c9470a122b3a6e2c08b1fb53706046809d035136fe01a82b09b2304744264a3583ae076451a4d2ba4fe319a694cfe1072d11062b1901e88771104694843f0876349a694cdfd088a34a2220cd2b1c1211046ff4d839992360630c8ca8809301240b04d73826649f26b7d0350abd359e9da91049a6b036c66f4d23a7ee369266fd11d1dd621aa519ca330a1628b2669c28b10d51b9619d86e498173d9412c47c9858a4dc20bec08f013602740c1817d0f92302c22c9296999f060c89b407f816201fa25fc0f11b01000600084be8ebf00043af4cb780024fc264ec00127dd32660008cde992b00047f84c8d80024f6a63cc0011f750fc600083f0892b000424a4c5d8002334a62dc0011f693156000932c88ff000423f4c3780024dba605c00121b12b2600093189147000476d48a18002412a44bc00124951be600086f8912b000496f488d80024b5a10ec0010439222600091c490ff000496c48778002403a296c0010a5921a6000926c90c7000456448578002451a426c0012449210e0008ed88ebb00043ae483d8002348a1a8c00106a11bc600086f090730004788483580023152419c001224d205e0008f38902b000485f481380024332405c0011ea5200e00090508d9f0004367480180023fda3f4c001200d1f8e0008e768fc300047b047df80023d62050c00101411f760008e468047000401147db818240023ecce7d0ba51f4e0c780dd22511f3677b8780826304c428047c98002027493790d88f83000403b911d220a3f9476c81608f7f0db4108828b21811ef627491d88f7315b490d47b78672494239ac2110bed) (ReplayFast.packedGroup 6 0x486c6b941cd8cc61ee4001887f079a0cdc74181cd055a17fc9e3841504b241dc80c43cd879a21fe15681cd0bfe3a0c20a86431f8e330a1e6c7b916e63ed474181cd078a0f3415685ff278e10543dc856725a60e047b0887f276a0f3440a8c9d02462e8a43fc331069e4104113887ea76b40642a781f783ee4f02276ce9111f6058a0e6c1cd0f72198c74182ad2872330a0e6c381055a198c0e685e30cbe0cdc74187b909da17fc3218fc704c200d47e682e3203107367418e91070223ec8ae85670bfe190c89c865f1f6a0ce48be8697071e058c83a803501160f4c9e483ad03993ed674787b98cc61ee474182ad1f6a175c59c4fb58d4e198c2f183910a26476c5fb8fb48f7317fc3218e89276a3a0c15687b9082a330a3dcc5ff0c8641449e68331276a1a9c2b382ad0702198c2f1865f28361ee42db8d8d1fba410c289935522dd4ed63538e83055a0e0433193cd06620e141c393b51c5f105471753b5855a178c32f93b4a79b17fc3218e608cc30f341e2875c87030e048c594430cc2198ca19502781320c426fec2112481195650c8a151e5e281a1c8c413082a155a1c0d43f0cc20cec8499443287a198c15693cd07021aa400a864d0676424c33387910e5a0e445c18ff71e2637f477843819d061984a1f82ad279a193419d90930cce510c3c88ebf0c0e50f432186630d520e441c0902722990e06a1c904520320e341c0865487230e441c78d8ca887198430386430cc63a241819442a87f198c3309433287a193433387911d7e41c44e6864d0cce1e4475f90710a162762a19c5ff0c864144a19543da87e198c1818661287a510e00a9442a86750cc156543f8bfe19843219051149942460f98b8c8cc344a433092070c9a0ad433387911d7e3a3c35390910a1e43fc84a89cca123198474786a70c9a199c3c88ebf0c8650fc19b909093f727ec287891e8cc30ab43318e83288a0f1c2b3943d0f1a4b4c3219449085e44ac993821f0046327428180d5196e16b433054498cc63a0ca1e83030bfe159ca23944386be510a098c42f22564ca48e98487013a04c2a23c333044243c2a22ce83287a49e41af86630606510e5818cb8a4f349e4a20c035269544e689c82ac9b7b369c6de82071ba950fe494891720e224eaa1ec2ad0cc650ce18193cd286550ee217912b23a62a1c23d802ea873105427154378606330a288c06b00e237242884dc79b8e43e2a1ad1d9082e122a9dac5ff055a13a49da90190b6e1ee28bbd07722ed403e2b382ad0bfe1054154901920ee40b40fb900ea8670aa46c654318a1e252aa17c83508c950b643b8cb6a857021404882af211d4bae02c8055010a024497554298de2485c400855e83eb4dac0fa855e9927324c1038cac8fb315b43ec49c1853a2702a13c429014150963d885e2846f0a4c11b5423878e166aa10d36322c1507e4ec850b139950761f08dd08993132411e49c185262702a0dd3b50bc950662eb93b4a7b71f742af53d58c7217d2460c8c11d054d6618493d4a64317fc10093cd13d9494e14e8293135148b6149905492fb48b44be52178de2118270dc68d2642485c70d51dd879e16627c2cc9b0846057a739d1dd1f0938262fb85f90ae610da379d3591ce6023437946cba7b60ca2288d3ab00b203047048022895f198c8ed84d71656494c93682190c1a12ba031c0630a221b2aa0bc5630b4d505624391d2a82718348b95411922e14244eb540f8626362471a540d882e105474c540b8a1e2b527d2cfa516fd362610881111b1150261e38022895f12bc8b954078c1a45b2a02c5132807182c8c64c6f98de04246245401a3ca02829d9c56d209e153c2e54183864e0d94193818306594e6e35487e902bd4d4604f8204a5cb15b42a785bf0bed48be9178c389c5f104c2af45e78aea179a70dc3b9004533762b692e51bc617ea5ddc35f1c35179e06085e700b24eaa5dad0a3193a13fa1e1c3c30c0210b49cd4b57824a12cc21a850295d3027c66e4ac38ae64d445d24a878116023430b45e7818217bc2f3809117691c6e38d8ae891fb194c34e93b30f511c6e543834711fa2b0a28ac5150e3525ae5bc850912d52c6e00f8bba96072c6c437c86f06860d1453b42818c023f1414085f4892338bc2484a9996ae2a641a28b02a27b1a8c3424e1b9196149c4338e1a9e4b16dc2fb4bb19e4a2ec2740c09d23a52ef611493c0977710d49714bb58ae64eac7408616974b10b47e24ba3a27a13fa28bc39124f9145628b8bb50a2a2e8a38dc51717751bd638d8bbd0dea14545d253ff8c0609829fec60127814fee2f293d4a7f310b47cf53d589da4f529f8c08906cd4fbe2af855b017211e425448b3868e22ca675c4f319d5115622a8cf48283050461c48b183e622c2877d0ef23a54f7667a8cd9080233c25a1c01f07ad05f60c5817c830f15940c34b3180da12b2248cb3109222d0a917d22f18ad4f6e35a82f2a7ab239470753cd83fa4dd4920483b8d4a20ea648cc9307fa32429e4ce83107a3e7a9e0d31b0bed4ed673e85b50c51486605a921885030a0411453ada756399c98d85731d014eae2fb85f900b603029d1c56d19c639f42fe4f039e0641341cc5019992e4064643525d8b1e49729c4c4790ab53f7605c8fdca15f17548574fd78e02083a63bc39d072e40f413c8fd6914b31dc4528c729eef3ddc333538192da))) (q (q (ReplayFast.packedGroup 6 0x1e6c0e9874327e102a609d8ea702761b0c11580a90f224cc2054d33103721e6c3a180a914ee49b4554416b87764e72054c72d1d7e06e47278945126e250c3f3836f06da168c1b08f991dea02a4147816b0c1e075437e41b99c9e2a1209dc6c30456393c40d86eb0cce1e443c7879b0e5a3904391874311b6247c32a89a91c6a0c4c1a09227057205941b7836d008206e413580a90dfa04ec49a860f186526a6508850912411956217940f143247548358654923f28ac50393bb14624ce40888d6c91b7393c37586670f1e390440d89f7140a27d41a18f1506c2144c305918d123d1b0e727881b2712199c3c8878f0f363afc3968e410e461d0c36192ad11b629fc65389a906de050c48ed1cf123926a64e189a9253615b499c4a7f934e244c4ce8a7f13351b0e72793890cce1e6c3a187910e5a206c361941b146250cca008313068204ec1b754339c9e251435d8910a8371cb450f940f280326149958a188d8727dc50289f51b2a260a089c1130d854fc69a58ebb00ea20ca9f4c07507ad4f3661994050d6528c65188a2aa793089c42b53898c8e19349c486eaa78f4ab4532491f923e14245004e4fa54e393a9dac609212e3a24318862d208d393e7278a54862f04441088316a7134ab44d34e69815a39a289cc07507964312835c60b2629119e21793290d9a18e4233504784423ffc9f1904706a1393e7278efd0f223afc8a3930120c9393e40d860120d63a2431686a7066e393c5918efd0f223afc912930126dd41ae40d906b0ada44e49c49339141a4ab44d651398c024da43179139164744ac80d860b16454ce677e87910e5a34dc188860b0422413a835cefd0f22206c3968ebf267241ac9c493a921064ab409f8ef113594ea652886ed14194e264fe92ad133d4ce630093690c5a50ec89cd13926dd41ae835857727124ab499c538992661bb4490506b922641ac48f53399226244407a8a668307088491a861503054cce0e984b0a4db1e443cd8ebf0e5a1d0c53f525585763aea8dbc211236d3aee7ff8ebb0185492e30592b4a46715b444451db8c1a4e428e7ca67056a46ec749c2071d25381670288ac8b4b226c25c85a4a357492c471516f9486143c4995139a55a5042887d1cf1db24ab47874541801215023e0c33b0f8143ce2ff90f28f7315c43dc4ba58ae62e92821c6a720850c76321831ca1e3180c8784541811e443a0bec68d02f90fae85183ea88cf150423350f3813e4fa2646c08d191922fe09a88be912b02c444a4fbb9f760bf2877c3cd04a24142852c3072511405e2ef8cc69d4f076c5334ea5a1e6481a601d0ef180607345c44c03a02e4a9c60181cd1ced364630180c326961f2c02a80711b220d449f1863b018204848104c03a02e4a9c8528c03039a180c8f387cb0c5e3a94151882d10f23a9ca004ea59d4a479a897d32927c610da879c1cd254e3daa852d0a521df4a9c80b50a5839a3daa80bd01714a9412e04593f10731405e80b8a4c9b23088436692ed1c8e12046c850179806481c0e68879034a191c19b860323ce18b4752828b20aa414c305860d091217dc528848b04824a740af818510993a963318ded067e168c5f28513286a1792601cea51e8e300a752cc03202e41ac752501793163bf40ec8797201f1c147854c03839a300c5c44ff78c4a1e0475f90fe9807300c0e689db1ed63bf43c88ebf105a4aec5709143149d3da630690a4980707341c08c03039a3da47a3cf4713c13da65378abb1dca27c27a3d2ad14a9394e1de8b40980707343238c031e8e3da483581d91ca6189c0d283391dfa1e3c39186a70cc627f418388c3072e0cfc8438a489ef30a4c11e4f699dfa1e4475f8aa320e2293a7a3c9db1d4b4a9c4c54c039ed6206e9539206900f07640ed898a870339dc9538a4c85f346ac51c41cd87020be46f58607278e0734601923323963bf43cd8743260a4c621c0c2f90aca37ac9998607278e0e0432f8643057651047e64805903620141a188069bd70be40e686630bfe4f1c154830b180647348e582971951300e0e6866305f217fc18593c716af13a46614403a1e627321a6c83d20950be67b481cd069a0cec33182f90d52424a1a6ce8305f2073420181bd0cce1e6c3a1834d17063d1c92a8d951fed0d3633182f9039a17fc3548f690c860d32595c03d1b99273e15d8ea5065112be9c4855e85f3198c7b481cd05f2273c25781af04222cac26b91db18063c3a4e7c2f90cc63da40e68015037a2cac8ed926d239e0a5c306905485f307343318f6905f2273c86c855316ad273e7418403839a0e04807913885f30be43318f691d060ab40e68403139e10545abc30b1985273e74888fb1bd5100e1c081cd1ed23a0c331856705f217fc807915d1d2213a45de88fb0116027c83a84a91b9a157a17cc1cd1ed23a0c1c0801516ae06340d19075201e19ac3cd87430f2e1d441dd8e9111f60be48019201202e3c7c5fb8403139d2d5e2ff86431ed20cd434b8015039a159c7418381201e3a445ab88fb21de44bc6e64deb9d220cec2b385ff02c60574038903307a618a48e983ad013a121c7bc44038a0e37ac2018b6696af2d5c90f8e129f6b0c2c7074729813e1ca27b4c1cd1cf645bca0393389ec3324c6404f5983f20bf26b9cf69079921fe0d283391eb1038e06580e28f730af49d444c5898a3cdc17943cd834a) (ReplayFast.packedGroup 6 0xfc424f8ba91216430c1e583a7085e48147848912923f02a40348223122a0ceca15807702aa15dc48f85530aa2151c72e83a70fd644144858f0920363dfc1e584291227244c024491f80ee0f0e19d92048447088c1e143f18cc615dc2f28e0e8787198c03494368447055403490970cc60aa405485770786088c0f28309198e068c0ce83090bbe15b46e4904f03fa36321e1c663236a0552111c66309d2198c034830902aa02a4111868f0aba062466383350612180420a8ba906be05644a142238cc601a418481550c0202a46638415044601cc5d44223923e055405480690786425c1548601281a10545d484a108ba10a449b8939051e26741f88ccf044602824cec57703ca198c03483091fb200744a2d04d1b1924e63318069061202a41af893902ba41144a1ccef119632e249cc0690cc615dc0aa80a90aba1a2c0f28309055218047ec8e7521fa4b946c649378a8a4c2c3d2491f8aee198c0348309202d247610f86e4911b372498b467582420cb2267c42f0c0219d2208d4150be90c16216802282ab01a405486630aee055448a81d3111a0c1452b8a67099d0c1603b8305123a10bc86284111215247648a83a700ee0cec9028f0902c2012408e93851771245603b833b0c024bcc372886b223a057c10d821f1f960324157846121ce1192208c4110826383a489c22117722e943678856911b17949ac486d82424eaa0aac155111a21b246dcc611619223603480a909ee3d1c437813a89ef0cd448e863909ed21b67d592ad22fd20d67ab83ea8943128476341cf8c02027c21481cf0d631804214847b08b90a8e358839684973a147c88483091505562678a57100e299a04bc163019223ea034c0a90496025c03481550cc615dc19c884103360c1c9fd87d50546213441a842912151f563048077218221ac10f821b03d20f2ca1745f38fd6326204bc0a9049601a488e80db02aa198c2bb80970faa295a2b9d0c110d607047f74377882a105c8824097a23a01dc93e80c911f60c1c9fd9105198e105c661406982aa02a412583390cc615dc300809700d20c1c42093fb10da18b42b9857506ee1d741e585f290db198c18381a1033607943009219122a1fe438c85df251101a604b857704961804054866300d218b42b6891f06e6405a034c24b0c0201a47d8909a8dd7045c8278227004501a604b866302aa092c30080a9067215dc18393fb0dd6331c2ef87f900da3a74034914f02c51fe66e489148dd73d041a98392812f055412580a905b61bac0cd8097122615b43fc46eb85b6092c30080a910da0b6c0aa824b01520ce4331830711b6223463b8393264e3d0482e86ea923f0ce431d91ef0aea15cc564875d1c9217ce2ba85730c7618049ef8ac90be6118a48ec42f23852456300904f0bea0894a1344f7885e44ac94f8a8d09ed244e31c8601085e406c7ae814b1fa6118204bc0a90342066c0aa824b111a1804217912b264e0a046e4800110c6002c8e980970a0243a486148db849618040aa80a911b621b64368e9a91b70d9c446842f264e3fe428048958c0210bc89588951b92474a436c1550ada02a412587f90c7210bc7ae886d02461bac03980c0911b2234506910926723f3a44ac42f023e14023fcc7f9111b4ab47d547f9a2124ea47e746eb9b9a49f406488fb218a04ca0aac0a90496198c0aa80770c121a9c74d81a524fa486c72e8879276a1bac0c28367026622346f646eba03647c4888415581521bac26587f9255a05544f047f98996055452a46eb8dd619ac3c88ef701521a9c12583390cc615dc3d289130ff2144c46d89148ff31a9c19c87a50916127c2f2830717f91bae37586650f2e1af405486a704960ce433187a50ff2144c4898915067e225248ac631067234746f6923d1e9a14c2489c6a7067206941838c7691b70cfc2d189e0912b168c52a436783160d9c13f8287209d1fe605486a70496180474d81a50672122c3d08489093e126c829861b0516182c6f6904f0bea3174938815e8497300c0e9824b0ff212c452b47f98cd61e4475f8c0303a61fe43b68db48ff32934125c0a90aee05ac601866304951fae01087f88fcf478c1a8424b834a0ce418392050496085a3d1cb4911cd1bf675b91a9246d1b0e0e9833f0cab36cc2bd428fa7921d72135d04502060b0c91d425384a648120dcc87f1ae604ca0b5c1e5180504ee76694050f4502a6727881b015204ec0b592ad0372299c0e981d513c106e640d8e4f015204ec0b5864d1c9e199c956879b0e86206c5338ca703a607540dc8143217626da0eac3330442030c9a58ba500aa01d4419885715d222520dcd2ad0c9a199c3cd87430f1e1c8c48e891482d71934333879b0e861e3c72081b903aa28ac0b5899908ce29920b5c6670f2e1af43c8876d0c0245cc9e38e370c1610bc244912b02d611720eac64d0cce1e6c3a1878f1c8218040ea8221143e46ec1a2828b1b664a9406141d58c9a199c3cd87430f1e39042848a1f0d6646ec6198513052e182c8c6898e8373248c49a91bb18663cbc14b860b126648d4488413b8152206c4fe92ad027606e44d384670a122ad20dcc81b1c9e02a44fe92ad027606e477e87910f363afc3a1899f03aa12c40a181d315f60dc20eac2c9059a0acc0e98eba837326742338509151104ee72792ad103624e448989430fd6088477e84b1174a)) (q (ReplayFast.packedGroup 6 0x76c4cb446fa08217b407b856d0cbe089c15d8eab069e0cc4044808d08de1a2c31f83b9076e38f456481a11cea058a237d0411d560d3c27d8f5b08dd13ee0468331024244340d0905d0172058c63888fb26f111be0468089025e007c21b87a11f2d10fe32181e5277a11ba07bc56d0cbe410415d92b71d560d3c64c92bb025610fc21785f101ee13ec824863f03ca3a949de80e508df2fa43ba91a713dd10fe32f8eab025604a421f90d72576167c317856d256e0d3c1988c99061a0b3c07280051e5e1f7c34686a7071a0e3c7f584e70006182c2e2846f277a4d748a9930c88df35946b18d471abe355c6a08d6108de3fa23efc6970f4a17fc0f28ea51d0d10fe75581290cbe0aec2b692bb2082089497d92b7069e0cc464c84fd209218fc348868b03ca3fac94e80e510020e6482e87df08c23a949de8be917de2fc460089ef087e46fa400c0e50d22218c40084611d4a49e69de8bc48faf3d043eb49ef94da27ba937c66328460732401c18b10051a1e32d8686a2b30f3c741514f8c0a21dc8ac875ca08f182c1b04c05980a3ada466c5670f1a190c19984670442400499493f910ae20cc9649021208e23340c18e3d246511e60d286a31d4647649f7847924de3d2c6e88351024a02cc93e50078d0a1a1c80348a98cb6453a425c6070ace00541108e83288e4c9c93c42d98ca60b644258eb085f70ad40f982fb20e110962b285d50cb6438c212809f050a3a14454529fa53e450a983c33125bd4ba60e98c02a5630a4c0f992b120e14b96321900aa5c71af48b952df857645dc4e752d18fd644ba952c1db1b3d4a7e7a9871c891f3bdc2474ff7a45a3fdc8c1525b8cbe159486692e9079e438c92d913a8e8b076c8a887111d421d1487f862707d94a6e30192b503fa1f62944c29d1f152e765ce81cca4574fd44544fb9a3823ee24dec29d13793d6631e86351eb131361ff8c2f020e31324dec2931379484e26a8c86a41f28e477a8ad2a07f390c7fa903f086d3eee9098a1a8e8f07840ef80228d930c0432e830a8b9318cc31d8fbb241d0cbe419832e8b7f02bc74642ed850a0bb42df85b705c617221dfc3fb077d160e2c183a6877f1b243a3874b073e3bbc1df859d275d489e34684649c474b7c51381d7137937463528dd09c4317549514cbf93b6075c52743d788c2117403983d69767015402d846089e732fc66284f318bd2ec65d981f315652e665d88b99174138667108e190d32388a90dd36302cd04c63008131287540b6810863b2651367e14e8eb29a331eb468c4c939f3e43cc6f14c818792159c5f6860523a61ac431447b18c0a1ec2622c33918371a9c80847c98f923a122d4c5630b5108fe11f81e483ef41dc0fb902c95372d8c54d834516092ec65cc8bb0916f0a4c14e88b6972b31145ca8207192612f46204b95990212f461f497f972a306c4bf810b1879306e60d8c1e921b0a7446fc293136d234e48688d3068a237a622cd9f097a3112637cc6f199903ce0799018a21f086c12f424d849a0aa2775d3711dd6443a4dcc29d137148661489080a3c70aa47e580b923c548567e08e6a9e8b027c7a248b1916222aa881cfa107ea4a348814c49999a30ac0838c48a3e330e467a810718ad478e04f9334a39f07f41f08256968700245a151b58c1a028a5e0c3b9086d15262a48bc09b3f324c6cf513d8cba44f28d4c47b0c2d2cc631a8b308da7121c369519ba6ba18349b6514f8baa1a0a887c4830ab943f61439240a1d3132c62d8002807b097c01e82609e6b41dc08d8326902f05bc01181e1102d15ae303856b03be166249bcf35126d42fe85f863ea13710bc7db506b8cba1a8c341504da4c24a34765845ca02f18142b3943a9ff317fc8284fefa1d614d444d4fd98ace4f02482c42f25c504ee09d8a31264e0cfc2a789049fa7182c7b2c56722553d4e35e91829e8f236c14b8faa9e5f0aec99b83289e4b15b42a78f249db70f1c1e788389d9b47d49d64ebb8c0610d420888349d4f0eec8624e9b83b607644c44e5d8dca21ac1dd82751f964412727c4892335392658b934d1625389e0ed89949b6b4df44ec4db383b607644c74d738c1648e26b6c5b12455333e32e86411eca0bca45ac1d903b622d264cc2bb069e4b4475544eb8d1a1a541ce44918a4e1bd4253849111ca13ac7134c7788521172630c601011a10a424d802e98bb0f2c03990c48ae72b0c19c8601085e002c0398281218a118431c85731cde406a5fec33906ae3d4a5a4c65d0c822cc631c863d255d2bee2168fe4956b12348cd4a8d85763ffa0e7d0c5039e2cc474c4a7f9ca62d42518d01b22564c9c7ae8f27030a000250cc601203610bc2084a07885e3a64862828100164c7a4fbcdc90b9527d68628eb5264d26a66e4904e934f18241268ea4933b087c41a494380ea0f2c9f64939877a2c0249bc363268116963bb87a70b49247e90a84270141244e1a784048fab01649df47af885a3b6a371c0c1225515ce1eb93872359088e75f872d0df9055603486010152198c2bb815504460cec03b942b122a1b8c24f85e5260e398c88e815f2172032406093cf0ae51b8e48a833b28561804882890b07e210a421683a7018201dc19d86011efe48140ce87e923ea1f521f8c0730f5d088e1118577221d088e0aa80690c0202a4331857704460cec03b942b122a247c3718e5b0612) (q (ReplayFast.packedGroup 6 0x4334463920922420cfc6fd906505760ca4431812b102e36d2463c6050cba19044538bed0aca0f3c76d863f196e27b486f48018c820c7474786050d2e4ee407592e10cba175433c867b2412448419f8dfb0576401c202431da0ca0c7414e8800863b0c746da833325ce200446387431e3a4ee2463c8c703b6449c7478f970f123f4c30e48c7863a36d419992e710023acc9dc431d863a48244318800911b0a44383820e90cf075c148888c90c7075c1488867224e218c446c7830e06083a433d34d2771218e7478f971fa645ca400c31d25c20cdc198880125ce0adc6da92091d1e3e5c87f871d0ec20f9480b9126863b0c749708337066220049dc92e71b6a210c893938f1702217e0eb8f2c90874b9c6da8e8f1f2e077477a871d0ec2429c2bd83bb0ac2281a18ec6951f2e3a3c18e8db50666419497388431f624ee442f92a5224d217e32f86930d2a1594453827d1db61e340ef8cb690871a5418e8db506660da45c08e8f1f2e10bc7f5860b277237ec1b0431da0ca0c74893884312ca3bdc39e8781235d0c761158369067a1a3c18e4843a0ca075c115836903ca03940d692f711e10c7632f8e8f063a3e5a400c33920c91fe67d58b7d11b645fc7e78f9522111f7e32d84e88faf196c340466f91c6257406e8a2e80070cec001911d15a203243eb40cf92161f8427e4003819e1f5c33786430ace032c2e6833b0f4a1b243ef91051f86152433683770006330a3efc643019e159c3eb80cb0b9a1fe4364858f198d1f5e3eb85670f1a4b4c3a3891d00451f5e1e38afa819f19bc3ef833b0cde190c3d285cd019e1aa2337d2d30c860cec3d285cd00ee181c73181af2186086c3f440cf867601dc0b092d30c861e9400a85670b9a499c9e587d7019e035c09180d50c7e19c432e866f268a13345dd47f98b9a4bca3efc5cd0c0e007c00683c7228a06c404d80e70f811f5e2e6874725e5173632180770676181c2b387a525a61f5c95185cd240a0e240d0819b2182086c0508429218646a431447d78ace1e34969833b0fae447456880c90fbe1b94741821f28111f7e969858f15f61d1a3ebc6070c860e240d0819b10d643042c7821b1fca228c88245cd97da4b4c2b380770676181c32190cd254648141c481a103364304322888d07ce17323dfc01511991dd68fa8ff0898f0c94263470d83a61d0c69a46f98df2036c75b87171d7e3b9c39e87bf1f311be603b833b223a05840c688c68deb0d0c03b86f50e7a3afc3968eb7183a48da37ad1ed1e3a06341458ad110d6044438646cba0e2075c38e87131ef119863218ff888f34fbc23c904b0951094e12981e48c8b3ec46e445c58b1e0f42293c6a30aad14562db828520e5137642f8a3888ff2e5480c446f89f2495a21fc4e10f66127c739434f8c9245a476b41819b5a37841198d2c825f068405040f7887e410411380f7256e11bc32185670bfe11fc31a812f1432300c0f180370302104427e4181a57641042f893691932000c2738cf7233630d2097c46f0bfe159c07b8c99025e0604a1282ac830304bc820822701ee11bc19885ff0c861a5c9b4852705763cd411292b71d56326479581e3006e00ec1a784631f86489c0c085f10bc6105c421897f0006219c6b2919b1c5504be820822701ee10fc2378567066217fc321869705763cd495b8eab18063fd41a7812f207e3a021a7c34f06620aec2cf838f0d9511fe19882bb1e6a0d3c983891288df10fc19880f7256e0d3c64c85df03ca300c300846f17f236ac9b492df0c6a18cc3228a190cce149c3c88db70eda145481c8b9888df10fc95b81e51806180464c80f70bbe2f949b489910bbe13742738cf4887f03dc95b8c99087e190c2ef81e509f62fe221fc3312082089c15d80f71e6a4bec95b834f193210fc983863308de1a5c9b48fc7071e2e0495d85270dea11fc2cf82ad0b3219842f1459fa172078a248d159229d11fe2ef81e51bde372c1038db688df03dc95b8c990bfe07942ef84fb191110fe1a7833105761b2a07bd041044a0aec97d92b71d560d3c1988c99087e11bc07b86910d16190c7f587d703ca184c6e48c0308fe0e64886880088ff417405c846081ef4adc32f856d08de10fc07b9041044e0aec97d8eab069e0cc431f80d708fe07946018601262a1e949b48527139e1ad479785b7071e12440978089005e254c2cf83cb08c6419c917886719f1167e01183af1c35124698a860101ae04742488dc9004601b4255cc7102c512468d680730956118a23fd2b70cbe0d3c19886291f6e16dc4e7446f993203dc21f856d0cbe0aec755846f0d1a1a2c353863f08fe12ac072814f08c62d6a23fc46f0d4e326407b897b1d560aec2b6865f0d1618fc06b843f0d1a3fac35380f72082089c97d8331193204746e481a102c601b403380b300463f441d784e708321242237c331069e3aac95b87d7087e03dc2b6865f05763264237818126be38f417e863f0d224ef47f585b717e911be1a792b701ee4104112846f1bda069415580b9222911be198834f1d564adc3eb843f0ada0aec97d846f0c024c543fc910d00da1be4230446f81ee2dca21fc0f72082089415d92fb256e3aac1a78331193217b42f8846f0556167c34b87d70732190c050913308fe07944468c03087e37b45b9459f9d560aec2b6865f0d1618fc06b83b901ee12da27dc9ef14da) (ReplayFast.packedGroup 6 0x131c3c88ebf062a244c52692e91de90c565b9812b257601a48c58e77039a04560e98a671499019609584cd022a2dcc13081151226019408a84c7062a1e42263d16b0cce19ac32587a30a162da21c0c1610422320a18acebf22d6293477a81d3039a0e02130c1250442131a08ac065062a133458a914b04c2045218ac31500ca133408a812b00ee14fc33681d30962295c3358e510a7519b608a866d254e287a336c12b10d60a2c138453f8256236c8bf84b110c609c218ac065099a045418a815502562c5455386f9229613dc095431580ca133408a8315162a14fc57786c714a514fe5c78b1502560cec37a8a52862b0194266853f062a04ac08a88db144a12c40e9886b05162c5c35490f71cb6182c316912a8a7f045415d82210a7d168e953917e8a7f04ac19d86e5065a074c09284b122fd0c5603284cd022a0c549538a0c862b0c54266453b9d4e15fa18ac12b062a2e0c29d8a68862b0cec77e8f0506861e443cd818d0e5a1d0c568836d0516044418a90c08a770adc3358c0717361c343cd41158256000c5888b7d022a2a8c27b8ae10b46293a08ac12b00062e1c5888b7d0a7621ac145853d0cd604543cd833f0e860b5466f8ae101b6301c527453d95ea2e1a29dc12b00062c44304833b0cda20f2138c2710a7e14ec422427184e214f47aa483d83d20a7485c83f1031a12247aa466d8256000c3368b7c8d8f45ac8a5812b0676049436382d515a2036c19f818d06de1cf475f81db05991be65728a530b470d0437c44cd80ca277c0958fab283e13dc4d689b713c20d0c266851328060d82266c06513be04ac7d5941f09ee26b44db83430b4506563d3818d0445019603289b7032a262c095941f09ee26b426681d3100e276c302827d13ba4cec4f044cd8256507c27b89ad1b3e27820e7d34f038213dc2a781cf186e363433f84cd203119e6320912b0c0210bc32e90c508c20fbc8d4920b04fa17647d34671824612d47ae4065832a04ac03291f70c12000c19d89150fd60e9c338802326c60fc485c811f016e06c2338c12b00ca2454336c1c1269d15ae0ed928884c304ac14e8077122a10bc86281d312160eec727416f8af615e40e98e5c80cb04ac6cb88cd1cee181c2b5918b02de229c7be81f300ca0054463416f8ad6462c4668e7702de04ac86c8d9723ee190433c883d102a098400683ad075e0eac1a6866d0cb619c46dc8503208a08046bf483d907a04aa33ccd970ad6462c0958679107b3d5c28988f08cf315ac4668e7702de04ac86c91f7102a19e4130c26107a519e631b863d0c820eac8e18a168ad7233473b816f025643648fb8015122615ac31e863b057e0984011883d0cf2293241ec16f0256181c4538eba8cf347dc0b780230256436441e88150752140c8ad84a7022219e40e987c504223e7a33cc6070b2a19ec33c857c84c3181c19d807103c209822b5c6410cba05bc86c8607067624740918953285a01c4130ce8304be098401c8b2a82df15ac0b785db22b9254e0ef81e12859247632e833b0c8224740ef93630ace32da48ec6410cba24747418fcd0bb60ab248ec33b0b9e3a0a466c8cd1b2e04ac19d8a4d03b62c3c6cf8913024a0aec110832c922744dc56f48cd9b2e462c4668a4c91e3187c58748cd83b64a2458748c7868e0d1456046558c060cec130825b00e226720cacfab11b644240ca8655067e0d145468fce90c7074c6694655a21204ac5b9800316fa01dc304934b04422ee40e9828b06da1cf439d876d1c8219520cac64102563eac19d8b730c121a5c884807711b6468c1a181950a0a0a7477c91210e822ddc35e861d0c16245443192b4832b236c7d591a302562dcc88483430c820cec304869700ee245414e912110c62dfc925819490c70cec10d8f8520b6375433d8de4832b3eac46d812b16e644248d1834300062df419d80770c12097c86081d31dc62dfc2b691f5051604ac5b9800316fa3f2c88283bb03290fae03983cf08c504ae095860b27723a3c7cb860d24724822095c12b07d6449c0548b8127723e5c8a38e8f0c021b8497384671b6a3af49708c330f5a1d0c9dc812b2656451a370c653068e231a1f5c12b228e4ee43298f971d1e190c30286e107d62e0435290d125ce0d1c43188c78d3a1e9c39683111b123bc2431ce8f1fa63e5a1f5ce8f1f2e3f4c74793b90256451c463834725ce218c7cb912d0a2638e49928567264e089c1e783ea918f04ac8a393b90ca63a3c7cb88631d62501434e48638256451c3d4879324391b869dc812b228e3a3c7cb92e1068a1b845c090471ec91b8637092e090870a5c7c546e18256451c83293b9068a3a3c30292892242074c13e9208863b4c942b39327043e1b841e78c9c825704ac42188c7224d04ae0958b8110c60c7489348638cbe04ac5c08e8f1f2e190c30292f117da15949dc886305160a4c6da878d23f632dc2b581df03f205bca1c88e52031231e7478f970ace04c2431ce8f1f2e43dc305842f1fd5210e0958b81063b4a9c832412b863a42b409593b91f2e4b8414e91271d1e41940ed8d9f25ce119c400c1e50552369218ec641063a3a3c400867b0f492006400812b224e218c64c884320c9218e6da82930256449c0ec82a903ca366a400cf971d1e119c74793b90df64b84095912725ce4a94832412b9f2e0c747478605277203ac97092f11002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a1e9c4a31d8d0e062b285931fe649fa1a0c33b00ee0e0437243138c923ddc2d342fb80e20972165d22919910ae630388a704fa49fc01d8f3e84c70d14885423981e20bea109c40d1d9507ae15481e50472084c14981ea842708e4131821303ca0aa42588987053a07aa11cce23053a08e214ac1d9131909b645e81d71191098e4de823985520c2c65442139382079427d82a903d70c2c6cd41cf911243b20b8c6950d1a34a42754165a1222aa2095c459266a40d208fc03b03d60f4c2c7841e819f102c73e408388ee3bea032d07d0be500ae222851f005500fe08f8601039e033c032822b025600fc27b88db22120d14329808316fa3d1c08a836d22163e9439e860b0ada1c3c8db85f68107073c095811f00ca08ac01f84f72212194c06788db068a42343548f47022a4f2c8858fa50c1648aa01fc11f039e033c032803f010605941eb8b171712503c7b287310c164b8a0b2c2cb010700fc0e780cf00ca236c88491a316fa0d04329829125160264885403f819e073c1678065045604ac09a85770472236c88491a30682194c15c83eb06220c4c028821302ca45fc3fc8ec303ba09b414a87171d5a408c13185370e4611cc278803f02e24e8404143eb819e236c0e780650e5a1cf499543d7885e18041a386e10c1646342fc851304223ac478c8310847308e4165c1cf023e033c0328ac115ce4cac88f93cc8473073c08f80cf00ca08e458b829706821caca074239839e047c370860b0c1a463491c82390a26187a0e7c1cf13fa073c095811f00ca3f3c27b8a77059647ac1a18aa88597073c0678a8482a710bc300912b143210448e9862f0a0211ec0a987a48473033c58941cf819e01940e788db221208e4165914a8473019411580cf055208e48d188db0522047c0958641248a45fc0eb83d703ca366c33d880087af01948bf81d70256047c3209245066a31ec06788db052208ac2b393cb07ae19ec8668fc31f6e0ab4819803b1fea4814375828f031a182c19f84d904d90f5e2b38fe300ca45fc0eb80cf11b60a441158d9b1c863fd425b43158522219c30e4239819e236c032834323d645fa0e7c0cf023e10bc3008065039e08e458b8a5503ae3bd4433871d22e61c4c30592591c6108e60e7812b023e019411584f71586033c11c83151622076472492390ada182c993918304221e043879150862b19c421786011b2a0d0c3a0919f0d7a12248b98e9707ae182c1e592390bce44aa11cc12b023e019411584f7158647dc300842f07d620e47cf854f04223d9430590f30ace1334067829322a618743c087890e1e1d0c11c8d9500ba19e458a41cf823e10bc0958065045613dc06782a915ce0c545708f650ace3204305828122a6073c572431580ca033c095811f09ee2b049a683152472182c2478a0c89b3189488542cb859645fa263c1d71ba50c56095811f1f4a13dc57142cb83ae0a4409d86670c4a08d678090fe8277075c446879a823f019408f81d71499047e5268065019e2c3c1488b730256047c8c5813b12263acc6cb413b866a0aec09282d5065a0cfc1089218823f01940678b0f05222dcc095907105963e3c38e8913067e1c4c19a8125046a0caa08ac657068a183488540cf819e047c032822b027601a48c58e77022a37aa09dc0cf00ca047c33180f7098e244c3c88ebf22862932067c13b023e0c5406780650a7635cc8a9413b823e033c18a812b00ca13dc3318bed0276295426c866b0f223afc0eb8a7889c70e3c0ae413b8276138c06745178c16460a271c065045604ac27b84cd885e324a09dc12b0672033c80883150aca2fb43028643099a197c8fb8065045613dc08f86630b320f3c76d8cb709c623940fc813b071a4062266c0cf062a047c33192390c162edc28b8bed11ca19943c88ebf0a7e1334554453f80ca41c429f4517819e0c5491c860b023e01a45518517171114fe09584f714aa14fc50645178256033c27b86e115c10c5628b812b019e019411584f7023e15cc8a991f70c1619c418a86e28ae7145c08f8b8900ca4a9c0ec8f4314a114ee5c492a714a9145e0678fd3023e01948c187830f26133476b8b8c899b047c8a98064823f047c529811f0a76293208fc0cf02560ce408f8517099a04ac8b584f715c9145e067811f00ca145c8b58f650c164a7a28bc12b067213362ff80ea823f047c5c3812b0f6e39da18acc5d0ae5047e03281dd1dee1c0478540cf96e604ac06787b72295033e8bf806503ae44247968a67234603dc7e74065899a033c8a5806502560c5408f85cd0b462df2067c12b00ca0c5408f80770c12173419c842f0ce2431448591f7019e11ec31686970bde4c9c33685168c5b18bc3168a308cdb087c41345178c1210bc9f3890b00ee21ac3e585170fc222522f7c63b0c6615d42f788a10dc9033e03b90c50ce210bc304912b260617e431c863b0c5a18cc10d8f5d019e22849ff411f899a0c54032812b1f56277c27b89ad023e267c03489db13c214fe7b2860b0dc1047e7d5812b062a13dc4d684cd13be019419c853f261e262c33592a7180e1e5c3c789db01b61af472086430c0a27644f08f811fde0e3c4ee8f3902ba3d94036811f0c8914fe09584cd13c2277c77e878f1c821e5c35e8fab062a13dc98789d91fde27742b6813a8a771edc09544cd82560c543db8064862b0194a0f936122d6) (ReplayFast.packedGroup 6 0x41c6128c75189a30ec61f822d18a20c3c99a89ae93cf325c085810718d23dcc62049a193fe037449e46ad96da0e4475c86ad13fe07cc07d88bb184630ac71983a114ba4f7c50748bb82920392356cb6d02920e4475c80e5186a2a7432b81f301f61ab46118e33074247849ef834715b5221680c810b010d21ae6458c850c3231f241dcf410a7d11e60d28d7c829305243528479107625ec52d483ba6c205243528eb910761a0432d8aad13ca0a4c838871d0d7a18842448ea3007d20ee23c81490bb22db238ac2b504690a5628c829514b114660ed8a1688f31edc19c86a51d7200fc0d291d91d4612bc20fcc4b27de107c2548dd1011610320a4c6410b3a052459a851908f2178430385a5a0a200fa23cc3390d4a3ae43208e5b0332129c0d28879095e11e20ccc1991d964f7228cceb9149227549588a9c84d7075c166900f0e39052e9db941c8293292475c85a50292176c13992b115564d3455741498b4a29243528eb90d0218dc43581490a32279c4d08013067e0d1c4d7923b023a09ac0a5814f245d146602e81d725620a4c557823d0c1a1c543c49182872b069401f4273934246544f141499d720e442d286a50d0218cc31a859d072a20ec28c838b033606940a4876717461c6471982010406008404f8272872b3ae4524886b072a3dcc8f84395872a056a435c8d1256222ea28cc5a50b3a3ae441d886b0b3a16947a68e670a322dc2435c767276e37422cacc711dba438447d90d30b2920ee7fa8f0885b744c416d45a58c0621aa28cc60d19f50e56822897e87230e4475c8a6913f90e4653483951432183452b8a310d4a39c434286330c6e20ec75c88850bb62b7c2d2839111361e9c3d58ebf0d7a3adc8c18a7d149a26921c8c5130a320e4455b45a59d721a9450c8395110a39c42ed8adf14ae0eec2b191350eda169466148859d721a943428a311432295c41d8ecb007e2a441ca8c5b0c1a03945618e4d110a26840eb85d095873a4407f9345119d0e5650c86a51ce23ae441d86850c660e5475c8aa894af3ae45348aa914d2286451886a50d0a18cc41d8e711d722b442ed8a9115de295c1f18ac30d2a0ce42cc8fc91c860fcc6ae4aef94d23ae454e45d18ba2460a568ca691d722864577860d14622bd4166871d0d7a460c56889a495eb3ae45348af495df29a450c8a310d4a3ae457790b715eb2b449414aef866e4a0c78d4adf95564d340ed89a1066e42da568ceb90df600fc62d912895873ae401f8c5b183644a252bceb90d4a29a452b90951545295e1fc8a5694d329a450c439583e6323c9ba8e33072a1a542fb4ab59922325a536c3f307ea00849a84a4da7c640047c48ffe943300fc62d86a50d0a18cc31a883b12d214245bb8a1922d928c6526883b14624db21cad3b707c20e52526ca4d14d31a94738883b1d7207cc64793751c664edc10083e1001600749a493aa94af20ec3528ec91ce129365188a4d1d7224ec06e88ce949b3ae44fe4a3198b600fa512cc5319e6130c67047d98cbe1f6250bc1d713c527be953920293db025480c49d9a61a021a04ac08718ea041c04a47758526461a16cc2b51d5a0d14891820705b1037e2b380df1fb22a1c3ba499da19a1faa4c8c121174a03043008857238a17da356c2b50d5a420a338c671029637024bdc65b1b2505d614e817492cb138435185db0d021b24738428d86760a324a9c00306391dae1de8ab48e7322e49b086e511b916a63b587390b511e4e7508793219e0b1a463c60d06290ae615c88c6923b076c4614913868e4552485d0d507f20ef48d5895f01ba28ea21fc5db087d23c63199166807b1a3401e8dcc8ff34b4c3fc467182f219c228fd2fb0a3d0bee19d82fa887f46c421f48db8c06443a466c35d239d23262598b1a889f02cc22745718ae23a2a463c5651c41150600e85408c27184c98b45118c0614421a6d0a3069922d617191768bcf15b42f3489580764972446c5d522c90f5e15d83d719d10ae62ea8425219a0ae4721486b867203aa422cefd0f2e1af4306836117ee029c875850d1089218e625803e908b05dc23482671cd103ee1bd93b718d2325c0858109184603ec620483da76e323a23ecf4102010e0633f865b0bfe11f41c048279c6202648b94817878a42a221bc09f086d200640081dd052e08f440b81470599205e75f873d028a3c7a400c1dd0e221c4c750874125b20b323fcc3d710951f862b393270382426c93a8f2b21891f5e91782e919a11f2e86688168f470d6c90847359e8a3c5c05c8fcb101628fa395cf451f7d1c367808ef4846b0a4c0eb82348df332a433f8cb48dcb076c14e820f1d9e1c02371c1db05221b1e77b8fd68d730ef40ed86b92601029e30690f68057029c0154679a77a02a486a467182964b72336d2ef1245199621c8ea48ca7299c46841538ace054c09846498baa1f5a317c4e1007d18b68d8803e8c4b47d47b145f3a72240dc89a45ef9ee61e7c1cc45cd8cde4db41f188ec8b4f47cc2ca45a38576371a2c9c64f221515a62b485988637390c794831a8ae71494280453f86a6444a29bd1a713e2075c537426d916a09b228fc35127bd13de5e68d3d17c113c62b6873481b33bfc8c480d889b3372491a447381ba27f220fc15f26ca04ae059812a881b062c9bd440b8cc623040e643eba78a07321ebc5672652077c0f092d5086a)) (q (ReplayFast.packedGroup 6 0xc403f847f070a0de416d8109010221340c2927d01c902061c88379070a0a2c7a08f4b01ca057c0928095010234ac0a088c281033ae413692830a6e020463781f3068e2b8a04ac05f1d72319c136928301e230f203fc6a51d7203a408440318d4a01ec2af84a5236202f475c803102964af41004031872204b404386a500f6156c2af805f1d7204e405e864108fe0a2c7e386af04a200c47a0807f12fe3d2c46180951c26050638688d881d3052c0748200825b1a9403d92f50bb606d42af84a51d720e4409c91b1017a190476e907503ea3fd4784859112fe483475e837311b233440a0812c83eb02f4352807b0abe129497a85db036a46c476e90750d0218cc75c813903ea165407241f5817a25fc9068e04836b021c0da85db078a10720dac00d0d4a01ec2af839100be3ae409c80872362008410087eb08fe19047e386af18e20426352855b0a26157c2448eb9027225fc906805f0d4a190404a82d31a9d021e352807b0abe12942578eb9072246c405e8641041607d4041801f001a039c04387eb0ece3f1c73386af19f648348cd8c38810f1a9403d855f07de082c97a8e430b2d01ee352839100f60e1c2ed86810bfe1fca03dc1a7034a0e4475c91b1017a06d408488c3010e07bc1d0820111b2002c03d88cd04da44fc77a4095853609b2043ceb90722017c35281390716021c04a847e810f0e440da8109118606941c591b100be3ae432083dd03ea082c3f5808708e64db486a865903e6076c2d49038841746c43528214836b06941c8838b1d721a9402f8139236206cc0748779040211fc3b381b50e9a40a2084c3911d721a9409c91b10c8204240fa820b042b06d41fb849d2051082e1c887eb01e507d6101809f0db904269b081a507220e2c75c86a500be04e48d880bd03ea0794084843f1a9e4c34239936d0cb208e2084c1e50212353c239936d21aa07cc1054109a50603c42108c011a7e08cc4c540bd88f23ae43528391007e04e420488c312fe0e1c8088479072210244618eb90d4a017c01f813912fe0dec62481a707161bec10a80f303fa042405e91b107420804187800b00f2302205ec45f017a484c4fc447988f2039205ec0f110ba02f46b444799d721a9402f803f02721bec10a840911860ce423c81a51a56306c22fd28310ba28d44c44421a61a076486a44098df61a941c8803f0c8210246be83870f49102601f839108421edc20482151d721a9402f813901ca10fc6a7930d052631f41c29250887f076c65f44218f6e00fc3528e7d084240a42af84831f3a069c7c6845e88433ae43528641251a3e4432d938306621e92204ceb90d4a00fc20481399ee604e2204c391007e085430286a5087e017c324904d1d7219047e3932108fd085632081e51fea181482883911e7a3ae407f84090b1e181475e843f0d4a1924826835d0c82306c618838724d6157c4bf86ad11c6085455a4409887e18143528649209a19040a4905107bf339461c91f10b990b4e9ae8e9526d909ce0fe83e104b106d62418fa30bb21dea0a4c0e51e12396c7fa41398312156a084ceb9067203640d2897e817b0a4c4c4405f949202f445d805f0d4a196c34085d502923ae49b081e503b630842398715261902f602f86a50cb61a042ea8b6a80bf02f402f8095a6c20792040cc970212310202fc14901ca292475c83910292020404a80bd027222ac0da837b04e60b4c4b88b5301ba300402f936113c50b4e169919512790b4e2b180dd203d09ce4b98a5b155a2d545cf80dd03b6300469c8d4d00be0b4c4f288cd1a9106d675c83910292020405e88ab027209cc4b98a5b173e03740ed81b484e7292475c83910292020405e88ab027209cc4d080dd232a25c2139c1b50a32076c4668aab03e635146aa81091a7504e677690451dfe03fc7b9801d0012007c1008c9502722534495893d12e625c44ba81f303b60d1c6c740bd817a176c1568eb904e63fd407f8149017a176c04a808101ca30e460c91f1261a22bc02f88e884e71a9484a4095817a1a9404a85db11e21a0204ac0950df6079204ac6fb1d72020404a827308fa17ba139ceb90102025445582731dfe3dcc1ef42739d7202042f780959c660d741f088cd18122794139898c810302f40a486a51d7202540408e3304020d7410183e10016022c03d8f7500f102562ed8681120618cc8b384210c0e4a8c204902b1d1902060a48eb901021de40f283a701fe1bec2df88b08103052404080950bdf05241c880e511da03ce4bf838b13d9025675c80ff0202002404486fb00f102060a486a51d72025407f85ef00120cdc040409582923ae404a8e7f006a4b3c07988aa812b0e4405e81491d721bcc459838b2032025445548b38de622c64bf88aa8bdf03fc2f78009259d22ae46188d11202465447f46f383661bca442c8c303b623aa0cbc19714290e8671983a1276e4f7a35bc34700251ab60598033195e01e2239c8cf08e624ea1efc88518d50c3e4c18985068e2662116c58d0bc108564bf8139116106d66a18d51021234e2096c8b3115502f605e88ec81f70d1c46c40bd96da052475c86ad134207cc06d8b3507223ae407d89e71c660e84100835d04060f8453693df003a06d4045809b013e04b407f897f18924a641c380eb061e33846298cb3194a321c63183df017a0144116802d0d6e0852187c0db166a) (ReplayFast.packedGroup 6 0x73211dcb11162e4b5c589423996ea08e456e82b703b6274477a803f0e3a1c843b0879b0af6188c3338b790c821a8c1248b37077a2d1c3d282350dca275c19b8b0c84732dd411c92a716f108e65ba81db047208ec54f82b5007e09268d88e0b16ed08e65ba8239153e08ee64c86e5161908e601f8b370c822dd435186b9168e1804922896321a24e4c586880113ad08de19c8353023a14fc0ae815f248e41b4976419581b60d020acc195236505462b69326812f130c59a40518d2a116c04b92968097010410640018002012c3c8830e8097012c1878000809f180421486b10be901363fc8ce880971cb4025804d009e21c414d884f00a21efc4414051809a21c4027879b0e8620a400093330002092411b925502a9013e11c880c809b013421c872d1d7e1c3c000804b110607340e98151101a20a476084c1107e0f5c427404d88721e3c720872d0e1e0924000804d00a2013c054883f111e38d4619884f0c1605647fd880c82b309241b486030442391c1308158809f223c3cd87430e5a09241b4804f009a0144817884f06f6143c3fa82611dbe203406d823b10510dee283887c84930004124830f8cce0004323864b11390a6e26088288493216414d800100d20924441430584421efc06f424984ea0924406429b90b203dc3c88237846e20a213ad2f5007d09263c882398e1e0134028900c846f1cb4260884e82a301340288236800309d4000815110190006000804d00a20a5c80287130e820dc40c782490472230a124c1d7118508e614b804d00a24014389874106e21c4475081430599000600087f482a3054400087f50a1221f20accae91c110546447815905360924000815082b30924286824900020564233823882b3000412487ed02b21fec3998d1884eb0a6c42c424985362164301888b000209241998467189621d428787fc8493213c124803f009e014481787330f5a0864443888b000246c413a87fb0ca21bbc305922b254a1ffa13ac3430fa61f3a124c04f00a240bc39987ad0432221c000882f0fca194428786ef1ae620920acc0010536013c02887ed205e1fba0a8c50d0fdd00064458001007d053e14b8114829b18fc19483b901ae12da083c65d25bd03a62f3932880a701ac038807704c2047409082210186136407485e71d990006933829b0001011e8e38d6e8003013c0268051061e13841c38001029a49940d18053008e3db468085ed1a15014e270926503461a8c9f585570d2a46c4083805322c200349f240538ce2014c872841880a7014c0268d311a5e110c43841078d2a1384029804d22fa41d493d8c011a661f3c083931119f90536000830f070e0534414818d0a961a54027830510b2223c966884e829b1294864814d029e054402680510bda30320a8c053009a30520a6c04b0d4613842ad84a5219206143ee869500a601440b1903500120034237814d268e0894651414d8d46156c0c2812501fa09d2000c387061e46c427086a318960cd4000814d0ab605640a88185262209d20acc6a309c2156c19a91b10492056481a80091e6e09d64bf837b11850926443804f009a01446808d0b0a9e17c467f8d110b4234242078d0e829b12740258c4b0d461904027804d00a2152c124814d0fd234346808d0b04fe09d42f88d051a06344434c8819052e2182000cc4b066a221c3518641009e013402892650aae4fac0d18249029a340468580010a9e344467f85a124c234221c3c6010d460c3c270909d0346127c9f587b32362221c320804f009a01446258249029a34040008d110c1a223a187c829070e1a8c320830f108e0e443d288708723013c02684390a0e0f44406888310ca21f40ee83bd024a36142948d06870f0cd4187438383ca075c9fb437b809a01443e387bb0f861304398871320090c3e0278051101a213c0eb87c4860b312c351860110e2141c1c1887c853700fc445829b060a499c4064305807e222c14d880d0fea143c37d88708537013402888290f9e0c143fa80dd04760a6c441884f0662306c2878870860b20a419c81a518961804438850710fa0c143308882860b013c026805103ba08ec3e280db1c26213a16dc60304421f9a169c4e500610a6e39784c08473143428587f0842b16dc714420b8aee07d633181ea836b182c289818d05164c0c19d8655217220d20d3c60303d5052e34c9172828315dc0f5413986aa3962096c39109c2085c24587b71fb9042602c805b0122024c7d940f383d203a601086030aea087c04440bd804620cc955409580b60c12044c5f7278617ea043d16319de238a040c03b083101ee5f5869680bf06fc9f04031807e00c402f86a5034a12bc75c83391d46476405e841e80bf00c405e8eb900be04047b9818901120274254855880bf00c405e805f0d4a3ae403d864907a23814040866f08e6242c26a84be810302f40188e0501ca05b403f805e80f700c403d8fa1251a40a203dc0bd00f645b203fc4d5186901ee05e8e05072200c403d80e50c8225fc1c38e6300fe08b41ef407f87220394018807b12fe069c05e8eb901e63f6c101407b8722039401880bd00be1a9475c807b22ba080403f88e303320f8c2e28f6107164fba03fc391017a03cc2e291f080f700c405e8c4302d900c63528641025a00c414d81e4806304b404386a500f6156c2af805f095e3ae41c881392362))) (q (q (ReplayFast.packedGroup 6 0x1d0c97e84b701ae0cb41978335067e0c62062c0e3005611e43c8870f078902ee0d7802b0456197c15d8e431fea0312015c1f90176052c92d81af01ee198c185802a817707e407181af01ee11e43cd87430f223afc0e681d3136e0b3406d93771dbe100a015c663005602ea0fcc65f0aca06bc60782bb03c30ccc32181e083bf06bc15d814b0aca190c32f92d303be473419981e184424f8c99487bf1c762f020efc14b01c606bc07b84790f2e1af43c8870f2396075c41341af8296038c23c87911d7e198c0d781df263223943308ef503a6073448a81d72399077e07184790f223afc0f08ef503ae11e40d781df03c200fc62280030f361d0c48689b71e3a27820f0c0e3035e077c0018479135a00fc09d8c45158103162b286430fc203120efc1df01c611e43c88ebf039a074c77a8ad483bf038c23c87911d7e07340e98ef502961594321865f0a0e0b1c566885115ba0acc246863f096612d43a39181135906be07184790f223afc0d781cd03a63bd4a188ad4835f038c0d7860503be18142b281d30b323b6c1e7864308f21e6c3a1878f1c8200fc0fc81e103ae245c74489571df20d0c4b641f9a5b6075c4d6831d15cd0786284865f08f21e443968ebf1d6e04fc06e8ffd04221ee465b88ee83bf074c32181d7101e00fc74492ea835f038c23c87911d7e3bd432f8565035e078416382b30c8607e40ef8851196e4b6a0fcc1af0aca078407184790f223afc77a864325b611e43c88ebf1dea197c16382b310a232dc0fc88c4835f038c23c87911d7e3bd416382b3035e4b6c42886050aca16641e7814b24b64c64321865f196e18fc0fc9419085e2b9c9aa8e450a260cfc2808fe71eb106be0a5925b0aca163c50380e308f21e4475f8ef525b5052e0d7814b0aca09242eb8bed01c6197c10e82bb2092390c7fa84b704ca190c7db8c551c75099607181af0aca09245f685d70296087407b83351cf5087623c87911d7e074c10e8ef51581087623c87911d7e3fd478481d31dea236416688bf007e252c19c81a528421ad491741af8bae181c2b288170492077c0f0814b01c611e43c88ebf03a63bd45f686430cc64b4c1eb9233193a480426b8cf525ea139a0a5c27106d235ea071c03f0aca197c23c87970d7a198c0a5833f043a175c07181cd0b1a50640d782f105ce09920d7c0e3039a4b4c1eb81af2405038e0a5821d067e190c32f84790f361d0c30280e3062e3a242b294191c8a3be4515431782960cfc10e85d701c618142b2865f08f21e5c35e941905e31f64722860b23062662071c14b05ce181410e85d70cc6159432f80e304cb00ac79240e385ce0bc430286630006038c13288c2843b052c2b2865f0cc62e7410e931d062e267487182e709d2383a18bc14b043a1594321865f0bfe3f0c2d390ab05de3f3210ec14b067e159432f827105ce172c305836114a9052e52a814b043a073433185652406481c16a85ff1926198418b8fc320620c2c1384317829611e410e9203240e19842ff82d50aca197c3cb86bd0bae3c94a0c8a0d0fb239141a1860b2306261a10ec21d0296480a10ec56503c2052c321865f08f21e6c3a1821d25ea06bc40f881d260a20da0d7d2f5039a077c2b281e10c86197c23c87910e5a32dc64e82b3107228349038435035e0c5c281414b829611f4001856503c2190c32f882b23f632dc97a865f0cc607e418582f4843b0aec607821d004232da23ec98b029611e43cb86bd1ae6460a0a6c4790f361d0c14e8f1d151a28420a5cbed263a18142b286430cbe11e43cd87430f2e1af49b7800324b62954330941902961df49aa860b1e4a18a415d83350299052e510847d131e052c88c447d8a36292223ccefd0cce192c5b841e183c21e340e6446f87360f02235c1d308b73fdc3c9860b0e2211e2071c64301c50006000884484d3000413444498002235a203c001251d101600086d68783000436a42718bae331a05dc65f0aca02ea0a0c293053a270a05dc2bb0c864aba015c0f70bca0aa40158271195100ae2f2802b02820734302859b077602ec02a805b08c212241e084df0fa10f0633587970ea2101a05dc5e5028207342cd83cf0b6249bc15d865f258616dc01585bd03f2008c05d90be8633504488c93668177073407b82a90c0a490431486130632112c229835b0d2e15f438480ba84e315dc2de81f92586197c15d8ff5210a3ba498981e3185200940198c11014a32ec65e839f0892051c3a483c0828303dc4e082a9195100ae0158a371392197c07b82a90eea075c6cd845b0baa2bf40a0860b1bfa075c71892190e220cfc381840503de45e20a0d0611bc20cfc28a8404805728bc0a08b3b01ee116c154877508de272c57f8ff703ae366c3c982710b1e1c4439f87831bae42f45968e3708d600aa237c0f71dfa1e443cb879b0e1e1c143a1846f067e3be41b089b50c1611e61e2924088df159432182bb0cbe101485f81ef0b6e08248bc81d31012073474183cf0dd5050633180f70281117e4c4920f1e5a26aa22dc2a90eea377a139c35d04e5107e9598b8a883b28bc1de8a3a881319fc8b142d185a233821efc94f0a1e2b5a1eec60725c90f161088fa8874336cc2584391975a46c45d343878c5e00c21bdc293053a26ea1a9c1cb03ed0c3e37c8cb284630cd4625422f9a3608bc1188d9a8537127c01f42498f62) (ReplayFast.packedGroup 6 0xc434a898924a217fc51a8b3b03ca0f4420e82f99b6236a2096c27519321a5492886030bfe2cec0968a3915a62ccc17c8e5313a104b62ff8b3b0c0609d434a925102da04b4750870308b609d434a92510bfe2cec3018c99159628cc74d8ef4825b09d434a925102da180c3d4803f04ea0bfc9d28b35067e1a7c096445b84ea0bfc10b828b1d36083a035c06b00e22a3415d835b20424f8c09080c084eb2cfc13a8b3b254e28ba1ebcf05031a0d0c37e4275967e09d418e8a2e8133460c04c9150863b075c22d4275967e0c7413a81d30176102a13acb3f04ea0c7423c87970e0a1e4475f845f01ee1dd4107427596820c7413a8b3f25a6159c23c878f1c821e4475f802b0816178c0e992691dea0f5c74889530f7e000c4a343d7a5a61f2c1eb8acc84eb262451c847d08f609d450d447b86d22cfc23c879b0e863eec77c431d863a11ec59f8a91052e1934333879b0e8646ec5a0447b967e0c74548864d0cce1e443c7879b0e5a3904248847b043a272a23dcb3f063a2a4423d864d0cce1e6c3a18369109629d477c447b86d2074c90e8a670f3613748a4431d967e2a4490e847b00fe1e3c72087910e5a2cfc2ff849114ce074c6018ca1063a271a24ec661007d0c7659f85670f1e39043c8872d25a60cdc425800316820c74878821106222b32248c989147211f45049027122511f696980150f7e24942878a2c88f748743c88ebf20e228ba237c33502c6057402e8121200a08f410881d3252a1242235c33b0de910261548d9a8543352c33f8d52829717fc2b386630816178c0a541ab8542153c0d5440380b2016c7e243c5858245ea1e0c0570242030419a85ff039a16644c883c7044e0c8c3ae439ba8224dbc956933e869b13a47da434b8812457a117cd1b045e3454690432f8672068474e806d21b50c4e1d38c028533423c83e89a72659099623d8736849319a43c88ebf197e3bd46738a7c84773bd4573421d868a0ad43a187210d820db47498ec083f3176c92440ad807e312c743407f84ca078458a80ad00fe2c4c10e81f91621087650f81e1254e2c520f0c07f162618b401f81e10c8202b4351821d272639ea10ed2670159078657c8a1f015a01fc5898ac1007e078458881db27a20eec49c856d24ce4d9c07292ef13ea30820f0c0ad00fe2c4c2ea823a815b02b458889b7052607643638a1e815b01fc5898265015a02ec58a40ad80fe2c4c2b282650baa00fc2ff8fc31f6e46c492d903080ff01fc3068b1680ff078410e8b1500fe00fc50f926701ca4bbc614407f815a2c4410e8b1503c2287c46e803f24ce08ec07292ef0bb619fc57c807f161508ee50f884901ca4bbc61c41e1936e0784560918304921e020f0c21d162a02b458881e1136e17fc50f81d70ba200fc11892ee83c3099415d821d162a19740568b1110b6159c0f0421d962e0994167885508f20d843cb833f0d7a087418682bb065e2fdc0bb80a721d6099c14c846908de0d2a10ecac1162e02b45888a1f1e5a074c2ce840a815b2c5c2bb859d043a02b411d421d8c9e183444c9068815b1834056821d0c3502b630680ad0c3a08761a68780815b11a40bb82650c9e1834167885504ce02b41e0839b06960c4c38e821d282e1ddc1a6c76d1c5a287a10ec20704390c4e327860d0ac61d843b2889320710bc630685630626029c1038f4284cb099457c82f11626077c58a8641078a2c442b1803f0d460d3458b860d249e2c049c9934d136d0f161788b13150a07cc1e28b0105e22c4c1328af9162e3da43c18769150a195c306933d16150f161788b13078a26dc54292b1143d0f1630281df162a0d341998862869b0bc45898b17150a1adc56041df950a287c15a826505e22c4c33181de851f0cd414742f184ca2be4542834d162a19341e28b1102aa2c04246905311be0f14588826515f20d3458a8a850c9a0554580848d20a60a2c49c905903a602a458b86670f1e390417885130caa48021e2cb17069a2c54542864d0cce1e3c720885b078a287c5338ca703a6036c0e6884b25fe254c5608b0312ae044c58643c5943e26dc1a68b151dca2a121a6c03f162e1a8c3208a85069a180c93383c50c164d9c8058ac10dc239ea1e2c34d0cb6099494d434d869a2c441328af9136e24340ec876b160218041e2860b256608443a28a1e878b26dc8c187811dee287a1a6c03f04e3175432d875284cb09c458a826506331a8c01f426584e22c5413285db162e2a145858659063200fc8d89249162618dc319801322ce0cfc581834d0f561a6c28d8b0d247a39ea1a6c6bd23060cbe7ff89b6863309c458a8b170c1a0c644bd8b12863309c458a8265162e18345898317870222a2138c26507d6074c5428a67143d09965888265162a2c5c1388b130ada2a1432686670f2e1af40548155143e4ab44db833b232e2b041308221225e1fac85a42f18efa3b143059235160509c6542864d0cce1e5c3b291da84cb09943168b1284cb2c445429195143d092675f9143143d087677a8a1e83bf427c588859d162a178c76b87911d7e0b1c0d7c1d30559052e2d38f2881c747740e640c59d7e4b6ca08914326dd02ee071802b017611ac0e640bb8cbe06bc015822b01ee052c154860503be190c2b282bb0c7e02ec2cc926f079e03143dc821d096a32dc83d8bb3069a01542a18d16843b08ac15d84790f36)) (q (ReplayFast.packedGroup 6 0x288c530818f0c9e18343ca91b3067e0d145088a010666197489e88b50b4504f6052803f021e025c09e8965267d07560529366827b15dc11c40c381860ccc110934b03aa28fc7b1410fa6de258c052813d09be2dec80a87990d7e01fc0c7810e827b25ac11f825d12f2029409e83f9007e25bc26a910307c60b44700425d814a08fc4ac813d149600fc35186490dca25da11fca4b01ba00fc35180a500fe063c4119101053a2b7439e93531d7e2d1c166820d03ae275a09eca4b027a0394614867f187105a63ca8a60814b00fc9b7816912d62dec052823f1d4a074c79680f707bd08fe00c823f0c0a4da4103816912d6090623c80c50f2108fe05280f726de081c0b4896b08f21e4475f823f13d2450c575423fa6de081c0b483a112d508ce07b865f0d4e18047d893b30c161df428987a11b92067c274855a841b00649c942078032479c01f41f183b63b3a0b6c0bb118105a605282ff037603946928c28827b03744b140f98c1613c2052d36f246208e400c803f16f64dbc4b18a9f11de0ad484487170e46143c1868b4715ba18149b4407b9512476c58f404583b21b62021cb470a1e258a020c2cf03be4cbc16780a9171100b6110860306660cac0ea934b00a63a92014c7590809009620080968033009409e80410052006432186930c821a4402181e504ba00b45ef8bcf17aa2f445f285e507f216743208307059e07c437f874f0c322f9c2da8044804b00645e9802900f63cac0e08fed0076009432181e5045604f43208bdf17862f6430c8fdf088a2f945f383bf0b6a2f6a03dc041008501165ed83a31dde0f62021c02d01f22f32020c6430c8201042ef8be4808300b40148be517be16dc30c8be6805b00645e94029808200a420b8be4805301ec5e6801917a603e4020807b179a00a400c86430d2619043488043093e2f5402282e704b200b4181404380f613da014c02917ca105c961402980f62f3401483f902da04f42ce801917c22f4c5f28bd717b6104c0218bd9073e081c5e785b717ce11c41f4874b014a2f8c0bb86991a7a14cc29040a580322f4c05282691796152c69e40a580f605a45e5854b09ed00a60b6807b0c8619045e680290bca2ffa014c0970032190c5e98bd717b6099c02183fd17b20f44225845708722f745e1846d00520294119878702d205dc5e58e6f17c505b65f286430c82103c2f2413d97ca190c32085de80f7010403d840f17c903d62a5803e80f701043218bdb17ca105c1d38be100f62f1c96084b91e6e2f8a03dc4bd258101069618be4805b05ac27d4019805a00643208b3909d22ffa016d2c3003300b400380590032015436d9078805b190c31586310d261a2c3208691005a02d402080e5017e0b741c5837f02da01ec17a82f7277a09dc7a780fd003a0c4c30981fe817f02d479d4041805a4c24320838b060900b60168041179a2f9401680bf0c8203d40ed8a5281eb190c3208b86817f19040208bd50616300c07a8f0f017e201c3218a4e81eb190c0ed8ed9257e02fe1bb8be080831a4c9639204805b0834072828b0c8618ac318864106322f54167830b06d20de417e86b5178a4ef423c935d0f2e1af45e58bd7179e2f240b4826f008204dc05f8bd1047e19945e680f5005a08ac1208bc321ee04f4310420d81ca190493c81ef051611e43cb870504190c66320830702d90c160d290e917f50b7604e809b0c5618c41c5837f1ebe066c17b816d8c861a4c34586410d2203940b642758c1a2aea11fc643047d05b633c807a825b086c8fa879c812f09d401f812d0c820b748288097167a0b7413a88e3145e0c143378eb716822cd415b87170e460c34548938f02da2cea186c651068e3aa20b6c27505ba28bc182866f061a4f4480f83bb02da37742b086fb140d0c1601f827505ba04b4320936915990b7616e8319007e04b413a895d04622b3216ec2dd15f22d0451783051b3d0c6618c81e104e90c6651782dd11c603740c78305224a0b32182c12d04ea074c0ed827d16750b7604b8b3c82a704241998304812f2d040a98097025a09d44c48caf02a60b744fc80971312286c890833f151a3eea16ec2dd1676054c306801323b64b5c2f983490ed21e0c30e861b053e14d42348443092e1d5c410844885bb1adc0a9809704ea262450482dd0006212451942dd825a09d41998c4b1d7a1bdc5674153812e271c13a864105ba0a346ee816d0cde054c2208b3a82a716740a942dd863209d20acc60d0c9e056204bc60d145e0c54096827505ba3af4517860d012e08ac54182bb0eea460c0eb87810efe17443878e411f5208f43b78211028e0cfc193833512a90b76517809705ba183413a91830526075c54887810f061dfc75f87031c82450c16391790ede2afc15981ef067e3dea16ec8c7145d025e32781f30c1a460c3c1877f0e4e1da47208df90b56226c313809705b904b6517845b025a0f5421e860115ed10f630186e307aa18044e241598686056410c43d58c063a6c2bb81e5025a0aa43ba8ecf0f021884223843d0886344c6d083d51b3904b6301812d08b717fc59d412d8c02271c22d812d08f63bdc392847d152a0ad459a908711c511f60ed82931dee1c0410481ef0f021d141088275269a460c310860b27462a4c59784470d9511ee19f845b0aee07940ed8275006205b401f901d08bf19fc644445b84ea) (q (ReplayFast.packedGroup 6 0x8f4166802700c500ae02e802d0056032403d8a89243a1e4475f80c900ba000451190711376000c00a81cd03a6053203dcb7b053a0174016802b00023bf43c887970f361c3c35e87431e3a01ec53d80151346209c0eb8a0080f70a749ca805c805b00ac07c80010192043c1bd833b285601740158155172e199c5bd87970eca0a7454491db00f605a42b6860b06c234dc19f8ac525a200b2087c05d021e2e5c82a860b02ce2dec053816900ba2dec0538b9720aa182c953816d246a29820b6c05d172e199c3cd87431e3a2b720b4c05d16f6032458f9235158a465c5114167819207aa087c02b01f32ac402e921d0f362ac40648b1d16f6087452f402b819200ac07c805d08f21e6c3a1810f163a0a741b6833f151a2bac1a18b7a821f0004015805d08f21e4475f8003002a07340e9810f029b03245118ef51589043e14e805d08f21e6c3a1836d067e0004001810f029a2dea087c05d039a074c23c87911d7e3bd456e402b80ba11e43cb870501920dec0f5810f02ce083c0e9802b1181059e02e84790f2e1c140e681d3041d043e06481eb00ba11e43cb86bd0f221c3c0b3810f039a074c413410f80ba03240878167819207ac02e831d1445043e0f584790f2e1af43c8870f104e074c0b640f9819215dc0f580f903a60324000891503b6480a07cc57700ba11e43cb86bd0e0a1e443b680c9000207ac30180f9021e288c530865f0ada0a748ba86210412182c2bf848903de17d42e983bb220a3992087c4b100b903e67a1805c8193081c00c805d019215dc000816b0c021692044ce430ace17fc0448de3086e324a064c001093a006406491e70032000406481a50d4e01745bd8647067227a48a982930c1618348298bad0f4a12242b68c030916079c85c925702ce17f2064c0c915d603e407b8ab113d201745bd86470cce1e4475f907114bd03e60648aeb01ee2ac452f805d16f6191c33387911d7e000473c8d908193297c02e8b7b0192217c4f440c996f601740008efd1e263cb43c880db03a61cb41a08b5c814b3bf43c8872d1a6e03e4188405d80ba1d6a04ac5670bfe3e7c04483ab0862003418d8e8280bb000402e8baf000627ac3028b7b113e159c04a87b117da0f240e98b8b09420324149860d0c3a1e043c18ebf0e0608245d881a115da3bd4531409580ba2ebc2b38001000627ac3028b7b113e043c2cc804f03a6025457680a502d22c8435483d303422acc4218a6283430cd415d835b064e48ec112811d014105a6000809515da0cd402e8baf012e000c4f58c1b01ee2eac5598a6309260a4c84c9070812b01745d7810f0c0a159c2cc81d3012e000400189eb012a0ce460d8bab0926298c14990991de90256000805d175e000c3028567021e16640e989eb012a2dea087c019000201745d7800313d618145bd810f15da00fc8288a6303ae025604a8a62821f01745d78001014a227c1e383cf051e0cfc5bd805d175e000400189eb1b9e1814149803f0d4e2c848309219042206ea064c49918ed0176087805c812b374c590405d80321e045bd800102d2017419d86091fca359c8828489089a186c30581bb2606086c3e08037012a03246ff8555007d017600c805d15da1e9c3c08b7b000227ac53181dd03423bd438e86010ec206ec2bd861b22e6188c590869b0a6a41445d541a193d608443a28a6282d30eec02e8aed27a2298a039c0190cbe48cc06580d702c101763c0889f00020cd4052868d02d207540d0805d00e601dc22989eb047e2e947e288330cea179a11fc3bb042230b453141a183aa08fc052868d00020cd444f84610342430c131822501420474134939a84c72dec052868d0002075411f90c308c206849a589eb085a15dc44f81bb22e61874590828b04d2147c7088d1f014218ec1e585dd0c2a17da0d0d34b13d610b4052868d16f6227c00081a1044e06ec8c141a1866a06843548e4b17263a7a0d0c3351d3a068409090e702c508fe1dd8b7b0912397c30d90b30c164c545c541d580022dec6b389eb03aa089c11f860b0c1a045c5c5861304c61224149862084d30cd40cd8c1684c70294346889f0002489c7638ac906b60cfc1a88ab3164241bc531423f814a1a3444f80010c3645cc2448b21244e3b1c22e8073085a10a41a8828e83ab02943468b7b113e00045d281bb0c3645cc2448b21244e3b1c22e8073085238420ddc60b0c1a107a0b4c0a50d1a000419a878116f605a4005800907e242e4039936300761224940811d08c6186c451860b0c1a089420f4169814a1a3400083350f0215dc44f816913d6059c5d28833065a048428b93aa82d30294346889f000201dc1108bb9174a0a2c419861d2042182c436410f83e2298a052c019248a0002021c48d012d00060dd804312c610e40b480a5021e2dec04b8b7510f62fb40008b7682d34dbc4b180a516f6037441840a5814a075209ec1dd1e3502960b48577021e08fc0c7813d012e00fc5bc91b1014a36cc1bd83710e7a1db475f857b258a46720b4c169021e2dec11f818f027a2de404b803f0a660974924865d153d05a611f818f021e025c01f8b7923622dec48d834502d109762ed8391236a27a211fc13d16f224640878b7b012e00fc8d889790c9e02944ac892d0c1a0a5c247826312ee24fc11cc5db0cba492209ecb7912c6029401f810f012e46c42708b7b027a) (ReplayFast.packedGroup 6 0x119c9b743df86720c6a105c20b08f21e443b688070afe0eec2bd85610aee05ac3cb86bd07be00048958e990c16304a1efc577041605ac300880707be00fc19384b10a122442200c327007d0fa627e800087bf0f7c305820b08f21e44387876d0aee05ac0ec857b0ac2413c108915087bf11e47a9879687b31aac203425b92423b84495421d957229ac592821d177d06ce791901304b505f64f7882c82d300c404b81a510f205a480e821702fa06cc13c86f087ab21e409c8306879b138401843c19c260002074c121044203a499485f905f615b492f43b5824a088413092ed161232341a843ab8a0e00021c8c333147e302a1a5c03f058b182411f425d83b6322212ac5b10b7606e2120c72b006217920d9c6a30aba0fe435182c50366331c8af86771f4239f47ce8483076631c4010800d187248bc461825d073e0e441e6935d08e60954668834525de444c1208603078109560c5895b04a909761fc82c50366331c8af8f9d18e248bc006801b00420ed41d984831f4219dc856825d11b20d2c66888f9068601fa1a5d2b903160c6429842c587f23cdc00f83aa836719fc1fc82c506963e847ce85d5036633bc61487eb118643540ed8c7e858b19cc33f83f90d460d2c7d08e7d1f3a120c2ea85bd00360ecc1cf83cd058a131463887eb067e062c6778531118623642818d8d02223c8c385884d04d90f3619a91c318e247240ae43c18782078c44643c183ca039461c842119110b462a78b4905a10efe6218419012d0ee6461910125dd0ebe2708097001a0eae7ce834a8747230c39c90d4832b3bd475b81d30329052616a8000803300640a4428d80320a320e7c019039d0bb600c82ec84a7006412943a1803217221cfc0191dd50e4600c87c88717006485f438980322cc21bfc01920ad0dee00c86d080cb00640324377803248ca1b9c0191cad0da600c8e60832700640c9435b80320ee21a4c01926ad0d1e00c85b886830064665432f80320dca193c01920a10c7600c9042800b0064002431b80321e9218cc019196d0c5e00c8c7886270064922431180324ec2186c01926e10c2e00c9368860b00642e342f78032170217ac01911410b7e00c888885bb006471d42d1803249ca151c01925510a3e00c8e5a84df00647d342698032490a131c01921b9032e00c80ca84bb0064712424180323f1a11fc0191d11082600c8fd083f300642b741e780320e220f0c019075d075600c8e628377006434b41b9803218fa0c8c8bf129504ee112851e82270c1c15140e385c60b7a026c2bb0099031633180c5060e2d5a062c0c5012e137c26988c303a6194a062c14f039a0314001933101c627f44cf803f0cc204ec0ef40e38226053c998878f1c821e443968ebf018a00fc32381cd0c0a159c0718e830cc2077c61983450d66182c8048513248218a40c682110896114c2ae83111b9a1a3c06d815f21060f045064113829e4cc43cd87430f221cb475f870f039a031400192d30322278452a8aa9194e193401f80db0cc2077c6cc86bb052e3c7c573833f031a11ba062c019029e159c0e68e83078e181407182ad25a603144198113270200fc77e93690f36077c912821d26dd044e00c813102a244ac1138c9d0b5903160a78113037219ac3c880c50cd61e443968567039a04c40a88211176e06ec4cf89e1062226b20ddd12b0c1648b20dcc113029e159c0e68097037244ac3058bb7245a47420dcc2410227053c2b381cd1d060f1c30280e3055a4b4c0dc800103aa00fc97a8b030376475c4b68aa902262b9a0ddc1bb1df907560a785670cd63a0c0e692d3055a181407183c7037206ee3cd8001007e4894284936f27024bd410e89568373006409881512256087c2d98023193a32dc06a8f5c832329547608aa882db01045514169803241440d2805082cf00648f340a58dda0294535414f8cc61794093c663060e331a087c525024e2ed2015c6a7007d009e23387f88003009c477802b00020ce4087803101b22a7c5b380f1188e19fc62b414da2c6025a087c0010056009c352810f19320bfc5fe803f06721a948088217079a21240a6410f800200ac0138c99021e297c57582b7029e06945d3850b046a2d6437d89e8829f0004015802705fe1a945fe8c9906720e5c1ce814f0df60cbc7f0414f905a043e00c80010056009c17f86a517fa326419c810f029e0e74877803e829f009c1ca8000821f0794087414d816206e2087cdb30056009c17f8c7e804f00ac0f08027149503e619a860304422a3403586c304bd0326244805d83e20a74865402780ba00fc372802700561a8c5ba83170c910176372802700ba2dec5bb814f153d01ee035934a80bb00fc02e807b0dca27a203dc01900561a8c146800080bb00ac000803f0d4643644eb4027804e275c000802b007e212401f802713d22dec4168001067600ac35186f5041a2baa013c03f005614cc5bd822b0cba0da402e82a903f2025c03d85d501920a5c000813503ae083c38087070e0a1e243a092a10322009a064c297000224240eb860d2826367c05185d10f0223640c680db0e1e0cd4264407b80561a8c32e868109960a5c187405d852e00ac2998b7b045619741b489070552017404b84e1072249240f2860d04ba075c6d180638216174202ec907045600ac5c884d503ca075c691402d867e411a013cebf0e1e))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c02040c39d823bd44cd40bb805200b406180bb01c2264c8c28a6a81c302ec07081198052159c081c13126dd02ee06180bb005a040c65f8029005a3cb45338119230a269407b89b082332ae407b8af0820700a458c87970d7a1e4475f870f0816074c04c930d05990386061802904b1030e0148b190f2e1af43c8870f0a76102c0e9809913c102ee0148b190f221c3c33181eb0f2e1af420581d301324ddc80b94108153026c80990fc814b027c09d406585260a744df404b83e63c8476b4029805201940254029807e00b405d802923fe02a430080650cc6030c4d9832703ca0c1c33c80e51db2352c12485372506029450940c3817600a40a7849f0152184c30080650ada198c06185f701c20c1c0818df306be3b4c40986a70ab9040e18e82a881c30194054856d0c02030c2fb854f247200a4309866306ce14c404d8f411bc60c1c6de40c3817600b4014814f093e02a4300856d00ca182c061842f264e3a642308cdd0502153c82e801d01c2144c29281030ece1df42da841508fe2e82070c56d01864c9c05d8029029e180424f842f08c2417403280a90a9e337430a86630a02038477983091b79030e05d802d0052053c24f80a900ca198c06180e106be0aa44de83091ba903862b684030d4e1e842ae819f1b91030e05d80290152184c032856d0cc61d8c1b38f491e8203840f540a980ca02ec33180a903d502ae2b684030116026c11289a881531804185803e80cb02ec016866305aa48d430580a908ce01949da853d173204645c440658ada00a497c82d5246a18540549329085a119c19980bb005a053c0618183074e18f431b82c11066225c03289430f8225f2054c2d5005215b41998221015200b405d92f90fd644bc1da80ab25f215b43f5912f044248d49f183330c0605dc5dc8f110066070c42b823d065e16cc663417786660a94426835102520caa054cc03015105be301856d043647d430a8288815701044a04029817602ac03980bb015600a40be403d805a141c56c4029817600fc01482bb25f2180c05582bf057a0acc31e84790f361d0c3c88ebf047e05ac16381d31d4a0a348f28511007905ae0168a6f144e4c14509403d86760b1c16481d301b600f2055c03f00520afc15d863d017615b405582c502d62c8c0ca890482d700a401f80ab058a0aec15f863d0cbe02ec0b5807706762454032804882d702ec1214155805a2e2403f8a4f0416259a055c0bb00520aec15e803f0c0215b4331828103d610bc193839a809702ec03940298176012c01480738cc605ac0f5402981561804025856d0cbe06e423c878f1c821e5c35e80bb005a198c01f816f02aa182c0398029225905562b6904f247245c425b80d301ae05540d54029815600fc29980bb005a0fe402584790f2e1af4039836102ee10e423c87970d7a00b48a9881113c6187430d851d053e099c01441559d5607aa055c03f009611e43cb86bd0cbe02ec016866303d6179407b93b30466182c039d18313e1012e025803f04be0b1405d866300e617941a64073805a4be4301856d0cbe06e40b78943015612dc99f92f90ada0cec03b807281570a640aa404b817600fc12f82c5005a10e429984790f361d0c3cb86bd0e0a441c5888b8907f20a74323804b20a618741b88ef90c22183c05583d884bf15b432f825f05ab00fc30184790f361d0c05d802d047e2b845c493051621097e0dc93e326520edc11ec3332652088416e40c58ada100c045809b043626a205dc0bb0189049e721926e818b03142eb8126828f075c1668147047909669bb940722a5090e016933e841749b457041f99c7e00020cac4790f361d0c3c8872d1d7e00b45938a6f1df2065419f82d515e506d6092810f866a4d8c7c340a98c060964312825e80d307e41bb402d815200b41058069021e077c54b8b511dfa4754306879b0c162d343a1923526462b52054c02d0152082c3018109036a0ed41d540f9847e00fa014c029092d00b607c810f005a2b545a89197147500b65a882f1169a082c546802d246903e60878243036a082c60784790f1e39043c8876d01f20ed480141b5a54e082c1218479007e059c03f850700021e6c3a1878f1c8229545068f1d09ea3c540da91ec85bf2b8c9828b8c84b7327416f4243821e206a0f7c03f06160e420e8c299218a01d40f441b38c1211849f4845c821f4a9c087416f893e1eba0aad1390631043e01f816f08320554105857703660ccc0e8907d0486043c9a7825a83a3106410581b3066605bc0aa92eb021e4c0c10f82bd0aea074414c860b0f7207bc000834f0a1224ca087c10f041618242098009057e4dbc25a806f085e3d7480d837704363f9c297841726b617e20d9c16f0832055423c87970d7a082c2bb840504b6101c03a829903d206ca14cc21f269d06ce10584790f2e1af42bb8299080a101c03a842f119218242098c9d0a8201bc7ae842706ee06cc10d93e71fce0e8478844078aee082c14c8609080e00741d388db00dd05be20c84790f221db410586090aee0cec03b891503a605bc2bf8561077604b488287c11f9600dc79944198696082a12dc00108f21e3c720850914ca096c49144178c6604c2209c479021e1e5c35e8609004601d49b78407885e2414230863909124884895410f88564dba037c0090c1210bc64e810f242e01bc48f44058416) (ReplayFast.packedGroup 6 0x292093c1cf06f5045e96f8f2e818b47bc3d140bb857e0e2a03ac4030dd501be96987be805f00fc0968127005e0054969842f21e64c941e783c700de04c40a8821102aa02548c187810e1e3ea4054406f853201bc011402f8aee04b40398127007e425c300842f005e0b14233842b018a01d44a190c508c217947bf825d091202ec50683432341031614c842f0046327403784fd018a144c96b813a805f15dc0938601007e00bc1b481ea805f049c01f8c610aee04b4217807302da025c2f2802f0912128c08b90c500f2002c0068e8508aa150c27e85010c724c9c18f8280822f10bc84b857707764e2c8598c37027648e42b68dc9050204a42b9402f98c210bc3008e9908c200bc0b584cf271602c466383ad022e0bb43b3416d8d1e049c01f8c610aee04b42178601212e01cc24f93d91d32118401783cb074a022c0588e2f0aba3ecc2898eb525ae1d9c09d81fd038e15b412d416b9d0a3e348f441559fa604b2098c12d27a604b42f19325055a16240984153877a025a0a7c199012d03e607981dd01f1048e0918000802b00545c340ad802a02b20a5c01511ed04ee00a8b8a8273005427d412d802a25aa093c0151d0d047e00a93bc823300545b74103802a2d3a07cc01513a503ce00a8a4481c3005458340c3802a2d7a05dc015145102a600a8a52814f00545534095802a277a044c01513e501ee00a8b6480e700545c7406d802a2b92027c01514e5012600a8996808318141e38568807b0c8c64f402d89fe0002014cf570001009e15d81b8802b00b452a801508f21e3c72087970d7a00a45288a0d004e2fdc10c90eb0a2601fc244848b007d00b601e802d004e010400181cd03a600540148f2d15c600fc330804f00fd00f60168041004e000c0e681d3002a00a458c87911d7e29e201bc29d151d00b600a802d004e01040148b190f221e6c75f872d0e8601b40b58037007a00045c48015005200b40248af1158e013e14e80a68093009c020833b005200b477a83d703a62c945fb80a70a260a2c32a403d80522c643c78e41002a00b401e850716c62d8410c8b04806f0cec03b8915009e0e9c0f4803b006e0744024406d840e0102027c6030aea4c0c10f812d263501060138663008207ac039804b8c021002020c027093a198c020802916321e5c35e87911d7e1c3c20581d3264200541818c8f0132030c4ca81f31305010602080730c0201040138663080207aa020c015004e00a496985ff0ace102c0fb8c93008213342148ff500960ce41ef8f09009201b4795813927fa026c09984e32281012e0148041004e159c2ff86630096169c3aa829b0bc5012e014840b1fea01042ff856703ee198c794924127fa0a1c04d8c5880830054014840b01120054014840b1926010421a9261004e17fc33181d308f21e5c35e87910e1e3ca49208fd90c16012c30e809924a6050414e8f2d130d012e330837d09ce047c1df40418052102c2ff856703ee0054013800b001200dc0198bbd0136010479c835506e60e3c8a040418bfe198c01480150ace002c5de80a9013600240fb8c58802b009c020804b07d600fc2ff8335037600542b392d3036a390c7fa810f023a013c04a8227044a3ca42cf88150fba068c2a9808108ea1252027c015021e19842b385ff25a60cd41e4804f07a6127c5d481a10eaa3cac4c8404b8052198c03d85df00960aa40f2802718060c4c1c68cc6809700a4013804b0176198c2ef807b03ca429205dc1fd04024edc94a407b8442180c013802902120ed458c87970e0a01ec6c880bb21820bec07940bb83a60a2c107407b8cc600a40168b190f36177c301804b004e0cd41398303043a42c413a8a8b1c2e497c9bf404b804e0cd401480f7057631ec05d807b009502ee33180f7034d01ee130822100f601ac8108a3f177204840704041804e0cd40148041029e03dc63d80bb0c060984110807b00d628fc1d38bb901c34f0492f8f451f96179c1f88e08817701040a7804b81ee07d2020c027066a00a433185ff0ace0054093814b0bc63f6492085a7050e215a013c0bb0c0600a4020815300963a940e9802701c22c643c88ebf1dea50c44a440e1805206f405d86030082054c02580271d4a074c33387911d7e3bd4a05404b807e010402583eb01764b4c1e493250f7e074c013802927da091458c92410f22182c75f8ef50476214c3be404b8052198c2f180410ace009c05d860300520ab40e9803f25ea054c0988b190f221e6c75f874300fe3bd453c82df10a62fda020c041040e02ea020c02d009601045c4404b82aa11e2020c04101762a3419f8333044211e43cd8743005a00a430183610c164c0c788828b06da4e645924041805a05b2013c02d008229bc498802914d6009c23c879b0e8602ec9cc833f151a05ac287834b1481010605d8041066e180c08c8369125d01062b384790f1e390405d86030052054c081804122de143c49a892304322482020ca43148e282c10c8a1c804f009c0208a470a1e24d2013c041124e0104014802722de1bb44fd40278176012c013802900823a941ae86030cc6065c64780f90605012e0208ea503a602ec3018029005a29ac50183a700961bb41458a13177208847468033150e4eaa020c0bb0052198c02092d3264200fc97a87bf06062c64647879b03be065c3a18ef9068647e2020c02d1406)) (q (ReplayFast.packedGroup 6 0x13a014c029064e008c0238014805300f401180150052014c0238069834a49f481a848a808f0cd403b803d008e141c03a80e080a70cd401e8086808f141c07c4029866a0cb4194827f23de008c01e8d1d0052151c3f4854b0906011c2e783be808f0cd4194832d04fe00f4011868d1a3a00a40d283651cda151c90d9161008e014c06680e680a717ac2f4833523de01dc034802702760bac30681808053073c8634023866a0494014802323de0ca4196827f0bda019c0cc817d02d61fa48c74023866a04941e28053007a18f4161819900b6008c043d365034a07aa03ec4af0b850106721804080ef00f404a4075852e0cb41948211067e4202035c073007a0254014806b027618348c1877f1c82226c28d811880d700a401e809500e600fc193807f0a0e040c1498109066a02a40f581dd1f16219c2b280a71c6e45cc32f84890c161d5403a80ab0c260484065924c80530494014805b010a023c0488093001e019c193852c80530cd40dd8029064e01ac1e2805300ee18f40b58329065a008c13f8a3c80ef0cd403b8053078a00f401681990a8a15340cb815f02ba4d9403e875d0046470406383171c2a052a03bc6390c761b140cc406b82fa06540334029866a06ec0358029032a019c0cc848727a901ae19a8225065a0cac31d92ca8053014c19a83c500d64d943ae883300460cb40148f27100501ae354819b025d014e0b681830331013e0f5803d866a021c0b3800f009e0474092812100ee00f4190860301d2014c044835900d62ee478690b901824f0432f806906b6067a044c603001e46f43c5808880ef3ffc04382bb02ce01dc3d48e470c1601cc03f8c33014d01de750808701520acc02781671caa014e301800f00a64d2a027c08702ce003c19a804f0c1201dc6ff81d502c231c423285cf10664082027c04f066a02f40b080ad00523c249a540bd810e059c0078071015a00a4016816d017902b604381670649021e0438125066a0884816828d0656016c0ca82db0d51021e04380c281130bec3ed408786260d2c3544067824a0002027c5070205012603382c5027600540058441002a04ec024934d009d019e0b3813b010e002c00a813b027240e42ef876d0f02079478d8049232202240334087802a002c306808681130f3409c8c88810f013c09e8088806746ac479400b8066002c0438113261a047c0188293015a079c37c40ad8d2a17fc005811f022600c421081e524a2435408f83d105f210748d5815301ba257a043c00b023e1a9c0438331193203ac986883b0526040492880fb0bfe02b207dc11f21aa10840f283d101f605c46c38d6b1b5204148d54171806219fc1bc8da481f700c422f839681d7002c08f80870662180c07540f387da10742bc40878226002c043847301e6047c9ae80311e9a3d04080903d01f605c4857812282e3002c08f803101b619fc1c2922f1836381207dc11f01b610840f281710cfe48bc07d8dae82e3235407d8da6810f002c079811f0d4e0bfc0438397066e3d3409188a90842079463f4123a336399c6644087810e044e0059361023d021e1aa8357001603cc1ba833f023e197417f828b26ba036c3538fd505a203ac2ae85130d42182c8cd84510c0215b41e885fd000a39f404340f38016047c35380f305fe1b7c9868293195103ce005811f0062132c9ae86a708e603cc1c986df067e1e7c986801311aa0a4c9b688c31bbe22a41c140f38016047c01880db0d4e19fc0798eed245e230c46c82b7046a4c341628e0481e70e6419b930d052632d2019c3cd023e002e06d803302ce1a9c0d28339241a157405991d9064e05c422c807d2526002c07983cd05fe19fc7ee8f030ecd03ce0d2803301b60ce40ae87bd286a1ad4917814a80cf010c079403381b6069419c815d241a1a9c019808b011a02c4886839d00ce0bfc20640678672069435380db241a00cc058839d060e036c0d2833902ba1a9c9068033016244341ce8067011a061443c80f705d60b840b981930b86048a019c0db034a0ce40ae920d022600cc35a814b19de059c0c286a702ee05f418380f7026600241ef807c82ef036c0d2833902ba044c01986b502960f5467740338672069490686a702e20f340e881a510f21f8c0b3920d0d4e0de417f867f0cee0c9c0198767276e0a8c14183410c720e7c439403383ca00cc302807c8227036c0e881a5067205740c2816710f21a9c80e83990d6a3d34155827b064e044c33f85c3024605dc0ef820b245e07d2105c58703c907d633f8543191209b443b8585075d077e06d920d20ba17f2089c167034a1a9c19c83990556036c0ae81851e9a09ec13b920d20ba407435a88690b8605dc08986330bf9044e06d833902ba06141cc8f4d0b8605dc82e811305fa18ec2fe41dd8152075c04a41d1834a0ce40ae803102961ad44bf41cf811a170a0b8c39d037602c41288170839b33e46758c64838f13a43ef86828187141428380c28387065c98a409787f6025a0dec3ff012d06d61fe8096834f135404b41a187c6025a0cfc4ef096d04ce27781328003140400041998a0600020cbc42f000106562198000830710d4000417d8a4600020bbc4f900010496092800082db12cc000416b896a0002062c2bb0189055655e8b8882a3195c374406b80aa01aa098c19b046d04b697c84d88253059c43f40a58116) (q (ReplayFast.packedGroup 6 0x44e0058b28822319f400a410d80163ee2084c7eb07ed0416316801480e30cec1478163037601c415840bf801602fa03bc00b00ee005203fc00b002a00fc03bc07f272e063403b92648207212400a405d8016017403f40fb80160054351807f01f6267c3e68e3681f70a3407840f98122258207bc00b060103ce048896681e3024449d40eb812222b2074c00b250a01fa070c00b1615037e01f80d9053a011452780cd002a002c65888490551011600a829d0c421e0c3818045019a499c4c540d9801601fa066c0911251031e2428616818723ec9b980150ce6160406540c1802a08ac88e83a30baa048a05ec1e51b4902c600a84cb114902b60058141081102ae00581e50a6e05041548c7c815300542b385ff0d46192431490f3082246a429340a78086290a048c03f002700c40098a55002a002c0488b0315521a8c04a8b8904e22e3495889e10c0e0834199822101bd025600586e500fd024600a800b155201fc0488151171a09c47c18b888123002c03f87270e7e3be2009c031014e27f405380910026230c005801500fe0d140c780f1250e42ec28d873d0e7e1db4393908705ae189c0f98a51236202540794013802a002c03f8345014e00c4527827100262942053c015001601fc01880a7068a0ad40548cd7015a09c4055829d022a2772056c00b00fe246c47940ab80160054351827121260ccc005807f068a0a74009908b15c6182c6fe928a8153029c005856b00fd029e00a800b006201fc0538aa304e22a94890860d160602a418a899e8153005435183dc814f0054005803100fe1a8c40092a5133e29dc1069128807b39f474283b3007a0fa2052c00b00fe293c5c490d523322b82042c17f002a002c6e08fc10d4606a42e18085032e50a2018c00b0062295403f88c3031e481c2848095801601fc14e91010e821af48ba903b0c16070c52840318016025403f80a5031e029c0188f6a814f0054005807f031e00fc351829d1046440439e870f1d7e07c40a389db041a2b82052c00b002a00fc351807f11e623e47028801254a22e404bc20d11b1025600a800b007e08e4351807f012a23e4702829d012e050c1dc813f0e7a4b340524097802a002c03f803f0d46039411c8095053a381430280972021029646c870f1d7e08340a388b8812f002c61382a91e2e093c1348c01028a307a04ac00b012201fc0c780dd034e1b9c8804093802a30e4614867f18690246005807f14920394476829d031e03746148c1f242a309a028c00b00fe2954018c1f1222d002e01f816701220054018805105fe002c0b383810125002e0b3800a8083039461c400b802a002c02882ff00820254135899e812b005400580310082132c15a9083046a1c7c4ea86bf0219024e00a805105fe010446788b9256223d2048c1e5012210fc0204091802a00c422f805080d30394614405180d20394028803e811f154401f408989e60002034c39500d1021e15b82b5150101a61038015010e022403483d106721a941ce8fdd1e9a0e5c0f6814d09563a12034c0150d4a0ce41cb839d0112021c0f684ed002a42bc00a83390d4a0e747a68089010e3f740344089802a0e1c00a808905a5010600a8387002a00c4047867f00820394272800b1871023e00a804101ca00c42728051801630a2020c015118600c427280410d4a0ce40b381a5011e085c80e8c4b1fba15740c58091029a488c028409189063e747d68c7119dd023e00a803109ca0ce417f80d90cfe06940b388c300821a949178c711f36487c3b8824b1e0601b47ee87668083005401886a500820ce4103808711861394044867f05fe036480881e519120a549d392828113005419c81691895021e1c38014808300541c380150112021c0478a4f0c0a4e3c13e80410849023e0448087149e00549c782b88113021c5248a4f14a218140d0803f001603948268c2e810f00541c380150062139400580e50aee0b140f28807054100e601c913a80ef0054660867f19e101ce88d84a6807b39f474281cd003e00f2036ccf119b2025c672406987ea0532028c16300a236fa025c0cb11f500be64782a71bee12ec9f9402b988e32f41658029897a2db2011c01507ca1db43c087730e861a8c8ef4015815200bc00a820700ed00560118077002a002c01f401580ee012c03b802b00ee0ce4014803f00da06ec0d2866102523adc94b9365002a1c5c058806900e6407c7208ded0a26188c627402980ee044424e8077002a00fc03691fd03e20cfc3808ded051600a203bc02f00e6021c04a808700ee01b414686a901520cec03f815902760d0c05480890e7a4c12044c60306761cb41118f990346067410886452569021e03f80a90046131c036407d83e623f203dc0d7033d01d60d18cec80d73c440df8aa080a70f4473e83ef075206ca027cfaf04fa0f42024ccbb012e32f2023c22126860b0c72386cd09020ccc1958603025a49dc73381971fe100f60bc92768053076c1074023804617fc0354023807e00f40f580470c02008c19a868d034a04c407b804900a615b4014863705823c0c027848b0da6170a027c1a5007a0cd42a1911106424d940344029807a011c300804f01ee01242b6868d004604c40d28029014a01d42458fd5060e13aa03ac5c31daa121c7a685fd064637b2029c07d0ab5013e023860100f6141c0114047864e) (ReplayFast.packedGroup 6 0x151c033802d006e3a141fa800d04e2071c2de87eb1b1a0664158843b0466089c00581611976331428d8a7e806f002c0b0814d1982027c24281711b0500b6016802f83e232e2016c00b02c2054c74283f504e2071c3f585bd19721b3c6c6402b866a054c2ae83c102ba120c0c285c28053008419a8231001605842a18551047e00ac0148cb903e200b40ca93351f361dc44a2402d83e2002c2a88335046205840b180b322ad00ae7c88477001a31c409581628053002c0588c47198a32a465e836b09860382010c143036232e200dc00b02c2054c638801b00920fcc7428147038e16f404f808d027e16bc01b8d8c8037002c0b080c3198d002e0168029007e05a400d811f03ca103c10b802f010e002c661802b1b1a00840e593b709720a62016c02d007d00be00d8128805b0a2400d8129005a06246238cc300ca32a425e802e80cb00a4016854b0512062470a801b0252021c946824f1bb100b600d8129010e00b4654802f03420192017c01b04d100b600d80290252021c946802d04d23762016c029010e4a347018e0102a6046431a8289001612ec28d802d1af100a60438cc1018e0a2401f8169023e00a4010402b80360794094829504d2366a014c1530a26155a010c01b03ca04a400580210492366c941861f0375008600d812900164b5c0328d9b03b2389a00dc2890036008404e81008043008400d904500d6021c07f8101003e034404d83f721f2185c65c82cb039d00863cf801b8042021c035801b03e23e240868cc301160fdc015401b807e006c0108087035a01ac0a981690352046408f86371ffe00a49a287791b1900a60df8cb880370084043806b005202041fb801b003e003401f8169023e1fac0739345197206fc0178d8c8117331c6c6811f0fd50206014800b011a027423b848319823834040813d1c2a331465c8539046d02062418477051500a6040806b010e00840148333007e054c08c8637268605cc1238d8c810301ac043802100520ccc898802f844a08ec0178225011602d401f815327b500be40593430c6e0202014cc8f001600a40f681cf1b8600bc08f851325ae0742014cd75247e37c40148df48043021c0638cc1001600fc0a98021044a0964126820d031632e2010c087018e330494680ad004217842c7806b1b19031e244814e80d701ac14481fd018e035c0a3821f0232017c55040d78512080438c9302818f089411d8f5080d70a240fe88cd028e087c08c868d0d1e3b4403540ad836a330a005c00b010e00fc10b83e102ca323a005c00b010f051c040c2810231002e005811300e70a746544047831a0692005c00b004305a401f400b810201cc08f80ad0042323c0f9800b0136022c6c682cb03a60a1c01f82170352281455d8047010e382a040c073023e0084005809f02123632039c0210016027c04585e11986363406b858f198232a40da8dc5095a05041ed8fe5043500860058283050a41dc04f828900e6008492085e0804337546ed82010392008483b811f015a4d0c1fb92631ae207b2039c00b0512080414293030281002e00582890405002e6638d8d1986002c8d480c7198209fc040811f03d202b40e081c50c064f02005ccc7191e07cc66482cb1952002c0a5821702321a3430c8cc1081e14ac03940ad83ca14dc056414f837a053a10ac71906a638a2016d0450059072e83b9375042a0a140a581cb26361a3408c407388ee0f6c039421382a6156a0dec29b037a084c65e429b9986009465d42999c0e1a646f841bd837a330a0daccbd036a32ea06bc025037a32ec7b38cbc81ab035c06a81b88517054c2ab4289842e00fa140c153007d09f6655827d04e909fe0de8cbc84fb06d4656427b812225a2065c2e304a900e617182f6803331c491180190071012e9b98581009500de0658f088017002c01b404f801619b200ac04f002909de1d1801480cb002c032423184620052138c015001609c213ac30f0029041e083801484e7002c394426b80163ef2134c00b1371099e005907e84c3002c7b7425f92f600520a0c00b02810976005867084b7002c39a425980161caa127c00b116d093600591bc8497002c3644249801626f2122c00b0a91090e9158014847f002c8f1423d8016093211dc00b1e8908e6005890c846f002c469423380162a6a113c00b153108960058f168447002c49b421f8d0e005210ec00b25fd086e0059102843341ac00a4217a27a0052107c8a90029081e667801483eb002c40241f180162ba20f6c00b0e3507ae00592ee83cf002c6e041df8016108a0eec00b1e4505ee005817a83ab002c7e041d1801626ca0e7c00b11c1070e0058753002906fe00588ca82ab002c0aa41bb8016388a0d8c00b160506b6005925e8353499c00a41a5a4ca00520cdd2490029066600590f4801f002c00741978016326a0cac00b2381064e3c280148317002c43741839fc600520c0c7b5002905f6671801482ef229c00a4173989600520b8c00b1e1905ae0058fca82d31a2400a416780160cf20b0c4e10029057e340801482b319ec00a41538d4600520a8c6730029052e32e8014828f196c00a414580160d8a0a1c00b06bd04fe00582ae827b002c0d8413b801606a209cc00b035904c60058a2a825f175400a412d8bb20052094c00b0551047e2ed8014823b19fc00a41198d0a005208ac00b130d)))) (q (q (ReplayFast.packedGroup 6 0x70c265818d05760ccc104830d03ce0484092819f0072273c19f80d906de141c39d8b4501da2d4200cc029028e066c0038e7d0a8e070c2b680370002035400c82bb004e0824186819f00ce079a00cc56d028e03548c9856d033a068c0178dc90a9e17f2003c005028e066c0e18029002a0444071800b04de0f440038019033a068c0328030803300140a3819b005204440058019002a070c071837f187209bc01a83d103c2075400b930d03663abc0b88256806f015c02d80008063372418993b2802b00fc00a8147033606740d192d31b92090a00ac005005204440a3813904c2079c0e1819b0a8e00f40718571001617fc15681e1007600540e981e3041a004e0098091019a03646cf894a805f051c2b689f68053051c008400f853a0362004c0290252002400b800da61a08e46134009801a0014004802f025e00a40f2812902b2052c31e800f015600c462482fd1eb216dc18981ab181221ac01b929080630014014812f03ca04a4018400f800a00a409781e50252003c018c2e713d9003e002802f025a091424d819d016e0024097802903ca04a40ac814b18920bf40fd83e70fd21d7c9238c0903e900360028029025e079409480cb13d900260028159005200bc00481570635002600280af04ba04bc0f2812902b2052c09c8079001e09ac09d8009001a0bf40bf93eb0196113c8dc402f825a04bc1e88029006200fc0d181e50252013c24480f5010600bc13e8a2504d1013e096812f07a2002c2de89ec806304bc0f28129025a052c0f38737001e0f44186800a805300140968159025e014401881e70e6e052c1e8800b005206340274051831a0a3c106804f819a02540524049834e03e2018c00502b20a32017c1a716d60174524402d825a16d4132800a805701445c4402985760c3200ec0f70009006e01888ac802f08ac00b80d9052203940948c26802f036400b936d045604a400d82912336028c08582748037230c148935d10ce40ea00bc0170036435437280cc803704bc1564017800a1fdc115824b01ee07947fa85ff025e05dc7db84d105ea15c406780118502057a007c00501ca0aec0b382e305ca0af44bf813903aa08a4007860102e5003e072897f26d630244ec400b800a0efc08e806c800b005c03080db001e00fc10c800b02c200142f08029003600ac008823b003a16dc664802d09363604660402b9ada003a00dc6b51e6203f4112806b01b645346548c6d18be0a7409b804e8023001403080db007e004404d802b003608ac017819703be45346778276805f08ac014800500c2036c007803f00160584179802f1f26017c0a6905f19de0f0c13b402f807e0014014806101b600b465c821d005d006e11280db003607946778c7f033a1082015c00f02962242008c029001600fc0b0800f043200142f0806101b6054c0088f07005600b41068c7f06261082016c00b02c20f440a68cbb20be33bc01940118052002c01f8161001e086400285e100c2036c0a58223037200b40fd82ef005601241338129002205c40a68cef01820f42015c00b02c2003c10c85e103f641f40f28f9300be08ac0a6905f0de233bc019802a809332e4024805900aa1f5411781f48093001403080db007e028401787e900ea33bc00d402f80c24d740c8834301b100b6007817d05e60a1c0a24029801600fc0b0800f043200142f0814b0b7a16bc2da802f004e00740c087eb1b1a08940ee8048803b003c0a5802f004e02741398048800b003c01f800b02c2054c0a5820f0ace00741fa8349013a0aec0028028803b00fc0a9820f001e018410c801d0b1e162c01690d9233601a411d812280d3363410a8cc8805b003c01f8219003a162c2c7856702a6083c09481f71b19007601f8153041e018406d800b02c2053482f801d19de00b40818129049e32a2016c00b007e018406d8161029a417c00e8cef1186466c2e681eb19920a740d68dd8803b00fc0058161029a417c2a1801700c2036c35a80fd0112026c93891a902b601a200bc061007e054c00b820f005a0074007814b04c6046c05d402d807e01842b38017801e002c0b082bf043217841d38b43002e00bc6c68193068e09e40b5814c802f003c005816116860e9c10c85e10012007c00b80db029607ec2d885bd024e053463f80d320be32ec677802d0065018601f8061185206a40724061801e00fc10c800b02c2054c094807300c2083c61480c31f3631c40c3877107e616646c6814d0c0a37140ff4073825215dc035c1e518fe01cc0dd4069a3363322032c28f07a1004e009896c80c304a41248ca8809300141794037868606ea017c389001d00b648e826d043a4352015c00f059e35dc6ad8d2700c2362a014c00f013e09cc1034001839a0002007c00f2312040407f809b003a0344663802904aa0812014c00f020203fc663800b001e46240688151037208942c18d8c804338740f2401b83ca09b41278d9a801f00fc00780e5185200840a9820f001e4d74239801b21aa00a401588c2805315ac0f540218042002c0b08029005e0fd2014c00b001e00a4239936d0042058401585cd1be207cc41e402b801e235465c819504d500a600780688043003c0728c2900374d74239834501b1003e010800f198e08c4005816102a6162c18983d0801f00840078231001605840a980291982053400d8e7d0056) (ReplayFast.packedGroup 6 0x3c01f81031159003e0078007007e040c0088048801f000c00680070b3a00fc08180e5186a466c007802e802b04d40484007800e005c00d8007800e278400381410252004c0eb801503ca31f200ac013000e05040eb8129002a1c743a088f901b23c7c8d28274802b1c4c35e8098800f183400980d9000e0ad41a2807c800f005406c8007003e26b4001800d0045007e1408312802b4cec06c40078c1a00142ce80130042001c06c860d0026075c4cf829d0b260cfc1a18507029226b2003c0d90c1a193c5f9800713b62a8c5708291057600542c9400781b2000c008829d001a0364306864f17e6001c021803f0a0e0b349cb801f01b606341e089ac804303644e680030522075c473800d005e018c051400581b20014306801302ea38b200ac50703f10016009800501b2005437189e0802b06a401f4013802600a400a8011020a29aa00ac02901b2000c0068015006204bc14e8021007e0a2c538851301be029c3028b6d273e28541068231002e2652010c0d9000600c4097829d004209d411d8225035a02e44059240806300fc014801314d60004001800d034a230c001800d00420364009829d005229ac000801504ea31cc0948241031e0a3c498402f84ea06b467b402981b20a7401082750052167401081ad0006003467b40298006003406c829d007e054c2ce80210026182c3068a6f023e17fc2b380a924820f6c83b802923ea05ac0b8855e805336ec2d08de8804f1784001402180422952011c01f007d0086010802301b2132c001812f023e136c4c5801f14a1008e0098a4e8043000c0098a4f023e136c08180cc803f0a44327860d2076028c3bf818d04263904812401380260364001800d131600fc0118a510002069424480448027000c00a828d0199004608f8002801700340014007807e003438e8ebf0d7a1cf431083710912011a002c09112d9000e00188f9003a000c00280d9007e001c1278129035e230c6cf8da511b23fd47218f091ab200bc118810f0416049403d8182800f000c00e80d9000a230c15681d31b3e2364037804c800b00fc00180d911f2054c00380050006230c005846b012d002e00188c3000a001c0a9800b06264a9446c400b800622f414b812904da02f2003c0d9053a00fc00e82cf00060094002819b07a200cc6f3823b044a04a412c833b000e387c0b983f51d0a0ec47d68043047a09440008c71110a03ba002c0eb000700740a580110072002c00280dd003a052c01f819b0022000c009833b1082036c03a815301b20a7437282750476089403886cf21b203140aa8cd0802703644af8043053a01fc12c8274800700740a5803f02a6057c0cd800b01b608340018013035e007a001c003223a08742a88020800b00fc00e80d902a6052c0af819b00222954013833f00160d0c01480010aa2037c0218031000a282c14e828f025209d2018c153005e06441068a3a8053295401383430296004419f800b01b648bc35a8029005e43ec0c84029a29a00f2002c3350009009e014803f004e00ec4fe402f802e4c32013c0270016036c098935d00ea0a7465a8cd104f204fa013c00b01b627f40748001004d00b6081803e80170094018800b01b1004626580108017009401f815302be132c017829d012600d40168c71047600dc1e882591d0a002a017c01d005e00ee0a58129007e054c0af84cb0076052c01f815302be132c01ec129006900ee08a829304e900de61c810301c900be01780d8806b0a7413a402f807e054c014802f006a052c0af84cb006e00e6094800f04e900de301803f00820cec0b94035953a03c43288035046200dc4cf85ff0c022a8c54b80fb0886220201bc1a901e100d60d88a77180a3adc10887171d7e390439e869d0ede36543058aa5256a267a017c02901b22aa4017803f16a20a740a5819b008601dc12c8cb48063066c01f402f807e0a740a9802d996a30e4094828f01c900269818603001a2a349eb900106b20ccc110802d00124e34788817112fd00b6301822103dd00ae199811680530b3c00e4005820e0012013c7d7000900961258004802b0564002400d823a0012004c2e9000900060028009002a0004096812f023a0f441df85bd001a009c0128caa804f0034000812d002a04bc00483d1005a335430c8cda801b0014000811d025a0054097800907a20efc2de800f001a32cc012c1291cd6099c11d86cf02dd0036000812d002a009403f40098012039405f8017001a0014000811d001200fc0ac80150aae1824042401f81e603340ed80128037024448b4009803a0014000812d025e006c5a18159051e225408e81470096007c7988008803f04a4127826d18f9006e0028001023a04b400a83bf0b6a39f498a4015800a0004097812d002a047405b808304820f4400d4019819a01740794015803e006400a401f800a00048318489025e063400781e518fa3d540dd401b801e09f200cc005000205641474015800a0004096824501ee39bc0ac811d02f60394004801a800300a40478000800f106c0054001807e00540148147031a070c0cd8547000e39f400c80531ee200040bc825d004e001473e8001028e0364015807f003e0fa431c816d21c642841738cd106862b540db8e18803f04cc00f83a7060a3a1411d8766804f001401481470336151c0038e7d002a006402980011ee2)) (q (ReplayFast.packedGroup 3 0x2a34094400d8002001c00b8013000a1b945788343177d001e008800181b20004009803f000604bc002829d04f6001c09489dd046a075c15b8c7d15c608b411840078002000c0978005005a09ea000c01301b2006401f801b0006003400980270002001c06c82130a260b645518003001a069424480d9053a468419f815502920cd412d8507002a31f45a5800f197d006e001800d0026009c00080d9007e03240d240198dca2e2200bc28104bd00561408252801f0a041884007804e0a0401f8003001a00042af84890031001606c803f001e00740128015000e00140d489810b3a448419f834300562542007c015000e) (q (ReplayFast.packedGroup 1 0x4003800d199a000c00b829d196604a40868225035a077400980050dca0024487400d802600143728001000e003419f8017177e0a741a28cb31572) (ReplayFast.packedGroup 0 0x6000400380d90026001426580170dca2e12001c00b01b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31944 : (runProg 6 (evenMask 217) (s31944,get4 s31944 0) p31944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h42 h46 h52 h56 h64 h68 h76 h84 h90 h106 h107 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31944 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4190 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R Z5319 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1829,(R (R Z6713 u4 4) u68 68),Z1829,Z1829⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7750 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z298,(R (R Z4566 u42 42) u106 106),Z298,Z298⟩,⟨(R u71 Z1171 71),(R Z5430 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R (R Z6799 u4 4) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3118⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4871 u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5598 u42 42) u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6920,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3509⟩,⟨⟨(R u71 Z742 71),(R Z5046 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,(R (R Z5772 u42 42) u106 106),Z1641,Z1641⟩,⟨Z2589,Z7268,Z2589,Z2589⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4265 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R (R Z5343 u90 90) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1870 u68 68),(R (R Z6734 u4 4) u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7815 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4650,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1202 56),(R (R Z5466 u42 42) u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2069,(R (R Z6822 u4 4) u68 68),Z2069,Z2069⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z631,(R Z4938 u90 90),Z631,Z631⟩,⟨Z1485,Z5630,Z1485,Z1485⟩,⟨Z2426,(R Z6982 u28 28),Z2426,Z2426⟩,Z3570⟩,⟨⟨Z798,(R Z5213 u107 107),Z798,Z798⟩,⟨(R u1 Z1669 1),(R (R Z5806 u107 107) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2632,Z7516,Z2632,Z2632⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4332 u42 42) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R Z5367 u90 90),Z1105,Z1105⟩,⟨Z1931,(R (R Z6751 u4 4) u68 68),Z1931,Z1931⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z4787 u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R Z5511 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,(R (R (R Z6843 u4 4) u28 28) u68 68),Z2204,Z2204⟩,Z3339⟩,⟨⟨Z663,Z4960,Z663,Z663⟩,⟨Z1554,(R (R (R Z5671 u42 42) u106 106) u127 127),Z1554,Z1554⟩,⟨(R Z2479 u64 64),Z7046,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3617⟩,⟨⟨(R u65 Z843 65),Z5245,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1737 u42 42),(R Z5868 u127 127),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2655,(R Z7594 u28 28),Z2655,Z2655⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨Z268,(R Z4467 u127 127),Z268,Z268⟩,⟨Z1128,(R Z5392 u90 90),Z1128,Z1128⟩,⟨(R Z1974 u110 110),(R (R Z6772 u4 4) u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4837 u76 76) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1368,(R (R Z5545 u42 42) u106 106),Z1368,Z1368⟩,⟨Z2285,(R (R Z6865 u4 4) u68 68),Z2285,Z2285⟩,Z3425⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5012 u42 42) u106 106) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1602 u127 127),Z5738,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2507,Z7154,Z2507,Z2507⟩,Z3754⟩,⟨⟨Z909,(R (R (R Z5276 u42 42) u106 106) u127 127),Z909,Z909⟩,⟨Z1770,(R (R Z6014 u4 4) u68 68),Z1770,Z1770⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7696 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4208,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5328 u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1845,(R (R Z6717 u4 4) u68 68),Z1845,Z1845⟩,⟨(R u126 Z2818 126),(R Z7754 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4582 u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1177,Z5435,Z1177,Z1177⟩,⟨Z2030,(R (R (R Z6804 u4 4) u52 52) u68 68),Z2030,Z2030⟩,Z3123⟩,⟨⟨Z553,(R Z4878 u76 76),Z553,Z553⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5607 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6925,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3517⟩,⟨⟨(R u71 Z749 71),(R Z5196 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1646,(R (R (R Z5778 u42 42) u106 106) u127 127),Z1646,Z1646⟩,⟨Z2596,(R Z7409 u52 52),Z2596,Z2596⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4275 u42 42) u90 90) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,(R Z5350 u90 90),Z1070,Z1070⟩,⟨(R u117 Z1900 117),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7847,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4686,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5472 u42 42) u106 106) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),(R (R (R Z6829 u4 4) u28 28) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z641,(R (R (R Z4942 u42 42) u90 90) u106 106),Z641,Z641⟩,⟨(R Z1496 u125 125),(R Z5646 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2449 u107 107),(R Z6995 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3579⟩,⟨⟨(R Z805 u76 76),Z5222,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1689 65),Z5818,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2637 u52 52),(R Z7523 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4366 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R (R (R (R Z5373 u42 42) u90 90) u106 106) u107 107),Z1110,Z1110⟩,⟨(R u46 Z1942 46),(R (R Z6755 u4 4) u68 68),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4793 u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5516,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2212,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2212,Z2212⟩,Z3375⟩,⟨⟨Z679,Z4968,Z679,Z679⟩,⟨Z1571,(R (R Z5710 u42 42) u106 106),Z1571,Z1571⟩,⟨Z2488,Z7082,Z2488,Z2488⟩,Z3641⟩,⟨⟨(R u65 Z851 65),Z5256,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,(R (R Z5966 u4 4) u68 68),Z1750,Z1750⟩,⟨Z2660,(R Z7628 u52 52),Z2660,Z2660⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨Z286,Z4486,Z286,Z286⟩,⟨(R u7 Z1139 7),(R (R Z5402 u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),(R (R Z6780 u4 4) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4850 u76 76) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1373,(R (R Z5558 u107 107) u127 127),Z1373,Z1373⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z6870 u4 4) u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3437⟩,⟨⟨(R u7 Z713 7),(R (R Z5016 u42 42) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R (R (R Z5754 u42 42) u106 106) u107 107),Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z7204,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5286,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1788,Z6114,Z1788,Z1788⟩,⟨(R u117 Z2749 117),Z7714,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4229,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5332 u90 90),Z1023,Z1023⟩,⟨Z1855,(R (R (R Z6721 u4 4) u28 28) u68 68),Z1855,Z1855⟩,⟨(R u56 Z2834 56),(R Z7765 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4590 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1193 20),(R (R Z5444 u42 42) u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u56 Z2044 56),(R (R Z6810 u4 4) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3204 126)⟩,⟨⟨Z599,(R Z4921 u90 90),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5611 u42 42) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6931,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3530⟩,⟨⟨Z775,(R Z5201 u90 90),Z775,Z775⟩,⟨Z1652,(R Z5790 u107 107),Z1652,Z1652⟩,⟨Z2605,Z7494,Z2605,Z2605⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4286 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R Z5354 u90 90) u107 107),Z1082,Z1082⟩,⟨(R u117 Z1909 117),(R (R Z6742 u4 4) u68 68),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z363 71),(R Z4746 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5482,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),(R (R Z6834 u4 4) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3320⟩,⟨⟨Z649,(R Z4946 u90 90),Z649,Z649⟩,⟨(R u126 Z1530 126),Z5661,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7022,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3594⟩,⟨⟨(R Z809 u76 76),Z5229,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5827 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,(R Z7544 u52 52),Z2643,Z2643⟩,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4384 u42 42) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R (R (R Z5377 u42 42) u90 90) u106 106),Z1118,Z1118⟩,⟨Z1956,(R (R Z6759 u4 4) u68 68),Z1956,Z1956⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4804 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,Z5525,Z1355,Z1355⟩,⟨Z2249,(R (R (R Z6854 u4 4) u52 52) u68 68),Z2249,Z2249⟩,Z3385⟩,⟨⟨Z684,Z4973,Z684,Z684⟩,⟨Z1581,(R (R (R Z5716 u42 42) u106 106) u127 127),Z1581,Z1581⟩,⟨Z2498,Z7091,Z2498,Z2498⟩,Z3656⟩,⟨⟨Z859,Z5260,Z859,Z859⟩,⟨(R Z1759 u106 106),(R (R Z5982 u4 4) u68 68),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2664,(R Z7641 u52 52),Z2664,Z2664⟩,(R (R (R Z4012 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨Z290,(R (R Z4515 u42 42) u106 106),Z290,Z290⟩,⟨(R u7 Z1148 7),(R (R Z5411 u90 90) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R (R Z6786 u4 4) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3104⟩,⟨⟨Z503,(R (R (R Z4861 u42 42) u76 76) u106 106),Z503,Z503⟩,⟨Z1384,Z5572,Z1384,Z1384⟩,⟨(R u46 Z2299 46),(R (R (R Z6876 u4 4) u52 52) u68 68),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3447⟩,⟨⟨(R u7 Z720 7),(R Z5023 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5760 u42 42) u106 106) u107 107) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z7238 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3780⟩,⟨⟨(R u20 Z922 20),(R Z5302 u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1814,Z6150,Z1814,Z1814⟩,⟨(R u117 Z2761 117),(R Z7734 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4251 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1047 u53 53),(R (R Z5339 u90 90) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1866 u68 68),(R (R (R Z6729 u4 4) u52 52) u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u56 Z2888 56),(R Z7774 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4614 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1198 56),(R Z5455 u107 107),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2057,(R (R Z6815 u4 4) u68 68),Z2057,Z2057⟩,Z3231⟩,⟨⟨Z625,Z4929,Z625,Z625⟩,⟨Z1475,(R Z5623 u107 107),Z1475,Z1475⟩,⟨Z2407,(R Z6957 u52 52),Z2407,Z2407⟩,Z3564⟩,⟨⟨Z783,(R (R Z5207 u90 90) u127 127),Z783,Z783⟩,⟨Z1656,(R Z5796 u107 107),Z1656,Z1656⟩,⟨Z2611,(R Z7510 u52 52),Z2611,Z2611⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4318,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5362 u90 90) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1924,(R (R (R Z6746 u4 4) u52 52) u68 68),Z1924,Z1924⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4774 u42 42) u76 76) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),Z5494,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R (R (R Z6839 u4 4) u28 28) u68 68),Z2194,Z2194⟩,Z3326⟩,⟨⟨Z654,Z4953,Z654,Z654⟩,⟨(R u126 Z1542 126),(R (R Z5665 u42 42) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2459,Z7039,Z2459,Z2459⟩,Z3613⟩,⟨⟨(R u1 Z823 1),(R Z5238 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R Z5842 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,(R Z7578 u28 28),Z2647,Z2647⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4431 u42 42) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R (R Z5384 u90 90) u107 107),Z1124,Z1124⟩,⟨Z1966,(R (R Z6764 u4 4) u68 68),Z1966,Z1966⟩,(R u57 Z3034 57)⟩,⟨⟨Z436,(R (R (R Z4816 u42 42) u76 76) u106 106),Z436,Z436⟩,⟨(R Z1363 u28 28),Z5536,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,(R (R (R Z6861 u4 4) u52 52) u68 68),Z2259,Z2259⟩,Z3413⟩,⟨⟨Z695,Z4983,Z695,Z695⟩,⟨Z1590,Z5726,Z1590,Z1590⟩,⟨(R Z2502 u110 110),(R Z7126 u52 52),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3696⟩,⟨⟨(R u20 Z877 20),(R (R Z5270 u42 42) u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1763 u106 106),(R (R Z5998 u4 4) u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2700,(R Z7690 u28 28),Z2700,Z2700⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨Z294,(R (R (R Z4556 u42 42) u106 106) u107 107),Z294,Z294⟩,⟨(R u71 Z1163 71),(R Z5422 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),(R (R Z6793 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3114⟩,⟨⟨Z519,(R (R (R (R Z4867 u42 42) u76 76) u106 106) u127 127),Z519,Z519⟩,⟨Z1391,(R (R Z5588 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2336,(R (R (R Z6881 u4 4) u52 52) u68 68),Z2336,Z2336⟩,Z3472⟩,⟨⟨(R u71 Z733 71),Z5031,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,(R (R Z5766 u42 42) u106 106),Z1637,Z1637⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7250 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3787⟩,⟨⟨Z958,(R Z5315 u90 90),Z958,Z958⟩,⟨Z1818,(R Z6394 u52 52),Z1818,Z1818⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z7739 u28 28) u52 52),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4198,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u84 84),(R Z5321 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1839 u52 52),(R (R Z6714 u4 4) u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7751 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4567 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5431,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R (R Z6800 u4 4) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3119⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4875 u76 76) u107 107) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5599 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6921,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3510⟩,⟨⟨(R u71 Z745 71),(R Z5193 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1642,(R (R (R Z5773 u42 42) u106 106) u127 127),Z1642,Z1642⟩,⟨Z2590,(R Z7290 u52 52),Z2590,Z2590⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4266 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R Z5344 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,(R (R Z6735 u4 4) u68 68),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z7817 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4654,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,(R (R Z5467 u42 42) u106 106),Z1210,Z1210⟩,⟨Z2071,(R (R Z6823 u4 4) u68 68),Z2071,Z2071⟩,(R u126 Z3302 126)⟩,⟨⟨Z632,(R Z4939 u90 90),Z632,Z632⟩,⟨Z1487,(R Z5631 u127 127),Z1487,Z1487⟩,⟨Z2429,Z6988,Z2429,Z2429⟩,Z3572⟩,⟨⟨Z799,Z5214,Z799,Z799⟩,⟨(R u1 Z1672 1),(R (R Z5810 u107 107) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2633,Z7518,Z2633,Z2633⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,(R Z5368 u90 90),Z1107,Z1107⟩,⟨(R u46 Z1935 46),(R (R Z6752 u4 4) u68 68),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z401 1),(R (R (R (R Z4789 u42 42) u76 76) u90 90) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),(R Z5512 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R (R (R Z6844 u4 4) u28 28) u68 68),Z2207,Z2207⟩,Z3341⟩,⟨⟨(R u46 Z665 46),(R Z4965 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1557,Z5691,Z1557,Z1557⟩,⟨Z2485,Z7068,Z2485,Z2485⟩,Z3619⟩,⟨⟨(R u65 Z845 65),(R Z5246 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1739,(R (R Z5954 u4 4) u68 68),Z1739,Z1739⟩,⟨Z2657,(R (R Z7595 u28 28) u52 52),Z2657,Z2657⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨Z269,(R (R Z4474 u42 42) u106 106),Z269,Z269⟩,⟨Z1129,(R Z5395 u90 90),Z1129,Z1129⟩,⟨(R Z1975 u110 110),(R (R Z6775 u4 4) u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3071⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z4839 u42 42) u76 76) u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1369,(R (R Z5546 u42 42) u106 106),Z1369,Z1369⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z6866 u4 4) u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3427⟩,⟨⟨(R Z704 u110 110),(R (R Z5013 u42 42) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1603 u127 127),(R Z5742 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2509 57),Z7159,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5279 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1773,(R (R Z6018 u4 4) u68 68),Z1773,Z1773⟩,⟨(R (R Z2717 u84 84) u120 120),Z7698,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4210,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R Z5329 u90 90),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨Z1846,(R (R Z6718 u4 4) u68 68),Z1846,Z1846⟩,⟨Z2825,(R Z7760 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4583 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5437,Z1182,Z1182⟩,⟨(R u56 Z2036 56),(R (R Z6805 u4 4) u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u126 Z3200 126)⟩,⟨⟨Z559,(R (R Z4882 u76 76) u127 127),Z559,Z559⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5608 u42 42) u106 106) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6926,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3519⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5198 u42 42) u90 90) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,(R (R Z5781 u42 42) u106 106),Z1649,Z1649⟩,⟨Z2598,(R Z7445 u28 28),Z2598,Z2598⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4276 u42 42) u90 90) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R (R Z5351 u90 90) u127 127),Z1076,Z1076⟩,⟨Z1902,(R (R Z6739 u4 4) u68 68),Z1902,Z1902⟩,⟨(R u121 Z2949 121),Z7850,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4736 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5475 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2080 u120 120),(R (R Z6831 u4 4) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3317⟩,⟨⟨Z644,(R (R Z4943 u90 90) u107 107),Z644,Z644⟩,⟨(R Z1497 u125 125),(R Z5652 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6996 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3589⟩,⟨⟨(R Z806 u76 76),Z5223,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1692 65),Z5821,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2638 u52 52),(R (R Z7529 u28 28) u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3884⟩⟩,⟨⟨⟨Z194,Z4374,Z194,Z194⟩,⟨Z1114,(R (R (R Z5374 u42 42) u90 90) u106 106),Z1114,Z1114⟩,⟨Z1951,(R (R Z6756 u4 4) u68 68),Z1951,Z1951⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z421 65),(R Z4799 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5521,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2242,(R (R Z6849 u4 4) u68 68),Z2242,Z2242⟩,Z3380⟩,⟨⟨Z680,(R (R Z4969 u42 42) u106 106),Z680,Z680⟩,⟨Z1574,(R (R Z5711 u42 42) u106 106),Z1574,Z1574⟩,⟨Z2489,(R Z7085 u28 28),Z2489,Z2489⟩,Z3645⟩,⟨⟨(R u65 Z853 65),(R Z5257 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1751,(R (R Z5970 u4 4) u68 68),Z1751,Z1751⟩,⟨Z2661,(R Z7630 u52 52),Z2661,Z2661⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨Z287,Z4494,Z287,Z287⟩,⟨(R u7 Z1141 7),(R Z5403 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R (R Z6782 u4 4) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4853 u76 76),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1374,Z5560,Z1374,Z1374⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R (R Z6872 u4 4) u52 52) u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3443⟩,⟨⟨(R u7 Z714 7),(R (R Z5019 u42 42) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R (R (R Z5755 u42 42) u106 106) u107 107),Z1614,Z1614⟩,⟨(R u121 Z2542 121),(R Z7205 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨(R Z915 u90 90),Z5290,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1790,(R Z6130 u28 28),Z1790,Z1790⟩,⟨(R u117 Z2752 117),Z7717,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4230,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R Z5334 u90 90),Z1025,Z1025⟩,⟨Z1856,(R (R Z6724 u4 4) u68 68),Z1856,Z1856⟩,⟨(R u117 Z2863 117),(R (R Z7766 u28 28) u52 52),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4594 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5449,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u56 Z2047 56),(R (R Z6811 u4 4) u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3206 126)⟩,⟨⟨Z609,Z4922,Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5612 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z6948,Z2401,Z2401⟩,Z3531⟩,⟨⟨Z777,(R Z5202 u90 90),Z777,Z777⟩,⟨Z1653,(R Z5791 u107 107),Z1653,Z1653⟩,⟨Z2607,Z7497,Z2607,Z2607⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4290 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R Z5356 u90 90),Z1088,Z1088⟩,⟨(R u117 Z1911 117),(R (R Z6743 u4 4) u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z4750 u76 76) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,Z5486,Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R (R Z6835 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3321⟩,⟨⟨Z651,(R Z4947 u90 90),Z651,Z651⟩,⟨(R u126 Z1535 126),(R Z5662 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z7023,Z2454,Z2454⟩,Z3596⟩,⟨⟨(R Z810 u76 76),(R Z5234 u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1700 65),Z5830,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,(R Z7555 u52 52),Z2644,Z2644⟩,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4422,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R (R Z5380 u42 42) u90 90) u106 106),Z1119,Z1119⟩,⟨Z1957,(R (R Z6760 u4 4) u68 68),Z1957,Z1957⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z428 65),(R Z4806 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5531 u127 127),Z1358,Z1358⟩,⟨Z2250,(R (R Z6856 u4 4) u68 68),Z2250,Z2250⟩,Z3386⟩,⟨⟨Z686,(R Z4978 u127 127),Z686,Z686⟩,⟨Z1582,(R Z5719 u107 107),Z1582,Z1582⟩,⟨Z2499,(R Z7093 u52 52),Z2499,Z2499⟩,Z3658⟩,⟨⟨Z864,Z5266,Z864,Z864⟩,⟨(R Z1760 u106 106),(R (R Z5986 u4 4) u68 68),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2665,(R Z7648 u28 28),Z2665,Z2665⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨Z291,Z4526,Z291,Z291⟩,⟨(R u7 Z1149 7),(R (R Z5417 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R (R Z6789 u4 4) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3105⟩,⟨⟨Z512,(R (R (R Z4862 u42 42) u76 76) u106 106),Z512,Z512⟩,⟨Z1388,(R Z5576 u127 127),Z1388,Z1388⟩,⟨Z2310,(R (R Z6878 u4 4) u68 68),Z2310,Z2310⟩,Z3469⟩,⟨⟨(R u7 Z722 7),(R Z5024 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1633,(R (R Z5761 u42 42) u106 106),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7247,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3783⟩,⟨⟨(R u20 Z926 20),(R Z5312 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1815 u107 107),Z6158,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2764 117),(R Z7736 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R Z4082 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4252 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),(R Z5340 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1867 u68 68),(R (R Z6731 u4 4) u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7791,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4618 u107 107) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1199 20),Z5458,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2058,(R (R (R Z6816 u4 4) u52 52) u68 68),Z2058,Z2058⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z626,Z4931,Z626,Z626⟩,⟨Z1476,(R (R Z5624 u107 107) u127 127),Z1476,Z1476⟩,⟨Z2413,(R Z6972 u28 28),Z2413,Z2413⟩,Z3566⟩,⟨⟨Z787,Z5208,Z787,Z787⟩,⟨Z1657,(R Z5797 u107 107),Z1657,Z1657⟩,⟨Z2612,(R Z7512 u28 28),Z2612,Z2612⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4322,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5363 u42 42) u90 90) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1925,(R (R Z6748 u4 4) u68 68),Z1925,Z1925⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z386 u68 68),(R (R Z4775 u76 76) u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1274 121),(R Z5498 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,(R (R (R Z6840 u4 4) u28 28) u68 68),Z2196,Z2196⟩,Z3333⟩,⟨⟨(R u46 Z656 46),(R (R Z4956 u42 42) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1546 126),(R (R Z5666 u42 42) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u46 Z2465 46),Z7040,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3614⟩,⟨⟨(R u1 Z825 1),Z5239,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,(R Z5846 u127 127),Z1712,Z1712⟩,⟨Z2648,Z7584,Z2648,Z2648⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4432 u42 42) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R (R Z5385 u90 90) u107 107),Z1125,Z1125⟩,⟨Z1969,(R (R Z6766 u4 4) u68 68),Z1969,Z1969⟩,(R u121 Z3046 121)⟩,⟨⟨Z440,(R (R Z4825 u76 76) u127 127),Z440,Z440⟩,⟨(R Z1364 u28 28),(R (R (R Z5542 u42 42) u106 106) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2260,(R (R Z6862 u4 4) u68 68),Z2260,Z2260⟩,Z3415⟩,⟨⟨(R Z700 u110 110),(R Z4990 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1591,Z5730,Z1591,Z1591⟩,⟨(R Z2503 u110 110),(R Z7129 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3716⟩,⟨⟨(R u20 Z879 20),(R (R Z5271 u42 42) u106 106),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1764 u106 106),(R (R Z6002 u4 4) u68 68),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2706,(R Z7693 u28 28),Z2706,Z2706⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨Z295,(R (R Z4557 u42 42) u106 106),Z295,Z295⟩,⟨(R u71 Z1165 71),Z5423,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),(R (R Z6794 u4 4) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3115⟩,⟨⟨(R Z540 u76 76),(R (R Z4868 u76 76) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,Z5591,Z1392,Z1392⟩,⟨Z2339,(R (R (R Z6883 u4 4) u52 52) u68 68),Z2339,Z2339⟩,Z3501⟩,⟨⟨(R u71 Z736 71),Z5034,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1638,Z1638⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7253 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3789⟩,⟨⟨Z961,(R Z5316 u90 90),Z961,Z961⟩,⟨Z1819,(R Z6554 u28 28),Z1819,Z1819⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7740 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4200,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R (R Z5326 u90 90) u127 127),Z969,Z969⟩,⟨(R (R Z1842 u4 4) u52 52),(R (R Z6715 u4 4) u68 68),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u126 Z2815 126),(R (R Z7752 u28 28) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4570 u42 42) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5433 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R (R Z6801 u4 4) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3120⟩,⟨⟨Z547,(R Z4876 u76 76),Z547,Z547⟩,⟨(R (R Z1443 u76 76) u90 90),Z5602,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6923,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3512⟩,⟨⟨(R u71 Z746 71),(R Z5194 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,(R (R Z5774 u42 42) u106 106),Z1643,Z1643⟩,⟨Z2592,Z7312,Z2592,Z2592⟩,Z3829⟩⟩,⟨⟨⟨Z35,(R Z4271 u90 90),Z35,Z35⟩,⟨(R u117 Z1064 117),(R Z5345 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1893,(R (R Z6736 u4 4) u68 68),Z1893,Z1893⟩,⟨(R u57 Z2941 57),(R Z7830 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4666,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R (R Z5468 u42 42) u106 106),Z1222,Z1222⟩,⟨Z2074,(R (R Z6825 u4 4) u68 68),Z2074,Z2074⟩,(R u126 Z3303 126)⟩,⟨⟨Z635,(R Z4940 u90 90),Z635,Z635⟩,⟨Z1490,Z5638,Z1490,Z1490⟩,⟨Z2431,(R Z6990 u52 52),Z2431,Z2431⟩,Z3574⟩,⟨⟨Z800,Z5216,Z800,Z800⟩,⟨(R u1 Z1674 1),(R (R Z5816 u107 107) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2634 u52 52),(R Z7520 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4342,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5371 u90 90),Z1108,Z1108⟩,⟨Z1937,(R (R Z6753 u4 4) u68 68),Z1937,Z1937⟩,Z3018⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1282 u90 90),Z5513,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2208,(R (R (R Z6845 u4 4) u28 28) u68 68),Z2208,Z2208⟩,Z3372⟩,⟨⟨(R u46 Z667 46),Z4966,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1560,(R (R (R Z5708 u42 42) u106 106) u107 107),Z1560,Z1560⟩,⟨Z2486,Z7069,Z2486,Z2486⟩,Z3620⟩,⟨⟨(R u65 Z847 65),Z5247,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1741,(R (R Z5958 u4 4) u68 68),Z1741,Z1741⟩,⟨Z2658,(R Z7596 u28 28),Z2658,Z2658⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨Z270,(R (R Z4475 u42 42) u106 106),Z270,Z270⟩,⟨(R u7 Z1135 7),(R (R Z5396 u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u110 110),(R (R (R Z6777 u4 4) u52 52) u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4840 u76 76) u107 107),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1370,(R (R Z5549 u42 42) u106 106),Z1370,Z1370⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z6867 u4 4) u52 52) u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3430⟩,⟨⟨(R u7 Z707 7),(R (R Z5014 u42 42) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u127 127),(R Z5752 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2535 121),Z7167,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3757⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5280 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1779,(R (R (R Z6022 u4 4) u52 52) u68 68),Z1779,Z1779⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7703 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4215 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R Z5330 u42 42) u90 90) u106 106),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,⟨Z1847,(R (R Z6719 u4 4) u68 68),Z1847,Z1847⟩,⟨(R u56 Z2830 56),(R Z7763 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4586 u42 42) u106 106) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1187 20),Z5438,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u56 Z2042 56),(R (R Z6807 u4 4) u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z4888 u76 76) u127 127),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1447,(R (R Z5609 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6929,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3524⟩,⟨⟨Z758,(R (R Z5199 u90 90) u107 107),Z758,Z758⟩,⟨Z1650,(R (R (R Z5782 u42 42) u106 106) u127 127),Z1650,Z1650⟩,⟨Z2599,(R Z7449 u28 28),Z2599,Z2599⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4278 u90 90) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z5352 u90 90),Z1077,Z1077⟩,⟨(R u117 Z1903 117),(R (R Z6740 u4 4) u68 68),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2951 121),(R Z7852 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4741 u42 42) u76 76) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1232 u120 120),(R Z5476 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2081 u120 120),(R (R Z6832 u4 4) u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3318⟩,⟨⟨Z646,(R Z4944 u90 90),Z646,Z646⟩,⟨(R Z1498 u125 125),(R (R Z5653 u42 42) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2451 u127 127),(R Z7000 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3591⟩,⟨⟨(R Z807 u76 76),(R (R Z5225 u42 42) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1694 65),Z5823,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,(R Z7530 u28 28),Z2640,Z2640⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4382 u42 42) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R (R (R Z5375 u42 42) u90 90) u106 106),Z1115,Z1115⟩,⟨Z1953,(R (R Z6757 u4 4) u68 68),Z1953,Z1953⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z422 65),(R Z4800 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5522 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2247,(R (R Z6852 u4 4) u68 68),Z2247,Z2247⟩,Z3382⟩,⟨⟨Z681,(R Z4970 u107 107),Z681,Z681⟩,⟨Z1579,(R (R Z5712 u42 42) u106 106),Z1579,Z1579⟩,⟨Z2490,Z7086,Z2490,Z2490⟩,Z3647⟩,⟨⟨(R u65 Z854 65),(R (R Z5258 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1754,(R (R Z5974 u4 4) u68 68),Z1754,Z1754⟩,⟨Z2662,(R Z7633 u28 28),Z2662,Z2662⟩,(R (R (R Z4010 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨Z288,Z4506,Z288,Z288⟩,⟨(R u7 Z1143 7),(R Z5406 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3102⟩,⟨⟨Z493,(R (R (R (R Z4859 u42 42) u76 76) u106 106) u107 107),Z493,Z493⟩,⟨Z1376,Z5564,Z1376,Z1376⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6874 u4 4) u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3445⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5020 u42 42) u106 106) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5756 u42 42) u106 106) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7213 u52 52),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3776⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5292,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1791,Z6134,Z1791,Z1791⟩,⟨(R u117 Z2755 117),Z7729,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4234,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R Z5335 u90 90),Z1044,Z1044⟩,⟨Z1858,(R (R Z6725 u4 4) u68 68),Z1858,Z1858⟩,⟨(R u117 Z2864 117),(R Z7767 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4598 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1196,(R Z5453 u127 127),Z1196,Z1196⟩,⟨Z2048,(R (R Z6813 u4 4) u68 68),Z2048,Z2048⟩,(R u126 Z3208 126)⟩,⟨⟨Z620,Z4924,Z620,Z620⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5615 u42 42) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2402,(R Z6949 u28 28),Z2402,Z2402⟩,Z3534⟩,⟨⟨Z780,(R Z5203 u90 90),Z780,Z780⟩,⟨Z1654,(R Z5794 u107 107),Z1654,Z1654⟩,⟨Z2608,(R Z7502 u28 28),Z2608,Z2608⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4306 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5357 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u117 Z1914 117),(R (R Z6744 u4 4) u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z4768 u76 76) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R Z5487 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R (R (R Z6837 u4 4) u52 52) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3322⟩,⟨⟨Z652,(R (R Z4951 u90 90) u127 127),Z652,Z652⟩,⟨(R u126 Z1536 126),(R (R (R Z5663 u42 42) u106 106) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u46 Z2456 46),(R Z7025 u52 52),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3610⟩,⟨⟨Z811,Z5235,Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5831 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,(R Z7559 u52 52),Z2645,Z2645⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4429 u42 42) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R (R (R (R Z5381 u42 42) u90 90) u106 106) u127 127),Z1121,Z1121⟩,⟨Z1962,(R (R Z6761 u4 4) u68 68),Z1962,Z1962⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4812 u76 76) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,(R (R Z5532 u42 42) u106 106),Z1361,Z1361⟩,⟨Z2251,(R (R Z6858 u4 4) u68 68),Z2251,Z2251⟩,Z3388⟩,⟨⟨Z689,Z4979,Z689,Z689⟩,⟨Z1584,(R Z5720 u107 107),Z1584,Z1584⟩,⟨Z2500,Z7103,Z2500,Z2500⟩,Z3666⟩,⟨⟨Z873,(R (R (R Z5268 u42 42) u106 106) u107 107),Z873,Z873⟩,⟨Z1761,(R (R (R Z5990 u4 4) u28 28) u68 68),Z1761,Z1761⟩,⟨Z2694,(R Z7688 u28 28),Z2694,Z2694⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨Z292,Z4527,Z292,Z292⟩,⟨(R u71 Z1158 71),Z5419,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R (R Z6790 u4 4) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3106⟩,⟨⟨Z514,(R (R (R Z4863 u42 42) u76 76) u106 106),Z514,Z514⟩,⟨Z1389,(R Z5580 u127 127),Z1389,Z1389⟩,⟨(R Z2321 u61 61),(R (R (R Z6879 u4 4) u52 52) u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3470⟩,⟨⟨(R u7 Z723 7),(R (R Z5028 u107 107) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1634,(R (R Z5762 u42 42) u106 106),Z1634,Z1634⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7248 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3784⟩,⟨⟨Z943,(R Z5313 u90 90),Z943,Z943⟩,⟨(R Z1816 u107 107),(R Z6162 u52 52),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7737 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R (R Z4083 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4260 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,(R Z5341 u90 90),Z1054,Z1054⟩,⟨(R Z1868 u68 68),(R (R Z6732 u4 4) u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7796 u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4619 u107 107) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z5464 u42 42) u106 106) u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2061,(R (R Z6818 u4 4) u68 68),Z2061,Z2061⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z628,(R Z4936 u127 127),Z628,Z628⟩,⟨Z1478,Z5626,Z1478,Z1478⟩,⟨Z2418,Z6978,Z2418,Z2418⟩,Z3568⟩,⟨⟨Z788,Z5209,Z788,Z788⟩,⟨Z1658,(R Z5800 u107 107),Z1658,Z1658⟩,⟨Z2613,Z7514,Z2613,Z2613⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R (R Z4330 u42 42) u106 106),Z88,Z88⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5365 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u46 Z1926 46),(R (R Z6749 u4 4) u68 68),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z389 1),(R Z4778 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R Z5502 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R (R (R Z6841 u4 4) u28 28) u68 68),Z2198,Z2198⟩,Z3335⟩,⟨⟨Z657,(R Z4957 u107 107),Z657,Z657⟩,⟨(R Z1547 u90 90),(R (R Z5667 u42 42) u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u46 Z2467 46),Z7041,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3615⟩,⟨⟨(R u1 Z827 1),Z5241,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1724,(R Z5852 u127 127),Z1724,Z1724⟩,⟨Z2649,(R Z7588 u28 28),Z2649,Z2649⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨Z247,(R Z4434 u107 107),Z247,Z247⟩,⟨Z1126,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1126,Z1126⟩,⟨(R Z1971 u110 110),(R (R Z6768 u4 4) u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z3048 121)⟩,⟨⟨Z452,(R (R (R Z4828 u42 42) u76 76) u106 106),Z452,Z452⟩,⟨(R Z1365 u28 28),(R (R Z5543 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2261,(R (R Z6863 u4 4) u68 68),Z2261,Z2261⟩,Z3422⟩,⟨⟨(R Z701 u110 110),(R (R Z4992 u42 42) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1600,Z5732,Z1600,Z1600⟩,⟨(R Z2504 u110 110),(R Z7130 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3735⟩,⟨⟨Z882,(R (R Z5272 u42 42) u106 106),Z882,Z882⟩,⟨Z1765,(R (R Z6006 u4 4) u68 68),Z1765,Z1765⟩,⟨(R Z2713 u120 120),(R Z7694 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z296,(R (R Z4559 u42 42) u106 106),Z296,Z296⟩,⟨(R u71 Z1167 71),Z5425,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R (R Z6795 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3116⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4869 u76 76) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1393,Z5596,Z1393,Z1393⟩,⟨(R (R Z2342 u110 110) u125 125),Z6911,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3505⟩,⟨⟨(R u71 Z739 71),Z5036,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1639,(R (R Z5768 u42 42) u106 106),Z1639,Z1639⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7254 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3823⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5317 u42 42) u90 90) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1820,(R (R Z6562 u28 28) u52 52),Z1820,Z1820⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7742 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4204,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z971 20),(R Z5327 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R Z6716 u4 4) u68 68),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u126 Z2816 126),(R Z7753 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4571 u42 42) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5434 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R (R Z6802 u4 4) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3121⟩,⟨⟨Z550,(R Z4877 u76 76),Z550,Z550⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5606,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6924,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3515⟩,⟨⟨(R u71 Z748 71),(R Z5195 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1644,(R (R Z5777 u42 42) u106 106),Z1644,Z1644⟩,⟨Z2593,(R Z7401 u28 28),Z2593,Z2593⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4274 u42 42) u90 90) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1067 117),(R Z5346 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1899,(R (R Z6737 u4 4) u68 68),Z1899,Z1899⟩,⟨(R u57 Z2946 57),Z7843,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4670 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),(R (R Z5471 u42 42) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2077 u120 120),(R (R (R Z6827 u4 4) u52 52) u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3306 126)⟩,⟨⟨Z638,(R Z4941 u90 90),Z638,Z638⟩,⟨(R Z1495 u125 125),(R Z5642 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6993 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3575⟩,⟨⟨Z804,(R Z5221 u127 127),Z804,Z804⟩,⟨(R u1 Z1675 1),Z5817,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2635 u52 52),(R Z7522 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4350,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,(R (R Z5372 u90 90) u127 127),Z1109,Z1109⟩,⟨(R u46 Z1939 46),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4792 u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5515,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2209,(R (R (R (R Z6846 u4 4) u28 28) u52 52) u68 68),Z2209,Z2209⟩,Z3373⟩,⟨⟨(R u46 Z670 46),Z4967,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1566,(R (R Z5709 u42 42) u106 106),Z1566,Z1566⟩,⟨Z2487,Z7078,Z2487,Z2487⟩,Z3635⟩,⟨⟨(R u65 Z849 65),(R (R Z5248 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R (R Z5962 u4 4) u68 68),Z1744,Z1744⟩,⟨Z2659,(R Z7616 u52 52),Z2659,Z2659⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨Z284,(R Z4478 u107 107),Z284,Z284⟩,⟨(R u7 Z1137 7),(R Z5397 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),(R (R Z6779 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z4849 u42 42) u76 76) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1372,(R (R (R Z5550 u42 42) u106 106) u127 127),Z1372,Z1372⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z6868 u4 4) u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3434⟩,⟨⟨(R u7 Z710 7),(R (R Z5015 u42 42) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),(R (R (R Z5753 u42 42) u106 106) u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7202,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3759⟩,⟨⟨(R Z913 u84 84),(R (R Z5284 u107 107) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1787,(R (R Z6026 u4 4) u68 68),Z1787,Z1787⟩,⟨(R u117 Z2746 117),(R Z7710 u52 52),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4216 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R Z5331 u90 90) u107 107),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨Z1850,(R (R Z6720 u4 4) u68 68),Z1850,Z1850⟩,⟨(R u56 Z2833 56),(R (R Z7764 u28 28) u52 52),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 Z1191 56),(R Z5442 u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2043,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2043,Z2043⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4889 u76 76),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1461,(R (R Z5610 u42 42) u106 106),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6930 u52 52),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3528⟩,⟨⟨Z770,(R Z5200 u90 90),Z770,Z770⟩,⟨Z1651,(R (R (R Z5788 u42 42) u106 106) u127 127),Z1651,Z1651⟩,⟨Z2602,Z7492,Z2602,Z2602⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4279 u90 90) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R (R (R Z5353 u42 42) u90 90) u106 106),Z1079,Z1079⟩,⟨(R u117 Z1905 117),(R (R Z6741 u4 4) u68 68),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4742 u76 76) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5480 u107 107) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R (R Z6833 u4 4) u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3319⟩,⟨⟨Z647,(R Z4945 u90 90),Z647,Z647⟩,⟨(R Z1499 u125 125),Z5658,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7010,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3593⟩,⟨⟨Z808,(R Z5226 u107 107),Z808,Z808⟩,⟨(R u65 Z1695 65),Z5826,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,(R Z7537 u52 52),Z2642,Z2642⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4383 u42 42) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R (R (R Z5376 u42 42) u90 90) u106 106),Z1116,Z1116⟩,⟨Z1954,(R (R Z6758 u4 4) u68 68),Z1954,Z1954⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4803 u42 42) u76 76) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,Z5524,Z1341,Z1341⟩,⟨Z2248,(R (R Z6853 u4 4) u68 68),Z2248,Z2248⟩,Z3384⟩,⟨⟨Z683,Z4971,Z683,Z683⟩,⟨Z1580,(R (R Z5715 u42 42) u106 106),Z1580,Z1580⟩,⟨Z2497,Z7088,Z2497,Z2497⟩,Z3651⟩,⟨⟨(R u65 Z856 65),(R Z5259 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,(R (R Z5978 u4 4) u68 68),Z1757,Z1757⟩,⟨Z2663,Z7639,Z2663,Z2663⟩,(R (R (R Z4011 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨Z289,(R Z4510 u127 127),Z289,Z289⟩,⟨(R u7 Z1146 7),(R (R Z5407 u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R (R Z6784 u4 4) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3103⟩,⟨⟨Z500,(R (R (R Z4860 u42 42) u76 76) u106 106),Z500,Z500⟩,⟨Z1378,Z5570,Z1378,Z1378⟩,⟨Z2295,(R (R Z6875 u4 4) u68 68),Z2295,Z2295⟩,Z3446⟩,⟨⟨(R u7 Z719 7),(R Z5021 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5759 u42 42) u106 106) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z7225 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3778⟩,⟨⟨Z917,Z5301,Z917,Z917⟩,⟨(R Z1813 u107 107),Z6146,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2758 117),(R Z7730 u52 52),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4246,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u53 53),(R Z5338 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1861,(R (R Z6727 u4 4) u68 68),Z1861,Z1861⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7768 u28 28) u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4602 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1197 56),(R (R Z5454 u42 42) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2052,(R (R Z6814 u4 4) u68 68),Z2052,Z2052⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z621,(R (R Z4927 u42 42) u106 106),Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5616 u42 42) u106 106) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z6955,Z2404,Z2404⟩,Z3563⟩,⟨⟨Z782,(R Z5206 u90 90),Z782,Z782⟩,⟨Z1655,(R (R Z5795 u107 107) u127 127),Z1655,Z1655⟩,⟨Z2610,Z7508,Z2610,Z2610⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4312 u90 90) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1099 u54 54),(R Z5361 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1919,(R (R Z6745 u4 4) u68 68),Z1919,Z1919⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z369 71),(R Z4771 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),Z5488,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6838 u4 4) u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3325⟩,⟨⟨Z653,Z4952,Z653,Z653⟩,⟨(R u126 Z1541 126),(R (R Z5664 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2458 46),Z7037,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3611⟩,⟨⟨(R u1 Z814 1),(R (R Z5237 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5837 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z7564 u52 52),Z2646,Z2646⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4430 u42 42) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R (R Z5383 u90 90) u107 107),Z1123,Z1123⟩,⟨Z1963,(R (R (R Z6762 u4 4) u52 52) u68 68),Z1963,Z1963⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z431 65),(R Z4813 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),Z5534,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2252,(R (R Z6859 u4 4) u68 68),Z2252,Z2252⟩,Z3390⟩,⟨⟨Z692,(R (R Z4981 u42 42) u106 106),Z692,Z692⟩,⟨Z1585,(R (R Z5724 u107 107) u127 127),Z1585,Z1585⟩,⟨(R Z2501 u110 110),Z7124,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3689⟩,⟨⟨(R u20 Z875 20),(R (R Z5269 u42 42) u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1762 u106 106),(R (R Z5994 u4 4) u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2695,(R Z7689 u28 28),Z2695,Z2695⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨Z293,(R (R (R Z4554 u42 42) u106 106) u107 107),Z293,Z293⟩,⟨(R u71 Z1161 71),(R (R Z5421 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),(R (R (R Z6791 u4 4) u52 52) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3107⟩,⟨⟨Z515,(R (R (R Z4866 u42 42) u76 76) u106 106),Z515,Z515⟩,⟨Z1390,Z5587,Z1390,Z1390⟩,⟨Z2334,(R (R Z6880 u4 4) u68 68),Z2334,Z2334⟩,Z3471⟩,⟨⟨(R u7 Z725 7),Z5030,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1635,(R (R Z5763 u42 42) u106 106),Z1635,Z1635⟩,⟨Z2560,(R Z7249 u28 28),Z2560,Z2560⟩,Z3786⟩,⟨⟨Z954,(R Z5314 u90 90),Z954,Z954⟩,⟨(R Z1817 u107 107),Z6166,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7738 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R (R Z4084 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4264 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5342 u42 42) u90 90) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1869 u68 68),(R (R Z6733 u4 4) u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7810 u52 52),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4644,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5465 u42 42) u106 106),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2067,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2067,Z2067⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z629,(R Z4937 u90 90),Z629,Z629⟩,⟨Z1481,Z5627,Z1481,Z1481⟩,⟨Z2423,(R Z6980 u52 52),Z2423,Z2423⟩,Z3569⟩,⟨⟨Z794,(R (R Z5212 u42 42) u106 106),Z794,Z794⟩,⟨(R u1 Z1663 1),(R Z5802 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,Z7515,Z2629,Z2629⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4331 u42 42) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5366 u90 90),Z1103,Z1103⟩,⟨Z1928,(R (R Z6750 u4 4) u68 68),Z1928,Z1928⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u1 Z392 1),(R (R Z4785 u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5509,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2202,(R (R (R Z6842 u4 4) u28 28) u68 68),Z2202,Z2202⟩,Z3337⟩,⟨⟨(R u46 Z659 46),Z4958,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1553,(R (R Z5670 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u46 Z2469 46),Z7042,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3616⟩,⟨⟨(R u65 Z840 65),Z5242,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z5856 u127 127),Z1735,Z1735⟩,⟨Z2652,(R Z7593 u28 28),Z2652,Z2652⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨Z267,Z4442,Z267,Z267⟩,⟨Z1127,(R Z5391 u90 90),Z1127,Z1127⟩,⟨(R Z1972 u110 110),(R (R (R Z6769 u4 4) u28 28) u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z462 u42 42),(R Z4831 u76 76),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1366 u28 28),(R (R Z5544 u42 42) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2262,(R (R Z6864 u4 4) u68 68),Z2262,Z2262⟩,Z3424⟩,⟨⟨(R Z702 u110 110),(R (R Z5002 u42 42) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1601 u127 127),Z5736,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2506 u110 110),Z7141,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3749⟩,⟨⟨Z897,(R (R Z5275 u42 42) u106 106),Z897,Z897⟩,⟨Z1768,(R (R Z6010 u4 4) u68 68),Z1768,Z1768⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7695 u28 28) u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨⟨Z297,(R (R Z4562 u42 42) u106 106),Z297,Z297⟩,⟨(R u71 Z1169 71),Z5426,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3117⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4870 u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1427,(R Z5597 u127 127),Z1427,Z1427⟩,⟨(R (R Z2344 u110 110) u125 125),Z6919,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3506⟩,⟨⟨(R u71 Z740 71),Z5040,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,(R (R Z5769 u42 42) u106 106),Z1640,Z1640⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7255 u28 28) u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3826⟩,⟨⟨(R Z966 u84 84),(R (R Z5318 u90 90) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1823,(R Z6694 u52 52),Z1823,Z1823⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7743 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z4099⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31944 ok31944)
