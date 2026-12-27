import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s38473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 891813891356016662) (lf 57349)) (node (lf 162730472685604) (lf 136349911810076) (lf 162730472685604) (lf 162730472685604)) (node (lf 6375989323) (lf 954873077803057210) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324303) (lf 1130522263792844822) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 139271) (lf 10470121500) (lf 891813892295540772) (lf 139271)) (node (lf 12819226791) (lf 1008911876090232872) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 8412697187890150195264) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130743) (lf 1130534359494672422) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 116553870163979) (lf 891817192172601406) (lf 12282159251)) (node (lf 34638576115739) (lf 1035922479140782124) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321749) (lf 125359358771296) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 1130525566756962392) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 139647305891946) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 7379562420672666271798) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1144050653250650218) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 891813890684928012) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3441003) (lf 972862187813208090) (lf 1597587)) (node (lf 95668988559498) (lf 1008892085552283676) (lf 95668988559498) (lf 95668988559498)) (node (lf 1712209) (lf 981901273039798330) (lf 1712209) (lf 1712209)) (node (lf 1941713) (lf 1130525562596212762) (lf 1941713) (lf 1941713))) (node (node (lf 1187857) (lf 3892641803) (lf 8781623046772594769956) (lf 1187857)) (node (lf 106114751766673) (lf 15301640232) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973385289) (lf 1144019866924957760) (lf 5973385289) (lf 5973385289)) (node (lf 1007707) (lf 1130512369932877872) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 1008911876090232843) (lf 972891881070067792) (lf 50031738740763)) (node (lf 69823350956087) (lf 8412616112101741101100) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701903) (lf 8486484175180238897236) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 7674512144379207122956) (lf 3211543) (lf 3211543))) (node (node (lf 2886000675) (lf 8264916049926136627228) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 9150485880549023481910) (lf 1630279) (lf 1630279)) (node (lf 61029808365639) (lf 1103489670241091596) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522875) (lf 8191264172823892541452) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 855775192826560544) (lf 13221601413)) (node (lf 97318390292621) (lf 11543085096) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1035953265466703930) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 134704670638112) (lf 2023669) (lf 2023669))) (node (node (lf 5570207763) (lf 954857684640038923) (lf 7969876236634862157862) (lf 5570207763)) (node (lf 20669939748) (lf 1117012562409111592) (lf 20669939748) (lf 20669939748)) (node (lf 16711950553) (lf 8265123239698251857992) (lf 16711950553) (lf 16711950553)) (node (lf 1810621) (lf 134704671424600) (lf 1810621) (lf 1810621))) (node (node (lf 51129505521691) (lf 15301959780) (lf 8191291221909447508030) (lf 51129505521691)) (node (lf 1144019871287656622) (lf 8486457131592242069548) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1843297) (lf 1144030862041235540) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 7305604284502109274124) (lf 3178785) (lf 3178785))) (node (node (lf 6778298403) (lf 9150404801462079504412) (lf 6778298403) (lf 6778298403)) (node (lf 1477229061188665412) (lf 9371900852629469298742) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1892581) (lf 1130500273425743892) (lf 1892581) (lf 1892581)) (node (lf 3490121) (lf 101165002129428) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1155211) (lf 3359103) (lf 999906875724562464) (lf 1155211)) (node (lf 3288719399) (lf 100062672109608) (lf 3288719399) (lf 3288719399)) (node (lf 51133264076869) (lf 9150485886046581620800) (lf 51133264076869) (lf 51133264076869)) (node (lf 2040053) (lf 1103500666968145956) (lf 2040053) (lf 2040053))) (node (node (lf 5704491029) (lf 12214951990) (lf 8191327239711350259754) (lf 5704491029)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350227) (lf 9371981927318366765128) (lf 122610379350227) (lf 122610379350227)) (node (lf 1148555359906676926) (lf 1130517868967493702) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 990895282651873420) (lf 119856096428122) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115624272048) (lf 9150620983040286703660) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095064) (lf 8486529217773582450784) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162411) (lf 7969732107153134878732) (lf 3162411) (lf 3162411))) (node (node (lf 30239321546787) (lf 864776897476165660) (lf 30239321546787) (lf 30239321546787)) (node (lf 1777865) (lf 9150620988537844842550) (lf 1777865) (lf 1777865)) (node (lf 61030076604459) (lf 1103472078725873686) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539285) (lf 7969849205141493235732) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 7305766419586253045782) (lf 286731)) (node (lf 58827831877675) (lf 8412670146501176623132) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1035937872303685690) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538449985582) (lf 137999044313114) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 81605370723245044590002182) (lf 1008892084880637959) (lf 1071957877390688292) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1116998268757737512) (lf 1450033) (lf 1450033)) (node (lf 5973368855) (lf 9371927879724791709760) (lf 5973368855) (lf 5973368855)) (node (lf 2039929) (lf 1130507971483648042) (lf 2039929) (lf 2039929))) (node (node (lf 12416376981) (lf 125351036928011) (lf 1071961177267748926) (lf 12416376981)) (node (lf 11585104751532957909018) (lf 105564659515436) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305051) (lf 139653010145376) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 5534689831825006821388) (lf 3326221) (lf 3326221))) (node (node (lf 999903581552459926) (lf 981870486713860124) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953868501719538221060) (lf 8265006136212335362102) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 59930162274341) (lf 1103464381473275916) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506485) (lf 999900281742016524) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3244399) (lf 7453250302382673575962) (lf 1409392645)) (node (lf 24741897609229) (lf 1026906484061798428) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252492816) (lf 1117009263874179130) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 130857723101360) (lf 137999849668640) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 3288604689) (lf 119852807553035) (lf 7969786164642314584102) (lf 3288604689)) (node (lf 864788446912544912) (lf 17046683688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901705) (lf 123158724870216) (lf 8120901705) (lf 8120901705)) (node (lf 1007725) (lf 1130522265537675312) (lf 1007725) (lf 1007725))) (node (node (lf 85232590957989897410068490) (lf 13422362631) (lf 1071975470918910040) (lf 85232590957989897410068490)) (node (lf 69823216705583) (lf 9371846803936382615596) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862875) (lf 8412724220483030745172) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326231) (lf 5682272791614206427148) (lf 3326231) (lf 3326231))) (node (node (lf 11476967587) (lf 9150359765465805717532) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 123157516910646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219110) (lf 1130517865075179532) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375425) (lf 5682272796012252938260) (lf 3375425) (lf 3375425)))) (node (node (node (lf 188423) (lf 3473785) (lf 104465953177632) (lf 188423)) (node (lf 130303739125901) (lf 1026915279751708712) (lf 130303739125901) (lf 130303739125901)) (node (lf 680003) (lf 1117019159478976570) (lf 680003) (lf 680003)) (node (lf 2007219) (lf 138004682096672) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 1008900880973791243) (lf 8781541983078813581350) (lf 12013707411)) (node (lf 1499191) (lf 123152416636968) (lf 1499191) (lf 1499191)) (node (lf 52233044189259) (lf 9150566955237920948296) (lf 52233044189259) (lf 52233044189259)) (node (lf 69826438225983) (lf 1130511271360757822) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 51129505521677) (lf 16643981323) (lf 8191291225207982391364) (lf 51129505521677)) (node (lf 1144019320927797406) (lf 8265123224305089069100) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690018337) (lf 1008926170412744794) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326241) (lf 8191048000041778364428) (lf 3326241) (lf 3326241))) (node (node (lf 3020201989) (lf 10469457948) (lf 3020201989) (lf 3020201989)) (node (lf 13490512069) (lf 981884781439172662) (lf 13490512069) (lf 13490512069)) (node (lf 1892553) (lf 1103490770289606676) (lf 1892553) (lf 1892553)) (node (lf 3293515) (lf 936830091722489876) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1155085) (lf 3473791) (lf 8191102056431446442020) (lf 1155085)) (node (lf 4228243499) (lf 475176) (lf 4228243499) (lf 4228243499)) (node (lf 12544200349672429731908) (lf 123158187999296) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8523817079) (lf 1130496976098770982) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408787) (lf 981884783653765174) (lf 891813893100847152) (lf 14295408787)) (node (lf 105015642742935) (lf 8412535047308448284716) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 123159530176596) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 1130534361642156102) (lf 3219847) (lf 3219847))) (node (node (lf 2214846491) (lf 1026943867054456843) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 9372062976718496792620) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1035951066711900256) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 7453232280287582666764) (lf 3309867) (lf 3309867))) (node (node (lf 56628540203047) (lf 7822320292945868685340) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 9372062982216054931510) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 109412288167125515646877738) (lf 1130496975025029142) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490135) (lf 101165136347158) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 738675003700281370) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 9371900838335818137628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 14227767354) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452495) (lf 1130500273828397082) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695889) (lf 85771235967004) (lf 7969876235535350530084) (lf 1695889)) (node (lf 35737416572945) (lf 1008916274136809512) (lf 35737416572945) (lf 35737416572945)) (node (lf 6376022087) (lf 9371954901322555981888) (lf 6376022087) (lf 6376022087)) (node (lf 25233924184) (lf 1130517867088445482) (lf 25233924184) (lf 25233924184))) (node (node (lf 14564139159) (lf 136347495383051) (lf 999906881764573252) (lf 14564139159)) (node (lf 12953559197) (lf 8412580083304722071596) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 139653278580836) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 6124985642184786214924) (lf 3260687) (lf 3260687))) (node (node (lf 10625612834976808796176) (lf 85769020833820) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377215173) (lf 9150449851752004452406) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134568224772871192612) (lf 1103472078054785036) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3424567) (lf 7969849200743446724620) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 972878684917268506) (lf 4630683653)) (node (lf 59926672416781) (lf 9371981903129110954012) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573321) (lf 1035947767908483130) (lf 123709085573321) (lf 123709085573321)) (node (lf 974899) (lf 16845832224) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 125351036780555) (lf 909828290939273254) (lf 11879456909)) (node (lf 417811) (lf 1035944469373550632) (lf 417811) (lf 417811)) (node (lf 66526963769417) (lf 136352864600136) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056429) (lf 138001461477438) (lf 2056429) (lf 2056429))) (node (node (lf 711654513434574986) (lf 14227767307) (lf 7969876249829001691198) (lf 711654513434574986)) (node (lf 106115691372719) (lf 125355869110316) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202699612367) (lf 8486529211176512684116) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277083) (lf 7453160222693544607756) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 7379517370382741323804) (lf 12013854883) (lf 12013854883)) (node (lf 126457663258823) (lf 136351656640566) (lf 126457663258823) (lf 126457663258823)) (node (lf 15504007335) (lf 1103464382010146836) (lf 15504007335) (lf 15504007335)) (node (lf 3522881) (lf 828747003763834900) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1646725) (lf 3219847) (lf 114361557975072) (lf 1646725)) (node (lf 6936768500368374268044) (lf 1144008871808172072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 1144050653250650170) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 1130500274499485732) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 1035922481624170540) (lf 7969786166841337839658) (lf 14161207443)) (node (lf 34638307581975) (lf 125351439925288) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 1008916274808094792) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544365527102) (lf 1103500668712976446) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10478164982626875768844) (lf 981901276328181844) (lf 8781560015069509140550) (lf 10478164982626875768844)) (node (lf 175926223028256) (lf 8412724198492798189612) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600517712) (lf 1026940568922259546) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162407) (lf 101164465258508) (lf 3162407) (lf 3162407))) (node (node (lf 125905692565637) (lf 1116978477548388380) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270279) (lf 8486511180285328752694) (lf 14564270279) (lf 14564270279)) (node (lf 136354878750920) (lf 1103500665894404116) (lf 136354878750920) (lf 136354878750920)) (node (lf 3260753) (lf 855785094202769428) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9887652997286160605188) (lf 85764591550475) (lf 7969759141945038684196) (lf 9887652997286160605188)) (node (lf 7449600047) (lf 126450682773544) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 136352327729216) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800679) (lf 1130507971215212582) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295408773) (lf 100062672109575) (lf 7231979457584931782704) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 9371765739143089799212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 136353669906516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 1130525565817438282) (lf 3285391) (lf 3285391))) (node (node (lf 2080595991) (lf 1117015860944044043) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 954863182198292534) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 1144037459111002208) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 7305676342096147333132) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120685952352403462) (lf 8486403079600620503068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860392116362) (lf 981890277923356730) (lf 119860392116362) (lf 119860392116362)) (node (lf 7315742765) (lf 1130507970141470742) (lf 7315742765) (lf 7315742765)) (node (lf 3490139) (lf 828752501456273430) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 855768595756744730) (lf 1204363)) (node (lf 783720904639398026) (lf 981870487788011548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 15435874362) (lf 14966972615) (lf 14966972615)) (node (lf 16040960177) (lf 1130514567479771162) (lf 16040960177) (lf 16040960177))) (node (node (lf 1433759) (lf 94560953106439) (lf 7969903257133114802212) (lf 1433759)) (node (lf 11215908654132681310224) (lf 1117002666804314152) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12618104422856315781142) (lf 1035933474525855808) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 1121531563521802424) (lf 1103512761998884906) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1777849) (lf 12885426187) (lf 972886383511928902) (lf 1777849)) (node (lf 35738356244535) (lf 109962706092076) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338139) (lf 16643981418) (lf 6510338139) (lf 6510338139)) (node (lf 3195157) (lf 7010429357724455305228) (lf 3195157) (lf 3195157))) (node (node (lf 10625756967207516225552) (lf 7084324429206577840156) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026930679425286276) (lf 8265042165009354391606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 1130496974353940492) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 7969885229540465754124) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1351813) (lf 3473779) (lf 8781541976481743814682) (lf 1351813)) (node (lf 11068532857727317475340) (lf 819749693805658152) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085524113) (lf 1035951066443415610) (lf 123709085524113) (lf 123709085524113)) (node (lf 811091) (lf 138001997414432) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 94561892663307) (lf 1071957877524906022) (lf 14027202705)) (node (lf 12282388643) (lf 1008926169741606952) (lf 12282388643) (lf 12282388643)) (node (lf 14564368585) (lf 8486457146985404858440) (lf 14564368585) (lf 14564368585)) (node (lf 2007261) (lf 134703731900490) (lf 2007261) (lf 2007261))) (node (node (lf 981871590588432522) (lf 15033171979) (lf 8191246185913173721150) (lf 981871590588432522)) (node (lf 140200686117023) (lf 139649520484396) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144037465621479582) (lf 1035944469642133588) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3440925) (lf 6272586616372495335436) (lf 3440925) (lf 3440925))) (node (node (lf 8338730055520019054755) (lf 8264961085922410414108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 8412670160794827784246) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 1103472078591655956) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 7674539170375017906196) (lf 3260741) (lf 3260741)))) (node (node (node (lf 106507) (lf 3441021) (lf 936853181466918944) (lf 106507)) (node (lf 8707709974640019669132) (lf 954863182198259752) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 8265042170506912530496) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 1103489671851704356) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 100059450884107) (lf 972878685991010346) (lf 1220629)) (node (lf 11437512784544503578662) (lf 136347495776296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961242) (lf 1026930673317609544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140203773386943) (lf 1130514570298343492) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 121506572230797) (lf 1144030862041055243) (lf 8191291228506517274698) (lf 121506572230797)) (node (lf 106115691389105) (lf 8486529189186280128556) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212113) (lf 9371981937213971415130) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309863) (lf 936825693675978764) (lf 3309863) (lf 3309863))) (node (node (lf 125355399856260) (lf 7822284264148849655836) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564270277) (lf 8486529194683838267446) (lf 14564270277) (lf 14564270277)) (node (lf 59930565173291) (lf 1130534358286712852) (lf 59930565173291) (lf 59930565173291)) (node (lf 3391829) (lf 972878684514615316) (lf 3391829) (lf 3391829)))) (node (node (node (lf 702640716170477700) (lf 819740903416971292) (lf 7305703376888051138596) (lf 702640716170477700)) (node (lf 16040468655) (lf 900825483422728232) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237781) (lf 8486457142587358347328) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798647) (lf 1130517866820010022) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691175955) (lf 105557411708939) (lf 7969885249331675054128) (lf 3691175955)) (node (lf 136902151184567) (lf 954857684640153644) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 126458467762266) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 1103503968455868496) (lf 3449251) (lf 3449251))) (node (node (lf 6375596055) (lf 1144039658134208523) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 1035927976698921014) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1144039658134257764) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 828759097855049740) (lf 3211569) (lf 3211569))) (node (node (lf 126456052433063) (lf 123155772080156) (lf 126456052433063) (lf 126456052433063)) (node (lf 5436465223) (lf 105560230330426) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 1130514567211335702) (lf 15906676909) (lf 15906676909)) (node (lf 3318163) (lf 7305703369191469744150) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 936849887629803542) (lf 90117)) (node (lf 162730942472228) (lf 139648446742556) (lf 162730942472228) (lf 162730942472228)) (node (lf 7449731147) (lf 981894675969933370) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291535) (lf 1103503964563554326) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647185) (lf 954848888546885643) (lf 936849888569327652) (lf 647185)) (node (lf 16040452263) (lf 1026926274868150312) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 8486484164185122619456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783975) (lf 1130500274902138922) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 119852807700491) (lf 909831590682116158) (lf 12282224791)) (node (lf 34638576050203) (lf 94565114003500) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321693) (lf 126458870415456) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 1103512765085892696) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 774704900767809564) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 105565330604086) (lf 1613893) (lf 1613893)) (node (lf 59930162520133) (lf 134704670924888) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391797) (lf 909828289194442764) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3457387) (lf 828753601236353050) (lf 1597603)) (node (lf 1417261) (lf 9150593952646429409308) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 1026937269984591930) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941681) (lf 1130534358689366042) (lf 1941681) (lf 1941681))) (node (node (lf 2214731789) (lf 105557411561483) (lf 828755801064947750) (lf 2214731789)) (node (lf 12953460909) (lf 15435874344) (lf 12953460909) (lf 12953460909)) (node (lf 8120901717) (lf 9372062987713613070400) (lf 8120901717) (lf 8120901717)) (node (lf 1007675) (lf 1130514568956166192) (lf 1007675) (lf 1007675))) (node (node (lf 85231410240267290920763402) (lf 1026926274868150283) (lf 999913478834339920) (lf 85231410240267290920763402)) (node (lf 69823350956079) (lf 8486403088396713525292) (lf 69823350956079) (lf 69823350956079)) (node (lf 8523604059) (lf 981901274113589332) (lf 8523604059) (lf 8523604059)) (node (lf 3227927) (lf 7969660049559096819724) (lf 3227927) (lf 3227927))) (node (node (lf 3422871587) (lf 8412490002516081475612) (lf 3422871587) (lf 3422871587)) (node (lf 4899528771) (lf 9371846809433940754486) (lf 4899528771) (lf 4899528771)) (node (lf 61029808365607) (lf 1103490769752735756) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277119) (lf 8781559983183671934988) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 972868784883023904) (lf 11074183301)) (node (lf 103915460059301) (lf 954857684640038952) (lf 103915460059301) (lf 103915460059301)) (node (lf 696403) (lf 125351439925306) (lf 696403) (lf 696403)) (node (lf 2056437) (lf 138003205521440) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 981879282806915079) (lf 7674737338654227218470) (lf 1812127763)) (node (lf 20669939732) (lf 1144034160575987752) (lf 20669939732) (lf 20669939732)) (node (lf 16711885001) (lf 8412697192288196706376) (lf 16711885001) (lf 16711885001)) (node (lf 1126034063100707004) (lf 138003608961118) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 15944730714125) (lf 15435874315) (lf 8191327250706466537534) (lf 15944730714125)) (node (lf 1144019871287656606) (lf 954857686116761644) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 53332690051161) (lf 9372062998708729348180) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211553) (lf 7453178237092054122508) (lf 3211553) (lf 3211553))) (node (node (lf 3020234789) (lf 9371765730346996776988) (lf 3020234789) (lf 3020234789)) (node (lf 1477229061658452036) (lf 8265123229802647207990) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16711999717) (lf 134702523645972) (lf 16711999717) (lf 16711999717)) (node (lf 3162443) (lf 855765297221861396) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1269899) (lf 3383707) (lf 1071965570347876384) (lf 1269899)) (node (lf 4228259887) (lf 1116992771199516712) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076821) (lf 9371846814931498893376) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007269) (lf 972867687720615972) (lf 2007269) (lf 2007269))) (node (node (lf 5704425477) (lf 954863182198259723) (lf 8781623050071129653290) (lf 5704425477)) (node (lf 105015777091735) (lf 7822239236948668891180) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350219) (lf 1117002666804592712) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 1103500669249847366) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 1117012563684425818) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115490054320) (lf 9371981911925203976236) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709958095056) (lf 1026943867457142880) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195179) (lf 6272640659568023879692) (lf 3195179) (lf 3195179))) (node (node (lf 30239724216359) (lf 9150449837458353291292) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 9371981917422762115126) (lf 58829979639883) (lf 58829979639883)) (node (lf 58830516477995) (lf 1130493676490096662) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359063) (lf 7969876226739257507860) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 7969849206241004863510) (lf 548883)) (node (lf 58827831894059) (lf 8486457122796149047324) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 109958276907066) (lf 14027448523) (lf 14027448523)) (node (lf 17114718439) (lf 1130493676758532122) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187979) (lf 1008892084880637963) (lf 7231979450987862016036) (lf 1187979)) (node (lf 35737416622121) (lf 13422362664) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376071239) (lf 8412724209487914467392) (lf 6376071239) (lf 6376071239)) (node (lf 206716307161176) (lf 1130511270018580522) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14563860629) (lf 7114014727) (lf 891820490707484740) (lf 14563860629)) (node (lf 11585104751532957843482) (lf 7822284272944942678060) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832853205) (lf 126459138850916) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 5682263784414951669772) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293663) (lf 1008892084880736284) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953940559313576148996) (lf 8412580088802280210486) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1603340847750594628) (lf 1130485979237498892) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3522869) (lf 7231979437793722482700) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 7674611231267590848538) (lf 2483134469)) (node (lf 59926403964965) (lf 9150611967044938924060) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513262256791076880) (lf 1144030862041055290) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1007735) (lf 138000118136864) (lf 1007735) (lf 1007735))) (node (node (lf 5436088337) (lf 119856096297000) (lf 855785095410728998) (lf 5436088337)) (node (lf 1466419) (lf 981901273039798312) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 125357748158536) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007709) (lf 1130525564072607792) (lf 1007709) (lf 1007709))) (node (node (lf 87421711769747) (lf 13422911560) (lf 1071978769453793374) (lf 87421711769747)) (node (lf 69823216705567) (lf 116559775957036) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025195679) (lf 1008922871877861460) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162395) (lf 6051207673089068548108) (lf 3162395) (lf 3162395))) (node (node (lf 12013838499) (lf 9371720694350722990108) (lf 12013838499) (lf 12013838499)) (node (lf 113263121064130) (lf 125356540198966) (lf 113263121064130) (lf 113263121064130)) (node (lf 13208400238163494748198) (lf 1103500665357533196) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408193) (lf 6051225691885624573972) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3506553) (lf 107764488110112) (lf 319495)) (node (lf 97318390243469) (lf 1035922479140667432) (lf 97318390243469) (lf 97318390243469)) (node (lf 679955) (lf 1144040757645852730) (lf 679955) (lf 679955)) (node (lf 2056439) (lf 1130494776941264932) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 1008900883859898412) (lf 7969930279830390702118) (lf 14161191059)) (node (lf 34638307680295) (lf 1117015860944044072) (lf 34638307680295) (lf 34638307680295)) (node (lf 52233044189211) (lf 9371927884122838220872) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529118) (lf 1130512370872401982) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10477894764999764770828) (lf 16644137080) (lf 8191327254005001420868) (lf 10477894764999764770828)) (node (lf 1581121) (lf 8412697176895033917484) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 9150593986731289870426) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178789) (lf 8781343810401557757964) (lf 3178789) (lf 3178789))) (node (node (lf 6778363941) (lf 981870486714007580) (lf 6778363941) (lf 6778363941)) (node (lf 13490512069) (lf 9150566945342316298294) (lf 13490512069) (lf 13490512069)) (node (lf 2040037) (lf 1130514567077117972) (lf 2040037) (lf 2040037)) (node (lf 3178833) (lf 972858889278324756) (lf 3178833) (lf 3178833)))) (node (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 828755800930730020) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 116553870164008) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429731860) (lf 125357211287616) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8121147495) (lf 1130500274633703462) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670547) (lf 1008906378532012043) (lf 909828291610361904) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 8486322023603420708908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 125358553464916) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 1130517869235929162) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 1035951068926492768) (lf 2214846487) (lf 2214846487)) (node (lf 5570601027) (lf 864791188308705334) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 9150621011627589025888) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 8191102043237306908684) (lf 3375405) (lf 3375405))) (node (node (lf 88858040197222780681601030) (lf 8043681221830785957916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982089117834) (lf 900825483422728250) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 109412288176132714901618730) (lf 1130500273559961622) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359067) (lf 855766396733489174) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 747682203089240090) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 8265123215508996046876) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 14630469690) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452463) (lf 138001058578458) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302667) (lf 1116978478823964700) (lf 7674737337554715590692) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 1026930672914726952) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6376022039) (lf 8486529200181396406336) (lf 6376022039) (lf 6376022039)) (node (lf 16712130777) (lf 1103500667370799146) (lf 16712130777) (lf 16712130777))) (node (node (lf 1515669) (lf 139646432919563) (lf 1071964475802632260) (lf 1515669)) (node (lf 12684992669) (lf 8486367059599694495788) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 15435907174) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 6272559594774731063308) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164884652048) (lf 1116978477548240924) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182341) (lf 9371810780636921724982) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603340847750348836) (lf 1130493675819008012) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3473719) (lf 7305793435686459179020) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 999900282681540634) (lf 4630814725)) (node (lf 59926403915789) (lf 1116978477548781596) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 119853881704506) (lf 14027448521) (lf 14027448521)) (node (lf 1007715) (lf 138001460477984) (lf 1007715) (lf 1007715))) (node (node (lf 14026940557) (lf 126450682626055) (lf 936849888703545382) (lf 14026940557)) (node (lf 3959873587) (lf 116555346772008) (lf 3959873587) (lf 3959873587)) (node (lf 123709622493385) (lf 139651399532616) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056413) (lf 134703329247300) (lf 2056413) (lf 2056413))) (node (node (lf 8043492070650799079562) (lf 14228217940) (lf 8781532989073698357310) (lf 8043492070650799079562)) (node (lf 106115691372703) (lf 126455380754476) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699612319) (lf 1026937270387376212) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293467) (lf 8781325796003048243212) (lf 3293467) (lf 3293467))) (node (node (lf 15235080355) (lf 100066027552796) (lf 15235080355) (lf 15235080355)) (node (lf 126457663250626) (lf 139650191573046) (lf 126457663250626) (lf 126457663250626)) (node (lf 16577847527) (lf 1130485979774369812) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 7010456383720266088468) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646737) (lf 3375485) (lf 118759604551712) (lf 1646737)) (node (lf 8707709976289488486564) (lf 100059450884136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 109964048269376) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 134702523777060) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 94567328989228) (lf 855785095679164458) (lf 12013756563)) (node (lf 65425170161703) (lf 1117018059967332392) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 9150593976835685220424) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388959) (lf 1130522266477199422) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 86322065875085) (lf 1008922874092453972) (lf 8781587036667273412678) (lf 86322065875085)) (node (lf 175926222913568) (lf 8486511174787770613804) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738600517664) (lf 9150612001129799385178) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211559) (lf 855760899175350284) (lf 3211559) (lf 3211559))) (node (node (lf 94569074278532) (lf 1144000075715264540) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270279) (lf 1008906379203444790) (lf 14564270279) (lf 14564270279)) (node (lf 61030211084387) (lf 1130522263658627092) (lf 61030211084387) (lf 61030211084387)) (node (lf 3293521) (lf 882806691967041556) (lf 3293521) (lf 3293521)))) (node (node (node (lf 95118293082253) (lf 774704900767711243) (lf 828759099465662500) (lf 95118293082253)) (node (lf 11879702699) (lf 7114014760) (lf 11879702699) (lf 11879702699)) (node (lf 121510330785989) (lf 139650862661696) (lf 121510330785989) (lf 121510330785989)) (node (lf 1040503) (lf 1103490771497566246) (lf 1040503) (lf 1040503))) (node (node (lf 117108525670533) (lf 100062672109579) (lf 7969849220534656024624) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 864785690750566444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 139652204838996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 1130534361910591562) (lf 3293443) (lf 3293443))) (node (node (lf 4228112411) (lf 1144037459110920203) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 981884780365168694) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 9372063005305799114848) (lf 6913024067) (lf 6913024067)) (node (lf 3506477) (lf 7453250294686092181516) (lf 3506477) (lf 3506477))) (node (node (lf 100067236438178) (lf 9150485866255372320796) (lf 100067236438178) (lf 100067236438178)) (node (lf 981897982089117834) (lf 1008911876090232890) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693613) (lf 1130511268676403222) (lf 7315693613) (lf 7315693613)) (node (lf 3539291) (lf 828753600967917590) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335435) (lf 3539303) (lf 882790193923620890) (lf 1335435)) (node (lf 783720904639398026) (lf 9150566931048665137180) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 868410) (lf 16040714439) (lf 16040714439)) (node (lf 1958097) (lf 1130517866014703642) (lf 1958097) (lf 1958097))) (node (node (lf 1695903) (lf 94560953106443) (lf 7969930278730879074340) (lf 1695903)) (node (lf 106114751783085) (lf 14227767336) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104419557378146326) (lf 9150620994035402981440) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2056315) (lf 1130534359763107882) (lf 2056315) (lf 2056315))) (node (node (lf 118759605059732) (lf 12886040640) (lf 999907981276201030) (lf 118759605059732)) (node (lf 69823350956091) (lf 7822320301741961707564) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 17046683754) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 7231790286609372577804) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 94568469331996) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 8412616117599299239990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 1130500272888872972) (lf 15369543845) (lf 15369543845)) (node (lf 3440955) (lf 8191246158425383026700) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1613957) (lf 3506547) (lf 101166075904032) (lf 1613957)) (node (lf 11068532859376786243596) (lf 94561892663336) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027399313) (lf 123152416636986) (lf 14027399313) (lf 14027399313)) (node (lf 811059) (lf 138002265882656) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 864785690750451723) (lf 7231979452087373643814) (lf 1204243)) (node (lf 12282388627) (lf 1026940568519524392) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 954873079279550536) (lf 16711885013) (lf 16711885013)) (node (lf 2007229) (lf 138002266783818) (lf 2007229) (lf 2007229))) (node (node (lf 1286173) (lf 15033524320) (lf 8781541996272953114686) (lf 1286173)) (node (lf 140200551833775) (lf 8043735273822407524396) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161129118) (lf 9150621005030519259220) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473693) (lf 828747003226963980) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 8412535038512355262492) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 8486457137089800208438) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 1103473178103300116) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 7969687075554907602964) (lf 3342661) (lf 3342661)))) (node (node (node (lf 221195) (lf 3473789) (lf 972881979022753824) (lf 221195)) (node (lf 8707709976289488437388) (lf 981884780365135912) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132995625029) (lf 8412616123096857378880) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859763) (lf 1103490771363348516) (lf 1859763) (lf 1859763))) (node (node (lf 1946329107) (lf 864791188308672523) (lf 999900283755282474) (lf 1946329107)) (node (lf 11437512784544503578646) (lf 139646433312808) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357895706) (lf 9150611991234194735176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1148555360443678942) (lf 1103500669115629636) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 846763051944411276) (lf 1008926169741606923) (lf 8781623067663315697738) (lf 846763051944411276)) (node (lf 869299194305118384) (lf 1026915280154820652) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025179345) (lf 1117012562409242714) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408169) (lf 972854491231813644) (lf 3408169) (lf 3408169))) (node (node (lf 1026915284114751620) (lf 8043645193033766928412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646789) (lf 1026920777712959542) (lf 1646789) (lf 1646789)) (node (lf 59930564976683) (lf 1130488178931875862) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424597) (lf 999900282278887444) (lf 3424597) (lf 3424597)))) (node (node (node (lf 774698310208405636) (lf 85765799510027) (lf 7969786163542802956324) (lf 774698310208405636)) (node (lf 11745452199) (lf 12885426216) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 9150539929242110165056) (lf 119311307415701) (lf 119311307415701)) (node (lf 974903) (lf 1103500667102363686) (lf 974903) (lf 974903))) (node (node (lf 3691241495) (lf 109955995090955) (lf 8781541988576371720240) (lf 3691241495)) (node (lf 16711622839) (lf 981879282807029804) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 14630600794) (lf 6510321755) (lf 6510321755)) (node (lf 3547567) (lf 1130525566220091472) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 136347495776263) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 100062672142390) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 1117019159479009382) (lf 15504007363) (lf 15504007363)) (node (lf 3260721) (lf 7010555458514021908492) (lf 3260721) (lf 3260721))) (node (node (lf 1035927981531652258) (lf 125354795368476) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6376005711) (lf 1116998268757737530) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 1103496267982045206) (lf 1957999) (lf 1957999)) (node (lf 3375457) (lf 7969786155846221561878) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155655) (lf 3539297) (lf 972878684648833046) (lf 155655)) (node (lf 1400875) (lf 8043735265026314502172) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1008916274136809530) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 1130525562327777302) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 253963) (lf 954848892238331932) (lf 972878685588357156) (lf 253963)) (node (lf 16040583343) (lf 1035933474257109032) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 981890278997311552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 134702523826218) (lf 17114783927) (lf 17114783927))) (node (node (lf 100066162565266) (lf 119856096297018) (lf 972881985465417790) (lf 100066162565266)) (node (lf 32439015923739) (lf 1116987273641410604) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 15033253984) (lf 6241820701) (lf 6241820701)) (node (lf 3260685) (lf 1130534362850115672) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 900805692213231644) (lf 14966579351) (lf 14966579351)) (node (lf 46734143692867) (lf 7822284278442500816950) (lf 46734143692867) (lf 46734143692867)) (node (lf 59930162520101) (lf 1103463281961631756) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424565) (lf 936849886958714892) (lf 3424565) (lf 3424565)))) (node (node (node (lf 873787397950750852) (lf 3539307) (lf 828755800259641370) (lf 873787397950750852)) (node (lf 26941055131685) (lf 9371954881531346681884) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 1035944469373550650) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906513073) (lf 134701180551200) (lf 15906513073) (lf 15906513073))) (node (node (lf 3288473613) (lf 1138728) (lf 828759099599880230) (lf 3288473613)) (node (lf 11879686289) (lf 868392) (lf 11879686289) (lf 11879686289)) (node (lf 6510288969) (lf 116561655005256) (lf 6510288969) (lf 6510288969)) (node (lf 2089211) (lf 1130517867491098672) (lf 2089211) (lf 2089211))) (node (node (lf 85232590831888008332066826) (lf 105560230330375) (lf 1071971072872398928) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 900814490588217388) (lf 69823350956063) (lf 69823350956063)) (node (lf 8523604047) (lf 9150566961834990714964) (lf 8523604047) (lf 8523604047)) (node (lf 3277079) (lf 8191020978444014092300) (lf 3277079) (lf 3277079))) (node (node (lf 3422904355) (lf 8486276978811053899804) (lf 3422904355) (lf 3422904355)) (node (lf 5302198343) (lf 116560447045686) (lf 5302198343) (lf 5302198343)) (node (lf 61029808136231) (lf 1130514566540247052) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309887) (lf 8781623033578455236620) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 101166478606368) (lf 13221666949)) (node (lf 95119232770189) (lf 981879282806915112) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1144039658134208570) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 134705073340448) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 981879282806915083) (lf 7969885243834116915238) (lf 10134659219)) (node (lf 169328146415636) (lf 1026943867054456872) (lf 169328146415636) (lf 169328146415636)) (node (lf 1117015867454554312) (lf 8486484168583169130568) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2089087) (lf 134706147819630) (lf 2089087) (lf 2089087))) (node (node (lf 18143888187405) (lf 868363) (lf 7969885260326791331908) (lf 18143888187405)) (node (lf 1144019871287591070) (lf 9150539918246993887276) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332690051105) (lf 8412724223781565628506) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244321) (lf 7674539165976971395084) (lf 3244321) (lf 3244321))) (node (node (lf 55528357437477) (lf 864776894657544220) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455614661) (lf 8412697182392592056374) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504023753) (lf 138001058529300) (lf 15504023753) (lf 15504023753)) (node (lf 3195211) (lf 882786895388737556) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1400971) (lf 3408255) (lf 1071975465952673824) (lf 1400971)) (node (lf 7449485359) (lf 1144014369366392872) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 116561118134336) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007253) (lf 1130525563267301412) (lf 2007253) (lf 2007253))) (node (node (lf 10182981046450943836164) (lf 954863185889493046) (lf 855785096081817648) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 8043600165833586163756) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 9372062992111659581512) (lf 121510733439131) (lf 121510733439131)) (node (lf 3187075) (lf 1103503967784779846) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651824268) (lf 1144034160575987723) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1597507) (lf 1116987273641803820) (lf 1597507) (lf 1597507)) (node (lf 123709958062288) (lf 9150612004428334268512) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244331) (lf 828753600296828940) (lf 3244331) (lf 3244331))) (node (node (lf 56628003282983) (lf 9371810766343270563868) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979607107) (lf 1116992771199942710) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176133265261609034) (lf 1103473178237517846) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408215) (lf 693636808134836246) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 8191210135125922136086) (lf 548899)) (node (lf 58827831861283) (lf 954848890023739420) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448519) (lf 1117002666804314170) (lf 14027448519) (lf 14027448519)) (node (lf 17114718415) (lf 1130494776270176282) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302673) (lf 1026906483658555403) (lf 7305793448880598712356) (lf 1302673)) (node (lf 35737416605737) (lf 954873077803057192) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376071191) (lf 8486511185782886891584) (lf 6376071191) (lf 6376071191)) (node (lf 25233924214) (lf 1130512369530224682) (lf 25233924214) (lf 25233924214))) (node (node (lf 1515671) (lf 7114014731) (lf 936856486981271620) (lf 1515671)) (node (lf 11585104749883086422042) (lf 8043645201829859950636) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853149) (lf 15301689444) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 666609712812425228) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293661) (lf 1026906483658653724) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940565910645915652) (lf 8486367065097252634678) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1603340847750594596) (lf 1130488178260787212) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3359031) (lf 7305766414088694906892) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 8191120065332397817882) (lf 4630618117)) (node (lf 26941055082509) (lf 9371972895929856196636) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 1008926169741606970) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974947) (lf 138000520839200) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 123151745089547) (lf 882806693175001126) (lf 5436219409)) (node (lf 450611) (lf 1008922871206674472) (lf 450611) (lf 450611)) (node (lf 66526963769429) (lf 126457259802696) (lf 66526963769429) (lf 66526963769429)) (node (lf 893021) (lf 1130534360165761072) (lf 893021) (lf 893021))) (node (node (lf 120407194837147) (lf 1008916277022687304) (lf 7305793463174249873470) (lf 120407194837147)) (node (lf 96111964126363120197550110) (lf 119858310889516) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862863) (lf 9150593983432754987092) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195163) (lf 6272568601973985820684) (lf 3195163) (lf 3195163))) (node (node (lf 15235063971) (lf 819740897981153308) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278210) (lf 126456051843126) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 13208400242012120989734) (lf 1130525561656688652) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3440961) (lf 6125012668180596998164) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 3539321) (lf 108863999754272) (lf 581639)) (node (lf 103915460010125) (lf 94565113888808) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 136347495776314) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 1130496975964553252) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 1026915279751708679) (lf 828759099868315690) (lf 10403111059)) (node (lf 34638307680279) (lf 1144037459110920232) (lf 34638307680279) (lf 34638307680279)) (node (lf 51133398278219) (lf 8412724213885960978504) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093884496544902529086) (lf 1130514569895690302) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478164982626875817996) (lf 17046790270) (lf 7674755370644922777670) (lf 10478164982626875817996)) (node (lf 35738356162593) (lf 8486484153190006341676) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332555800609) (lf 9371954915616207143002) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260709) (lf 738667307118886924) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 1026906483658801180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013063) (lf 9371927874227233570870) (lf 119311039013063) (lf 119311039013063)) (node (lf 1876169) (lf 1103496267847827476) (lf 1876169) (lf 1876169)) (node (lf 3211601) (lf 828752501322055700) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9887580933094851559428) (lf 3539327) (lf 7231889378995314442276) (lf 9887580933094851559428)) (node (lf 4228243495) (lf 119852807700520) (lf 4228243495) (lf 4228243495)) (node (lf 12544200348022960848916) (lf 126456722931776) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 991351) (lf 134702523793446) (lf 991351) (lf 991351))) (node (node (lf 10537312389) (lf 1008906381418037302) (lf 936849889374634032) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 819749697295401004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 126458065109076) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 1103500669518282826) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 123152416636939) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 900819985864540214) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 9371981940512506298464) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 828755799320117260) (lf 3391789) (lf 3391789))) (node (node (lf 88859811084653856798556166) (lf 8265042150715703230492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113263322349706) (lf 12885426234) (lf 113263322349706) (lf 113263322349706)) (node (lf 1941613) (lf 134702523662358) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 6272631657866327261206) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 765696601867157530) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 8412697168098940895260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 15033172026) (lf 14966972619) (lf 14966972619)) (node (lf 1144045712428351662) (lf 1130507970409906202) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1433739) (lf 1144000075715018763) (lf 7969885242734605287460) (lf 1433739)) (node (lf 11215841098488869093392) (lf 1035937872303685672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6375923735) (lf 1026926275271098432) (lf 6375923735) (lf 6375923735)) (node (lf 16712130745) (lf 1130522265135022122) (lf 16712130745) (lf 16712130745))) (node (node (lf 1777813) (lf 900825483422728203) (lf 909835988728627270) (lf 1777813)) (node (lf 105565801250972) (lf 864785693569187884) (lf 105565801250972) (lf 105565801250972)) (node (lf 1008927827197329564) (lf 136354877866086) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326223) (lf 6493920523659648335884) (lf 3326223) (lf 3326223))) (node (node (lf 10625756967207516225564) (lf 1144000075715117084) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1026937276696404162) (lf 109963377180726) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369789637) (lf 1103473177566429196) (lf 15369789637) (lf 15369789637)) (node (lf 3522871) (lf 7969876222341210996748) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1155205) (lf 3391859) (lf 7453340374375221149722) (lf 1155205)) (node (lf 11068262641749675245580) (lf 1144000075715657756) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101206735) (lf 1117012562409111610) (lf 15101206735) (lf 15101206735)) (node (lf 1007699) (lf 138001863180320) (lf 1007699) (lf 1007699))) (node (node (lf 1450129) (lf 139646432772107) (lf 972878685722574886) (lf 1450129)) (node (lf 3959840803) (lf 1117009263874179112) (lf 3959840803) (lf 3959840803)) (node (lf 136904298930389) (lf 8265096218100487585864) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056381) (lf 134703463465030) (lf 2056381) (lf 2056381))) (node (node (lf 981871590655615114) (lf 14630469643) (lf 7674737351848366751806) (lf 981871590655615114)) (node (lf 140200686117047) (lf 11543593004) (lf 140200686117047) (lf 140200686117047)) (node (lf 1144037465621479630) (lf 9150611997831264501844) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3375389) (lf 6051225687487578062860) (lf 3375389) (lf 3375389))) (node (node (lf 12013887651) (lf 7822239228152575868956) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 8043735279319965663286) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1130488178797658132) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 7231817312605183361044) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13422952580) (lf 3391869) (lf 122058139484192) (lf 13422952580)) (node (lf 8707655931444491223180) (lf 900819985864507432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 7822320312737077985344) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 101166076616740) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 1144008871808172043) (lf 891813892698193962) (lf 14161240211)) (node (lf 65425170161687) (lf 1144039658134208552) (lf 65425170161687) (lf 65425170161687)) (node (lf 50033349713947) (lf 9371954905720602493000) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310388927) (lf 1130525565012131902) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 103914386186389) (lf 1026937269984591883) (lf 8191327255104513048646) (lf 103914386186389)) (node (lf 106115691421881) (lf 9150593961442522431532) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944727638820388896) (lf 1035947768177016922) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227943) (lf 882782497342226444) (lf 3227943) (lf 3227943))) (node (node (lf 125355869642914) (lf 7379562406379015110684) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646791) (lf 9150593966940080570422) (lf 1646791) (lf 1646791)) (node (lf 61030211084363) (lf 1130525562193559572) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342673) (lf 891813891221798932) (lf 3342673) (lf 3342673)))) (node (node (node (lf 95118293049477) (lf 774704907143184412) (lf 7010555471708161441828) (lf 95118293049477)) (node (lf 11879702695) (lf 136347495383080) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 8265096213702441074752) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 1130512369261789222) (lf 8523800631) (lf 8523800631))) (node (node (lf 954848892909928580) (lf 100064887128118) (lf 7305793455477668479024) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 900814488306401324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 123159932829786) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3318163) (lf 1103500669920936016) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 1144037459983581280) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1008906378532044854) (lf 15235326147) (lf 15235326147)) (node (lf 6913024035) (lf 9371981942711529554020) (lf 6913024035) (lf 6913024035)) (node (lf 3522861) (lf 7969759128750899150860) (lf 3522861) (lf 3522861))) (node (node (lf 126455515504802) (lf 116558702215196) (lf 126455515504802) (lf 126455515504802)) (node (lf 1695823) (lf 1026926274868150330) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 1103490770423824406) (lf 1941733) (lf 1941733)) (node (lf 3178845) (lf 6494019608349008805910) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597579) (lf 3359083) (lf 891797393312579610) (lf 1597579)) (node (lf 95669055742090) (lf 9371927859933582409756) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040845519) (lf 16643981370) (lf 16040845519) (lf 16040845519)) (node (lf 1958065) (lf 1103500666297057306) (lf 1958065) (lf 1958065))) (node (node (lf 1695919) (lf 94567328481320) (lf 8191291207615796346916) (lf 1695919)) (node (lf 11879702701) (lf 14630469672) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 9371981922920320254016) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 138001058758704) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 954868679756480523) (lf 1071965575314260038) (lf 1269787)) (node (lf 35738356211759) (lf 8043681230626878980140) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510338127) (lf 139654620758136) (lf 6510338127) (lf 6510338127)) (node (lf 3277077) (lf 7305577262904345001996) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 7822194192156302082076) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 8486403093894271664182) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074083391570215076) (lf 134702523580428) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 8781541968785162420236) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3539315) (lf 972867685371379744) (lf 10000375941)) (node (lf 97318390292645) (lf 864785690750451752) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206673) (lf 1117015860944044090) (lf 15101206673) (lf 15101206673)) (node (lf 679987) (lf 134704133701664) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 11543085067) (lf 7305793449980110340134) (lf 1543675923)) (node (lf 100067571941522) (lf 1035947767908483112) (lf 100067571941522) (lf 100067571941522)) (node (lf 136904298930377) (lf 9150539933640156676168) (lf 136904298930377) (lf 136904298930377)) (node (lf 1941725) (lf 134704134553680) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236565) (lf 15301640199) (lf 7969903271426765963326) (lf 18143888236565)) (node (lf 140200551833759) (lf 8265096202707324796972) (lf 140200551833759) (lf 140200551833759)) (node (lf 1144037465621381278) (lf 9371981933915436531796) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3490077) (lf 7010456379322219577356) (lf 3490077) (lf 3490077))) (node (node (lf 2751766563) (lf 8486322014807327686684) (lf 2751766563) (lf 2751766563)) (node (lf 48933703852101) (lf 954863183674900534) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143297191) (lf 1130496974890811412) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 738671705165398036) (lf 3227975) (lf 3227975)))) (node (node (node (lf 352267) (lf 3506557) (lf 999903577189629984) (lf 352267)) (node (lf 1433647) (lf 1026920777309929512) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 8486403099391829803072) (lf 51132995624981) (lf 51132995624981)) (node (lf 1728691) (lf 1130514568150859812) (lf 1728691) (lf 1728691))) (node (node (lf 5704425491) (lf 12214255623) (lf 7969849217236121141290) (lf 5704425491)) (node (lf 11437512780695877238806) (lf 1144050653250650152) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584816600607743361050) (lf 1035937872572366920) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1148555360443678910) (lf 1130534361507938372) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 990878240020267148) (lf 1008926172627337306) (lf 8191327260602071187536) (lf 990878240020267148)) (node (lf 106115624304824) (lf 9150611975841031946284) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709890961617) (lf 1144034160576118874) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457321) (lf 828752500785184780) (lf 3457321) (lf 3457321))) (node (node (lf 125355869642884) (lf 8412580074508629049372) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564335817) (lf 9371972910223507357750) (lf 14564335817) (lf 14564335817)) (node (lf 61030076801099) (lf 134700240994326) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473749) (lf 1071957876316946452) (lf 3473749) (lf 3473749)))) (node (node (node (lf 774704907278172292) (lf 864776894657298443) (lf 855785095276511268) (lf 774704907278172292)) (node (lf 12819226795) (lf 954868679756480552) (lf 12819226795) (lf 12819226795)) (node (lf 121510330671253) (lf 9371900858127027437632) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114800375) (lf 1130522264866586662) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256632915856606773254) (lf 475147) (lf 8781623053369664536624) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 1008900880973905964) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 136354072559706) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 1130534362313244752) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 136347495776267) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1116992771199549494) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 1144040757645885542) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 7969786150348663422988) (lf 3309873) (lf 3309873))) (node (node (lf 26940786663461) (lf 126454307012636) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 1144019866924613690) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324327) (lf 1130517865746268182) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408225) (lf 8781442895090918227990) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155659) (lf 3375461) (lf 999900282413105174) (lf 155659)) (node (lf 32438747504683) (lf 8265096193911231774748) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 1026930672914726970) (lf 7449731143) (lf 7449731143)) (node (lf 13503516619794991923246) (lf 1130534358420930582) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 385035) (lf 981870486713761803) (lf 999900283352629284) (lf 385035)) (node (lf 8781505959783715651750) (lf 105560230330408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834291348) (lf 9150566950839874437184) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781943) (lf 138001058709546) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237141) (lf 123151745236999) (lf 999903583229689918) (lf 1237141)) (node (lf 11585104751532957909034) (lf 1144008871808286764) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12839366271999406669852) (lf 136354475212896) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3293453) (lf 1130534363252768862) (lf 3293453) (lf 3293453))) (node (node (lf 14966841503) (lf 10469310492) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 8043645207327418089526) (lf 55531042054213) (lf 55531042054213)) (node (lf 55531981545509) (lf 1130484879725854732) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473717) (lf 972878683977744396) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3211631) (lf 7010528444612839030810) (lf 1089541)) (node (lf 26941055131661) (lf 8486529180390187106332) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502259728) (lf 116555346772026) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1712305) (lf 137999715434528) (lf 1712305) (lf 1712305))) (node (node (lf 5435957261) (lf 116553870016523) (lf 7305703377987562766374) (lf 5435957261)) (node (lf 12953460881) (lf 16643981352) (lf 12953460881) (lf 12953460881)) (node (lf 8120967257) (lf 119860189937736) (lf 8120967257) (lf 8120967257)) (node (lf 2056411) (lf 1103500667773452336) (lf 2056411) (lf 2056411))) (node (node (lf 85232590957989897477251082) (lf 1144019866924613643) (lf 999917876880851032) (lf 85232590957989897477251082)) (node (lf 69823216705591) (lf 9150485875051465343020) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 9371927890719907987540) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293463) (lf 8781316788803793485836) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 774704904928591900) (lf 11208532131) (lf 11208532131)) (node (lf 6912811079) (lf 119858981978166) (lf 6912811079) (lf 6912811079)) (node (lf 13208400242012121219142) (lf 1103496267310956556) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3350935) (lf 8781650055176219508748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 972874282441244704) (lf 13221798021)) (node (lf 103915460059277) (lf 1008900880973791272) (lf 103915460059277) (lf 103915460059277)) (node (lf 745555) (lf 126450951569466) (lf 745555) (lf 745555)) (node (lf 2007251) (lf 138003608223776) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 981879286095626284) (lf 8191246172719034187814) (lf 10403094675)) (node (lf 20669825044) (lf 1035951066443415592) (lf 20669825044) (lf 20669825044)) (node (lf 1794139) (lf 981894677043822664) (lf 1794139) (lf 1794139)) (node (lf 69826975227967) (lf 138004682702958) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 51129505521685) (lf 1138794) (lf 7969930296323065118788) (lf 51129505521685)) (node (lf 9371810785588483047582) (lf 9371900847131911159852) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332690018385) (lf 8486511200076538052698) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 7969687071156861091852) (lf 3277089) (lf 3277089))) (node (node (lf 6778331173) (lf 900805692213379100) (lf 6778331173) (lf 6778331173)) (node (lf 119310502125765) (lf 8486484158687564480566) (lf 119310502125765) (lf 119310502125765)) (node (lf 2040039) (lf 1130507970007253012) (lf 2040039) (lf 2040039)) (node (lf 3244363) (lf 891794094777696276) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1663115) (lf 3441023) (lf 828753601907441700) (lf 1663115)) (node (lf 3154468903) (lf 109955995090984) (lf 3154468903) (lf 3154468903)) (node (lf 51132995510293) (lf 119859653066816) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 1130534359360454692) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 981884780365135883) (lf 882806693846089776) (lf 10537312403)) (node (lf 105015642841239) (lf 8264961094718503436332) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 119860995244116) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 1130525565549002822) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 1144034161448697946) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 1144008871808679980) (lf 4765294659) (lf 4765294659)) (node (lf 123709823844560) (lf 9371972933313251541088) (lf 123709823844560) (lf 123709823844560)) (node (lf 3260715) (lf 7010510422517748121612) (lf 3260715) (lf 3260715))) (node (node (lf 56628540153895) (lf 109961632350236) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175256455500754599946) (lf 1144014369366818870) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 109412288176133265261609002) (lf 1130494776001740822) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424599) (lf 7010456384819777716246) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 8781541974282720559126) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 9150539909450900865052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 1144024264971190330) (lf 14966989007) (lf 14966989007)) (node (lf 17114718383) (lf 1130496975293464602) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433745) (lf 85769020735499) (lf 7674728330355460833316) (lf 1433745)) (node (lf 35737416605713) (lf 981894675969933352) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973270551) (lf 9150593972437638709312) (lf 5973270551) (lf 5973270551)) (node (lf 206716307161176) (lf 1130514568553513002) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1777815) (lf 9329000506) (lf 972885284000301124) (lf 1777815)) (node (lf 12953559213) (lf 8265006130714777223212) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 136354743648356) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 6051198665889813790732) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293649) (lf 1035913683047612444) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377182403) (lf 864791191127326774) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 137998104789004) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408183) (lf 7453340366678639755276) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 909828290133966874) (lf 2483200005)) (node (lf 59926672416805) (lf 1035913683316555804) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256791027728) (lf 1026940568519524410) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 974931) (lf 16443179040) (lf 974931) (lf 974931))) (node (node (lf 1187981) (lf 125351036780551) (lf 891813892429758502) (lf 1187981)) (node (lf 483379) (lf 1026937269984591912) (lf 483379) (lf 483379)) (node (lf 66526426865737) (lf 13422641224) (lf 66526426865737) (lf 66526426865737)) (node (lf 208915397443676) (lf 134702926594110) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 120407060603027) (lf 1144024264971190283) (lf 7674728344649111994430) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 123156845821996) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862815) (lf 9371954912317672259668) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244315) (lf 6493929530858903093260) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 7084369465202851627036) (lf 11476983971) (lf 11476983971)) (node (lf 126457260597442) (lf 12214681654) (lf 126457260597442) (lf 126457260597442)) (node (lf 16040911075) (lf 1130534357749841932) (lf 16040911075) (lf 16040911075)) (node (lf 3506497) (lf 6272586620770541846548) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1187973) (lf 3187075) (lf 111063023042592) (lf 1187973)) (node (lf 130303739076749) (lf 1116987273641295912) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 139646433312826) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 1103478676735262756) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 1026915279751708683) (lf 7453277332776530870314) (lf 12013723795)) (node (lf 30239992635415) (lf 1035953265466703912) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 8486511190180933402696) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544902398014) (lf 1130517868430622782) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164980977407000588) (lf 981901273039798283) (lf 8191264204709729747014) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 981879283881033772) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332287299617) (lf 8486529214475047567450) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309861) (lf 765688905285763084) (lf 3309861) (lf 3309861))) (node (node (lf 125905692565667) (lf 85769020981276) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 8412724203990356328502) (lf 14027399367) (lf 14027399367)) (node (lf 2040009) (lf 1130517865612050452) (lf 2040009) (lf 2040009)) (node (lf 3244369) (lf 828753600833699860) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9887652990688889487364) (lf 85771235328007) (lf 7305676355290286866468) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 125351036928040) (lf 7449468967) (lf 7449468967)) (node (lf 12544200349672429617172) (lf 12885770304) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8121147447) (lf 138001058676774) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295474325) (lf 1026920777309929483) (lf 972878686393663536) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 9150404810258172526636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 14227947604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 1130522267282505802) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 123154631311456) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 12214288438) (lf 13356277955) (lf 13356277955)) (node (lf 6778806339) (lf 1117015860944126048) (lf 6778806339) (lf 6778806339)) (node (lf 3440941) (lf 7010528436916257636364) (lf 3440941) (lf 3440941))) (node (node (lf 88859811120685952419553286) (lf 8412616103305648078876) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119860593516682) (lf 954868679756480570) (lf 119860593516682) (lf 119860593516682)) (node (lf 7315742821) (lf 138001058545686) (lf 7315742821) (lf 7315742821)) (node (lf 3440987) (lf 6493992586751244533782) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 101165404782618) (lf 1597573)) (node (lf 96218878664867) (lf 8486484144393913319452) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 15301640250) (lf 16040714443) (lf 16040714443)) (node (lf 1958125) (lf 1130512368456482842) (lf 1958125) (lf 1958125))) (node (node (lf 1695883) (lf 1144000076588236828) (lf 8191246171619522560036) (lf 1695883)) (node (lf 11215908654132681342992) (lf 109958276907048) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856315781190) (lf 9371972915721065496640) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 16711884985) (lf 1130525563669954602) (lf 16711884985) (lf 16711884985))) (node (node (lf 14564139157) (lf 12885426183) (lf 936857586492899398) (lf 14564139157)) (node (lf 1564735) (lf 9150449846254446313516) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 139653412798566) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 828743704692031500) (lf 3178773) (lf 3178773))) (node (node (lf 87046201075363972919820304) (lf 774704901707366428) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 954873085387358340) (lf 8043681236124437119030) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15369789605) (lf 1130494775330652172) (lf 15369789605) (lf 15369789605)) (node (lf 3359035) (lf 7453376395475658784780) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1220741) (lf 3424627) (lf 7969885237237047148570) (lf 1220741)) (node (lf 11068532859376786292772) (lf 9372062967922403770396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101206729) (lf 1144034160575987770) (lf 15101206729) (lf 15101206729)) (node (lf 1007667) (lf 134703462531104) (lf 1007667) (lf 1007667))) (node (node (lf 1712273) (lf 819749693805658123) (lf 999900283486847014) (lf 1712273)) (node (lf 3959840787) (lf 1144030862041055272) (lf 3959840787) (lf 3959840787)) (node (lf 15101272277) (lf 8412670170690432434248) (lf 15101272277) (lf 15101272277)) (node (lf 2007277) (lf 138001998348358) (lf 2007277) (lf 2007277))) (node (node (lf 981870491076804746) (lf 14630871130) (lf 7969885257028256448574) (lf 981870491076804746)) (node (lf 140200686117039) (lf 136350985551916) (lf 140200686117039) (lf 140200686117039)) (node (lf 1008928926708908190) (lf 9371972926716181774420) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391773) (lf 6125012663782550487052) (lf 3391773) (lf 3391773))) (node (node (lf 15235113123) (lf 8043600157037493141532) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 8265096208204882935862) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 137998641659924) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 7305604288900155785236) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138699) (lf 3416479) (lf 909831583300042784) (lf 1138699)) (node (lf 8707709976289488486540) (lf 12214255656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 981901281160872082) (lf 8043681241621995257920) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2056371) (lf 1130507971080994852) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 1144008872681259052) (lf 909828291207708714) (lf 7748434236364146507923)) (node (lf 11437260579116744491030) (lf 1144040757645852712) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584825608357357961290) (lf 8486529204579442917448) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204310257855) (lf 1130534361105285182) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 103914386186381) (lf 1117009265149542484) (lf 8781623065464292442182) (lf 103914386186381)) (node (lf 106115691421873) (lf 9371954890327439704108) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212121) (lf 9150621008329054142554) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260711) (lf 891789696731185164) (lf 3260711) (lf 3260711))) (node (node (lf 1026915284114751620) (lf 105563585773596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399365) (lf 9371954895824997842998) (lf 14027399365) (lf 14027399365)) (node (lf 61030211084331) (lf 1103512760522489876) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375445) (lf 936849887495585812) (lf 3375445) (lf 3375445)))) (node (node (node (lf 6346382602072256233604) (lf 819740897712504843) (lf 7231916400593078714404) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 139646432919592) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237829) (lf 8412670166292385923136) (lf 121510599237829) (lf 121510599237829)) (node (lf 974951) (lf 1130514568285077542) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 1144014369366392843) (lf 7969876242132420296752) (lf 1237015)) (node (lf 12953526455) (lf 11543199788) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 125358956118106) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326211) (lf 1130522267685158992) (lf 3326211) (lf 3326211))) (node (node (lf 4228112407) (lf 1117018059967332363) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 1026920777309962294) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 1117018059967381604) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 8191120057635816423436) (lf 3178801) (lf 3178801))) (node (node (lf 126456052375714) (lf 119857237147676) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436465227) (lf 1035933474257109050) (lf 5436465227) (lf 5436465227)) (node (lf 1941677) (lf 1130512368188047382) (lf 1941677) (lf 1941677)) (node (lf 3277151) (lf 828759098526138390) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335443) (lf 3391851) (lf 936833390257373210) (lf 1335443)) (node (lf 94569476931722) (lf 8412724189696705167388) (lf 94569476931722) (lf 94569476931722)) (node (lf 8781650092566125297862) (lf 17046683706) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040730801) (lf 1130522264061280282) (lf 16040730801) (lf 16040730801))) (node (node (lf 927837191354318986) (lf 100059182333963) (lf 8191327236412815376420) (lf 927837191354318986)) (node (lf 12953460911) (lf 15033172008) (lf 12953460911) (lf 12953460911)) (node (lf 6510288981) (lf 1116998268758081600) (lf 6510288981) (lf 6510288981)) (node (lf 1007723) (lf 1130507971886301232) (lf 1007723) (lf 1007723))) (node (node (lf 50031738724379) (lf 981890277923356683) (lf 972888582535184458) (lf 50031738724379)) (node (lf 35738356211743) (lf 8265042159511796252716) (lf 35738356211743) (lf 35738356211743)) (node (lf 8523620447) (lf 8412697198885266473044) (lf 8523620447) (lf 8523620447)) (node (lf 3162391) (lf 7453151215494289850380) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 8043555121041219354652) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276696404100) (lf 900819988146356278) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892455) (lf 1130507969470382092) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 7969903243938975268876) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 101166210138144) (lf 11074117765)) (node (lf 103915728511147) (lf 900814488306286632) (lf 103915728511147) (lf 103915728511147)) (node (lf 1008921229322158224) (lf 1144037459110920250) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13651140118577370775602) (lf 138002668584992) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1812111379) (lf 11543863340) (lf 7674728331454972461094) (lf 1812111379)) (node (lf 3422855189) (lf 119853881704488) (lf 3422855189) (lf 3422855189)) (node (lf 15101272265) (lf 9371900862525073948744) (lf 15101272265) (lf 15101272265)) (node (lf 1941693) (lf 138002669437008) (lf 1941693) (lf 1941693))) (node (node (lf 18143888236557) (lf 15301640203) (lf 7969930293024530235454) (lf 18143888236557)) (node (lf 864796144030826654) (lf 8412670155297269645356) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1144036915530023070) (lf 1117009263874359380) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522845) (lf 7231817308207136849932) (lf 3522845) (lf 3522845))) (node (node (lf 3020202019) (lf 819740901202378780) (lf 3020202019) (lf 3020202019)) (node (lf 12101460473106039095364) (lf 9150539923744552026166) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 9076870067985174806694) (lf 1103478675661520916) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457353) (lf 765693303332274196) (lf 3457353) (lf 3457353)))) (node (node (node (lf 614411) (lf 3539325) (lf 972885277557686304) (lf 614411)) (node (lf 3288719403) (lf 1035927976698888232) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 900825485704495168) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 1130517866685792292) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1946329093) (lf 12214255627) (lf 8191210146121038413866) (lf 1946329093)) (node (lf 11437512784544503480342) (lf 7379517379178834346028) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825607806998102042) (lf 9150620998433449492552) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1148555360443547838) (lf 1130514570432561222) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 990895282651873428) (lf 1035947770391609434) (lf 8781623070961850581072) (lf 990895282651873428)) (node (lf 106115624304816) (lf 9371972904725949218860) (lf 106115624304816) (lf 106115624304816)) (node (lf 1013431976714764496) (lf 9372063002007264231514) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522857) (lf 7010501415318493364236) (lf 3522857) (lf 3522857))) (node (node (lf 1368103) (lf 8486367050803601473564) (lf 1368103) (lf 1368103)) (node (lf 1712329) (lf 1035927976967716918) (lf 1712329) (lf 1712329)) (node (lf 61030076801067) (lf 137998775877654) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490133) (lf 7453340371076686266388) (lf 3490133) (lf 3490133)))) (node (node (node (lf 139275) (lf 10469212171) (lf 882806693040783396) (lf 139275)) (node (lf 16040452267) (lf 981890277923356712) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406084) (lf 8265123235300205346880) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 1130525563401519142) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546515) (lf 1138746) (lf 882809992917844030) (lf 10671546515)) (node (lf 136352328261814) (lf 1026915279751823404) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 139652607492186) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 1103503968992739416) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 139646433312779) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 1144014369366425654) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 9372063008604333998182) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3326257) (lf 855785093665898508) (lf 3326257) (lf 3326257))) (node (node (lf 1333091880732508196) (lf 10469851164) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5302214727) (lf 13422362682) (lf 5302214727) (lf 5302214727)) (node (lf 61030076833839) (lf 1103500666028621846) (lf 61030076833839) (lf 61030076833839)) (node (lf 3440993) (lf 855785094336987158) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p38473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8349398e49014609dc02c86b50d6649d474d9269249e061c0c1817f1e0e381c7118161027e030c024923d24961a9492c808904ce3a040f982c901fa1c7c39086e50dd21d043968193024a048c28d820b1469493e106927304ee1a949275269841a49cc13b86a524d2493e9278344a4d336bc1068e49003e4954711813f24ea3a6c35a86b104b2069c74082670096008c051924b00b21a9c04d818703060fcc7838e071de648f406184d324d149de428872ca4eb36bc10692731c92028c925827700b2088c35386a5047a0884733801f004600ac92a8e23027e01ac37f86e50e5649d41a2809b030e060c1f98f071c0e3bcc06184d3024949d6106924f24e71ad4358927184ae096c032827d24d549be10686b50d621a94045808d011e0d1415080af04ae49b612d926b83520882934c12501121cb4933c8510e1908361068ec6a4cb1b94931c741032549660619258a4c30644920c08924821d0292fc6a724bb018c09a523fa47e04fc0308dae8e331ad43528341069209dc1b1420d8d4a1c641068ead06b20d1492bc08d055108369268e9b041a0894733822724ae36ba92dc0c301124966385870d0dca1ba43a0872d032614640925257807e018435a86b3015e074c03b801f0226057c92ac17f243d1c660478095249a3a6c10682771d5a089473382271b5e00fc03b8099007e074c00f921f02261c6291cc72510561d5a38cc6b50d66057a1a1c74310a21c62106d2571d8e0d647569239041a0d0c35281d51cce07f4740925505c20d2292bd2390d4a0d1492ac20d06860a0413b8e811d5a07f40ea8e66a4a7218c419524f86b23b1a926c065249d22760558efc91331bd43ac420d8d4e1a945288a45041a061c2918f06841b293451d889d249e3a6c105820d06862cc42f7856d1132226c3538a450d4a2944926831724a60d041a282c9050209dc7408ead03d61d54376870f24aa02240548e48a4ab1a6c91e83e30da21794432881f90ae207a929cec70696293451d889d249e3a6c105889911361a9c522924d06b2392475680a905260fd41f183ef1de549463ac80890dea1c4a922c6a72489493e13e821ca49b492c72441d583aa00540ee524b82ce1a9c0b4816b1c46381c924c0632489491e0d081eaa48b033409c42938526490e04487772483213c385523f827604f409f8dd91b5e00f403b523d8d4e1014200922d9dd246d47794343868648dc916923b8b9a015291cc18702fe3b1c7248e231e0e1ad4359811902263c142b08dd902be152409e89a0a46f1a9491ac08d011e0d22919c1a703e50d0e2e68343245a48c635a86a500aa0464046808f016a48be1b18344a45b1ac43298643007200ec2ce522b816a48a601d8054a2eb19a436686f9a2ea1a2a1a1c3430b961be45b2522786de0eba911c0171dbb008c0e946f98686173478286a5164e2da42e08b610ce215c491188670df2205c2d383bb07723bf476e92258076462a911c6a516d21a6c18b86cca44319c436686fd90c21bf4594c8530d5d0d0e1a18b28a43f1a9c90ec06302712ca618b8b28a437106429f4b299c0e3c14352869b22ee2d9c90d8b290b8a2d8c2b8866b0d1a210437e8813091e169a90dc4a91e0945de3349176a43310642af434385c63b1a1a0c34301320d0290bc09b06891e5630586dc8df71bec3ca52158612484e3cb86fd10821a328f3d1e70f2d06c60d881b30cbd484633e920f8976483633082fd0d31482e33491eaa3af475c3cb520990861e0e42b8782a40f211437c87ad069d481637287cb0851480e33b83a7092d480633082fb0d3147fe0c38345013a14f28fec6810cc20be434c51fb835a00928fcc6fd0f5147de33a86cea3eb1bf43d48350a3e70d4416d91f18f521e36431878ca3df06341a851ed81de057a8f5c69d0d9d1e163c283510df21eb28f4c86123cf218c3c051e58586468e35791a30f09478e15681e705b120de41b863ea3c31ce43edc8470fb51fae3f588630e69477e352867d0db947763f888030f3d476e43187eaa3b31fac8ebc8631081475637c879105b5474e26c863f0fde211c41b51d1892e1f5c3f1c8630fc5472e8e5865ea39f211c3c251cd854e0a7c04f46178c2e1b0a8e5c01f004215fa8e4c3110d85471e00787b5109e1b8a8e2c68b0aa2470e42288470ffd470633a832105b146fe25091bd888611a28ddc01300420e5a8dccf95045a43da8dbc30f15ed46d6033841306ee0fca8d9c29523631d444278776a35f02340488536a35b1a948d5c30f0d8546a64158724a34f025c01251a58d5e202c8d1c84710b106b60d581ad0cbd468620983aaa33f19f429a519d883a027a8cdc3f7085546661ef8054a32f198433e8698a32b1a946275193816a01528c8c3db00a9463e42787caa31b156436143eb80ce0dc41f54539881a0f141b783ac8a6b14e404d8534a31702dc8c4c3d700a9461e20683cf07590fae20583eaa30b10341e783aaa3071abc1a7885510ae1eaa8c0c86310a545fe13f821c843306bc10c517d8d1a16348bdc8431013215c404517989f6136221cc4310872027a8bbc68d0d9a45d6420917390c621828b8c0d5026545be337868ea2db113c2288024a2d71a8c1598319060d07ee0d7827b03f545a627d86a10a32111c26b5167894e12a462c4b99894e12a45cc5165991e1294630516383ce07fa8b0c3a7077d) (ReplayFast.packedGroup 6 0x210490a82fd17c94856334868c8e331c640bf8e128ec3083435a86b31c12384470780a925ae00e43b081130446089c0af80771b19484e03186a7027204d435a86b3003e004c06381d304960592372c6e51cd53a764328ca190ae1fb2367cca10cea0acc530869b1d3a0c243cb879b0f42218c42387b30f021e4443682c105b2071c0f3921524261b3a90ac69b23ee48542e186a70a46355290ac6a70a46354274ec6750d361a3442188570f324ba2650c2b30d361a946508d810cde4852650c2b3034a1a946508a610d360c243cb88630f020bf47588e1302fe0d2414082771cde4c4474e41a594c21a6c35281a505660c243cb87a110c61ecc3c0884110da23cc98792fb0582071c2e58d78a5f71a6c15983090f36211c3c8879710c61e0453092fb23824c460fe82c0a61f1a6c3528d8123ee484e3528d810d4e148c6ad48f38cde1a320d2c6a517ce1a9c5e488f314c20d2c1a08adb0d364c3c5f2921306120c2c0d282b726221ec43d9886d2627148c905531180920d3c1a8828d051605ac10880fd250a1d92909c6a517ce19a4909530f94c21a6c15783090f2e218c3c082c1038e172c5ed51f5a3ea1e5a422c84710894b9e389808895b738549228df094c329cc3528adb0d6a4b9c18b831b064e2a1c530930d85ee0d72985c4370acd4c266f792451c254b9e53986a7157e1a9456d869b0ce6148c367886510ae1e6497347d990ae1f62983c2af05854bfe1108e88a5f30d2c97f92f923294c1697f8bf8a6031a949808b02a607383470a86570c96376c17a82d125fe2dea980cb67064e2bb297fc6a525fe0c641938ca0a5ff1a945f3831b171d4bf68fc8308a5f74ba48fcc34f23f21e5a97cc32116f54bde339851f0d9d4bd615782c0a5e73b342018ed6a5df018c97752f182fe0d22977c21f043a007c04c921ea5db4b4c6ed524582fa4912975c0630d4e031c0a98136a5d30acc1938308a5cf0abc18452e590c6218490552e39c1e178470c52e18a46381296fc0af25454b760639254a5b716dc30a4d87a5b64b746c3813d1b194b760a2813f1b694b6e6db8e090286363a934c6a524d2185296cce3b02d637e296bc10d25714b5615792c8a5734ae46ed81691bbd4b4e07e80c3017a36d23abc04b0e221d5c044860303e14b4610892cf8112499c3b1476180ba0984025877d052e18043bb8211109e1d826c9c6e91b263662966c1870a7d4b163538e8f236a3a32945c1a10b4a07c273ac83f0ea91ba611682271c991b9608686e91cea1bb46f386e502d638a273ac05700b601747068e6902fe4a2a376c0a91c511b963748de700920834966826501121c2c38786e50dda1d0439192cf1cd238a496280490d4e1a9407e82c906820d2c0cc85410a6a39fc24a85190a3e39d46ae91b50bc239da967c06504fa08741109273002a02bc02a83e107aa39f42478e74a59b1a9c20184071cee46d473a52c58176030c96252cb815a0222964c2c123ce0c22963c8630f2d4b1692a8e0ca587026c1a452c18d4e0fbe03383eea57f0b0495ed2090d194aee030807aa57305ac0b88e088ef31d8c3bc82949b2708946c952b79cee169476f470190a21c02921d2430529460631f86af230220ca37ec6fd0d9d4ad637e920aa5673b849558efaa4a718fc9298806a56300fc03b52afa5424a8a956c8510ec54aae20c928ca55305a409f808900da4a9e385884f0dfd4a96052822d05294a8e030803500ed4a8635a86b3253f041c0af529d8d6a1acc94dc035006e058a949c40b25254a6620184071dbd4a5e3878088a52b012c0268e74a527018435383eea5231ad435286570c960bc41b18340a51f1254750528d8d4e1a9429f528ba43e09f4937c01f044149663538403080e3a8c8da8ea0a48b018c922522fa36a3b9a374d22f24e6493410686e91d0e083491786e905021ad4352805d24b20d8c1a0834505920ba40b3818702fe49ba944ce17236a3862943c0c30de14a0e01c9198a4f302b41fe877ca4d30fd43be525b8e021de64288778a4b3083491786e91d393946033840b013d1ba6939924d05021ad435986a70d4a0b841a481f30126026c0b3818702fe008c0cd81a702c20fcc92c86e91c5a38446cd8e511d063aac751813f09a608a44cf46e980924a04934925b0dd208941138d92a4b7099471d8da51c323bc4054813f0812496a934c6b50d6605843538d991c9a383c7158e8f1d2e08b409f84d3133d49660c18093249a49646f4522f850249e40d392690502083435a86a5245e059c0c3818302fe0d8c1a082c925051bc63788088a50b20fc391528380c23c149408e9d24df09946f78e311c26012406180a901fa49bc391883f0e1d1bc63788710a45f0a0435a86a5245d1df60448713052e1bd637a877ca503016c02e8e0ea4f30a0435a86a524f20d141a482e106c549fe427871ea4fb00d493dc5c900a949e614080611e0a023435a86b104a649d601a807aa4b7012492d526f9bde3b0c0248409011149a617081f28e6320ac39846e984d6017435384030bc22d3c10887630dd21c3404480a91c12134c7235259803e495401186a70136061c0c183f31bd6378c6ed8df91c0a08942f084d3169d3c160d78220841b08349378ec7006a01541ea83e1021a3ba4782848f1c0d1bc6378872501f9493e0308078a4970bdc1b1420d841a024c927420d9b5e)) (q (ReplayFast.packedGroup 6 0x1ede41f87b6a5f706a412b52e180c2090410e47a58f4a1fe439952a7a54e022296bc85125a71c34044518f811210b48c7870aa5731a9c96980fd00c602ec09b52b19d060c0c74f412b80ca04aa909c19506a54656032823d043d462606180fc9e0b0c0c1074ec989f6111c28c84d89c6b05fc13b83449c2701741074de3a32a022209ac0630d6a1acc35382750552023405881351b6b487c063816494c30a341a94a3586360d3a4dfc86511e3215c3cc47ed82fe0a041a241a5834a36d40898e1288631acc35386a50a6a14fc21885668ecf1f543d387088ebb0dbc1d5468f8ed21fe438342e38162092c15441a59c26042470481a502da4ae41718e14834b1a3c70886b50d6603640af8e1302120bdc3ae8d87034a382c058806105921fb470a88f105ca09d46ed8f05055201249698e0f2502088c3928269033e20ac3b348f18212384c17b810d26051fb63478e110d6a1acc06c815f1c26042417b875d1b0e069470580b105920b8417182771c1a376c154804b033a4b4c11182410e4a383c940882b04ce1d9e3b382108ebb1a6c35289e1146a273c157831b25f91a3e35a86b301b2057c70481091c260bdc530869b0d1e27844e7834d25aa38540fe82e11c191a3e35a86b301b2057c6c385c580c200d40578078834b0184058824b2561065642287ac825706bc13d822082131ad435981090256057c352868f034a06541938a350d4e35746da86430caa03846a08481096e35c429a85191c41065635a86b3021204ac0af8db5034a4be4982831706ba190c32a89bf01c22ef408c848082571d740c0921f0176018c3538135027629840d2868f02121fb42e2812b11e24be40b686a501fa1c7c4278741032a2bb62a085348ebb29840d2868f02121fb409586b525f24c1418b835d0d66190c32a82fd023212048c445c58d4a04ac5f386a71792491497c9305062e17143ae81811c0a1b2428d8ec91c0d1d7635a92f9260a0c5c909835e8b8b491435a92f9260a0c5c1af8de303860a8c576412ba48a1ad497c9305062e0d7c35283270eba04ac6f386e51c6a378a095d2450eba4b5c046832700c61ad497c9305062e0d7c35986a70d4a079c6be812b026e059497080350b894b8603186b525f24c1418b835f007e092c03d412b811a49146d980630d4a004c09585c5146a05146c5824b00ed4b5e922875d064e018c35a92f9260a0c5c1af86b30d4e1a9409a921f02ca007c00980b12592379c0f38d7d242617163528de3038e35e42e28054a59309d40f952418d1a48de357884310ae21523aec2d105661ad497c9305062e0d7c14492372602070c160878710621d740ff5237a5f20a8c98252338f0e3c06418875c8fdb069434792f9260a0c5c53086b50d4a1fb4193835f1c1249146ef82d11c521b947138e3583860a8c5b347ed8212069497c9305062e1ad43f6835c97a7004c01a8b9f82ca04da3f6cdb70d66190c32a82fd02322f942408e43177a119425684af1c6a2f4c3f68b9e8213069434786a70212018c0638137243e06047804ec99d922f4a8e1d241032d465641587109e031ad497c9305062e0d7435986a70d4a03bc17e81170ac246241938d5d1a8236046b884a30a323c028c4c6a70d4a2f9c5e48bbd17ca148c2518f008213069418b92f9260a04246ed80d91c260bf434786a523122f9c5f28761855e1d8416151898d1e069435282b3064e0b546c09179a57a0b0a3cbc6b502260d72347c1a525f24c1418b868f0f2e376c8bc81098d6a04241ae51798f2e1a9c3528db522f2388429a86b30c8619548c48c27096e12028c4c6b50d66057c07089cea2f31a9c619852323293b2635a86b31d920d7a3cbd2450d1e1a9c6199195034a4be498283170d6a1acc3cb80c7243e0d7c0c08e050d92146c7038c3b1d93187c2b147978d1e49145bd91950cea1acc32186550f2e1204764917918993b263538c33232a1a9425a853525c11e5e922868f1b66069497c93050d66309c98482fd189a1e5c24e84ad095e119461d8c0b1be61fb61eb85668f2f0464700468f96f6465433a86a71866069497c9305062e1a6c3cb8ec905fa31348bc8c27088a13f4251868f1086215c3f6852309b145e68ca86a718661acc321869b0caa120424e84b70d1e30ec2238523108632848bc4ec98d6a0d723cbc1a525f24c1418b86b50f2e31345c7c2fd06b91e5e0d28b7b059a465438c87618f161ecc42692148e33036416146e584ea48ca367d1c30aa506960d286e51c2a1a9c48787611b8e1c6409c8013026a1ad435986430caa1b3c7698481184e1194764849f187605942b380af23111b3e3538eb11866465435286cf1876146c29a8ed48d9f130436782fe8e331a9c619871923291d863538c33232a031c90f87198302148c76a46e58e321a940d283410d9f1a9c619919505fa313490a884110c6218498941a58d3606940dd92d4834b4b5c35281a50d9e1e5c372817f069209f45c7835914c21ad434d86b104a62bb415781c325911b965c78359246e23d43528be714c2384497d827d05020a1470786e5034207f43b08e0aa5f71a9c5e486a517ce0d240c385231c411e5e367869b055e0c243cb87a110c61ecc420886d261e4bec5f2530f8d4a48545f352fb8d4a2f9c321864b0d361a6426092f717a54b5e75881a50d9e2e3c3528be70d360abc184879710c6) (q (ReplayFast.packedGroup 6 0x37647388ecb041a16942f09397188e047c9508a2e9bb30c0c6ec8ed725653766181864b0ca616fc94a83f51bb217849608c4710a21c3404480ab1c52169471c4dd987ea02447408e49034202ac044870d10a21cb43b1820f044648fc09180bf020e37629b3d3ad074210349d18ecd26ce3bc29d1c6b30ac60fd49d2939b1daa39fc7838e471df6012c96bc0ab25ae4b029cdc6a709a64df49ac8e33041a152c2f08d48a6b31a9c18193a7185a152c7245329821a3b0a74aceeb015638ea293cecf015638ca169ce9b0ca6192c74685bf27520b4a094ce8f0c3a3a6c2018e69009602d470793a525021ad43598e2b0252149c04480a31b32018401a929f00f11fde01a91928a4f1a9c352853f0e2220ac3fb8e2b1d36100c05a8e691d123a5c36484d30a4e152c9949358825338ac7478e9b080639a402593a50ca6192c094808901563a449d1840f081a4ea474b85bf05a504a674d84031cd2012c387883f0f7a04a474b939b081e0db49d48e9107520eec0878e9482531c4441587f70e1a21443968e2b08063a2436484d30a4e152409453a5a74a09a41338e70a74b4e9474453bb8a9610aa38ec82b0e394ee620e92daa76f0fd41ff83e51d954ed629f8ef0a7670d340c853aba756381a9d8cea31d061784756533b8b6e07d298fd31f26763a0a9d7c5e11d214eb6313841ea75717846f453a99d36169473453a584da39a2937c06324de04e29cbce71041a1a9c329864b0b7e3b2c2d28d54a6531a9c329864b0d4a0e842d285bf1ab21b249cb5313a6264ca29b8c34d265148be353922ea4b34964756536d87ea4d849b69370a73f0874744522d827601e2094c1291d290b561fa83f907fa0fdc91683e505a924163538303274e24149cf53a18d4e1a9474d8e891d221b2405c8967013d4df69be93a127464e949d493a726654ea6767840d1d954e9e35386a506061b2461b53a5a7423bf42068ee8a7473a442068e8ca743104420d8ee0a73f027c05c8efca6671a9c7738e971e0e46d418193331de1082e28b820b231d4e76151807aa7373a5c20c8e8c865305cc0ba8ed484171084359854b0ac61a9c3528c2d1a9a352410583291d11491e133924692bf083473886a70ca6192c1d085a50b7e257c6aa8c31013e09cc744829d04122d329ccc2a304394e5e77d8e9701724e3a9cac13f14394e4e3e5842ca72321443e2538f80ca09cc04f538d854a027a9c5ce690bae365a6decd9f0bae3a22094c6570c9604a4082811105d904a60b9809d012e016c00f80bb018a08840948125060636f29c4c2e906914e1e35383f380ce0fca9c2c6a52707306c60f93818bfa30629bfc5e116f54df620784191dc13b5e7758efd0bc23b5a9bdce9b0bae36ba960c72d0ec61f149604ed78742194c3258ed71cf10f9614183e4a6f34de429f52db8d4a0a0c96d53798832107477452c182e6016c9605377869a27529bac09d0a7d4dce207853ea6e34dc476f83f70c363b829b8c3ff07f2186c775536f84c609b4735536d8d4a09fc2da8614a6d7107429f52e19cfe3c1c329864b1dce3b5e2df85df8b4a311a2ebc27325c113462ee9180841b083476b44cb8d6218a2165c4d31cee1a943648303189e177c2eb84cb09a205d434d871110561e8c165832ea6d33bcc329864b0d4a16fc95b8c4aa6cf3bcc18186c926cb3bac35986a50ac638ec2a58c3ea40b0224902870aa6c7369412b933d844e4cf29b0c06504fe088401186a7082e0fca9afced5092a37c29aecde9092a3a5a9adce971b323a4426992931d1d4d66388882b0fee3a247468e2b1d2e3a6c36485270a82152c2a48e911d2a0f3421f47158e2a02229abce0509a637e29aacf0709a648b29a9ce07080637e29a8c83f0dd54d3698c934ca5830034960522d8d4e48b29a7c6a71d963b548da84d31d994b1696284d31d2d4d36744826b1dad36f6715813d1b794d2e2e081d8a69307e415482c906960cb2971d2e31c454d1e1809180943b1a9c35286c909a6287298cc26926314d1635387cf0faa20fc3d387bd0e2a0ea4044836506da09a41f98e8ea31f152c8c75343a65e391a98dcaed08594b062f083e887cb1a9498d400d84d20c0c005800d02520f9410a42d5a5823b7a166c2d5059a460294cd2991dd20ffc77953419daa06146f8533f8e16022299ec34d06062bca99dd31f04c63a2299cc54b17e54a263538401080a4a2299bc61d1c214cd699a826f04e239c299ace8104da3b5a917d22f1de10b4e35386a51d123a3c36484d31ab10b2e16982cb23014cce2f08c32a66349440f651b19c0e1a9c329864b042a311c3b185bf10a246d43868df90806022214cc223043907be04d80990d4a18542cf81ef23620a62997c1871c654cb642b88350c7d4cae0d4825a94cb1a94532831b14a5462641f872323114c4e35386a526260c641908c36a6531a9c3528b8719120c9c5f8532785460d7a992c30306594bfe04c80930336068497f53239d364654733532180ba017c24a92c4a63f09a412f8e9ea63b026c04c86a507fe100c7738f07263716f430a531984e23a6a98bc34d05314c562a5842ca47b102491e53138d4e1a945e6831b16e54c4641587a2a61f1874724530984460aa2981c40101114c0674f82d11bd54be697c8bf8a4cf003c04492670dcd49ae032926aa5fb4bf471151958352465297ec3031d35) (ReplayFast.packedGroup 6 0x58409f89fe8eb302340c292d687430b2c09480990126195c325861d266a0e8473b923f05ea37e41688759256e3a3a3acce7700963bcc02d81670d4a0c0c0d08b7f16f618042fe81f10eb2189c3fc8e9525cd48fe91f83a1859604a404c8093256e0e826edc0a325510e8609486570c960e8417a8ddb05954a862f092f89bb702345ef803526f10e8630e82cb074204a404c8093030a376c1e792a125c2005401a822125894b860468054a58b1a9c962830325c24ccc9d389cb26b23922970c4d326aa391c6d685e1027e273a962ce9b1b3238ac9ca8e969bb704a40c2861d266a0b2c1d081670132024c0818ddb256f4eb41104ddb80b6376c181929f1e0e391c77d84030bc24b0405588510e1a242c044529f89a64e9c94f52b38d92152c6a6521b811a1acc35386a5006a46c629a80551b1712fc2b34bdf8d6a1acc0b091b106062dbc6c582d11c522f7c6cb4d8b9bbe2f7c6c551b19c5639a46cc8de9027e0b444d94ddb8d66158c35386a51d2238ac9628e970a962f0c6a68327185936f66d68e4717bf04fc4e442d38a9630b2165c05b0252059c94a861d25324cd41658ecd1ce2083476592ff06da0b4c6f880c317be17847448dbd232a395c015800f0dce21443868089092a028c9a14bdf8c9639c430e820d1d96169432985bf0d6a1acc9cb8c47023e28bc75885df8226057a169ce710c3a083476585a50c96194c2df86b50d661a9c07b93411c66134c9cb85e11d1236f42eb813f02c2285a165c6270c9604a430e86530b7e026404986570d4a0b2c73b8ef3256e0b4c17a8df905a22de45f1830306363a3c9cc8b8c85a73bac35986a5030a38ec2b18ef10a961b246b642cb8252187499a864b0ca616fc94c929500b6059c32b82d305ea376c03485d705962f7c2ef92b32715177e16885df060637a25efcbdf1c970c0c9bf42cb9d02381c97e82ca9bb7192c32985bf25324a5435a86b30d4a05846ed8e4b1b2e38a49c2813f13660c9c5014e4ba7524e8a6edce811c0e392c168830316dd0b4e094861d266a4a6494a805b0d6a195c325818525c20b4c8ca810d05da0d7498984d31cca3bec72385d71bb636b2169c2d31d2d392e02d8efd26f64c8c7248ddb814e00ac9544129825201941398221275a392c30e8e231c1a385432b86530c9616fc70b85a523620bd490d8dda9c9704a4032827304424eb409482051c9636f48ca8e57005639c4025861d25e63b3402d933500ca09cc110819b1d960db48d88df1018605c400786e710a21c3404480a31c65392e094806504e6088472593ad816a00549bcc3d500a9392e30e93350252019413986570ca6192c2df91b105ea4de49a88e4b1cee37e477992b724370b445d64e4b80ca4654139821d0446088402d864b0ca616fc94c92950336081490d93a327524e2c73c8e4b014e00ac9548e28a7531a941688df7270a16941938d16a7471a945d68baf0bfa2eca90dc05b1c0e3bf49bd93231dd2030c90d537982520194139861d016a4eb404f536786021b1c8c0535181724d3e207809ea36304a403282732362088290dc36d0056029c037800f26a21c0a8d8c01f0cae192c08682ed02092f36953806e8253194c32581290c3a4b8c0b983291d9a39c4744820d255617842df8ecb272e16940908c4682534a0435386a5025218749718bcd2362486c766820d016a17849b3853f25af0e84353934f245e0f3c02a8037006a4a746c38a18a437195c32582f50d4e1a9418192d71cee37e477982d116fe1b2490d8ef0a5af0c0c1d086570c960bd435392d726ce4de461993ab0bc20b44740537987424b5c35386a50a7e4da29b3c41926cd4da6269935705a239fa96bc3030d4e1a945b98b7b09a617849bc8f06a3632f3430e92e30c96194c2df91b11d9a39c4765820d016a16942f09397188e134c08f8ed51d6228bc94e8055023210c28d8c64b0c3a194c2df8bcd25c6195c09482f5060646c473b8df91de64adc1688b78a3632f3430e92e30cae192c09482f5274a4a04970928d081e46c24d6c9ad064227122efc2d11bee381c9d585dea3630c0c94c929516de46c474092b39cf24b5c71451b1a52a06841688df71bbe37f470393ab0b4a02ac8d84bcd8c3a4b8c32b864b02520bd435386a51d123a3c7348de91d360b445ef83a124362f326ecc03500a92f3635386a51d2e4b143648bcc97bf3a6c35386530c961a6c3528e8d0b7e4ea45bc8bc717c62f7c4afc30109aa133c36387f78bba17548c042cb85a22dba094c1290c3a4b8c6ec895f25560e849d286a705963b34719934f041a178491783cf25421fdc50c813f1b3d48be76a8e330d661a9c2b18ecf0a963522165d2ab07424b8c940830326d24acc73b8e3b245e012c91e86c9274e4d9416583cf01121fdc0518da4a5670c0c95583a10d4e100c2f0890b1866134c9608e4710a21c3404480a3015636b495983cf0fed4da618192ab07421a9c7249355253e0f3c95087f713964d6609f8daea53f3c1c359935892bf192c32985bf016a1ad435993691d9a39c4765820d12be16942f08c47023e4a7c51753698d4e1a9418193a31de64da436493b4a7471a9c352853f25c30c0c35293a30bc2313c36492e0a7471acc78384d30c4e4d662b193591df94b8e97181a49bb3376491fc10d1d753766325861d0ca64a040949367255616fc2078517274a)))) (q (q (ReplayFast.packedGroup 6 0xbd47358ead26021fdc4cccb6f0d4a0c6c5d947f7a626133c26a869b0d4a266498247558cae192c17a86b506be4dbc3aa87f71c5238ac7248ddf05a2392a3fbd313099e13540b9805b0d361a941a680a9260a0f8c9d5804901121c4441587a30fee17842ee85d51cd20b445b58b930ce64d1a3fbc1731d023a6c16893248eab4ec495892f8841f1ad4094835f041e4bfa268c5e11e0d049e35a812906be07ac9b7817300b61a9c35281271cee3a8c7798e3b00960d3405484d10ea63bc43fb853f07ea1d523fbcea31c7602a402d86b50d661a9c3528da502c21b1c09f809d13ca278429d86010a82470a3a9ce3b1de605cc02d86a70d4a48f4364808919122ff4385811f109e1d040c844d19d4638ec1a686b506be1ac41438e8f26520c0c03080af09a24cba093c12903d6049c3a987f7041d26662ee85d516d64d9c5c947f78d4e1a9429f86b107411d560258065013a103c10e8223048a49e414981fd1cbd0c062a080af006a48b40cb420f8d6a04a41af81eb0eaa1fdc180820f1cfd1fde35a835f0cae192c97e8e46860302bc01a86b506be195c3258999256e1ad41af820f069a0c0499b84ca8603133c26a86530c961a6c35285bf1dce16945fb8c9d193219cc18087f69333195c3258f0709a64ada4afc6c919111d5635a835f0d6605843aa86b50d6605847248e4709a628746de81131b0d1d56353869b0d4a0d343aa820f1b5a1d6609f89db138a27944af89e08eab1a9c7838daf09a604fc4ed47538d6a0d7c9b7817300b61a9c3528e6b24b23ab41078eab0ea600d4057853f0096103c20c8ea51d4248fc1b685a50e1e20fc3de8055076a0ea23a9c6a70d4a4dd4363c0650d6a1ac4936821c841f195c32592fc824f04a40f586b1050e049c1078061015e134604f83a1881e18a2107c12903d61ad41af83a10d661ac412b816109a2365c09386a70d4a4dcc09481eb0d6a0d7c1d086b302c2134409386a70d4a14fc0d0804b06064dbc0b9805b07ea106410788510e1a48fc76b8ee0841f0c0c02d87632582083c1138dae89a31ad4358825726de1a9c34d86a51d3639a47158d9900960d3409f8de313b626644e289e513c213ec26a85f106021b1c2684127825207ac35a835f26664b146cd936f024e4a7c73f43a1a6de1a949d88e6b1d064ac492c8ead1216313c5fc86c906424b0475588510ea64aac9458ea083d70e8413f8065044206a410e822302524dbc0b9805b03d639dc7518e5d1c76012c0fe834d01524db414941eb82520e84032827f04421a940f5808d0136185400a927a83d71ac435a806504fe087411081a904b6066c0f5841d015e027a0f5c6b506be1acc3538bdf015e027c208841b0ac64a540f58e791c521d6473f41eb80b605cc9b792750e1e20fc3aa86b506be195c3258c7f05ea4c4c26993691cca07f40f54c7f80b605cc9b792750e16213c3bb8c7f09a604346de4c7f9c8e399405481fd262d2f7e35986a70d4a38b475580af09a6027c20885631d4a152c63f8c2d063635321d0c12907422f7c352809b0132185404686b506be38ec93e932897bf1a941d0809b0132185404692cb24362f7a99bc3cf00a9486e30d921a97bf195c32583a1011a026c35280990c2a4b2c0c282f517bd365e714933d1b2d4b2e35a812906be49f46cd52c5a58a39fc26992caa6671ad4094835f1cd24b145bf43a182520e8474783031d461ad435386a506be38ec1a6936b265f1a9c5f886a517fa148c77853299d1e3a8c35a86b126c50e8609486b506be0e847348e6b1c520c0c1a68bec87430e8420886a70d4a14fc962532384a601ea6f1c17300b61a9c7418d991c5604fc052834d032e27844ed874707c6378a981c71101114b1602586b502520d7c9b7817300b6366c962830325fe4b2c2698e47069a02a45fc83e301121c4441587a3264a4ca49b452cb8d6a0d7c32b864b25954bfe32b864b1d564bf626992cb9b7a4abc98952c580d21ad41af84210cae192c7418e2b26b64ade9b88dbd255f043417a4d9b8d6a1acc358825702c24abc1818d9b256e134c723933d1b594ade3538bf115f60d341138d8e9b371a9c7168d9b1d5604fc26989caa55f1a9c7418d991c563a5c09f834d09a6276a1d0c3a11cd20c0c0948e6b0d6a1a9c352835f1c520d345f884d326d639fa954c3f7259536f635a86570c960bb41ad9312874304a49b786b50d4e1a941af83a126d6049e057804b02e6016c5bf8303034249d438688510e5a1d8c1078223254636f409d81270246030c9ab5275a47e3a9471f8efb01524c0a91fc3f7011202b40558e2c9b7b02bc9574b7f8d66158c3538e831c563a5c7488759869a134c2a58c7e87431ad4094835f0d661a9c352816126d61a9c1d083031b7a134c60943a18d66158c7418e2b1d2e3a441a682cb8a9631a2094c129012602640b382cb1c2a3864706805f009609b41d092e31c4646542eb821d0806382c6c6822300562f340518e0887430a2499b42cb8252026404982cb07421d6495b8e888eb30e8430e92f3041a4cd40948e7125fe3b341658167011a17843ac8189265e2dfc1e78dd90096016c6cf80a301121c34428876300aa084401c82291cad2dfe09483a1059639c4766861d041a17843ac8189265e4bcc99a92ff0096016c0b3808d0126149c044870d10a21d8c108822324ea2dee35a86b31b3e) (q (ReplayFast.packedGroup 6 0xe401a929d04a6364c6c389a683d70034766807102564a0404084cb01074edc71981691d3e02a4095931f034a3b2c02680890e1a21443e2836d25b6107476a84d307cd003635a808106be01c409586a5001a3a8c71d8e8f26520d341818035015e2ff45fc932f27723bcc2fe927b17ed00360388081001a07ac105830301060a4e05b91988427069c0ec420f8202035a105c0b70d6a0d7c095931f1d063a6c715834d04160f3c6ec8e2b0d6a1acc353869b0d4a05843ac8d98841704ac7418e2b069a082c74b80a9080605cc94086a70d4a3a3402680890e16213c3a0820f00c20c0429a420f9d0638ac026834d04163a5c35a86b30d4e1a940b08aed1bc5082e35386a509a6257a0f7c3f708063bf20f5c081001a132a093c08d012214fa006c61b0019020e01b8035253a361c4e4400d80e2069414180810d6a0d7c0b9812b263e4a0435892db012e024404d841d1b362dfc1078bdf006a49d4386870f10a220fc39687630f7a003404181f5034e4c8a041c12b034a083c0b9859f01060ed402a4083824e0ea47738ee11c72134c056820a8103189c0408ecd00e204ac744861d041a178405a8e330d663b3c5bd803500aa0f8476985670a9e3412040c6270102020c0f780b500e21874779812b1d1e05cc9a6827525023bac74a83fd011207ac10941ef809201346fc81ef1dbd084e05a82750e1a1c44428882b0ec61e8c7828293261107ae0958e8f0336067c0fa8e5d007249ea041c61d010201c40f582130c4e020c05a812b269a09d435986a70d4a08542f092c110a2209c303859f03ea00548d84215913a3922109c0b5025638ac05580a31d2208546cc41eb8c4e01c409592810102187405a8173269a07ac1818213059610649bc83d50b76005c1d642cba5320224026890b0bc23ba2109c303016a09d4386871110a220ac3b187a305260aa411182131e0a066c0cf81f524f600e42f08e6685270c0c05a817304ea0d2c151932526920b2493d8015259107ae095934d04ea3a6c748840303d63a349d685bb03e907ae05a86a70d4a0134044870b109e1f2c98d812b076a0edc02a803b1d1504a60948e3f014e363a094c0ab014636a2093c3ff07ee3b82040c071025602047668e891daa02d4093820d0bc24b5c765935f021e122c76941279daa06947658495091637c40878ed2810301c409580811de23a3c18181271de61b243139364824f3bc471d86b30d4e187c2b18eeb26ca152c2918c2c81030ca4038827502564a0430e9319016a049c154822302520b4c19682cb01020a4c7838e970bc20c0c0f5821305920b943b291891c090a4e0958293065b3b0c2698e87274e3b1a169c40108063c1a165c12b26320ca494082931e0e3a5c2f0830312164b3c1094293884204ac13a84d326260b940c48293274e24147038435092a4e6a149c27502564d749be93a0825304ac0948039034e49ec0fa4127865204ac94086b506ba049c3138128842b00d48cc4129842a0a4c72380ab07ee04a210acefb253e3a42094c6b30ac64c6409482931e0e3a5c18185e1033e242c967821485271acc2b186a70d4a134c94f8e9b256638aa107c6b30ac601347468ee71dc238e4181854b120d069620d83e482531a9c7268e651c4e0c0c26982d2824f0bdc372407180e238340258e1900be04a470a936f1c221ad41af8e0902da02a409381a51c46100c044870b109e1ddc14984ca83df061495541a5815238541a68e0d0096069416583ff07ee0f8c70b8e1b26e2083c16481ef25550b2e02f80a902da012c044871110561e8c385884f0eee0d3498b877d04460b2c70782cd80ca45fa165c1a50412089c1968d8d03ce02bc93e8bf6824f04a40388e150d6a0d7c706936f1c2238240548e1900be05b40258e2125120224385884f0eee0d340938293a62e083e05b81fd2506382a093ce211c121acc70d8563059501c609381291d9a016c719816900e24bcc7588e9f1c6602a4738804b04c2022438688510ec6083426580b707be0a4c02a8e890022083a149c2610d6a1acc0d085e10422088c1138d9f0bbe4a8a107c0b70d6a1ac41ef928300aa005401a825b043d01c674f8e33015239c4130804b0d4a083c20e8071016e0b3414982991cae06749468093013218542cf81ed0ea2213c3bb8295044608949cf44cf84fe1852182c0990a7d0b3635386a5086e14d214cc03900a90a4e0fe80550072395a038c41d1d3e38cc05481691ce20984025805b0d4a3b3c91f870b109e1bfc9468099011a185493e927b1b3e009c01c813f00e21b1c374420f8c3638cc0b4805b1d3e02a402582611daa1004044870b109e1fd426985fb0d661a9c34d86a51d9e158c917854b185a353433986cd10c22194431885710a61e6441a820f055e0c1a107c5db0bc60c14357863f0282110c28341eb86064a82093c1eb02524dbc0b9805b0d6a195c32586a506be049c0498099041e39dc7518ef31c76012c1a680a90ea63bc40c282f51bf24c141688b6b17260c0c3008e8f05321df2107c1270132024c35a812906be07ac32b864b041e061417a8755043a1b1c12282931c5238b47248ddf1c4e0b440fe8a650fed0a4e11186570c960bd498984cf09aa4dbc0b9805b0d3627141a680a9260a0f8c14985dd0baa276c6f382cd0fed276e025877c85273a04733804b03fa0a4a4e2c6570c96) (ReplayFast.packedGroup 6 0x487c09b8099011a06040f98055034e094c03d8165022a020c0448e30826b07ac922801f018e07cc08d808f02530f8402a4071801a0474038812915b6044c08c8ed3026a003408e8adb1c6601e474f8ecd03d605ac024812b263e1ad4359925f027605940cc80af1d9e01541e7848f1d9504a60069245027237e408981191dde06940c08128834b3bbc9228df903d61ad4359925f02ca02bc02a848d08623bc209cc07900e204ac98f800d03d6044c08c808302720264046818100aa07bc0448e43091a391a044c177034a02a41a6808883df100498e40898092017c03186a7011204dc09d9260834b3aa42468eaa8113012402f801f017607cc16480fd0e4a20ac3888089042a02a41e7928f1d5504e600686b5010607ac03186b324be05940578055034a04e4721848d0862391a0d2c3f5013e0a0c0f783cf253104e6006925f027601e4095931f010605dc024805f027202a41a69260827300340f586b50d66497c0b280af00aa01e4754848d08623aaa041c05f00f204ac98f86b506be00349228ddf1bd60d3409c808307fe4d4c0d28df6827304ac02689251bee06949d5407180f20034922811d02722b6c7668e9f03d6044c08c8ed300e2497c09ac181026901c63598ed31c6639c4130816b00e21ad409d8165015e01540cc83df1d9d0666054805f2552153c932870a8273003492280710cae192c17a86b500f20d7c35986430caa04e473b8ea325b238ec6fc81eb02260b44054834d1b96020408c871f09023bbc4278b850e8211940cc8ed90a9e462c7754139801a491432b864b05ea1ad403c835f26264dbc08e810900e2017c1f18119010605dc106808d014204e4044420d801a01e492286570c960bd435a835f2626047408483e3022604640f58055076a0f7c922807126de017c0418177042a1c2c387884f107e1f2c391813903020b2c09d820d017a37046e78dd31baa151c21380a91b6d0b2e0bb924500e24ae41688e7d091a39fa09cd24500e2018c353925f027204ec05d820c842b017c91f80891d4a02a471f420d82ee1c2c387884f107e1d0439180fd05a239ac71486ed2765020e9228ddf1bd605b4054834d01121c2c4278741033206447008549027638140c0925e810302f407e40798102003403c8ecd1d62047456d827502323b4c04182cb026b123476a4083823a2b6c0f580b50226371c05e81191da601541da8e3302d604ac7448ecf0a4e0fdc2a7808302124b242f0801f041a487c0d281811d96125476a408380920b2407e871f109e4e4a03cc08104ea04ac00692450d6a195c32586b100f20d7417781350dca4b240fc8259002a007c2cf92eb0162015490f811b076a026c0b3818107ba0f4c75d811d02124c4c031805f07c6020c0248e311d7e3adc76180ab268a4c52041d24500c637f46ef8e051bee02ac98a804d268901e6040800d00f24b2400a801f243e023402a83df001a020403c92c9003e487c0c09245023a042400a808d0232059c03186a7026e020c6fc8eef02531234778408380aa0ed409d812b248a18749a693ab0092085203cc0810256003492282c9016a07ac02a811300f24b647478df91b9609a402480bd01fa1c94415871107be49146fc804902563a3c02e92d91d2a3bac16a808880f302d400681eb00aa0f7c02f808104ea02d400681eb05ee04d41118113023201541da82c90256491403186b50d661a9c35286b10ace18749a681ef24f617341ed81f50252020c0cd853504b201e4024817705a604ec3fc8769105a08541088e9b1d2e1b2430442158652085471585e1261d08560f7805f042a0c02194c4d11d2d085610a80ab275d0c06044870b109e1d043e58193262a152477b42cb80c606049a84081801a020476680630d6a1acc35382cb0bae09cc110801f026e05940898eb0859707ac05a8055076a017c719811d15b605ac92280710cae192c17a8109274a3a242f0820d0c3e3b3c29383f701121c2c42787cb1d620fdc08c8ed303bb153c2134081801a491432b864b05ea018c35a86b30d4e02042eb82730595020600692450cae192c17a861d266a1ad4040835d03b907ae01b81ea83bb0474084924503ba3aea040c0b5022602048cc81eb80c61ad435986a717a507769d5830103d504a603186b50d661a9c0ec81dd003e092c5cf4081822602d4094803500aa020405a803500c64e72094c6b50d66059492f818102ce0474084924500c61ad435986a70d4a04a40b2813701760ca473b8e3b1de637e46e58ef11b4a0b44364814513850ca6038805f275607bc044870f107e1c8c07e830185a239a42f08e8085a71c4c393808901fa02f46db80ab1b9d0b2e110801f026e05943cb8113041737bc0f582d11cdd07ae4cc8b8281071acc2b386430caa12046fe8ddf1b6638046f9854f08ca33a2040c5cf05fd01c6024804b1bcd0036038812b001a386497181a51c2e0ffc1b6808102564a0470a8e0902da069470b804d1c1e09a470880a901121c3c41f87230f7a1c2c4278741069a0a0c32b864b03d6069c04181f303ea0bbc2cf8199021e0ea42528e1e83d738440d28e17009a0a0c0958e0f2502382c11285b724d1020e0d28e17009a0a0c0d381f30226043416492ec81030034038812b0c3a4b8a006c07102564a0435a86b1010200347668e9f1d12020c10685e103d602dc1ef8055006e))) (q (ReplayFast.packedGroup 6 0x397631d85909caf17d43614e4d8cc20e7e18985f70d850e561ca8017073d392e023839e9c930ab438f82c09c8f1bcc31f4e438a3638fe27d85529c77142c22683e49c7317bc6db4e338a46137a718c44d052d38b618d830a9c570e4416a4e29855a0c8416d45e98bc61bac2f4476b8dc61daa713c79b239e4c1a710c4a31c3f38442354e1b8fb2147c3fe85509c2b146c26d4e118de6382e425868a9c131f6c2354e078cd21a2a702c27d068938062bc8577004936be2818dae9bfb11341944df9853a4e326c9c4fd1b2537de307860d013e10f42b14df38c1e027a6f8c19506a137be07783e49bd703840a74de78e2608e26f1c4a31b65377e37585e29bb30c5c1a84dd5a58e1cd26e9c11702bd373e34c862b0d15372e59482af258e0c326e3c2a30c513706157830c9b7b06a410d4db780be01746cb4db3a46e1a2a6d7c05b00b236b60c6814c9b53132c3f78d9f908a1a2a6cdc40f087a027a6cbc56d0bd1364e22284dc9b1f09f49784d8d8026074a1e3c36f078e0eaa2ddc5a90dd216ea6c3c041249d3226181832e98ff010c0ec4bfd805201240518bdf010249fc37f4bdf828a01aa5e9c66303b12f362888164973f3e8c2d28f9696ff05f4066813096f713a41064b6b897e159241dc06b1076064a576c0b50d1f00ec8c841a184ce06843474adb8262497406a83288c3318643614a65881e14f250eca1d07f610148a64a1da2b20fe48a749e18a261b0a4edc68508fd27161bd83790cbd266691c80fc92bf0dd41cb4925881a0eb2485c60d08fd241e398870500d924161fd872a913b060c04f48638dba10b2430c03d2575217e13c82a890bb0f8408d485b8dfe01b242cc2a910af027421f4855830e0cfa429c03d249d048e18181730245214618985f704b1213e13b818726a1211e0c38836818b0314082483f8b3e0eb241ec19300da20ee3808742907310641d94837850a467241ac419076120ce38d870290630dbc417c4190755209e05481450052209a416c2af060d10be36e842e90574bd48f38306904f089c3474823881a0eaa40ec2c10f061eac1a748198a9e064a40bc40d087d204e31086c2849b093c12686c2901b4b1c594480b8db21852401c0230731200633086c28ff300d405791988fef1cac93147f58e46176a3f8c46501c9095612a833e8fd303943f3c71d09ed1f7e36c83408fab00fc92741db835a076a3e2c59d0f011f0e36c834484ab0a1423f425184aa1afc12847c1a34a16423dfc6f70bad1ef601f87bb8166493a0c8c0c302d21c0c38292850d3603f40c882c906960cfa3d9c0b325751ec61b7839a8d1f01ac34782108ef3097c3bc47a78d321c941a8437586ea0dcc32f47a38f1a1e023d0c25f044a1de60cf877904210bce31f870d0aa10bae175865105e51e6602c8bcc8f2f012c99846fd8d3a1bf23abc26f0ead1e5602e8f048f230fec98a478b84c64c5a3bac04d25151dc634e92b48edb1a748bb4769a2ce4592040c16b01011d8e35192d48ebf1a8c97447598086074a3aac69d22e91d4e34e91f68bd71a7c2f545e98d3e17a22f3c69f0bcd179634f85e489bf1a8426f44db8d42136a26bc6a109ad048e02d812280df0164037421180ba0842092c05b024901ae02c806a87d3017c1f441f1809607c20f6c04b03d903f602480fc87cf017c1f3406d80b201b2365c69d0d950c1e351830689bb1a8426e44d98d421362186c6a306190c2e351830a86131a8c18446cd8d3a1b32368c69d0da11d4642388368e9f211c40b4747908e1f9a39fc8470f211cf6423880a8c03215c300473790ae1db2396c8570e6d13d641f84f48e3720fc38d472b909e4cfa278c84f09e11c9e42787c28e4b1ecc3d847238f661e8238fc7b30f151c4e3d987748e231ecc3af470f8f661cfa386c80310011c2e40187f08def200c3f446f390061f7a377c8030f811bb6401873c8dd720c441146e990622062373c8310f7d1b96418880c8b3b218c2ce46e390c62072370c86310251b7e3d3882e8dbb1e9c3ea46db8f4e1eea363c7f910591abe3fc874e8d3720ac3a344f390a213ca34cc85f0d5d18fe42e86ae8c03215435745e390b61aba2eec8590d5d176e41e863e8baf20ec31f45bb907218fa2cec8330c7d141e3fa8506801f1bdc00745278de6003a27bc6ef001d13d6375800e89e71b9c00744f18dc6003a277c27d04411356025924689a3144c8f6415d82d20572265c6a11d91121e34e92f6890b1a943ca407d80c201f21f6c06707d90fc603383f084430194110421b80ca086a10ec065043908660328218843f019410f44838d4a1b82240c6a50db911fe35286da88631a9436f43e58cca12021f1c6a709e10ea635384f2865b1a9c27a43298d4e13ba03bc06100ed0c06331859c85ab199424342d38cca120a165c66508fd0a5e3328484842b198434c420d80c645c2099c063026504c60318130826f018c09b420b8d4e13da0f7c377234107ae01c9192834b02dc94141998aee0e020aec05b017e04f4091415b8f0e04e64188770826b0c3c129410982ba1b040ad408983fa0a52041c34d052d01ee3e5842a80f3098c14b4071909e1caa006c0711d76003403c80710cae192c92282ef0d6a0d6c758820b00f604ac98f407b801a01e403881eb023a195c325924505de042435a835b00c61acc35386b126260f8c105812b026a) (q (ReplayFast.packedGroup 6 0x12ec10a489180c2018c08448759fee429416890e4901b12c42818db283af23fc77e88e103ae203443a84c1042a234c04b8095012619fc33e88d10c2a0d2446b85fd064e442243acefd233a0254049806510ea224410484c1042a19f41a48897064e434a43acefd012e024c0318875098e047c26082150cfa14fc81988c70412148c4c048c780ca018c81248759dfa3eb443a89510412019c0318efb12c121d646388750a12019c03188e4918f3ea425a9197229921d618b88c7233a007400c845710e9254604a809300ca434c1a4867d10f12036406894a925b19e42b89180890b1a0c242489381c2224a465c22d1ed9075e40681d71295221603380630a1a0ea20ebc1d706223bf404b8093110a19f4465853708fe18741b148cb86220184031850d02c122161888efd012a024c1a4835c83af238477e8097012a024c031892d0a6e075c33e8349110a40cc8838327229a047c44b4885910a257428f8966910b1464291897490eb0064008835d06c23bac36080f509762bb416541d79dfa085425d8efd012e024c496853700c6075c442895312d625420ebcefd125a21d42e781d6918f025400d81f290eb025c049853700c6232c43a88c712d7047c28c9032925b238477e806700c63ea48368fc107520cb428b8441117e085449991890d4624b42809044925b127433d82b30d46130c49685c712d6480c3f2932d0ae225ba7e0d1a11275075e00e8011072e019400d892b0b96251c4a081d7114a08247e051a1917e462427c8fa90d4624cc822c63f0de641128bfc2bd0cbd41b604b809300ce018c327867d0a7a082a822ce8301c222027e0c387038a41b2754cea90aa53bee28488e5865a193c43cc4c1042920364708fad1dfa22fc43c88e50cde203444091891f523d3c35186990c021c7c42193070d160364476c49d0235203645f88791dfa23944408947126608242f882b300c20194282880d1eda04fc82248e5a33a239447645d78bae23d6379846890f322fc03080631f8221e447a8311234123d67e0888090f321e44728efd10f219bc351806100ca221428084ad0d16210c3c1860125ea08cc1158f6c91cb0acc351806100c60c440b0810909f20364161871f23121a6243cc5410d46018403188f510f20c448d88efb11ca140431f86f302c2042428680d922fd46c618891b09f8322fc35185031f8248ec47a88e516523ea48ed88e90997047c265523ba47622fa91ec537090548ee33785030d46462491cc6011086129c3454fc1917e3bf428184ad1f821bcc22c813b0d46018400c801101c203d4235862f0d163c5c76b8842a45f17ec18b84809f831a8c425863f22de23d27d8cfc11f6204fc78b4faf8a123eba910c8430f064c1a77ecefd244148b638f884d0d1548868b888bea43717ec2404f4f89fe24da794c0610022019400d81d904b13bae7a78eeb06063ca28fbc06100ca095c12885f920c147b62c691d58dca1e1a8b8c30f00c201941519170a3870ab41614efd9dfa23fa8d8c06100c6468628980ef02c546761888ef6a333473c97a4f0f9f7a04fc78751918116004491d4f2980c2018c7948eea9ef708a41128f7aa317468c97a507590861e0c97a4f5f9ebe089c83a4efd85fa252c77e811311023d3c10489469f7f15b42c64faf80ce018c29483a89e9f01947d78f4f027e050c7df4f4f9f5e01840328f13027a3d3a8c4c5f1128d3bf6188806100c63bdc084816101b203bc27c850d260e1e243798efd126624dc222846aa2ff11ac22288e89f53019c031850b1f5145de23591758586404e38f87e09f5311341964f378022006c0e94f299e6e0b447d48fe5028a3ca27d6c093003204122d7c5af0cbd3cde030806320263eb40a28f36901b1a8c406830ca2e317dc12b51658be2082418685e70dd61e728acc5e30dca162a7d7c06100ca018c79c9015028a3eba8a7c6eb0bcd45364b3832711d1452e12c90618022006c0ec4ddf9bbe179a7e1c6a30c013d4e3518ed29dd701840318ee99dd23baa7a2c66f1e893ba67748fc302863d4a7d9c8f10f1d3d6e8ea88669dd73bac80c4f4585b61a2c37d884c91eb17c447a4f07855e4792782c51b09b13bf649d84ad12653bee47284ad11d93bde03080630a220582779c145027a3d12704ce090bb93bc672384689ddf1b041b14eeb9f66051479e4ee9827a04fc78c4ee782863d6a770c27b035e07d276fc2751d9d3b663168639092d3b5e3c1860104660b1a76ac69d0be217f49104ed38be2082459492c7060d06de0da81b70cbd3b3e0d381f49d9b1ecc189924e9d97012c0ce84f09d93017c200872a9d8f3b1c2a3854f20c13b1e8a5854b20bd3b0e33886cc9d7f106c1d84eb7a5ca2102758d17b0d193a762b6859085bf3a7426c42d785ae18c416f4ead84ee0cfa755c27705513aa6386863e8fe300c43f846098bc21822752c06504fa027a751c5f725751a1e069921c8af715ec343865e9d43027404881f51d3f005402a4e9b82fa03340824e9582fe09f419f4e91a39e1eb2746c363030609dc1a44e899d120d8a2d0c5a1092d3a2e18b835c9d13213c2b34e878ad61632741c443093e11aa740c6e1100d39e62218e789cff147c24385531cfb1c344354e79893e121c23587db10cd39de2608e718a221582735c50f0d8539a628782ca9ccf031c0984e65889a0b2a72fc4b51c75) (ReplayFast.packedGroup 6 0xab41624d978bde365a909d2130d154f0e31e82c0a78319d419086cca77f1a7c2b8866b265a36da8f3d1e710593c1e3518f06a77b0c6c90a91d710594ee68ee8d92a76f105c13f93b58442008c1f9537ba6f6219a9d8c2ad0f8a470a9d7d1e90d9903360be80cd02654eb60dd8300a6c71a2c42187830fb24d8a9d5d01308d54ea694c8690a6f31a749bc4db790861a32410c6691b6e208295ac6010bba210c8e792b50d194e9e0c68150a74b391c23653a38f020b028eccf571085254e22289530cd247629d0c469092e0edc2a8539f8cfa242a50cc0e114314e7628d92b8a737071c56c539986a606543464fdd88863f729cbc01703b147668ec868ca72b105c3144e21888638829c6c2a104b524b634f82ad12594e2e6e091e725e93ade75b868aa7130e9c2d345eb8ae217f42f5538583520c029bfc0e11c2d4df61c391be9fbb03847104e119c2211a2710c66d1c413f6e3f0871f238537c66f8916e9fa33f447ee86c91fb54dee4229214a6f318044219214a6eb12ac2568ce2a6e319a48be536f81c211bc80982c6a6db19f42185369818e03d29b3cc390bfa30fa9b2c9bf0d994cde99b85470a9e39122f4c69f0bde17a29b1c46b26c318f41614dcb8d46372a2f4c56d0bd14d7634e86691b654d5e91b8690a66f39042a58efea6470bfc76047c988061f22884c511221120ee051883aa5ef06140824f7b81524bda41ec0a310793d7e7bd8f5e991309a4644482784be209a98ec66d266d20de0308836a5b300ac96c4e798bde39e2751c0b31d454bae053806c97bf00a45ef4e33888e38ca70ac4fb1c291e5613487948f2302ac3c8478b81521e2a3bac26b0ee9491e1fb93229d9b060498e4e9d80524baa741c5ef1d39388e0c192469c330c843a94e178a023a0a707c0b31d99020602480809c1b02d49bc464b80b61a9c02f8e19236a385c02e8e0f025638349b08e230ca6192c9ab53178d4e04dc010925d01360fcc0bf800c81ab060406a45b18b624c5a8d0c03523412dee0c08b7a843309ec10c48bd84924d72447c05900ba223c43988bd11194d769ae92bb002a005c10d809d07d94d7e02d805d1b814d76047809104364d6e01183eca6b3107413f809ea6af16942df8942878f10641e35355889a4d4e07782969bcf072c11c4db7908a1a323b5c5f50ed624fa45ecdb70396379c412476b8bee17b402c805d117a072c4a282390ed636da9a8c335247d4d360e285f31d0d4d2613a81f8a68f20243ad5345803e004c0ec5343834e07da9a0c65d05e14cfe05992a28a7710740c386d90a754cf602180f4a04313f481053378946110c24d50218a0a27da773cf471dce408299ac50f07c94cce33b866d0ce635fa998c0b90ac94cbe65b80e113dd13a61c38a8a81ab03542744837815e20da994c44d07c54c9605383fd0f311be633486f8a6470da41f3531f8b6a49624edc34513b60cfa98ec41509d614ea98dd31b0386071c4d1531b9306072c4c6439f8a220e7a98cc31106b94c5e32686450ca619640d8931584ea07d2822c66b0ad641143465181855a460297bc14525ed4c4e27e844508d14bfe27e844525fd1be637c86ca907b00a441e4797833a1e5a987d2070d21226644c81eca61313ac099530583a60c02980c4ef06bd4bfe3ec84689e8f051409e8f46a5fb07f41a946af8d5e073297cd2e907d54bde116806a81fb05e407e52f3870e12848a252f186364ae2705c4970dee382a976c4430f7d4bae0a280a300d94ba671d8396a5cb1c6c397483d828a20f2971c0a3107920ce01480a310654b6e32c82968ddf1a2c37783c0a5b308b403752d790921a4296ac20922d54b3e38f82c6a59719b434552c98a2e1582962c6270acd4b062f981cb058e47542c952b99d6e48523cbc1fd0f2d4ade95e91c287871b9c1e1407b8e5601ea76cced90b4d48b69169306a56b18c416152b38f06470a958c68b0b3a2102100c7871e020802955c56d0bde1632377c6ef1095376e02d8ddaa03b15ac2c54f578f060b1a419c14510653d067a0901d02863d5a7a0c145027a3d02954c63d0c62125a72bc6631cad4a8633486caa53f0c6c905529d889a142c08b829686db0db41f3529990864a563c182c0a51f071c97a5221a4421a42946c1cb0be6164a419c06d10660392945c7d90ffa14042a952898886480a942c30f05460d8a941c5f923594a062fc86c2903b0ab440e527fa3aa0b0293ec3210ea649e61a792758e4a21b2936c50d0d8549a68099306a4cb0e9c1c3910a8f7f19dc3df9202a4c7172c0ec479784c21e5a8f9c17102e647ca930c6590cba06e292fc5130595496620d83aca48f0a049c4480b8122023c405523f8d0a1202274c4e9243948ee0d881f28f930fa430386c70f91474e024817925cd46c61bf865e81a3034408251a1815e01528bbcdf10d2145360aa8e66a2130c4c0b08bcd018e4872869c41706fe0fb2836c6e30f01411642188090b153fde27f86a10566047c8e94fc18fd605327d6c60b0d0611fa77dc44f07313bae31d82c49cf30e1c4c0c56d0b1525d6317863122ed25be288856292d71a1419a843092cf1afc1af45918c72117c2c8495d8a0239e2430c86102bd254e27d851b09ad25462f981c5051a08ea472c32106a1238625b8e3a91af204438881fe91a7428c85885e1217123468b881d6918f17748e782c0912f))))) (q (q (q (ReplayFast.packedGroup 6 0x510aa48c1c72921550e2899542aa93140427d8d26aa8f145c37e5545823a057aaa1d20f0c9e54faaa0ce1923d347a4a12553f81de12ec1f24b138bfa2c4aa9ec56d0bcd54e60e39538a34b1a7c8d2553b83964a3411c8713102154e6a1291d51f7d54de0e59535a4fe3efa9a3d347040554ce350869f1aa1453e2f1856d229d54c60f385a8aa5f477c20e936caa5b105429b541b855a072c8f682c09bb3145c6ec936ca8335064a0d552b938a0eca6d4c66d1b5154a604d843eaa4f17ec28b9430aa4b027413f923ca99b10541f74821a99a2082a91d1db09b1386e2558e1b237d5486350869f19f53b761d39080808f011c76e8396a0bb4174196551f803e008c22b551d851a49f2a8dc0910a79546630088650d95545e34e869f1b01545620a83ecaa270ab48f25511893e341aa87d50126b93c166508f049bc719b46f154618a2e10c2a26d44d28c154365d7950b8be22b82a84ccef0be22caaa83c01500460e5aa82c6a10d3e352297fd2ff2a01357634f8d5caa07373c38f82c10c6e18c46d9550199f617c45964f05888a3c12a7fcd050be22cbaa7ec51b161953ee31b82c09c2318f43188e10a9f31a8434f8d22a9ef19bc3358bbaa9eb34bc2588cbea9e70ab433782d899a7334c63a54f1851a0d3a669c4b118a932d665a849f094e53c265accb50946334a65acd2d095232d2669c4a119a553c62528cbca9df19a4337866b17c553b61f79141882a105ca18505d882a14f282cd0592282153c82e50598a92151c82c505ba0b644fc2a5914282c7018c0308162a9d71a8434f8d5a97931a8434f8bc89b9f21346e754e989f62e9aa73c2730435539604e8536a9c703941a18192a9c30dc41f654df9a3617c459c54c58a265312943c049250d537668c85f1166d536e28980ef09720b52a6cc0ef02c9535e24e82d48e33110431e8718a9ab0aac16054d38bea200293cd2790d9953460e182c0a99f148c95054cda42a4de4420917309931324a2a54cba7820c8493c54c98a3e129c37c47198e320a5aa63c1ad03a5531625d94aa9abb1a743508d5ca987070ca1254c18cde36caa29c6a128a552fe3d58352a94b0634a528150a517127c94554bd845a0b1aa5dc50313fd52e63358db2a96f4854a5ad17d108618ec94a54b38c6249faa58c0d9093a52be8ec8690a95b13ec67d54ab81de0b52a54c0d9294f12ec71d54a58e721c3c8e786990c6e0b0aa51ca290be6269a26bc44709ad528627d8cf6a93f0c842434a478396071c523549d99fa13ec6834eeba39e3baaa4dc0b10c5152660e581c7149d525ea4b8d4b09fe288aa4bc4fb0a06286a9a9c51326a552560e38a4aa92731a427d8c66a923072c522548f89f626229ccc18d273152368bd868aa91703640a754898a1611341658e3b06e201141cc482190425072a43c0d9238550862fa9420a90b323c28189e2959b2d5c0e18acca90719a4a40c66b1a2d50fe2b8943e963f12a458f547f83862b12a3ec5ef0be2268aa24c5ef289151ee50094798a06341aa3bc4b907c951d60548796a8e7340428189faa8e3036471d546f98d2140c4eb546d831a2392a35c50b089a011c0218296a60b17d49825469851a460aa30d46119cd519e2f78ceaa70b4e1410d4dc78bea0fbc1f8840b082e371c9825465838608daa31c5f71b8d481e903868c903b0c8440e4eb18bde3ac44c0546189f633a247ac3871cf223d44074a3d8396071c51e545f89fa33da8d2d1a513014e162bc9384a8bb1c7ca28545b89560e1c23454598e7a1eb2a2bc4fd19fd51562fe86710d95514e2228ef0a5630ab495854518c620b02a27d39507dd513627e850119e9353627e85011a99512e2568bcea89317c4588544783862abaa22c43716d545d68ba846ea887071c52854418a3e1b2aa1fc3a7095250fa9d5c4a108864eaaa1fc68b10921ba42d3543d8ad619ac8be543b855a19e42ce50a783ce0e9c85354398ae217f49c45437894e34a29d0c70d0dee1bcc33984430a3e4e82a1acfdb1c2d50ce2b6869f055a19d4a1287870f021b942ce845b1d054a6694c916ea86319f423f542f8cf24902a10d305284150b633589fca85700fc03e5429816a0aa2a13c1cb284b0ab41605423888611aa8d8c37d23614b3e9678698a843504c1f6541f83960b1aa0cc5ef28314c1601180172609504e04e8091282550762b885fd0bc939267248698a83734342f98b34a83317c4598541781b225d2a0ac64f07c5504e1549394a60b0dfc1b89304a8230c042e68396a81f12b4a06c0e112e9502ea0389f52813140c67454078a0214144fc47a7831a1e9aa02d1d50589500e1448252a80312b44ba53638bde31aa4bac97526c54ffe0fe834ea7fb17bc68053fb8bde343a9fcc5ef13f54fde335868ca7eb03844ba93d4a7e70fb49cac40b27294fc60e38e86a7df038495b53ed88160fb29f5c7890e3e1bcc34c863508d94fa63428430a6c34d8423653e7895a3402945c51f2516385a723ce4708dd4f9624f8d649d53147c75453e386ee104c1f653e1a27e44dc1db9130a7bf17bc30053dd8d3e15b42f793dba34a163294cc2ad25314f661428628a7af186c23f53d5a3b21a2a9e9c09b068d367e3cd86691b3d4f461908df0a79f047c6e052398cda48e29e6c01f0042088404e83f2a76b026404d93b4a79709f49e4c17f06894f1e05b8054a78b) (ReplayFast.packedGroup 6 0x4bc276ac5110eb2144c28684f9161f17045874d4d811a54a2587cd4d161e543c18d8c1d2b7e1b2476a52dda10a3e1c11690eea4af026492b4eababba3aaa42cc0b910b1217eae6885e9af702441544759a34217d433183111af614449bd816102ca1d6496e93269af70c448d085f50cc635ec28986c32c0e17d42898758a5d74c141f94f05805a4baa3acc66306221b0c32995010eb20c026bdc311234217d43318d7b1e0a1b0c3ac9607854649cc1af53018352087a3acc31102c2059492a87589dab3b549784f059af6468478283110bea0a8c12b81cf26013c1665a8f04ac0753bc08455fb811e0274add54ef82fe4872782c50d09f20c448d085c11e0a0d7418b95fa9e0b143427c82f71e0a53bc68e4f0589f23c12afec2092715363600f8d8c9af70c448d085f50cc635ec3618653060254060b0816500c6495406392dd008a0034a0bc37100494bc6a7f93789dab1be428d950126f10fc61f8857706e20c026bdc50d09f217d48d083111da61704a0b835d062e3574afd94f52c0e58149788d7b1daa3492afdd5fb2a1f580c6ae950f2bfa2cdaa0bccb5282d581ea7f93791a0d5816256950926f1505e8d094170bea0c44769850d09f257eaa0bc2f7282d543e95c851b2a1d504600a80232821505e2fa91a106223b4c27c85c11e0b580c27c850d2c0a3c149ae811d2a12505c0845603ac06341a782d605242a4d7442195091e0a5402b02c69d166e5814afecd7b186a57f46ad5605983a0c9c5d84ed38546096a50ec401143935eea6e8b370a36307437e86310ce23b4c6bd54efa9be3574a774b6396c62bec28d92a0ac0753fc9ae52558046007c353921d24aa026c9c3800cac03196418055ff8a46147c6a555fd855e3b4a3c2c7850581515ea2b8d5d0c02210ca4055ef969e17f45a655d5a42a213439295d1869e08949de411185da044417a4c89850207d23d2c2850c29048e05f81230f4a32225fdcbfb16ad56e620c83ac97f756e4ae18c9f04122feaae1c6f92b865752871c51f15f9438687186c921c153f6ae88b6897f348545fc876c98f731ec5a24e298cea38a28f3c0b12bb52c3e62c95ef161e574c5ab4b0fa3ce070ca7e8b0e9a9b53d46a695fb9aba537c9ab8d1cabf30c6c1a84e91a9e23a4497a51a78a1a115409791a72bef545419651a78a1a56841f183ed025e469aafac447088634923d1d4250f4638a2af9d06521fa0d343b655f1825a0f8a5fcc8430f064bd45fc55ef98e257b690a88430f064bd45f651e79502146c53f4c7b98f630a469f820923cd57ae18d8b6cabd30c6c3aa55e78a3e30f2af2d2f50a3e2fcaaf1c1c32715578622695a0ab632aa40e195b0abbf070c0ff4ed589564dd476a8cdeaa93070c97a4d4daa923532aeec08f011a0d12aedd5cd0c5157668779085044a4362aebc1c315b2082453a55d5a42a56fc42187830582574e0e18a7aaba336041048c50ab9f12dc2b355c98a3e2d52589cb130df153bea778db2ab6b0ae4ae454b980821eca978cb2716aa12ac5a24b1396264bc45b1cb010bfa2c0a5abcb0716ae2c4cadf8b650bfa2d82589cb1316292d5e37c8b36960f2c1c5ab8b6916c6537c35195b52971573604780910c29572e15793beab930aec0124c9b881e10fa624c28303e91b4636586d10ce2312418d8c9aab8f4bd460e55c58a2e5682adcd5b92b864a841578bfaab870abc5fc55c1863647ac4df830aab7f1be495c95bd86364e02addc43f0c5156e663892150df2210c478830d17f32fe42fe8bf6a6cf4d9c61d5381a702306aadbcc4d0bfa3122adac50119e537066e08c1eab5f111c2919202ab5b144c8b6802501d60f92a7ad5af2b5a53d2ad9c115021156c660f8d1d055e4ea29b2d2f51855334e18d93650615316662c8c6118f612ac6474c5999a612bc2568c58ab5f33946a184ab1ae556b625784ad19a956ae18d830686eb0af41ba4b8597de0c9c5c255a98a76061417555a78e7e219aad2c5111001568e90e8108ab431434194559f85f60bb28f3d2f50636479aaced075242947a68f493c0ab37079c8e04d6b9596079c6b5559980e60582884c09f00e64422a40c68d242a5202acbc31b0ed94dee28886c2a5434dec950559580e6095aac9c3210ea9564618980730542095aa2bd45719e5563e24e851126165622ac6c45307d9562e25184a91635562625184a9197552de2548c54857f0afc23650a1839652da1a3c08f011a0d1a84cd07121321784850558789fa33baac2c4fd174d560e27e8cfaab0309dc1a3557fa5322e92abec69d0d3e3502abdc4bf261555e643393c0a37346e4848557786c6045c2b35523aa462ca216fc6730a46111c16f86caa41b1304906557599fa13f46785573870e32c2ab8c52d090555be1c38ca69bef14446fb847eaadb144c1f2556b8a0233aaab4c71f109a23caab3c4ad19dd55968e68362a96752cc2c655638dba1d2275bc6691d6d4b5e96b858caac3147c95c4e83a4fe3a0aaa6c1cb055a55327dfc5ef1f7d36a62538da8a86750cc7244751855a19d43a8555f8be617bc5b2555d8ece109aaadc0ad0851556639386fea5af1b9496b52b18cde4ac28bdc40307cd3efe345917b1f7d555e809846caaab548c3c05553870e32a2aa8c8110e22458a6a6cd4d1a5d553e33984470a460b7c8f5554d8cf61f14a12554ba6da54bc29b54438396)) (q (ReplayFast.packedGroup 6 0xdcc196415582aa04241b9c11d1b8105560228155072e0dcc1964c59a9be515a5b0c7591daa011c24e807b16c2316211bc209046d31665848a7b038657b261cd58319dd30b625194b696c3158428b92b92b7a4a82566c4fd18c901ee023807b1a3a129c6b68acd0bcf19ac95e407b80f6179c023849d0e9f03bc71d45e7996a011a03dc759008e127476a85e7295601ea2f3c759008e01ec1c9838f008e46843a7849d00c6179c00f95ac8e9f03bc08445e7a5c2487203dcc59289a4bc403d874e808f17040234325896e1582023cca30eb2011c589422b8412552483685e6808f1d64023822b08b215048d0813b187241c4703884d0e4a210c3c18b6118f6381c426872510861e0c39b8669185a216c14694f114c20c940e193d5058208ec15880a30052538a61cce07108623c4748422b8eb246841158f5f1c0e210c4788e9116c2381c4268725108623c43c18eab06364bd461c834e9d5719a442d935d14d2070c9ea846718213a4657b8ec9161108ae3ac822b16273a443a7422b808e3b543ac91a1284208ac334868b109a1c9442187830e6e15045898b6118f6216c8664b138cd21a2c42188f116262c2428b83a9023a2bdc42cc2af10b108ae2a086690d16213439288430f061cdc7558b61045631ec35690cd94d20a340e18a6129e208ec9ea816d10793aae334868b10861f644788eab219a3b263b082af1d922162866caf926262bea838c0ef11c13e463b080d911c13d7e7488b369d572c2c9898b0c9d2331c460e831b154e38460e18e9098f70c6cae892f484574d7470388430f0631ec97a822b277931ee6088c7b1c220b02627c6a30d3e313a566cacd187d011e0238ca3ab622ce261bc6a10d4630da61dc38f089e0a5a023c5c1008d0c8e1918c1490b717c460d432389f6304a023c0470eb23b5442d83230e9e31c49aa807a8647216c02387591daa4d54191485b808e1d6476a91a110b61d3c638807b183a0c6c2268c3b2bc20cb428b811d19461eac3d488f122e60c2431891ea99470c6c6514c3b8b36538404e809b1af60d147af8eaa80f7537434e949d183a01ec30087aa80f70c6ca7882af00f5216e02387591c0e21048b98f910646578428b86f9241656f4ae18b08864741c442d8322987308944164c2d94e629c453685f11041216e70388430f0656fc616831b10b64bd2616d0cd29fe30ec61688211871433628d8c1286472c4c191831b0eaa57bc28d8b2ea0e3524c584935d20d717c46374f918eb217d4a0994e09d57307418d8ca30f5623c44164ca3a9e22a9a63dc1c314d12fee364907c96c3381c4218bed0f06574c97a4b57840a20b2587c31b1d211d3e5828b17149e2d845b2831b0ce215c42fe86cd10ca219c43687830e9e1c9497a93ff0b5101ee53a8ad906363d4a023c07b2a2e1d64a6e90650d321c4c0238ca316d22b74a7e828d28c91b4618d94f0808f3e4403d95170eb2537483285dd239e170476a85f5161e1b4432c8047060206ecae34047808e31ea368cb572a2e53748328b29258e180443295a1065a145c08e86d117f656dc716831b2bae1d8a63dc75900f617045ab91a1070616547f0821f098a287430e8b5720ca5374a8b92571af63aac63d95d7098a14f487090dc98f717748e78c7b27863bc2832ccf10a02341a7f0c5f528213e463ac94209ec335ec3144b57ab922d5a764c11d01b20422465d0cd119641aa5fcd0d921de089c7c34b63a1fe4444364911295fb019ca0b4a1d943a43447be822920f5287650e8225045a3dd250ecf61044e41c242dc691109a1c9442091730eaa482ca7895d526ce146c536485986360c22191cb6315f901ee2e0832326721d645878691109a1c942e0807b1daa46842fa813b143a2fe4adf85172b420ea4262845302aa0ebc42d85fb0eaa0c6c871885914d229842a28c1490b34d7442c950890b756fc348884d0e4a18a4af993950d920d4489e8fe121e63e4489b816f005202a4132804d1d92216a5fcd3390eb22c3c34888430f0617d45fc85fb0df2145cad0865908a6456c01d839697f34ce43ac8b0f00f63b542fa86291a9a2fe453283a897f301ec2fa862926721d6458785c1234204745fd94f50a2e56842628659244a0c040dd8bf90d9241942a28c68a72b577442b93c8943b4ce43ac8b0f0b823b548d085f5272a56fc28b95a10cb2114c50e83010376059406c94aea72b17d43ac85c126723b5458791a102c204749ca8bfb08a657129cac69110861e0c08e8bfb0a2e568432c8a1d22b74eb4af24a1d943a0e5a89ed15b0d9244f299cc07b22bf17d49ca9500a2af14042aa4acd959a4bd27d2c04302c92c1e2808c64943b01140b2485f8116025415448599c0e212c334869d1b6617c461d93a1181501ee99c87591af654042e0885f10b209cc14491a10d222134392834f06a601ec191d5b1160d01ee0b695bf0646145c36484c5076243847d2915f22ae287402e80a30a96013403d427384e608726dac6c31b6a058299cc7591af6495c76a8b0f2a024ce429e83a8a6731d646bd95010b82217c6398b0f1c0e210c3c18859023a2fec28b84c52b421964a8781bb17f21b2497a90652672457aa87c5f515da0c02a80d30507d935ee04e8d7aa9eb31cc9ae950929fe25d406c8109023a147c5fd4b0fa89a2c3a76ac5130a2232d476a430784120c1a978d4f52c0a) (q (ReplayFast.packedGroup 6 0x3d067a08f50accb3fc41689066812b025404981d7067d598e10488caacc304fc0c9565f812614f2b2ec201058947660e391d92429596e0118021057959662fb8800aa7317bca9c548da91a2602b2bc6ad2c55595628185011411594e35286c2a95b52b4682565184b202c492742b18562036c161564f8a061802b26c6bb0d6e0194030825703ad4a5694a863b0b1d068e0ce81a30581592e33086651969592669a81c7156951fe33792bd2849291e523947f16a1591e0e38992ac8b18ec1605643828a4c6a6e0c663007207640d481d50d761adc8d08dc0ac831aec35b83d51c1a468412b562d8cc6199469481c71559494e2f9962c9df3494c2c541ed84c207b271ec7011d39152624e93371c7a15242a78ef892af198c3308957145546962f791a49a5b288c0708d2cac7f10f42b347b180761ec24abc6630cca28242568a1e9127036435c86bb0cc219940b1889312ad58f6070898aac7703844c25639a7220f9aae1c0312b853b96247848d1dc90c361578209061958de0e3959caa6319e4a9855dfa466577aa01c31922d60d3c1029402ac6b01cc12d56338a0a4792b18c6a323052786332831313c158be157882a89cf0df427383f2ac5b072ca594803802a200ab15c1c72965515e0f39456a14319a42f990a0ac530cd41b056278cca1a9c28586c2ac4b50c442791deac4719b428c91c4ac4312dc16a54e3817a05aca71561f8a121444099561d8d7a1b0412b50cd806a43328e8caff038e28ea80bce79095e523279dd1bd088647425fbcbf7202e3cea8d9c22d014a46cab0dc513052d327635d86b902bd2fde0a28f3a971b32745fb8327171958660b680ab0e294f6613f8220a3f319e40f393d8a03710341d84fcba2d60c648fc4fc7a27a10c2472d27511c93d5628286009e7f3cfc0a1813d1ea93cfe79f814520353d467a88f1c9f8b208c7ddc01700a93ede7918fbb027e3f2a7dacfb5027e3f127a8cfc7027e3eda79dcf51027a3cea80bc143202d2ba60e381c315d1585e01c94c68ef71a6c3bd4c7f835a31fab0ac31102c14cee0db821a835f06bc99d4fe782da3f9aae7c50f2b9d583e009960e86130acc1845613830204c2b08c05d00b63ce2b07c02107310dd6011802106e950169128566a51b5014946560da15e0b44880505b8db61c2240cc0ab103141669a2810484f7416482d41f3835e09ec0f9560b88260ddc1d956098b623b7c18041dd87760772b03c3712a295816024804b05b904d62fb8134abe7142429483e2abdf0a0c0fc54b581b21d82a59d4b50c5a52caa5ad4b50d1957b6070850512e938fe28c8e3eabcb0fdc214533581b24cd2365c66b0bfa1b2aaf0c65907c60cb41bf9514ab1f1a9cac755d78d820f92aeac33306c1574e3748868a7871c7c97a41c983924bd2993c56d0dca1bac9e1858ca3bb0c3c99344d9a3ba13623d1c6750f4557460d881f68eff02b414a84290dba1dfaae4c0b7269f061c9a743c5878a20c2ae2c0bf02d20492ae1c367077256fe2328388ab7b0f7405b95b18ab6326a994c50b265156b625d91968b5b079c2d6558f8a1a2002a9fd3072a7b404c70b55298bee46b2a30c31728c13d6e3398f5b090d50062809400a5674acc432550f81b24adaa7ad2752bf152fe056835283d307a42d44def8a2637baa5ec5510842518aa5bc61d06bd52ae07091c2a8ef144c0779476a8cb0abc184545785660b62a29c5132391505e282846ea8274f04ad391c0a823196c32682f0a8131a8c157859ca7ff1e0c35182af0b3a180427c8718a7b30acc18c82d8a79317bc404881f1d0e4f0e9d681bb040a094a96dd2db06013dee0148f7aa75f144ca9f53ad8bde54f29cac6a51cad4e362829408930317bc4c04837830e20da96cc0a525b12f7e0518bde989f1a746274e658a1639929b3c68105f621e2378c0490de147ce0b491f2a6ab00e48fd4ed7a6aa08c635482311dae52fa9aac6010bba1eac8e794bd06a50a862a88e7d23d50a6e150829b013d43ce28490f2a67319f423f828526d9184e341861309014bfe0709306a5e34734ab286bf0c514b8625b93349be718346f9519584ee4f628adc52d121544f619c8337013d43ce2948562a1c706342818552a1c301cc9c650dd808201140844e1b8a02386a868d127092a4462080c10105e1433605792baa0e333942508d42959b2b34633506d89fa24da7afc4fd28a52f361888bcc9dab11142364ca390864bfca844c59994a140465440e7889a114490e4047a342011c18980e70a2653623acc3190f09039e0238313234217d4331875904ae096c0d48c5901ce328a764c2bb243931668d085f5008e0c4c3ac825b04ae06a42888c588eb307ac3ac804706262d868d08b6081cf4dec5e681611b6a1a9c07394ef1d57026c748c3ef001937060f582569947465462c4c7b8af23f8262cc2570442023c04e827f2b752d862fa825904b60c0414e857904411d660238313234217d43ac80230b360dca3acc047062646843ac4b13854a576a3acc5f5072e00540e8837384b2096c14e822085e7147c179415581de12dc2b0810901aa0f92023c5c1008d01ee18d93af25e9011e0238d1d0eb22c4c023c04702aa3b5424e807b0ace4894a5541558eb22d8433185f500f6011c76a91a128423164353937b2b1e562ca4088430f0623c460f820902aa4bd40dd83010cb2) (ReplayFast.packedGroup 6 0x57a73ad1d50b1d39ce28785669cb7147c6a34e458d820d7271bc1812a593876327865d05dd3836151835a9bf7456cb1f809e88df1414070926908dd37d611a815b0581379638d80e49bbb468ca614dd7862637362fb96269b933a6c0844dbb830e14f26d8c65b0c9a0bb26d1c3fb02f61caa279c0a909e53656188835e9b1305fc08447b38f66005c9f64905815624125c6c3b503dd1e5636c87a4836306c40fa45b3816e1e52279c265252d06be2798f09035e16cc78e41af87aa06bc78b84f31e1212345c641af835e3c926c2c0b71f890fd61b783f49acb105427583f292531b64093482f81220eaa3e5c01f04411dd60b787748b5f0ff41389296835f20bc00b8293002e383478a81af1e1a02a41bb8f1f00be0dbc78d80211e420fdc2d78f230a9e0ef421389290f9a1f2c9c8872b0e42491c0b48f19098e53bc7854bf387a607ba2d9c48f0b652e3608c8f22971706dc11049578a1e0a5a1e6c3cd03dd1e860c181048f2b0f3c7dd91868eeb0fec8c74729816a027a390c16d04c61caa2dfc377230906be12e825f04c209947898f11035e3c9a273c41509cd16ce79185af82323c5a279c10d1e2d13567139464885316cc2d743f587924c7a1d0c31300e605921b2c3e51bde399a172c09f1be60e8448542e38be62ce2133cbf71f6109065c68c4b06322f8a108cbdd192e0c6462241b383662e2c1938bf483670c8418d8b7683432e34190831b16f104ae5c4832717e504a60948229044a3cba094cf2b044e3fba06bc50d2be102ee05487a08103008c0d98fe10739006600c86610546020417f8e2e810300643208649017604640868e411bba0b8c247848d05ea38dc7228187010102ee00c8e2e810310648a540519aca398200cc0190cc2199415282a300a20b2417f8081006e041c02a80f5022a37b41da813b01ae05ac3138ebd0156153c40c87490dba07742168eb507ee4f8c75c40818c4e0a8c330805105920bfc6e18223010236745ef87050d36051435c86631d7a04a46f6810f01ae159c05d881902ce4162094cbdf0e121b74382869b028a00a4051866105fe19940b5883b1032150406b84c507a60ed475a83f908510206151866100a20b2417f86b9054a092c8d080351ca655ec07f812901ad01460d0808100a21aec15285f7025200d40958258810300e411e40518c4e1ae42b3808103423b04b258051047a02ea040c62702260684151866105fe0b9404082671ba1020608986610546068417f82e105ca088c1718dff1b9a3b44024816b017a0204120824b23421c843948e931cc20ed495686dd00ba067c13482110f2a00bc2798e1d06ca135477a80ab0f223d441fa8efe89ab187c9f68f030bc23bb2171c2a30cc20bfc172862704cf1ae433086650ace32d4028823d07aa396a11ec6630425068611181a1047a39ec7368113021a36ec6f28bfd091e365473983d5234108f608c8e6c8343099c083810d1b86099c1518107021e08f4086829d03423b0211ec6b90ace158421a81852295068635c86bb0512088c07f8e5305c608f40b28d9d1d0a028c0a28bdf005206844ab87031cea13549a392aa84cf088c13385bf0eea04646f68bfd022a04646e14775823236722dfc5bf04ce0a8c1118d850c4e36243ba8db11b4637d45fe8dc89b6302ac0ee87cd0e02123c9914d89822659c26c2c6410c92035c6e6811305e107761fc81dc8b7f099c2df81130232189c1118dcd0d721aec0b286610cca159c3ba854f1b0a36246d88145140e128c5114d858d72159c025822302d637ec6c2861d1c1a375c013826f264937ee152822301fe2ff46c883d5053137366d58dff17fa37423bacda71b9a2ff46fd45bf8d72190432482a504460bc46ce8ded17fa370c01b811500aa3b04abd83cf1d7a153c5d442679d32090430e86270496099c01a964084cf099c35c86630c8a190433085bf0ba255ec1f08e5b0ee91bc605e86f08eeb012c7498ee31dea37fc02e877507f202ac0b592509d33187412582410d7200d48d0964107c255ec72d8f0284cf099c1378e989ea301747a8474d8e3a1d32b39c13107c5592601e80f487d30fa421455e5abca17841f4c7cd27220fa21fac3f50302452a022c04501e94c8e6d88bdf1b11452e33186bb054a17dc6fc938f00c2452a06bc661264502ee07f8e528033198c9a280130032007c35c82a5053a0a8c02a86270c3a38342e483e103ea035c6fc83f5017655ecb16ce5301fe3b0205dc663268a02ec35c866105fe0434164957b1cb63bd47718dff1e0639ec72085a504de02ac0b589430de1396e07f8d659bc2123c72d40ff8cc6198407f962d094635940e38aca81ff198c3308665093e129cb2440d78c821924330864701fe59cc17f811301ae0bd2b39cec12ce337b42478eb49c07123c2458e0281af05fc06b4ee59bea3b9477143b388360ecab37c767085159b6331866507291826135860896eb0c6c1908b74acd7034c09855eb864257aab34cbc118560c6463e5667947a2a0a16fc11f05bd58ce17d82eaa3af1414676506d8a2255ea487c6a30d3e243a808c443094611aa7dec0e12c653ede8b791d722d53b9e7738fb69e9f3d3c44044b389664c2a7d5c5112ca524de49d84fb126d2146030806510a124ce836893291cb239470c4f5184d21bc23d3c5030f4d3c3e7878faa9e9b3d3480881431f79)))) (q (q (ReplayFast.packedGroup 6 0x3c3e79a8f0e9e9b3d340a1813f1f913d360d7813d1eb13cd67a68145027a3cd2943c5090a1e115a8a4d1491f0a02b47bc5149814a029c8764ec79d8e4522824c2251eb93ffe23f8348905f0dbc1e5882e9eff41247ff8bfd1efd084e01c821300aa023c76781a726953d0e02c805f1e8540ce02d92869f1341547c4813f20651d9e51b8523143516be05585ae80df0fdc213876700dd5b7e02e805900be3dca8a1c50f05a944e689c8495091a44da89cd139091e450a109c5cd04255b7607482d2adb71a9c32f96d788aa5b5ab6cc5111d095b5e2298024a67b120429f4de393ea28048108de29ff301240268ff8a2a30fe41fe83f722a110b61fe842ca03300e40ec42138072084a065c0cb26793fae3ee86e70781225e17d8681112d3f9e01f81d89fcb10f43144177874e3d020b9c17302e205ac0bb901882e73f940b481731fd53f967f38fe4adab141407092ceada7105c1f6535980ca4d624e9c17f2cd526be6568ced070e342a4d6c9ad135e274ab68c5231acd41d683a868a9c931a7472456cf8c5211fc05b83df19355b36678850514014e1e08481650a1a53ba7b8c05d00b23dc2919d23304054026245848d2011487e0c08415243e00849c3555faabe2d742f88d76ad970c4c50056c983764bd23dfc4a5088e14643df56c78ce2146c8f55185a30a0d42b62c18d023e47d27d9d6b51f6647e2b61c18124b947d618c91f52d694a96131925ba5b2496c9524c0fabd6303ab60c4310e1a145c871419586360652b5fd08521de07f485a56bd8a360842b5dc2ff02354ace964929ea32b4acc70c4345a32a0d12b5cc28506894866360840d243106561a88195242955560fa8ee104ea0942143d343050d279608f9555260d136626c83089387274c0708c2a935b26b44d7c9c313ca0c9c4d756b7982a140c4e456b586320c224e1c31b0632270ab59c18d2bf13b0e8b98ec2ad63196c8c351cbacd6472c09856af855e54d60e39534ad5b0abca9a56ab982212b460a56a9870e11bab53c5ef1a355a96af689c8ad471b0435f95e106015a8663295ed13ad367e6cf88589cfb39f470c49cf939e0384613569f817a20ca134c26d04d2428ab4ed0d306515a6e09e95f8ad33404c162421186363ada0d9c1b304215a5e1ef8628ad2b194432486570cba2e2a067c0cf0f415a4e792832cad23111c2918496ad1f0c9c2435681864e1d4ab30c6730cf62fa2705c66d088e146470555ffabfe357a074c0e901e20092aadc1692cc14e8625093a08c13100c30441dd81560772a2dc50128b551063399440846f17c411b554587fa556a8d3c01f234d438618890e08ea31a743a85525813254926f5c5051bd536b62818dac86db0ffc1b64f198a1e5512322c6452d010ba61748f18826b0a8c09a55c5827a5712aeac2f72ba94cce36293329da717dc7694dfd8a1637f2b08c0592c2149260be9248ad1b02cc6c354338d3a50cab45c5f706e554d62f79534a7eb14149fa51a78026469a091c173024505562888154aa6f17c4a9b553b8be654ea6f3c5f31bcd549619b95249da70c3c769540f8a0a503a665cccb0a3e3302b44c1d503b206a4b0e4e3789d638da8fdc04323f559860519660ad0f05fc752568586ae1b0a9a0c64f26815a0e28784b50abd5a06326865b0ca63c42140c28103f138ae25c8e2a8543147c150567f8bee2782b3ec73f05b139f673e90e2acf719ec1d3856b03ce16aaa2bc67928ad4b2e30593508d9f1b3c965567985fa4a12485c531121559de28d82a0aceb17dc1518f2f1da559c619a835aa8ef1134a3b53a18a024e82b20c311261957c60c688e4aaef111c90145ad8cf60e9c2d652758ce60c6c51a927523d5551625a83e49d1314441888e892631548e25b8deea82f13fc08f9522a7c70364aa252818cc64a029b7c31727d137c618c8309027a37c29a3c4830c3e0d7a991c697250946ae2fb91aa864b143c1924e6b8cca39aa968c56b0b4d076ea3581da9c1b0c3c70652ad81c2505a822d04507064fdc42193ff108146ce0fe91b2962b17bc2f98b14a4d305bc0b68eb6a4a32b6c1d4457d8afa08828f8d3d904a13c8e02e92d082533c8c0948f2ca347596c4e2518f855e0b128c3c2ef05e20a040d84303a1460c0c8555185a3e20b628a7c66f2481452e0e38feea0b71a8c159932c857f1f6415f932ca0b300b41c4905b00d93fbe2f186990dca1c7c7f74ff58be6072c40487831fdf59142c64fed86364d747038eb7109a151439295f89fc3129c9654fc5830a14f27d8c31b090d3d468e68d949e5f07540ec85f725f53cae1ec83948f87061c36c841d0a7a3cac3e1831102ca186c30e95768f870a140c387c29e571434288853a8bb715ac33b85da9e4f16dcaf746118d0614b4308847e9db319dc3f186e11db13c96098813703020ca2274c4e915413c8e03481291fda08b47fa4f2180d2089c4654f1f938a0eaa78ec28110a913a62748a9a9e3714149b7425584aa10c278cc18305020cfa631c319064e318a78bc40b07e50d0e40c83430fe13c562ee86330b1537361878dcc9e27031c09947bb807a1eea788c9c5075d14aeaff8d7281af14ac06b4e75838e39d41634f0d895a36ca483c02d014604fc48381249e171a8c6d94f098a6a3c0e0c384849ddb071c15792be9d7317bc67d4e998bde453a749c62f0c5614147044e858626) (q (ReplayFast.packedGroup 6 0x29e23fac4d913e226c4b8589850e22176c18c89eb138e29543fa828d09f658c2388d6f717d630145b68a6715ea300c2f981c5051a13ec34c91830e220c5c8b18485181126c606b9727112e26c252ad6af1649271e54b8a3e93635c9c06b89c70a2e171cb7f89f109b229542ed815519ae26c252acbeb16da299c57a8cb9181127c626c80d72e4e316c6038b2115262e6c1468fcb041233624c2cfad2e1e121226cc0d72e4e225c26c45bb8a664db40bf932889b31a9406b972709b216ec33e86650976399471d837501e20e622ddc8970b751fd62238a908b7727c4352967f0b8e33344c285db056616ec62b8cc1151e0c64b8045bb823e2a542dd87f48bb729545cb82af251e111c38f85da999b33345b64cc78a6e095254ad6c518b916eeb7b84470b751fd6b7b8a7914aa2a5422387f493e31a94b3f850f096a5bfc44b8ff693d72a3cb578cc6938f50c430d9682930b5bdc4e389f113d6261415784472e293fde2e3867d2e4a095428b8b951362333466bccd7151e54e46634cd799ae2a54a9c8cdc99af15ac33c84471fed3336b7b8c031812299c4f7c4472a4d26c64f584471361136635280d72cfe5c9c62d8c0713de171c66b84d9199a0634b968b9b912e2e6ab96c677055e0c648c281e71525136635280d72cfe27bcb9384b5112e1362b95c5290649514e3329452ae531a144b582f7121614cc8e69628ae4f5c8c65857258a5e1582b91ccab1c8e5c8a99ac44126695c8e655962b151541162b5866b20893f067e084dcae4308249d654d787060364a6b4cc3900e1b8c9d644d981ae5be42878c071736330c2b08447063213fc08f851709b15c7e8b683e4adf3143cb7c571d89fe329ab8dc9c70a063012b8bc9e70a0632a2b87c18729ca0cfa54bca9314ce2a5c1579536ae130cd404a913cae0f53bc90e96d58a5e10c2020c51307ca0b54227839900820592b1dd21d2c29588e1c18fc8ab1b0e0cab8c719256155461ba8398a937072c51f45dbadee176c5ce542f89f6588a9e1d5b505e12c7e2538b1e999f129c667533facb63c7a997c17f02bd055628981552a4603bc25b8fc90ace158402080d52dc94c66297901106bd47ce2988482a0230a9c808501d890a1742808d1cd1be655c27dec4a313e53d163369240816302c49514cb9838a4d341469550951b063471f49b1a6ce171c4d897171309141e2f981cb2da9119e9e1881081af3294b848cab08ce13e428485071c8e035c5ff96f72e0e5bdc24f84432c763822233d70917fe119c06b8cab151a3d142838e47093e110cb7b85dd1de2473c94784e8951b19f448586610d4a14a42188fad0e7a05fc098845523951cf629495f32b1a0ea206bd70908ce2ffc06b8cb70a1a1a947268b1b0b8e2a3465c40d78d4a119cb84850d1c9a19f448580d705fa4c6439e833503ad1cf618882fd26320ce4ab240d7ae122ffc23380d70a1a3ef465485010d4a3934b7b85c72e162c642ee873d195a4d34274901c9f7b1a9472696f718b63334590850119b217c434c871315260a340e1823681af143433e85291f5e10c46fb817f01ae25bc1d4845327d9336e070953e92cf1bcc8084467994a119c66d8cb50b22259a233c4672e1214a47d790f3087a10d489e861b0905388699f949b2545336eb8484670c4a316465a8967995632c4723971a8c4b0c4428685291f5e25bca1796530c4a10f421a913d12cd119e233859119b63884723c5ef195d38862338bff055e5bdc7de89e699b7336c9978e208b2314144f3446797fe119c6558e4718b232d48f985909c8f5c245ff84671956143435285f706261b0c1ca8cb5098a47cc76d446797fe5c2435285291f5e3eb4655942f073e554ca0c8e47196232bc3368466aaa71a14218833d1bed50be7d785290c8e190406b8df69c8f391cb7b8b29258e314c657820922d62e52723d6f7164e2c8ca178ade8b232c642f996f70bba3bc4723873d039616428f9ccb518b25bdcab99553055e5c3c91c4f458a0a14044f64507aaa64694668414185665ad418c8f4523e60d440618141024a01c4283571badee4d5ab8ccef10c5e36cab8bd6f72a4e27c2b89c1bb1da5549e0e3856b27470ab4a1d93a2951b5c4c54647f58ad61fd22ddc56b056619e40f38ff72a4e16eab62cccf173a5b144f847f5856619e43fa96b495230abcb7b8ccf15225c56947871f0bb55c4e94791d526995c462608566ac830cd4b20570f8b124ea2b86c22127b209f4240570b8be617bc5924467855e3ac42339178ae13329c5ff8ca5195632bc54585ef09fa5bdcb83c5dd239e4a3ab82c2fb232d5c0e1878362ae0306340e38784aae732f4ab98cdaadff142c25a96f8adfb14a423f56fb81c2279ab7cc5290ac15bde3518bfe9c3f18ac31a8e1eadeb110c70456f3a23242d42d29128ade30c441b156ef861e4a02b76c5171ce150d60709434add740ec843854b21055ba609a84ef23b938c62858e30adcf030cb7343f3898e0fcab73c4c702495b960af8e0f021144e61898252a01b44e480646cf894e1b3ab70c4b71cd143f6b709080a1f719fc10a4ffd9ffa43ec24790fcadc7420483396e18b4a4222b4ac4370c51402e89c900a8967143c259420d889a08329f5c66b0cde297a9d2c27d2d2941ee839869720f54d2e9f582c30c6e18f49d24fc98a260b527acc4a709462cf279ac03700a9) (ReplayFast.packedGroup 6 0x5e8e9a495ef0c5103ae07980eb1c015e869a481f92bde57eabcfc3132f3b144cbcdc5cd051d5e662819356af2f5e5c54194c316215e5e51e92aaa2df17c4584445b8bde45bc420869f0cde0ab422d8db2859f110c33782cea63b110c336869110862eac34f856d265a0abc5b742cf8ae24efc1d385ab059e4c72bcac443277d5d46ba889b28bff17c4b274587a29e13e42c341e98ae217fc0f4576d8d4a59fa38cc8430f06210438c943aaae35db44fb4587a5320e0c2c39570ac530bdcb1457938622057aaccc30f2b3110b6056842cacc319b4b3056918ce65a42705c4a71c1502060d38080a85f129ca1744258ca21092b88c17f24b9469e28897109e8700848d342e780b63d0a067c2e7019d5e4635a86b106e55e3e35a86b3006a00dc0b251b384c246caa0bc6a3282d377e34f8ddeabcb0fdcaf254338bde50ca786c5011e19223ea3e888e9d331a7c74c4f2185123c82390c0a90e4124160b7890481030054040436581ce0d928c5c6a323155e361569536ab1b1a44421878310121a7c2b6958d1301281e2538a06af174d5c70f94f8ac635284680530da61a0fb404d8e672c6157cea90944d26ad109632e84252be55e26a909356af0f24dc9ab5785870e2e92bc1c38718215e061c1898088b715b4758845b0b3927ae25489eaaeff313c9ab577d93ba13fc640577b93fe13fc67d54bba9763412bbcc511179a031cb0a577781de144c7424861811a21828e2d1c51535564e2fe9592aeeb111c2919416ae9f5d3c4fd57738946110c9584bb7894e128c5db5771894e2d42bb3d0212ece5dbe27f8ce6aed75dac4c3576d89f627e2bb5c4ff1539475e8eb89fcaed327fc2828ceeaecf1aac6f14fff881e10447ff56ed88865bb282ad40f14513fa682a904d092a3fa2bb2c66f0cd62f62b93d3fd1ac55c5618785f72e2a04d2120c4a32e4d06860d08240a2cb15c48b257638d461a7c53954a3a8be33aaa1bd4a319d54f9e9f39436a6331b6498c4e5b8a46396aab5d56b1a0135c634f957d095a35c2bb0cd3d095a35b2bafcbd1095a2eea8e4c5f50cc64722baecc730632307abadcba90a022e92bacc9b30a062ea2babca030a0a33cabaacc650a0a275ab4eca9f0a06261aa51c50513f5512658a9449192951f6a3e94a2acab2e9428289b2a2eb2a6c28289869a5317c45524a8facaa2a3c694516b894e2b12689c18d14c13026351869f188d118e6898fcb175907263378463039230227e5cb3318da4f4460c454d8a12153266ed71504a5317628280e122e91e9689e87a48393337459181c918b91536326969c88c733745918c0927a23172147d395008d072610482ad22d60c647e5879b11e23d4c14791cf0e7e1eac98381c905b60d44231854d29c5484e9868e3a995f2c642f88cae884b14a44e98430884712c48b7884d0e4a212c386866f23de0634281831d063e484c2aa84250846490aba9c0b304ad5d4627f8ba6ae9f13fc67b574dae0e04b42948254ae97070c94c5719ae8e5c62ba4c7810f1a4702ba3c63508d15a4e284969292cf4bfc07089670f115d161a081b322094f461048fb69c0f381c42091731c32564c2048321109a1c943c688430f0622c4a128e2929e64f441a7816b28e9539604c94e4ae8717c44ff574186761a1428796d5096e37ea581c6a30d3e2c0ab4ec6590a525a74b7e573f86264a02091c12321b120e61d9883908fd5cf614d830f06bd3e9601f8fa486770cec307923eae7714448e45739ab422dfab7fd6ff1a055cde0478d8699af128c66b435586aa1b0ab9ac4ff19f1227621e843511395cce1c894daae63216c4cb572f85ee0cccb96c10305d55c9e2538d2e98eb129c2518c74ae3b53fc2569508940f128c503480d9a061ab440689fcad7305fcb5c57158faa095ab87c5191ad95c2e28f90e2ae0315e407456d58d0a0cf4b6a56ff8a0233b2b76c0e11c115b162f78d12a8c3438ca3091eead33142436156839dc23b3c12956758d7a55eab1ecd611c2e34c254bc6a3152d536618894d89c3b38740d85631a65210549864861862214340968860abd7008c10d53c7823600dc9e34aadac7a2ab2a8dc11b052e12e49145327894e3342430c8612c294c36226850b255f5a4c063832ca38b140454f5163811a546a7fbc30f2ce93f9e98d8503148d3ef633286a7089a197a744c4330876027a738c3832379391e029809e99b34abc1764cd7894e2ab2666c03f0211330619d809e997f5c5c62d8db29973094c7f38256996f006492b4c63802601d49c34c5b9c8e32aa62bd4190c01303e33484fb0a3647120edc44d03b5301e06381369747148c94f4b9b92d610749a849e589fe279221cc4bf2e4a10e42b34b818a0a3f72080c2bb02012c9619a930c83b7199435381da96431a7434f8d78952f1a7c6214a958666027a549c44301c25a642354a918a3e1b3a547d6550a0a287a0a4c149047529e6b8e89e68b2316446524a67a5921bf252ac409248527c62518cb693d7128c65f49c78bde4c9a4d8c5231995261628d88e48feb46747448e708e235bb495c45db9f7a27a21bac37517020dd46318bea86eb303c18c95eb1745035e06b972724220dd226cc1b7043d0dd6b9380d7112e1a9406b97270cfa136448585bb0a16113433284bb1cca0d941ba83ed0659136626c89f113621c44b7b89850bb61fd462b8c5d13de))) (q (ReplayFast.packedGroup 6 0x1e0c8e1813b0b02210434f8689051e0c4c0e684631b6615c4a1d845d018630420e6c66f0d1a21043f188490dd217c4a848b19059e118a019c66f0d1a210c3c191c301b2036c019866f0d1a003c34f85cd0b82073427c9717101a15c438c83830cde108e346884907831b9c0f4c3a70781073634f866f00ea36cc00785c10b9a00cc34682ad108207340f484231a0633d42b884472875108e2f8866f0d1a21043c682ad2c0a51fc425870d10921ba4421872d21c64e646d78519194e33e42118571074e07f42d541e98d3e279c4fc89fd13ee15c43df41cd8cde01d400785c10b9a00cc34688430f06470c06c850b1c6230ec1c197b3023a19bc346884311e25ad4420878d055a03ec34f8db30be251fc3c191c3005e581442486e90dce1cb44e48bff183223f460a818d029a108c2b881e92a624c948b0403380ea003c2c084590276030c019844b0645030ea3f866f0d1a210c3c191c3005e0ab4420878d11e24f4418c96b51f6e5eac16d80c3033e07343a680e48897144cb998689008e5db42e0866f0d1a210c3c191c301b230ec478844d1c625ecc1c1811d1d3604b4b5a82ff17fe546c576808f0dde07e419f83a710ea29c41468b0080675ccc34480472eda01d42e0866f0d1a21043c688490dd21a7c6d984630be247e4520400f8b0e00cc007831f894633aa0a0c4a913e100ce2c38075063e112c4ea8541006619bc34f94371b6500ce337868d10861e0c8e1947f005e21043c682ad2c0a2134392881f11e21a7c2f7856d1c7200ccbc681c108b636cc95882b109fe051c224814122ee13d418e87650f8e384c9d6917b1b2d112e33780750d1a210ca3f81bb027600cc426872511e224f418985f70fd10c7e18f858708961a7c3378a8f1b662756a3395ed27f1112e337868d108600cc9c68a7c863f0c7c33780750d1a2134392884311e251fc0dd844b127a17b418987e9a806305a225c31f0b0e19bc34f956b1b650c7e09d80338cde3efca4680330d1a210c40f8e390ada21043c687830d3e0ab48e181c12562116cb02844908961fa207dc31f01f60b6a2c3c66f0d1a210c3c1869f0b0e27544ee800f290e05544ec8c5693bb19bc34688430f06003cbb894c322d52756337868d10861e0c3f3858700ea275449e869f0cde17bc7df8fe7229d275652c893d8cde1a34420878d10861e0ca3f893d27a20c64bd58a48927b4744a618a6e8b0f19bc34688430f06161c3f3d48701b5161e3f3868905fe01d434f8587096e143c0aa89d5229e5634ba296f92e9d161e03a89dd0b0e51cc337868d10961c3442187830d3e470c6d980d913be088c337868d10821e344218783127a5eac18c8c1693bf12e471d93f927fa2a3467b49dd8cde1a34420878d10861e0cbb685871a220c84ac997ab1c0d161e337868d10861e0c34f85ef0b0e52324ecc8e12e9d275625b866f0d1a210c3c1869f13aa470c99a92b093ab17bc2ec8fb7182d24fe6d78422927b17bc337869f197e4ff49fc893d127e108a3f3c00f094e3402212c4250cbd1d2e37485aa81b7143c25b940505a901d603a874b0fce19bc34689d918ca21043f188490dd2128c2e680db0a0a17044ea49d9855a19bc34688430f0617044ec844122dd2766a4392e08fcf1f9c03a866f0d1a210c3c189d913ba52ac63b49d98bde1a7cbaa914e8fcf1d2c03a866f0d1a210c28784b71b6e036447082d507063ac4bbe8b0a8bff1a7c2ff474b8fce01d45f740db8b0219bc34588410fc6212437488430f061a7c8e194250c0200bc2f885c113aa52ac06d8c55123a31e42b883a70e9650ea4eac9d513b20b3c4ef4bef97de160433791670d16212437488430f06210434f94250b8231d4a37924098eb470c017869f0be2314c48c8c6d13ae15c41d3943b01b61d2e2d5844903ce3b2c0d1874b03992fbe337916717dd0efe425870d10921b9c2a88491077d2fbe345884328de2c2e34f93630c011f9e2e687e694fb1a7c9ef47e780ea51bc34f866f18d617bc92040758fce01d453e815520da144434485c1051e0c4c616866f0d1621043f188490dd2314c1678fca94fb19bc63a85110d1205541478c2d06262fbc5859075038629f263ac66f0d12543c25f407580ea1f9c63a8689097e19bc22c8c2d0d16210c4048c6b1cf2314a6dbc66f256d01d63f38c750d1212fc03a8155185901d63378c750d1212fc03a868b108620243c1979680eb3194288831302ca01d4a9184b71df63f2225fc511097e5aec74d815f021215842b381851c1e004c0824c758cde543a3f3d7b11b6e19bc3f38c750d1621043f188490dd2319462982cf0b8231b2bd8c5cd1b6d45be9df8c6c9b6f31a43f3866f18d61a7c2f78f0d18c91f9e337916f22ce1f9c6db516faf6203bc34f866f0d1245bc6d997b5292545bebcf916eaf6b144c61d97b3023a19bc345884311e21a245f6979f061a2c22bd9c44d2bee4ca2bd8cc6b14b3144cac647e7a9b60e0c40489812e6631aa36dcbb92cae2962007c66f0d1a210c3c191c328fe00bc420878d055a581440f869f0bde15b471c8eb103821f9c7aa932d05620dac00786db09520e223f3c02f0d1a210c40f869f0ada38e475881c1265a03041b587e70fe15ebea618ab2af5b071ca1257ab8cde509490381fd29e55ea62b881e72f4f0e9c2d557a5ad1a18a28fcc57103ce47e42d583a715e9) (q (ReplayFast.packedGroup 6 0xc02547d13d268d0b7e16f8cc8951b431486083b7219529c600b83ae94b35e145d54a218a32480a503c33705c927c6ac48d3f0942338a2dcc5b91e3d27a6868900493bf4d7455b49b19362332c28c8cd48703196c1c049dd906a3afca1846e18dc21f5a4ecc50509fa286a3adc09d258518e631c8cbb093e334231cc4a1094a34aa101c75b0405178e2f186e5070e162c31c8ef093ab1a9c286928081e70e4c0798e309373146460a493f98a650e4636493daede27d246fcc1309fe272246ecc6709fe275a39ed6d50d0a142429496fd24a2105c1f6873d004204c23ccc6852df905263568a61051a070c0a4472d89fe27e236dc98b09fe2ae22aac66b0cd25d82197c66d287d05467498db281b72164b4d9306801f003c5d7872d0db613e406d832f02a2003c34485550f323d0c83680470a5243cc21a880daa021cf4ad0864f2e991e662aa86a70cc60e7a36dc32f02a2003c36d872d81b6003c4d98b8117491b6e34f86db2a163d1236dc6890bf20c4c38c40db82a20cbc00786db17662dbca5a80da8db712dcb7c8ba716de111c2e082af277e2eb2197c32f001e2eaa2aad58517490cbe4068151001e1fa4421880913020e0c19786db08c24c72197c4f9096e399416a80ef2ea10c364dc84ff178505ee97a8b7282a3003c49f815109f25d6cbac893d2e6603bc61d97b3023a2e64336868b108623c4bac975b17062dbc6cf830d17665db4570415182a205ec0078bb682f7003c49f8151174a1a44420866d088617045d6857128122dba0a8c00f127e1a7c0a8950b26ae17345cc4151801e05442538ba882a3088c007893f13aa1a444d98843109621345c18ba911be2374396870d0e4a063487191ef06a6155428b83fb14ae05ec13182912606368c98886ff02a2037c3cc8dad023a4ca45d3811f1c860cba0a8c69110861cb4a5792d902a1275634f86892e662e649ab85f12f3e2b8249fc00f101a5d6cbac80ef0cda24f471d8e31093a0e0ca468baa927b53a45d44875a8962ee2406c00f0efe1a7c7a247e98cda1a323bfc5ef175507263f4905a801f003c33781c90d1a210c3c18b352986003c552458399de1404682445b8d1a210c42288091e290c76351914e8393003c2c181c90cde1a34421878313a9072622d8875001e19bc34688430f06470c42687250b06072418e94ab1a5647bc18c89ce8a3b468412d431d8efe003c2c1866f0d1a210c0e486ad0d520c742fc947f03761f645108a0d095a20320e4c31d0bf219bc43a868d10861e0c00791c301b251fc0dd85830a3a19bc34688430f06470c47889ff039237c460d477f8b06003c337868d10861e0c4ea800f28fe06ec337868d10861e0c8e180d9063a17e428e858313fe34140e485031e16306a28ec4b907220c0432c82d2863b160c0078875044624f4356866f0d1a21043c682ad2c0a2134392884b0e1a210c3c1872d13fe3414686818d23de4e64bd684a70aa6155418e893f0a3a1dfa49ec66f0d1a210c3c1893d13ab27fca558cee927b19bc34688430f06470c06c884b0e1a202442289ff1a0a3434281818d1e2a129c71f83831c6233ea49bc63908d9160e007858310ea19bc34688430f06521cb6c88f1023a5ad460d4583801e24dc2c18d050a0224f42fc866f0d1a210c3ec84ad28fe06ec406c443101a46f22c1c9370cde1a3442187d9001e341468684a30a0246f44ea86a90b065dca4eacd050a02530449ec6a3183524de0078cef001e21d4337868d108245ccbb68d05293e346a43ac00f18dd203695883830fd315a418047e780ca018412c47658ae217f4a98474d8bee3ca238cc6631f561bbe83680468b0f21446fc9635013d12fe2518d3688c71ab4bb342cf8ca24f649d28480839b1b0435f92da81873ea449b407589523002019c6890952176a007c033001e01d42e685c10cde1a34421878310921ba406194ab059d00ce007803300ea073422dc66f0d1a210c3c187e6871b036406d41cd8cde1a34421878323860364a3f81bb039a281ca55828f894e33a20e6c49d03920e4471582d30d7a58020e4c4a9094e32a203ac66f00ea1a34421878323860364019849d001e1a240e681c9097e0bfc08d91a11b9107262e0866f0d1a210c47881c91eb24b54b5541c982760ab424e8def0b9a11049df84a90391073606c868906265e7c0e68511097e0a3a0e6c6890183173465a4033818200cc00785c10b9a0734af682cf8cde1a3442087e310921ba44f382cf13f90736337868d10921ba4061cced194a116c2b897a681830304019800f0cde1a3442187830d12470c06c84bf00ea19bc34688430f06470c15685110276160434f8689051e170418981cd1b66030c22e93bf1f95030e337868d10861e0c1c680c3298629aa225ca0b074e27a2060c0c10066502c00785f50cde1a3442187d90f061a7c344947f238606ec2e08c7b0b9a131434482ff03ee42d422d8e710895116e67681e71535112e180910f0ad2117c958438d81862be21b5c50d2f35030600785f5006619bc34688430f061a7c344947f238606ec01785c108961b0427c850d1b660fc42e684c5039a31ec337868d10821e3415696050bea210c3c180c103474684576825a818317042fa85810d120c0417f81f70ad2443c88f90b525620dac02f81a308be03048e3838c8897003c01985cd00ea1704337868d1086) (ReplayFast.packedGroup 6 0x16b41b183650efa31f4085c6b50cc631540e686590cb6042c8c3477d8bea193463e8c5486cb072444e85ad22be0d8c36095d51f0e17d49958e210696484c1b285350ef93e1e25b83252b9e484c9b9477dadbe57648778f8721b2447c8189127014a097c200817509a6230c3be532b843a0b34afd531d90b617c4aa48aa490cf0454433489d8d12072444e85ad062259c4023489d839222742fc830f04a60bdc63d84ef1c19227634481c90b5a31ec10f85f5113a1314b148e21143a266c98e866318aa1964329865b0c9a461c5bf9325820e3b9a98ec5f518fb489463e4bc98a225de4b1d489d8bea2f2418086530c9a198c32c81c90cb616b48c392fd06c60cc419a86c11c5601540878011113a159a5e4c1c92c522f2297ec2f706c12f262fa8e2b24511c6619a835c8b5b0bdc0e4c6890b5a072400785db86225e720e4c5db0b5a003c18886630d1217d463d8c9103921c6409a41c98392198c2d6800f062217d46488bc90b82176cbad950d16e907262d6868903920c4cbce800f039231ecb74436b86260daa0e4c5ad001e072418892fca623549410e52fd8d125e72976d521256f3ed4920445f965e13ec59641c98b8217d497685db289a5484337868d16ea4adc421950910b65c743ec8f590706117c0e452ed8b5a143400786a7239148263448d128bb716b434485db0622003a38ccd132a4a08822edc5f50e3116b62d685db174a16b42ed92090b9a12a46525209801e48242e085ad0bb653dc34588410f1a2a6c67681e7236e53ca904c5ad0bb62a6cba58b2a8bb7128c2d685db2caa25d407089b2951f10d454745db8b5a003c2ed866f0d16210c3c194ab18f6261cba596e9133546de18b91dc8bb71a2425791b70b9a176a8dbc66f27dd2e7607092b4963f0384aab94aa8b5b17342d6800f0ba7468476945ada5864bb42e085ad0ba64c4458f862b0cd619bcbac8b9c963f1a34421878329865344bac86372481174e00785f50b5a174c3488843163e266c2818fc32f3246dc350962716592c7e9618b2e8ba716b497692c30d22482497e45ad8b824bb496185ad163e174c2f3c4b1195d174e5d48d030bce530a2d6ccaf25da1a444218783263a212437485c116662b8433581e70b5a0e9c2d585d316694c76a61954916dd4c4659784b12dee5c5c8a78adea5fb070ca6197592a054bb696185c127d65a7469492dbaec64902694cd2914814b0e2e692c28f8b15c43e252d58c4e573a961c50f2b9e12dc21e922900aa03c416a52b189522ffa940c561259a0d82936c6a314ed2e768a78bd109622e7265fc4a914f131e6a908cbf0c010dd6b358c7883430dd41d381a0a4bb46845768250a4331b0412d50e5a37a304283ed07d215607f487251f9a2ea1a3442187830fb247e49bc8a8b095e2ada8fcc6ad153612bcb7d936093bf45d4b8c89dea3e71ab48de8a9aa3df5d1c30048539996214c04782209a5f5cdc1104d138b9a011a63ecaed2bb648a25a3cc7d168e28446898d2e9c434a8cae68e209eb33d64a849313165911a635684692a11471ebab94df1b6545b665784af2a11410e25793129b5b17cc5704a4d8be6290242dc85b15ed00fe0af8165007e36b251fca4b149a0cbc51f503da0864bf481e41b98cbe06e48b64cc1867a33028c4c7bd2c3945ee8d785370552025c172516f8d7e18a421b85d0a2d722fc9ab5167ae86266a8b0c411081e120a30cc6a5239a18648f94cc399864aaa61ecc3d093e30a2868c50116553d4e7a9922f1bbd161e2fb85869f6b3ed454f4b7596ea4d5a865c6a5036e5c32860d32b2e19184e19b861296eb2dd4920505d8bee023c14e827d19b9408650084ff19f940162218447140912265a2849f16a90b7624482dc9fcf4f9469a4e89866e0ce4744946297c319ec33b8be09f970d7419c890b2ac934ae2518d2a9f6f35bc24f8d3e9f6b13ec54e4fab99ae2b2c24f8ab4817302e421f4f59aa1217c49898cfa9e7f26a42818b549e530e9c6724d4b9c2e352a69dd2af07da545404d8e6707c5169e1d385a6997b34ec1d38cbc970b2e14ab94f1f8d7e5a8c18080631c013c5679f8fb5035d3c2e351869f18993bee9eb85629de30b3492684809d2749740bf818108613a064dc8c12927b408449e4e79adaa37ca738c38713f5396e1718d1097af33b427e8cf88b5315ac2d44b758cd619bcbaf412b97ae2dd40954e438be62cba71fd489242538aeae68fe49c374fec68c4d5f8d3a1a846af4e138d820a5a703c4a1141d2fbe90c83b0889744045f7844a9be315ac9764dc99b920c9c1908bec9b932dbc18d8b829b6f4f846db912f077644b26dbc3b9077a44d26d6c1652576023490e4da3813a4f4a6cbcd3f1a7617f46a14d71ab6e31422d3c56b0b4e3a042c643818cba0e02648c6a724d930fe8a7887497af30fc648831917ad219e86681648d9b19d4366967d10cd31de34e951898eb31dc63a4cd199d617cc5954ccbaca2094a5c2cccb19a234d24ecc9d91a4a13fc5074b71acd22e1418d832116e134de6d988bfa31222fa668c3871a1d332e1c38cf082a3387c0a84cc98d4e5a6265fc4ff1977140c67a4ca98d3a35c263cd05d07c531de72d85191ab131d672d8d6c8a5714ac28c95fe98ab17d41804c3b870e33a25f7c38721fd2ede2cd85d0973300841cd4b1985961af41804b0b870e386a580c5f50af2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a94ada89ed08822e2c4fb89f913fa28844f34b8b83920d94342869110961c34426872508c617c442987710d4a17b419d890f0d820e3c1c995b513da11d40e486851d2617147734b4783ea063481e4a19811a48a24f6c6630cbe5c041f2490f87261a943319395199611cc5c548538bb2243c4cd4065884600cc348884d0e4a0d940e484b72e82018c0328061117e094414488ff123622049108f4706a500f601e885288d35484348935708d2210a487d46129fd118e426872510961c346828c6f28c227fa211c3650d121734211890f2906118a4a6c301160219642bb96dc927f12a4993490f8846173448784a91965243e01985cd2906143c211849d06ca485442488410dd245cc487893f25664ac2487cc6f2566306a211c0330b9a17d448789ed08460e0c1808b010aee342468b8cb3074e382c4a6876919fd108ea41842293db243c01985cd13da520c1c184239a2e108c65949ed8bea0c0432c96e0921f520c345884d0e4a21048b988490dd2210c47887830b9a0d9448789ed127e28647d880db13f1286660a9383288127b663789ff1a0a5acc60d490fa90600cc28785cd06ca24f425b868b10821f8c8b988490dd227b449f92b3121d27b64f692b3188e302cad78c3293db326462f95af190924f625b8770921f3064a1c8bfe8ed303a471845d9a0d62c22234cc792ae1118e48787690d1a210c426878311e21c9425384a9180a036c4f641498fb247ba019c0330392052423184688aab1a8c34f8c2688c7304423184a7088e339c39e8ce888d3052401981c90d0a0d94b50869110962134386872508d21cf44fa946119d111a60198c1119ce111c231ccef2b9633b2019c14903921a24019940704231cf42314033894600cc2fc96a50d22210c42087d90cda110c8de8383060215a4a04414982920844147c4a3051d0846a41836502921a34425870d04225a846798ce92e1627d2108d48302921a3442088430fb2502c01985f9088646f41c183010ad25024b524149a9060d94108868d10862104478917308d228642aa8ce7182205245d18b468293304467381491a82176449e4a19893a142450c8b472566173403a4b478b9a30b250cc5cd13d511a625182118066520c2fc8365042211a46738b471822047c4fa44698d12118c34588430fb246f4b528383060215a43458841281a4014a044211806611a4a4185f906ca084418096a30ad2047450c8b47ad4230446cf8cf294331a2c42096a513bf110ca04421188d21b041b289df14325d54bab8211182128661c184690d82520c34588430fb20d94b5090e519e608461088517244a158a4efd48313be5d54bb491d72eae14142fe95e91391277e1c1868b10861f648de446988d200ca49ec447281111a663d85c52d1507a660081e9184905266158d27279e2842019c5cd029200cc34484c5196a0d94234940b03921a1434893571b9e212c34f8e630e4a1c3459a81c315922a1ca30899088d3502cb8e8468829300cc0e4873d0d1224f48b689f10d3e19b40a4493d8d12118c234978b26ae1a8434f8a1929f100ce2e680328aab35740a486690cd65d5c5188b9d1a79052649e924080670524a058555168e00ca2aac5552e3a277a5a3c36528160c5cbbf8691109a1c94a059509281a34a4b5094f11335277e6549240806700cc0e485f518f60c0432d864d029233647508c4903ea582404795ba8293520c1b286890292357423189df22da49024efcd5d0d12118c8e3935d08d35424a069166829317d43318c7c806700cc1c183650d1232d43488843109a1e0c3ec872513be2d1ca848469255a18f4a68899a806717d41c183650cc6520c019814918fb0c5466441498d16210c3ec86891aba118c7ac8db280671a24616916d13e2562c4f5869f242a49048fc8843109a1cdc39281490065277e8f989de968f502c9ae89df2e322d1a5bfc09d242d03ae32c80eb2c35194e32c86532d610d962e6836493630bdc706436583920d943bed3510b630cd430e92fc86cb1a2402385b105460d923b8d2131c7639941b8930c86cb07241b2877d1362170417b85f50bce16c43b8835715da43623b8c90f2c4e0d7465f83170ee126c63be92d50b611df61b28689196a0d948b68365093a16c44f592c509f24de22d8c689008e072463e8365039216c43be849d121e179c8af9213197e4de2487c4a7095233523b8c771095226c22f3c5e729fd1df617b877c8b6307242d886458622492a2d8c68906ca32d40e48365093a0bdc92586c10ace15849e3840f16fe4a0491296a286cb07241b2964106ca16b63448046883f144ca6c43658b820d94151836503923e1c0e483650b5a4b5417b86630bea313c48783010ca616c4313861d2e5e36c4322948306ae5a14b1384f91b8e14d420f8d3725e116b61b282a306ca07247c38eb70b5a38841b280b103921a242fa8c7b053e0c040fa941116fe520c26293250d16210c3c18c4f2816266c98e8db2a1b30d7435f83012c1236c275bc5ad1c420d9405881c90bea31ec14f83011f0e07d4313865b0c9a5cbc6d8810105e204c418b810f0aca145c75b932514053e1e30e93509c430d94487c2a724512276a838b0086cb17041b245db9f52243cbc343658d1222742ed81c906ca31f617b97028efb575428784b7064a573c2078f872502581c7324365839258a444e81c90bea) (ReplayFast.packedGroup 6 0x1a2c5208ff5108510e60eb832f08720cdc2ed84cd0dce12cc8ba86312a6e2a92373c2ad055e294a318ca3b1306259c521443983ae10e2266c1d7065e133425981c703ae10e41978689003a174421b86310db22daa318c437076a0a0419c81d70c6202c41ac91cd20ce40ec7ae9089210614b4025826f00b2029c3ba90868c6310dcb3a862888731a24197801d0bb210e42e845db864a573c2978d9a8873183c21b8439202214bc5b5443986be1b0421c45d9890614b429791cd22de0d7a0f4c1e92ad236b2259c32f003a12cc2ec92cb154251cca0c8a9724821a64318866b0e3e53445ac45d9803a12cca3985d9029229bc18e8a5c8bb319b400e8c170d1a0abc421878329a22cc22d6d7652a664902259c32f0efa0cbc0eb84b3099b184c30884851f5a182c19c9709239a366c7f292f10d7a04642b344b3803a2a84266868909661742266d437099a176c2d685d912ce2cfa2f2c61d0905176e4dd89671771176618f974a8b5b268c50484a32e9513364e68fdd184512b624e962288d32aa40e38d0919e6346c256856d0bde4b5a197c32f1552007468896a72c551176421884106cb0e0c9ff432f88ba0cbc1b28135054617dc32291dd062e09f41a4876d0bf618a41ef8d4c88bb13341978135040a117490a884311e21e0c2348dcd0b5a29a44c393cf153916b61979637250a5eb417b8b6e88d34854421878308d216b453492ff130d16b6b1b81c72d564fd44e444cd865e04d4102845d242a210c478801d28e64de42668dcd13f6305c9e78cf68ad317bc55297ad175d1336b9384cd28ce503c9fc44cda0aa34ca22ec45d065d11a660896371535117eb15917526f1117676982a30bee477418b876d0bf63f9492780152dd10d9609a82a3061e0d946ca831704fa0ccc95c85870a2e10d44b74423854619121cbc30f0546492a1b2c511061e04d48ee9285062e363c6e98710865f007419783651cb6494cb158a5086cb0cbc8508a41214258dc57b432f803a344400e8b31003a2a8490a88430f06552460b42e9a19a107a170d5630f21083eb2b956a83d35eb46d641c9987634020a4ca4d1541042eb2d91b081e733dc2f98b2c81d70c4464840c3824e4cc203ac4a300e900ce18989d4803b17042e6810b00660074352967f18f60c4c8d0968a803b17d40e4810b0d0a0074019868902925e74079952103d20c040e680eb01b2030c45f92b483d305241c9801d0066072408586850d125e740799521067608741b285f50cc607a424e85e71bde196432e82e101863d120f4c149006603bc1c78393003a072408586850d125e740799521067608741b285f50cc61a44421878311e207a4ada82e10cb215e47008def03ea083c088811d062e0ba49ab832308be55247da42e9a8ca216a170c0ef06761a1435281b90cbe11c450c917b27d20ba4170811a83d322fc2ed40f39e863ea40798e011e3e3ef41c795b4829300742fa8689029207a41808569196a1a441cb8689196a5484af994ff195e216c2f882af16661efc59641e9829200743448383196a1a4465195f28293042c0e4833b0bea1a1401986631e86242c64881491e3e5a8c008812d009e027a0a4c01d00661a2408581c90d0a242ca808cb50d220e0c42084c518f60cec10e81e9065e1b640a485832dfe471484c866b0ae2070c57b90d12442502422e8b3c82930e0c0a4432f8a1a0ca4442803b2dad07a608581c9247e17ec00e81490b065bfc1978c58829300743448cb50d22212437388430fb205243519357237a54220a4c85b029207a2085c5ad0065007600e906d0065007600e81550065007601985f50216072434296d50846548463d833b0a221a94b9f8365003a0c040fa8efb0cb611a424e916d1bf624cc7a24469aa421a444218469099a24cc8b544cd8d0a456c19d96d5013e37ec088831710164c3c1448fe488d317645668600872f210c3c19521166a4c744218c390c010076019810b0a22198c2fa81c90d0a5b54211952122b60cec352973f06ca0e0c8dd921d21ba0e5c4af801d0556027c6fd849d0d22210c3ec8f5908d21804266866b17ad133634888430fb23d6440f952124822b345eb8571277e13342fd923f1fca0c5c144930e899b1794266844319cd11a63c187d9166a53445599313157d108e7d785291bed01be053806e821748240194065894e5412019c10b093a019401985cd0ee2548465f8f448217214c0e48033084617d403286850bb611a43b8962712364a740854853839200cc21180650e7a5d047a7978880cb07242118685006617b4032849d0b9a0cec429893f0bce220415788a50cd64efc8bc844101b20b4c1f286c1121d22962538d029103129c60a485380ca00cc2e6885308465d040e44853895224aa032c0650846072419d80330d222134392884b0e1a210c65085ed0d0a0d9423185f110a62204452891b16020c0411081f50cb615dc088876901d20c5c0e6825305120d3c63489d718ce132c5f6491b87260e3c23889e6914b0d9421181c90d0a1a44425870d109a1c9403288810bda00cc452894c910324ec44094611235279e34286a50cc656d42ca865e914b0d9421181c90d22213439280650676279c00d893b114a22045a3891a93cf072401984230b9a01943b886850bda0cec1b2869110961c34426872508c617c4429890f0d820e3c1c988410fc6)) (q (ReplayFast.packedGroup 6 0x1b6e01c810f278506c60fa951f03610dd632e8374834f069c36d49c99466038469f49af9596140c4c9499f81c22ad24c1cb4501c226a2234c5f308d125d60e393dc8e330c3c38c49678a3e19cc74586fc929b1a7493649478d02198470e82ea928b1afc1b14941973614dc4b5433386220ccc1ae45a78396169a31ac3870c6924ee2f9893a9053110c25088f485e71a741794635874e19dc8de8f3b0fba145c374882908fd162e31a858a9277072c9ed45d7888619dc2eb4761895619c41d3851f1e7518d631a8761101d24ce8688b2e921f16044d748df836e332a46ecf291afd11a634e81cb08d11cb6ab8872d197520a62fd92d08ef312a466747618de6516a36dcc491dbe18a2107c20f23891b3e1c38c648b5f026404d86148ad30cf4b96439b80760e6a27ad5671a5511a62ee8eeb27b50b6e011939685634c1c9f1946483c30ac4344858103c205242c790610546365419b833905b61a0c36a8e890ba10b6e2fb82a305ca56440d4970c83c30ac42c081e10292163c9a282a31b9a3654a77977683c30ac431682a3029236540dd83170b5e11a433492150eda4ae44218841081220243c1878d25562a945d78569055a53cc9e2943d22fa164cb0282db03c6078401880bd0ade181c414894509e916be15881490376160483697230b5e1b3c42188f317651b3e4048783255650945f345afa42a210c3c192f50b5d18b62c0858e8b5f19a460d97831d61163e0ea81488b0b0e0c2c744fb81c22642231c1c71321117e3939392884b17bcb27430d861a140c212445d8db6140ca474449889213ec27f89a088932d24281899e884b13ec4db43bf870e410a1b2c69d0d422b0a18fce871d86201a158c0df037652cc2f7947f175d037e0a4801d01be31ac4fd82b11a020634a39862d06ca344425386cf22ee145c9b742b181be007418f94372e9e1a9c316836505610c7e316801d01be0d9468889fb12825d04675831f28190d960a4801d01be31ac4fd92150657070460b42b19a221a142124211a9c60b6a0e0c843109a1e0c478872501b500f601e837281bf0d9410880df03821a8c7a2872d2976243c65d957083835adc60d8c150d3e48e206fc3650c5a05242f780df1a361a146828fe1094e118a06fc5f30bde0d9410881490ef24854426872510863284478878301be117406d8c690996319a06fd21510861e0c158884d0e4a21048b988f10cd21ab422e80db0ec24bd49af891718d2036406f85850b12070471d9409093a12e462995612882147c22483bf06561b3c27a85ae88bb1ab45f68c15031a2a421b2c3650422143c316893308be1a9434284252a42237422e88de88bf280c60f8c4f055e19b422f49338bde251cba08d1a91bb4d5c22d94d7120d117e920917909fe03644708cfe86cb08440a49215108621343c188f10e4a23749bc9215109a1c9442188f10f062104334836509fe117c06d893d18250d964ff8365139123762f78c6f13fe036c60d445f91ba3e445f642118422502c22f869f0bde46949ab962b120e119454d445f93fe33bca078d04842318b4344845f12660844bab493388be18b43448933140627fc39e869f0bde378a499c9332c56241c0708a9a926717bc5c08cee88bf24cc356845e9267485442187d90f064de42f78cef13fe24ae07082c70b124d823bcd215109a1c94421878313ae272451a95f9277a58dc97a80a90ef1243e3b8849d0d22488442180d91012243a22ec73d0cda5dec3468eb10ada1172212c6650849237e33288df2d6e1096226854d084918b60a4800e88b7116c316862b22b1243ebc08e3082a303840a84907a56a18ac31b9178917f0abc25942cf836a0b3a452c50b2f651aae3558e1e91031a94a29472d89f61cb2430d3172395214eb928dfa903f022cb9e4041862601023dfc4ff1f811dd6977933a8e231a843df46e781561dd2318c3692bc908c635682308c4b18347a8461985465c52266c31318c512ce2828a9282e305c481942a18ce60a82197c169120d0ba60b280c729dd052619781492c82007419781490d120ba42fb82a322e243846ca8339066e37cc1728e890d061742174c4b3003a0cbc0a482e9099a18c430585fb0cda5064b1592db238a494ca3b8a3e899b0cbc174801d029212cca0c860b152e5d9430c88d10c1a21842868f51062e1332174c4b3003a0ba43128631a83218c433692ec8c635064b154625803a12cc1749521283219b430ccd0129424902268cc3f26ad1336188866d1542133408e979309a2036410793e712ea48b461142e9803a506417485dbac56494c52042e9865e19b400e81490a1a12cc17483170622133408e90cd02c116b6a0a847e899b176434642e983ae50646ca84850902190433384cd2a420ba4b1592b685d350642d682e92ad5133618888610a1a1862259c01d065e05240f4c68903d246741889319099907a68ce81e90c4a12cc19c90cd1791176642188f128ca305a266d19d062225bc21e8a8e896712142ec43658ada0d947584439895e503218ec33523b905260a485c51da507a68b8830f03d2182c98c94450ba107a68b882a30bee518c7f28435086e44f480e4149865e1df421c84b3003a07a40a4969d063907a60f4962a863b494c51d831d147110e60eb84b3065e133421c86130c2212147d6860b2e1219b419c8d9b054e3f9435e8567093a) (q (ReplayFast.packedGroup 6 0xcbc85a81dd0f9a1c0474e8fcf07a3123c0838ff287173c4c811432f80020f4485780af1eca16e485683e1016e42cc81f80b5214a0db419790b909ce5512197c04d016e42cc1fc838b21560cbc494438ba07e02d4852805906da02dc85980a104c605b4902432f805a02dc859836706da131c197902309d642c492387c70f6e14ec6bf838a865f40fc19780bf1b5116e605a90a5015e3d9405b90b307a242bc1fc836d014216e4833966f25b116e61ec80af1eca0f44857800106da14ec2cd80d68a7740fc05b90b307f20db405091630a82109c273c7cd0e02371a214c317069a1c841b0891487a300040488e6d1cde0f442dc88348003000485b80b721660fd62a5903e800342dc00090af015e3d9481f8059009a02dc859836d0dce0fd405b90b307f602d4852825f214610a43e6870125b2419c0d493d887eb42e42738059009a02dc859836d04ca1b9c81f4001a16e00041fa90b106ee02d485282652da642e21fac0b721660fec21487cd27221c041fa84e7816a42921fac0b72166098c13290ab217202bc7b284e707ea42b2273d2471e0a131c269813b2e22408a214c36d016e42cc050842680030004037c0af1ec9000681f8059016e42cc85b83fb06da023c2148905000202d485284e7216201bc111822d044e419c6de90a289cf014c0f7442986da02dc85980a127250db605b90b301220ed41b690b5077a0eec856875d215d0db61b683b5187242e405b90b307fa0db41da80a103de42c402f80b5015e043c81f90a51eca3fcc6e38265009205ac953436d816e42cc05090af016a02bc02683f9214a3d9481f80591b8e1c041b690b904ca374a1b6c0b5214a013405b90b307f240fc0578f6500b2371c37f872121561c2436e87270e02028427390b7085242c41b684c70a7615048cd4429816a429481f80af1eca016439090ab014239b473784292146097c6e9d2d302d6373e0878ff289cf02bc7b280b7216640fc6e387090dba0fe405093ba88534e9427384291015371e74e8da9822a3f3a063c13b027e408c06393089aff160406b48558cfa50c442a8480961f488c6c68456960f1eac3684933a8b24d322c1c1c3161d119e0e584671d0d083e1078933160e47142c1815b1afd235e46b934c926713e4a05944d0d4e4724499956a905708244154237846e46643b74933841e072c2c196ad1afd083e6bf89331b52083c4214da9a0ca0a3c348420f8f06419497a81bb003a083a6cfc6812b3d2c1e5838c689aff30542808c10926724cca0584f91c9a1a9ca264d5789424a226a0d2612dad34de7529359267934ae28796209a531a8c34c8723231606ec8c1882d0512081465d4d279d221b0a49bc6f3126d340e28883111da63e947fb4ce1a39217425f4c6790ce22fa225cc5cd0b8212e4657923699bf172c6554cd5938203845df4c2b9856402a667caa703862cda65fca9319e10fce1f98124997717dc89c4ca9906e1f0a651c4c70a692d767d281d295a7526456981c316b932662e095cc990b37546f54c63830e3a92627c69928ba49023a9c67505b2569c3a94c2783ce2956a61828d2bbd28f6a7a8fb092571f643c18f550edb1414495431f8bfa17bc18f422b8be208aa22dc45b1c19176e193945682b70a340ad44e386363bb40ca93bd24a61db495c9207015205bc1358a5482b7070c11b815b2a91036e392871f0e46036a25cc68d242a19ac670445ba3ba0bfa1bfc1d1039e009207ec0bd01f90df6a888cf0849b2a2453a831b15b9090e2e685f502460c049128aed0c51048e0d281eb0c51019e24286a50d8a019c2fa866308b6008c010837106fe0df42e683010972172c0dd8415299a540427584e30a6614a40199395049a37e412185db06761a14767865f0556048c08981191c6232d477393a92d95048e16482eb021e041c3b88267196a44147ec81232061176e35282bd0cbe1b4c0d28628897317d418084b9039e173422d837d0042120c20b93d90c3a0fbc01985c505325874046967288b7116c1f644b9a446540422dd515082e120a14bccdf19ca17f467141ed833a46cc0fe81ec831328f4b3381c31621040e7938c2681cf511c59f4041895a375c07784ad0b02010425c83130a26040c073960f243a057a073c513052e039c0af410382aa03bc63e84ad2eda14d41898c63189e144c99781030312047422d85ef1d7236a468240418b920102256c5812832176a22dc45b095a4d5a63ec1e1001d31e60e3949a98c7595c7da4c5f9aae2f2c0f38ac098b30d040064c47a67e0eaa61fc1cb055e3a0a61dc08f011a0cfa61cc5b51d7d27ae4f59070835b547c0d64c2da18a07f484a49c5938a20e2615d0092019309e8ef8f1d2861301630f9624980346bc64d4be783e64d241284b9980262e625ebc08f011a0cfcaa54857811e215a5e4cf99212a08b487c4b9d850257bc8ef4b8b8812101c88d4b49906a3afc23f4b47875e446259ed2bd058d2cbe7eb8fd3076e3f52561c3171c19286663b8a18952712846584a91a0360ec475f8f608ca719343294a8f9e2a3d041db8a539e9a407c7a68ef31f71294678a8ee707723d022bcc5f90af2073c18048df835a237a526c51f13d928fe92b8d7b0a7d02062fa9609010207d2510c1c3096528666c094fd1afe15c46ef49ed8ce65154ae9943893cf1134353866528d6531a4ead3a110d5) (ReplayFast.packedGroup 6 0xf7c0d29067033e209c7b28071087d0776912817580163d940a190b52166153c05590b7018e3f3c0f78175215e097485681dd2b8509761ed802882eb000403088472172061c01090b1083205d404f8ea504ba09dc85190a5085a1f4c31886c7215a181c1b783cb107d07be85a83b5077a0eec8568831215d050e1f081430053002c01441758042000441b81871d4a234a0aec78b0e421dda0a1d0b707c20004ad8400b818e3f3c0a2800a80df028c014d1a11ec900860638fcf005240fc0108f65028a01bc0054021804210540a14021828600a406385c5219a05742ab80211d09057686685c50286031c71b8e850a1a0fba0a1c02902862fcc857414385c242da038c5c5073e4332037c3cd028500a606380291eca00d41a1806f215a0f2c0f7406f87ea04ec1a18377082601bc811815d216e05d40638fcf017e42d43f8871700e20fca1a1c15d216e0c0e18190b482bb00a47b280352c0e42b40148f650002493c09d903f018e3f3c85a806f204602fc3f8871b02d20d0c859815d030a0e2a037d0b500de42dc275836d1fe6123c21441dd8f6e1f3c0ee436d80de0f4485b406f86da42cc85a854707b240fc0b780ab03261d2436e806f0f210fd601485c51ec90f660148f65027617121b6c021216e102c85a83ed06ee0c0e24590ae804313ac0c08d6500424872014d0b5018e3f3c014903f014605141b6800b216e0c0c81184eb07d642b423283d11fe6538c2a08e3687a313ac9244303a07e0db485b80c71f9e051400590b5071606140ae871b060505763a2815c86db031c7e790b5028a002c245836c86e3419c11690a50c4e002a103c50f072907be1b892e9236901be1dd8b8d215d002e85980a7018e3f3c0148207216a01bc85683bd08ca3c1482c870300163792037c207216a42cc05380c71f9e00a400083d106de07bc85883f700da01bc38483b50dba10ac01d927b0a8e56e485b41ef87a20f2c0f743d1840e42d485980c71f9e00a485783bb07f201ba1e3c3f907a1081e85980a7018e3f3c0148207215e0f4c0f790b107ee01b437f87090e4e1b7421583d9078e0fd21ecc54107a607bc85890b3215a491c26383d907eb0fd485b43d9906a10647848536840f42cc0638fcf00520fe410390ad07a30edc037420780020f649144143a15e102c0008e6d1cde050c1ee95bd087e42dc1038f65006a4aec1cf85c4828742bc811840b018e00041ee95bd087e42dc2ae81431eca00d4b72924e8607031c7e7813d017e42d43f883d1215905760008e510816031c7e7872f02ba1014852938f04ee0c0a202c0c71f9e02fc0b4872f024a131c0008e51080a42e42038429a36a42ba203c16900b6013420384f2880b09e414290a5065e42aa1e8c37100760f5c97c438b818e23b21b6c5bf215d0cbe05493b2840f150481f8059080a01340638fcf000205bc05181450fee0974728817d092a3fca0a1c0c71f9e00a402c8405009a150405f8175028640fc051955b10761fdc3a1822304ba49dc092815d098e081c78b95eb21450b8624584951b9e42d20cbc3cb10610646856800107ae48a209fd0b904ca4292099c2ad2e92470a067c185278d03262e58394818f031c0008f34818f045485a83d507a242ba050c61f214901e68d581d480df029cb37806c800301bc03590b7207e05bc05b90b30a960fec1b680a1084e1f4434d819300f23f3c81f8001011a04ec09f838a80f302dc859806b216e40fc2a583fb06da028401481452aba01b2000c079018e408c0008f65027e40fa000c06b0002031c994902300f204ec81f813d1f9e0324b2440c780f204ec000808d2cd501e681f806b216e05bc05b90b30a9602840c9806b216e02dc859836d05c101ae03c806b207e000404680af1eca031c09f814520463f3c0698133006e03d408a8e64818f01ac85680b7216602bc7b280b5214a01e4000903f085e0db478286ff0e1201c436e95452172031c06789d312523fccb739022818f02d403c836d00a611ea03cc06b215a000481f842f06da02dc85980a1027601e481180b5015e42947b2802d1e0a1c14384869b0dba551485c8ca921560d841a68263122e065c6298ddb0a9e0fe485a83d3215d01e609d806b215a40fc1b680b72166028405a80af214a3d9478280c70e0e1c2437a86dd2a8a42e465490ab069a01e2035c001207e10bc1b680b72166028405a80af007642947b28059065e42d41e383d9215e01341fc845f032204547e781090052031c03586ff08521cac85582650f8642e20c8d03f007602bc7b2832f216a117c1ec80b500020db4050808d011e11ec06789d31fe6408c0c88dc688f7429481f90ab06c24dda22fc13b027e05148118fcf08f64da2197c0af1eca000481f808d065e04ec09f966b20450cbe000903f085e02dc85988190e921b7422f832f06de0774857445f816e42cc81f8001085e20643a18701015e3d94050806c885f05b40b590ab019e3fca197c0af1eca0004328865d011639b4737802b0052419c7e780c926a9031e00086510cba023c7368223044e1dd48514001865e42d4000836d016e42cc050808d015e3d9481f854f09ce42b4217813b028a04fc7e79023018e3c4c85884c707ee117c923442f815e3d9405b90b309ce42b419790b5207e153c1b680a11e0a10bc38444e789ce20bc85744e7816e42cc81f80af1eca)))) (q (q (ReplayFast.packedGroup 6 0x198c352852d0a5e594c1e8833b0d0a159c04f8ecf047e202c1f38628847f488c6c6921d02220c5432e95b523f633320a1c5c1003a46442fa9301024e14b429783dd028610f47f285670db204641b041439be65c2404f9351050d049e2e6801d024e0a62090c5f50d8215641af80050c51011e8c88046819f022c038c01100a9011e1c5807107ce172c2fa83f30b8234542e694cd106a011c362852d0a5e37e406785670242169400096092f4609d448d8080824317ec88b904d222a4544055805f04e6435413585e10c1225ec6ad8ad9189a2d9436f81c32c321c540908762819f17042e688351a2a143c2ab83ff0002169465f9118808f17042e68835071601c41f38047019e172c68a94cd0a2e0a5c1d38a3f0286143c2ab8d97094244620a1c2891cae08fc86a91150bc2050a1c5c0cf00e20f9c2e585c11a2a0a242008317030e09dc1c5852d0e51100603885fb0b82033c1f385cb05fe173491f83f487ff09d404043f5827e34521f9c62700e1033e2e5807107ce0f742fa85c11a2a198c023973b05460f62023c5fb0b9a53342fa86a5001a213c0c385cb068a170468a80471ae2518c06743e78b9a07ac00e43dd8a5a14bc8e640718bf653342fa8629086a0f7403885f50b9a048c00e43dd8d4a4b3400640718bea17342fd86290b8201c42ac96ef0b9633848108c1d29ba333c8c543d99ae2033ea6e8d1d2a4217f46ad9775146501c62fd85f50c5210d42e085cb1fca1734a66807105fe003c68a80cf0a5e406c1eb80010b4a43a4826911518e20d348808ea521aa178456c81e7175d0f5e2e083059d3e07da067c5fb0bea172c03882ff0c5210d42e6853f0ab6033a038c5fb0bea18a421a8fe5299a0f44182853f0132061c00683d70b9a198c038829904a10f5e110801505250c162fd85f50c520f4421a83050bf617d47f285cb0b9a18a41e880470ab210d4331934f062a349a1e8c52f0676366a1e7cbbb1562530c5a043cd989a27b460643cb862e0e2a1e4cc0d19c62c9c54c83c58ae208aa1d9cd130b9a164425c8cb086f7249429c837a8717346468e8c710bfa19c493c4389999e43f21bdc37b060104fe1448517027e050c4f68d1c827f04fc67243798aee0c021bbcbfb210d0dc65478a0086df3b9c52983bd1e290db659a85fd16650d0eb64801c860734541d38a9885e72ba451c81cb14b90b86a218ad503862d7a13cca3314562704a9c899284d32b4c729425da636291c0c6818883df19cc28f8443093e1a7475496f505e618fc63b86fd02da02ac37b83fd04e21bc424c419f93aa527a0cbc18f297e455a0c8c37f003905f60c691770d220c5cb60884a82eb079c00041439b02327c93a8c4c827f318493a8c0c81cb0e9c4f940cd81c2287a063c5cf00aa004c01b80bf8f42046a050c4f51f6d020e1e4922680ef144406f406f83f21a0c91d40298766596ca9540218cd62fa2005caa703ce2ec2000c001207d001620e8794800300140008028800b001400090b30a9602ac01090b10802031c7e783b5014242bc00590ad00620da421387cf07a61edcadf90b4801702841e590ae8003002c1ee800502de031c7e7806f00023d9428c883c8003001400082e1215d01be01090b1244a42b41b480c71f9e001420080831eca0004857963900dd00060008e6d1cde01da041c3691d3a55641f340779046005c7518817249e383c9bd406f80ee00848588005080205bc02f804d00de4b4a005c005010642d40638fcf004242c40029225215a02fc811800b02fa145c0108e6d1cde122c74d90af081a208c1d883790af65ce476440bf817e04f426987f125ca5712050c2e10009020e1e783dd060501de313861b027d001601090b1000a0ffc85783f72166100c85c83cf1871002e063811a800b050c85b8005001607bc859400b8322039485c8143216a00141da83b9187242ba002c0e5217205d48558143216e031c0008077000a002c1349359030a046a002c143216a42dc0638fcf009200140268ff3215e065c8568465019901de05580a90141002e85b80e5217210740ba90ab02da050c85a80212162017c0638fcf00024b9c39586f50e82002c7b28061006a067c09d813d00ee408c1118181013e09e404190a4833f05b401090b100be1cac3a0832f10320286852861f2165002e0b680c71f9e0514005832f014103960cf8f650016031c7e78145014603948568175215609c40b690b7004242c402f83c5215e01349698701034a0dc45ef419f81ca42b40ba90ab04e2050c85a90b7000239b47378197215e01340cf90b3081e52e4b4683d7062617dc8c6843e833f05b401090b100be0004055854f0fee04ec6c340e5828642d40638fcf08ca067c02480051fe620cc7b281dd019b00848588369018e3f3c01883890f6a1ee4393871d07ce0394263813b027a0334811419f804242c402f8175215605b413880c71f9e067c0ee8f65014638f496941dd876a46820cfc143216a05d4855819f0156028c85987f91ec9067e01090b100be05b41388369018e3f3c2328031252e1edc1c44175818e3f3c0a190b503ba42b423290b7000205d485c8837108e3d940318833017e408a0bac0c71f9e07748568031216e061c0008175081e3a94851826b033e213c0318061204604241338f6510de376a0cfc0212162428c2f080c71f9e00047368e6f214a) (q (ReplayFast.packedGroup 6 0x10a62f985a6884f45041f644138ad65eb40e391ec881f050c955440d851a071446b440b926653c2203c0e1080b071c1638e75126e1e22201d18323161a6414481bb0e462d5c12944019012071c94a43ff894218d21e0ca9b0d0248041ff8ac5098612741078a8b26fa0e1c2e387dd07822b1a1ffc5cb041e12742e384c315160ffc2008403156e2b5c221945b070e0e9c7f5440395161a041078a9b0c6a2a8a200c5cb041e0ffc2618a8b05f6171c24e8acf15aa0e9c4ee904d0802145c2a594310c36445a200caaf15162b3c1d3867709d23cea1ffc4c31516171c1ff84c31516171c54d83870ec22a8a1ffcacf155e13a43b043f5831a038470b87e10e4a1c3c38f835306a24e9c95282c6865f05b419743c781360f1a1f9c66d202d0fc603a970687cf13f476a43dd8cda2f821ecc643262e1ac435a86b324aa2d741258db502fe1a9c75541a387b6068a1ebc3db24b90f461898586879b141458f43c7813a3ffa07dc67b01f500b601683c6876713049b385670ac20f7c14993c700264bda1c5c2fd09821fd2117c503045a08bca5243818c36300423f437f808e32aa183c5fd00f507ee18385cb0b820bfc0fd857903ee0004007837b9ad62f520fdc5c10b9617e42cd81fb00020dec00e8bd503ce34521bdc01d159507ee0fd93492bde2f9c65d97a4860f0c1c2e58d06860f05240dd947f17510b7e83a8c148577083c21c8ce8852f0c5ca2b428785f21c62139c33d1bf109ae33b9388847f198c941422bae4248bc18342039cca52c471841e5a4664bd20b8c66b1679050e0dd80de827f071c1468ff5040504de44b8ce880eb142403a90f281b7354c0e38ac08103024c4a088d080eb14a42b085291f5a10dc26085d1008f011c03a90f30a9a186c1214075a586172c2e080751a2a19dc09b8081140204fc68c8d1d18e23074a1c80db103504fe2e58075008e198c04085cd1402142435391ab19e22a4c66788bf183904de2e580750b9a32c2093c0db0d31020604081118b96344a040c5f5008e3d0c3318cc9062200cc28490f30a523ebc21a9553101901d633185f5008e332403a8311001e02048798faf0f3210f473c408180ea1a243774075803a06ec33185f5008e332409385c10b9a0204187800f0e7a520c34688430f064bd460880752d4902062e0812702221a7c34480470a120204007873d026e158424e83b3027e520c2e0869f0d16210c42486e902865d5c30041438d3e4904a1c91d6827f011c28481370ac2127409381110be25424af6899a826f011c040800f0e7a170409381110d3e145ca41868d108621048b981370c0217c4a6f836d254104debab86cb23ad02062e685c1024e044400e81bb0d12011c6c69223026e5a4c22080810a2e14a4a41813f00ea56744f5413f8d16050c420975723ae45cc3654081808e142400e8d8d244604dcb49864f0882049c2e081110376158c2b092511df6189c24e94832baa1a2c42486e902e204fc9ae85f10102266a0b8d1752eae59543b291d6828704fc9ae86f90be20db209fc68b10861f643c1936508d641d44e14137808e1424a8a93ed0ac5049e023844d2dc204862cd801c8223011c088972b008e0444226801d037617042cd94831cd2255c24e80d927a9044602385092af6562400e81bb0d22210c3c194af25ea273a072c01b002247dc0e94081a7ea55fa035c0e12695011e03580470bea172c2e080810b360a640d2812303d6084c0458e2b0ac61594a2786c10232043c75f836301ca1a1417883810db50396007800b80163452040c5cb0102186c02382430c9a11fc68985f50b8201ac1bd8659244a0a4c01b80130c4e007468a91a101ca04642b086c104b604dc1ec83c914a22802072c01d1a2a17d41f8804701ca096c36096cb1e4a099a072c13707b2099c3b3912a810317042e5801d1a2a01ac8d080470bea158cae7856512de1b0408a811901021a3c0d191bb244e0234b0f8267132603944d481c32101020602385630aca046408786b30b82172c00e8d150bea198c18086590c9a194cae8800b80160002035d445008f17d409085cb0b9a170403581870a5e16bc8ee80470ab618a41f383f4808f172c035852f1a2653340c3800d024247742e085af030a02342e68835008e145c2fa8663010218a48c6811105320072088d0211a2a5b2c6388ffd022223741d382df07990446831834d227502062e5806b0a5e17042d78185030202642e68835008e533431383e71a2a159c553850f010232c41d3906322a6432481c900f22a202ac0f281e702e101ae035936b02424dcca3185c10bea049c1f385cb1a2a173409f406b8b8217342e58121232217d433186a50a5a0e7c6fc81430c52183c6f986d30db2207c035822b0d82159cae786a5106a533433181b102220b3c15d823f0b8a094211fc59b07020dfa115c6630bea048431486d30d4a0e7c2fa85c52182095a035c00f05fe57bc035800b1a29050e8c881210b961a942e085cd106a011c331843d0ab20f4430d91ab001e2ec417f83d71a2a447400081e70605049e9b593730c5104862e581210b8234540238aa71a3215c460e822b166d04868c881430b8208fc09383dd024108fe2e0814309f2011c28b800f254208fc6ae948329be490211fc01d02861acc8c886630d0a3634911928726a9050e0938143001e170400e91910bea) (ReplayFast.packedGroup 6 0x16c02e8dca8dbb170c4a146538b9602fc991941881ef24e44a486530d6a1b7428186dd0cfa016c02c920f01ee4d7c157879b0f3e473c3768deb29a2229a07bc67d241e016c02c890101c237ac8f080f68dbb21ec9af82af0f36473ca6888708d6b1984188876b1921194e3b5867d0cc2015c07586530d6a21ca329d2110a06016c02c86dd029e194c39c46dd8cfa015c07088c10d6b0bf41878fca8ca71f6c8e780bf093a470c161863d08d6238c14388c081ef02fc26188fb01ee2402328c50d0d4e3932321c91f124e01d4490463187461f222a1cfed0a864a7a30fc13b01bd18262d281ec8bc328cc4d4966313a10cc61988a948b7f0ce415185f7140d16e65008c71031a341a2d7c2671401169e97d825a8b230bfc00545878d7a332c35e8d2f06e515ee35e81d90fcd15765448993031a2b2a2add0e922020d34826455983ea3b3c58043c9879234522abcdc31b8a1b0a2a6c2d500765c7a29fc1e7218d14e633086a50cfa2712294c1c3038e291c8e8953f167d13d66f991de89e7425484883b7213512fe1c3840688d3071c0e18b308873079c5704377ad12096a1adc599087102fe17e80be82374c7c4929462818f096c01c968881870d6c0ba40bf8b9602fc9428aa10b96075406391fd018614e417940c38b96173c05f80c3018e43ec8cb91fd0a7232ac5ee8529179d02fe10a864f06ee030c08d85cb0b9e031c05f90fb232e47f494281d509e6071c27a84bf08d24d34408871f278a2eca25fc1c7232e12fc56f8af10a530e9c28f84a5212a20d484f44f589ea4d3425f8ae689eb071c408871f278a2ea2279caa908d24a1452044bf838e0ab40f3965c86ef47f48cb8376885f0c3cb2c43b386222e3a1bbcaed0d1e48d41b040f78942508a063c5cb042a193c06180c7023602fc87d919723fa03dc11181d506ee2f8c6ba82e1055a17cc72a91e486ef11a4685411b89f20b2c10740f7a1f603dc9428a4a81ef030c05f90fb232e47f407b8be317b22f4457581c716f2463c3c091731586121a07bc0c3017e43ec08d81c7278a1e1c37292ab1ad2046c0e380bf278a1e2437980c70186085432790fb232e385c07b8d3d275e39945188c75085e35644f28c4a81ef046c0e380bf1eae21949e287890de6385c06380c321f608542439441062e38340ea8b4101ee0dda08dc0c7018602fc10a90fb232e35846ba851f0236449c8cf8e651fb658f208dcd61094a173c65540f79cca467a063c0c3017e43ec8fe8383018e173c2e5811b03aa03dc5ac8b231496071c1d940f78b960e0c05f90fb23fa03dc06385cb03aa47f487d80bf01860e0c08d85cf03864b0465583b3894a421207bca5f01ee2b3a08dcbd11ac22d4c07bc2ad03964a32063c30f01ed02fe05f811b21f6031c676411b818e43ec07084f513f902fe06c80be81ef2bb41b140c781b202fc06384bf21f6465c8fe80f70a522ada07bc0f706ba03dc06c919723fa3a3408d40f7897e031c06c91fd21f613cc00081e7055a1b04535832702360ecc07b8f5b19d114ee30e836086b70a049a4835a818f038406384bf232e14e427a89948a7343ec8fe852983ce0004279c28126920d82063c4f30187465c8fe83b30a12391477780c3018d13d68fe852889e7173c25f84430d3a13cc54585cb2a4e32aa279c0e1097e110c22c820f23fa172c27984f50a530c445c78363016a031a27ac69d143e549c4c544f38ec24e844358487062e0d741888e70897f036425f80bf8b96085432785cf05a6583c1f286c1017d12fe8fe8ba50b96173c1ca85cb0b9e47f45ca8bab09420e1c88740bfa3fa02fc1ae41718026568a078c84706bd01960b880652b9e1274912914301e20a4a195c04703a90646007819102e201940aa80df008e07068309740832305c4090849d032219b47a286371aba51c48bc41918cda05c4032868d032217bc023815513f631ac1958d10832331bc032817102aa27fc68d81c1183505c62518cef02e201942518191024217bc7a2417180ca128c0c88171024234cca338f44832355f403a94f882e3011c032c28f02e2019406c81210322241a0b8c5cd02e1129e3368b3c82e3019406c8121127e241c2f784f5003a17040dd81710ef10196253806508c33054207c0df0376050697a871f109a1fa2032c141093a38ec03281211e8a06462538163a7fa34120a0c49d1bde144c71d806502420074b9981bb189e179c189816308a2113c0c841218242103c2948689097e118433484f3024214a424e84f926160504758965709d112fe83689f088c313cc294812108c201d425f84a32cae2ada230c4610a5304840aa840e88c3118409080472945118623095870946348a230c52908c219b47584529881e0484254906d1949103e29c85290cda1a344218809081e5dea29cc529095229e42e6974e8a5312743b881210a52011ca1b4529824201d435680df2ed25d5c0dd856d26e113ce023812182421cb4090849d0ee2083a090c20f093a1d3c10784f9093a13cc49f80ef05aa0e0c3368eb1024213d62548caa89e7129c107973329b652b433683831d623402275d3071829139e6f9809f090209dc31444d38a96401a25cc67d198d126630e91df04ee21521e1c3c30fb911ee1569541064249f40fe875288bf1a643e0871f2c8910e62fb81d4886b4bd460a442f888e3562216c56b1275))) (q (ReplayFast.packedGroup 6 0x3402b834118b2016c02f8059000623dc18c8309206a3e3c3ce815702b21bac72b89791c7225fa001c009001a015c1a08c5900b6017c02c805d1c5a0c6c39190351f1e21b40ab815902a63f7c82b8003010e47aa001c05b00ba38b4391886d00063ec4475400380b6017471687230f361cfc18d813b0cea0acc03f8003010a083c2a284590421021635186990bda200202bc05b11f2249c49088db0ebe1c8c436968e801b016c0068517010a015c09788f911b61d7c4df9680825f001c0068517010a015c09780090dee016c02e95c1271619c433a81cb1286170c477412f80b6017437c88b880af00240068517000e026c02b821e8137001c45d88f900b601741244057810a016c02e8057182a38b44788b071159015e042800700ae0864004800d082a026c3d588651f62228409794f08137016c02c805d0e6e23c471688a112a2194a042c00700ae0864004800d082a249c46a891301360214097c3171f8a58ca042c05b00ba0214185409b92262354493805b11ee0c64184808591e21eaca7888b480af0024003809b000e016c02e80571176092447c405780120034766805b00ba015c042834111b20c84813408580b601740c340578a2e016c02e8084801b0174097800d00ae01647bb81591d2e002400381f100ba04bc0068009059a23e421b834111b20c8486f443785f6436a166c0070012003402e821f00b619ccae08249a716070c451421f80b6017445d88b911aa021633995c0801b003404241f182ae07c210ec8db0636236204dc8d51226016c02e95e3116900362cf812f00ae0024003805900ba582c006809b0a3e08747b8848b074e3dd4261892e843b055c0ac843703e3016c02e88d512264e2c0e594d312f1003609780570012167cb0581f1086e00320f8c05900ba3dc42d28f6303e21fb47b741f18c960922097c0570012001c330805925de086416693cb043a19ec04c812f09da1364340867f020a582c4a181f10dde087c1248f670b4a3e32124c6c9124e244c18c88f6843f3e7424a8f3283e3001c33d850d25de22f40ab880080af001c02b821d043e02749ad405780b60174816805d00b60024003805900ae24844b98c15119225b471685f10f3a04e42e58a470471015e02d805d2c22001c3d980572055026e02d805d124225cc60a8cd3010f19c4042c5c71285015e2a590148013001c33086a50cfa00248a08085010e4db499c8ef100ae042c1f64057867a015c04f80af2c21021e0428009000e19f4330805b00ba021c04d818785f6409204dc6a502165452043c67d1de1021633e80071de200240428e3726da4ce40bf864b067d0026003867d00b6017c02e80091de240a2004c00700120216352800d8cc2055c0ac876b0d85002633e805f00b201747788f72800f017c02c805d001a19440c3857d1ee60b9c003936d26721f2ca774007813600342be82e700b2017c02e8f73000e3e3caee9686800f017c2be8059001a001c7d18651030e09247d04007801a016402f857d05ce5ae47c7865124923cc40c38fa1092a12347cb8f9f000e130c75f400780b2017c0048007010a021c2cf85bd1ed20b444cc81f081371944006857d05ce017c02c805d1ee6027404d926e8afb061c328800d0afa017402c961124923cb47bb91b5092a3dc22bec1870ca24edca18857d1c0a19ec0c394310ca2003402d80591e923d2c1248f3c8afb19449da42498d9225cc28c8964830f1944006805b00b201741248181030e0b9c79c93b723be14d2124c651001a54b48cf866100be01646d282e7243a1a1c06a801f0cbe14dc02c805f00ba3dcc04e841d083215f412489428c97016402e82fb1ed909265cf81f51ed10036006864b0492143472642498dfa0034325805b00be017438489e1049253b48144709926224d402d805f1b261fcc3918705a6be23f237ec3130bee563c006864b2cfe016c02f86fd122625944ac8d930fe61c8c9af46fd862617dcac7800d0c9659fc37e893500b6017c70a87f30e461c149af88f88e0b016c02f8e150fe61c8c02e87039c5a23f237ec05b00be0174490895b182a33a49dc8e2c801b0564006442f8a2210bc006c00d1c991bbe7b58fa70b4a3e6a33dd3b5279a4872006c64b24aa1a9c21b84ef0442003404e83ee886f192c922805f00ba37a47479321243e3a5a217c05f00b20174217864b25de36647479293243e25ba217c0f7234e10dc260842f0ed65692217c05900ba4d9c0aa8e770a2e19ec217890111f6128437785c312120e1ca9d467b80b6017c02e88bb118222e445b935f0cf61e7cae0870b11aa364c03a88c48df322dc33a95c08def23e446c89132a3a2282377c8fb00b601644a18bef074e3e640ab9036885f016c02e938b0396070c02388b081ef03dc21786e7898202fa2f5c04712a910be07b842f12fa38e441287230bd51b766c987eb1bd517ae9af8910885f011c4bb40f781ee10bc2f589488d6b389c9af45eb926a02fc26184bb0bd21fcc391935f0bd21fbc3a387db120223ec222851928b6355c36e89088bd3017c8b4442f81ee016c02f897112b602fc22384bb041e13743f9872326be305207bc0f712921ad402f805d085e25cc60a896d26be1e7437585eb1c72250c2e18968885f017c02e842f10f6243428185e90ca7172c484442f8d4e194c2e586e709f2140c217888e8dcf) (q (ReplayFast.packedGroup 6 0x171c4ee8ce724ca33e20f8ceb91d0e33e20dad4ab01c24eaa0c3c1fd21d105661c386330d52162a03cccff00f2056406b85cf19f905ee7848fac82b31734653414f9a2a286c61a8d252bea19dc07094090fae352a03cc14f00f205642e08cc50cd605ec54593f710821e3418e8b97055a079c8db82d882f701e42e08cc50cd62c743468a8b1086070c3c192f5180505660a785cd00f301e406b815919ee078418e9253089229144ba8b4e82b359040f08abb178a23cc156884310821e0c3c694d1169617248ee8d4f052e30ba0abc153029101e602380d720da037c023807903c2054e18e81d480f306ec0238c2f142a0abc03c8d1f094612ca03cc0470d4a19942878078829f304c0a781410376007467b414f9826053c35192531d7252cc0dd80df165a5db41078f44829f494c336868d10861e0c97a81bb01be003c596868506765b54428915b221105360c88690829750940bd41398d1a210c3c192f5182504de5ce8174825f038425340f7844e08b4837409b91963c841149072810f169c80c4085838e35da03fc68511a20d7c2f2805f8a6214cc8e6405d9ac22b140f38bce80b7317c28c837a80b354f416340578d0a2ec2006c53b0901000e001800d10861fa2006c8f10e0900262e091e6800700240068003113601fc006800300ae23246d787390fb6252402c88b7112e4dfc4604059801a000c03f8057119236bc39c91cf12925eb42e588ce80af000c0068949008e233c9b388b70b8e226c4a18007af5a071c0f38200800701fc02c805d00be015c042818d115a000c39d8139008e379c4584003913e01fc02d8059000637ac45340039292130403f800300b6016428785610a2e021c454800709fe522a043ce5f00ea03648ca88b4810b015c03f894900b601640428daf029a052c45684ff0a0a03644548e5f114d021639c91cf00ae017c44f8949284e172c458405783860a3402f807f0006016c02c805d046a1dbc3b991cf0dda36bc6f58057058e23ac47180d911c2001a02fc9490b96017c0e581c31161017e006805f03aa2524006800300b20bec96f8f5c80bf172c4a44057855a016402e828d038637d2006c00310fe021402b80f7001a256c48f8daf0e6a4b1c9af8902801b03dc0428949010e017c006892122d21fbc8e7889711b6228cbd685cb1245003600684ff010a2524043805b00be026c22384dd0fde473c44b88eb115a5eb42e58968813713fc02d805f1b5e063439a86ed23b61ebc6ec84da810f021c042805701ee04bc070809b0d6a240a097c94f19d224742f487eb1b5d026e02d805f00b21b72043c0570006016c02f88871106364c3f9872326be21ea042c05700060214043809b110e13f4441409b89fe14144a740879292021427c84b50ac2145c02b8003010e21ec27f8902810f252400180f700b6017c9af86b50f3e03643858f190882137c443891f028e47d409740859292015c001805b00be021c28784b50ac2145c04d87f309b6240c04286b48137021c02b80030e1e1c8c9af805b00b2026c43d408780b6017c04387390e6a473c8ed81371292015c0018887129e03848e1812fa6ce239a043c0570006016c02c8087110e37ac4a740879292000c02d805f26ce021c441887710e2364c3f791cf2f5a04ba043c05b00be021c09bc44709b9021e4a493670fde473c04388a711c65eb42f5408780b601646f5400d80ae000c02d805f00b200344b28895010e1b744ac4087810e00344b98003112a015c4b284ff00b6017c02c844709ba1fcc387809b829e021606c8006801b021c49c8085001a03dc48c84ff129203dc02d809b0e1621ac291954f26ce386410e412f808e2232006c12f0e160032097c0570006026c443400d8f3e003204dc05b00be38ca043c07f01ee015c02d805f00b2021c4b28927031a111c3df408780b6017c0048daf0e6a476c70a8085926a015e04280f711f201fc04389490136015c0428daf031a1ce438786ed239e20143d791c329560d4406c831726da145c871849d1c762402043c09b00ea24e202bc057010e0214489409b810a015c4894087810a01d460a8949010a021c44b88d8810f01fc04280f711f224046d780e10e721f6c70b408580ae000c3518085112a01d4445935f0e46021c441820f0d324d7c3cd87db1292000c02d805d2716127c8de85890b962232043c6b501b2529c4a4408592920214a5486b4810b021c02d8059013601d40428ce88137015c02d8059010a2562043c057010e36bc39a92c726bd021e2638949000603dc02d80590c8621f4281935f0f3e1bb46f5814f29522472042cc8526bd015e004805700b6017403f8daf0e6a4b1c381407f800621fa02bc0f7123223f402d805d1c5a1e7c376879b239e000c43f894900b601646f58057008e04dc0fd40579292000c02b896912aa173c2608e3e80af4a3c45689490006173c2608e3f114d003600180f700b6017443d8e2d10f9002607b8918800f143cae784b71a564b84b4683eb0ac22dec1734003929203dc217809b00060034004800700ae0bec02d805f00b2017475d8f83205e435c0ac93cb22060c6c0f8405780061a040068009000e017c02e88b900ae0c5c17d90d70432413c176834d036a539c875405780b6017c02b82fb205d015e02f805d00ae38d49e590cf051a228202bc05f05f6440a001c8fd0012) (ReplayFast.packedGroup 6 0x31c459b8e11183901f6046808f00ce173402385cb196a131463d801d043643343948a1d166d01be1c7837880cf173403e85cb00b600a42fa80470b822a44a108067033202040dd8d8d13ce0e0431481a70c1e4e1403780c5035603a48668299235e10c418b80d301ee044ca7795211f922944396812129ba2a9c4f1946913510486023872d2a42019427b935681ef4334178810724923f2459785af17ee01945fc899a81d33cdc08c86db01a7003c2c840c58072074a037c06f293a0484336907517fd02062fa85c100522a44a108067033201f42e5805b008e00741808b010102034c1c080c481a73ea43b440c58c523124087811928221642040c65905a6252c07440678052172c03e808100ce43342e085f515222edc00e80471962345459b8aa7018a323c0e18248818b0e9c2528bc88103022c347406788ee4e54352805b0cc6165423885cb008e17045db801d1a2a00a4a1085f5152201f448d82ff2ba20c54778800100ce5274553806f03ce0e9c57790cd21d203dc7c040678b820cb46fe8e9b00ce32a4121407d80b600a42fa80470c3a508442f8d7b24ae120423f853704ee142c2269627065a0c548a6833f26a6246cab6406fadee32bc7a28cb080b717d434180290b9a2a44342800f0cfa193c023942100b6142c1968dfd1d361b5cbd0806785fe3454000806706060e9c0f38ba080cf4004b068bb080b700a42fa86830c9a173454886850cfa0bfc007804704861a0c33e8d150d0a1b4caf78cb100020e9c02d911a805300a41c88393008e1a9433185c10b9616545db801d00ce193c32e844d013a4c444a581b903f24d444a0861d2ba9019e03785c10b9600a42ca8391176e007468a92270bea22041c9807d00ce020474982430bf60f240bb8a00810300a4037859504862bb436a836106be0464aeb4067805216542fa8881071e589c04080671bfa1b4c12140678bea4fcc1ab806681030e3c452850b1f7a242c06994e11e4901be2fa88810052172c1c885c1176e0074331838f008e0e4c03e847d08ea34ec5db9229180e027498886a5054e58a403781130bc200048d7805b1f1100a62fa88810052142c2268e31255e4c1498640298712186c02383890c1a4bac2fa80810a760ce42e691cd0d4a14b42e08663066a00a44408e930bf6172c0628eef022617040cc85f5008e3bbc1aa83011602196408c96dc86ab0f7439681bb2856149c1b883c8818b14ec19a85c10712183402385f50b960f7497586a50a5a198c014819911023a4c9ca8355018a152a0ccc44f0331152e39681cd037650ac29385ae818b1a9429d86630bea0d5419a85c10712183402380810672172c1ee97a311021cb42e6852d005200142fd80c5022a03a458081bb0a4e0f2400089e9094a0dea29dc5cd0712011c2968431235e0a6402a8037039a52da296c3890c9e1b5430e836106be044c70943898bea0e24296452780ca149a1c4c389008e193423f85cd235e01521c4c53b0c9a11fc2408339002e4d440eb85cb008e02742e085590bea20e48d782e506b2165c00e8d150712000229dc5f50a5b17340918c548a4f5484281d07510b64d5a27fc5cd0989027604c809d066e183c91e44f7803a06ec0a0885a89eb269caf68b4289e35a9460844ed8fd2210c3009379186d12c62588ce889c7075406f4159895605642f1423b8d5a0d4c1a7823b02da4b8a26fcc4f0c5618dc95f415d88f61e8c24995268007000c0ae44dd80061bc20f7c00303dd136e00184e289b3000c3fb44b9800651d225bc00324cd12d60018796894f000c8e9449980063b2a245c00309ed11e600184f08893000c38a443d80064c0a21bc0030a4d10be00187568853000c9214415883a1b646dd43eb9a322cdc1048c1c861358bc60a42ed8a5a34da173c1c32bf90b368308850852f15e427742359a3a33c44ae8d06845359ec370937c843f12ec05f414b8be63fba058c21f0162052c42f8c0524ae35ec33e8623016a139a10fc21f02961b14a48822900f208d42f98e8710221c7c2c081d50b8e02c41da89dd284e2e1c52d8249851a0e9c83c42358d8a08a40a580790cfa08d4b82869710f256b410783ff167508d60a58a450452001c57242298b8e02c40a58c83169a04fc55e421d8cee10a210cc5f3283507ee7818fac816302fc058833923be187410e40b1829608a44a08249043254bc33082350d4a0bf431196850cfa52442c081d5017e02c4a2981fa81633a4c058851513ee11e4787423585fa08d41b1424985fa02440459565046b19f41888e930d8a171c1148079029652442c081d5017e0ed4907820f046a203c37991a1022a4df47878a04846b4aac6aa8b4f269a2afa114c67d2419089e05f821d8d2e0d8210cd70911a213d2100c33923b907c60bf818126d905ee29786970ac9052eb3c817b0cc21a941cf82190bee19f426093670b8e1264314860f02961b1403c88ab157e5dac42988290a1e2aaa0bdc21d02f62a7410082fb0297071c0f891d50295087610f821d11d222aca9c8960843f0bec100421daa9619f410e809d012218342df8854843b087434b8200843b02fc25c40c7a342031a10cc6c500f20ed410c8d4d0a5e087210cc3b50432300410ec61b286108662fb867d22b610f4313861b23be3a9409191a104a1084621f8c9b273d0806ad681fb8d8a01e41da8581072a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a64391914f28ca2dda075c1cd00ea00244b581e1152e506407595a103ae073c096811d1f5a5d940e885fb21a6105c31281b907da1b54786965b1f7a2ee4107914e83a300244b581cd039e04740f0848300ca0c5c2ec868a839f14341f185ad0752114cb6941cd8012138a0dccd6116a2358c60a82af22c903ae226820f09a100262e68663039a03ac03280750372083c0e780090b8201f433693570d16210c42487830dd20744af683cf044217c4bd78bbc844313d458d8a432f522b8a0e8c0650cda1a2c42187832e620abc0e894d10be226420e8c06509ea2674bca89a4839f1a8c34f8555139e1aaa0e6c599003906e6285823f005106ae0058066829b19dc4ef403382321b6a005c09d0066003c3f488430f06002c0dd92f5008e05340c886850b2e073c0e885cd0b82198c47f81ab29aa5b6a0d5c7e910821f8c5ff8c131d0255dc60c40338b9617342e08d15035600cc68c80471a0e30742b882af19621c4467e41ab8016011c04e85c10b9606ac60e80470b9602746388d07008e172c04e85b90b96002c0dd92f50f121c34157814d008e51ec2e68785062e4fa428b8553094a32c20d5cd1503764d0c17f8001035606e45d8414d808e02742e581110016166c0dd85cd0b8205341108d152b8e1e0c3d58c1d1a3a341c12181cd18e1090e51996b3193d08860dd948110861e0c97a822107de08d604882988443080c0c884f0829b027400580470b9606ec2e685c10442090c0a68249046a3452124c191290641d20a6cc1d029a21048b98c1f1836515460c42438a560644a41813920ea26e2110c1110016073c2e685c1008e17e412186270f7a215c6a68a6504425874928424396260a6211acd071a3232c45268d1c843727e428f8a0283a74bd427841cd8ce20c1a0dcc1e7055a2a243ac8a74835706ac2ae41b78a664fa20bbd23f04e618a2005c5cd00160c4c2fc81a316c1002e2e5801d008e341c2e5801d0b9a32c42e5801d001605dc0db93e90a2e48fc2fd804728f6170468a809d074e129476c87fb0b72154a0dbc5cb003a347402385cb003a341c2e5801d013a011c2dc8c71147a30720c1c4a5054105de023809d0b96007463885b9008e172c00e831702ee0d4468387a922e6121c68e41778b9600742e68cb10306002c34281770cc606dc0dc847521960f5a0dcc5c10b96007468a96cb074e1b040c185cd0bf205dc03783af001606e40e980630399074e1c9891b2e3d07360308f40837317042e5801d1a2a5b2c1d3818300160cf42e685f902ee01bc1d7801f02620f5c1238f40836f0e4c35285f90cc64e542c38ccb08e606da0c1c5cd0bf205dc2bc8c55052e19640c18115039a468412c418385960b4c360803c82ef002c2e085cb003a34542e6804718f632d42628c8903061a145a481b918aa0a5c32c8577234205dcb4582512de611fc36096cb054a044ca8a80551dce004c79241b98016060c3428c7b2e1a0f5a0c1c09d0306577434741838b9a002c8d081828017172c04e82ff001506ae68a837b03ce2e440c689c0801717e402385c10b9a5e8400e85cb0b82002a0c1c5f9008e17342bc817703060a2462a85c12aaa044406f85cb013a074c10d8317035606e20c1c18304a106ae62a81110b96170402380df1a2a19640d5811302320b4c6cb8a0101c208d210dc64d0cb633620e9c11101be172c2e086771a2906e668e927918e106ae1e58db08307060c31441778c3a47c204ed17102ee06ac04e8185866226c204ec5f905460614314809d193106ae2fc82a3030a18a404e8111061e02440ccccdd27b2005492785a6830b173404e811105460c3c02385f9033215e442b81850122088466e41858b9a0a8c18780470bf210fc8ee80b324e105de0c29463033215e40bb80470b9a060a0ccc09d0222166cb468ed2830b477404e85c102ee1d6c2674177813a0a8c18785f9026a095c08887d5246a4772004c5cd006617e4331830f0d4e1b0c04e82a302ee587430c8199001105de1878dcd0066477482e81768307215c110409d81a602742e5845a813b06142fc80470b9a027418781830b36068a0c1c2a30cc654a42bc8221030506661519189026906163318dcd066e1734a9482a302ee060e8d0961c82ef13bc935889c82db1a241ee868d10821e34421878325ea50bc5b98a6d23c630c20a5d76d00cd048e9e08e1908120c8415687250e3e1bec1a78351284a4704054816f096903de0e582fb112e395410780c481a70c7403e40c58396052a040c16d04c60cbc34d843c80fb172c06985cd019e17348d080f70d0a3bc40238067196a17d409080b500fa165c50e801d166d01f62fa80f702420244091807d008e170434280670d4a198c32f8301018a020458741238b9a01f434280670d4a198c01d895e80fb173434286a50cc6197432d82432c2e03a4306808b00f9048619d8685013e0b945cd8d7a81ef1a142e685c100ce0cec3528663011a0cf49f48533030a06c417a865b01d30a649148c5481a7011c03384fe818b0cec34286a52e5225ac9a882f7036256a44a040818b82019c2fa80470b9a172c5a484c5196a020421f84e70a6610c419e818305fe27a2040c0670b9a011c2e585c10bea023c03e8ecf244606ec65a820f024600e406985fb2b6a336418b80810fd2210c42487830dd251442818633181209acb7b4081954e) (q (ReplayFast.packedGroup 6 0x1ab4209408599620284042837f2dee16043f4884318b61802042ccb101de021465540a1814232ac077ccb10fd2210c3c1801d2d922ffa050ccb10fd2210c2c096f718b618041079717008232b48228bfe810b595c545406b86360ac202cc50500d50036050800d0b02016406b8085041e02fc24e838700c603bc2e383ff145d03be237840714e502162c080d7070e01cc6b78a3326ea2b640428f1a80b301cc2e78d6f001a01cc4e4939b00b1003605080731a7e0bf40068bbd0b8e2acc09b8d38801b01cc69f82fd00c60cd400640a199de03bc354807300c607346b78c9f1466063449587ab0ffa0d4418b84310a2e028487141cd8b02083c03181cd01c2171c2e78a2f0c7218d406b41cd8b02083c2e780d7070e10144c88ac907ea2a1a077c20f039a03bc0e8c1c729f6452a077c0ef055e29ca0e6c7870e3e1b9434c86330b1a071c55240ef89f60b0a039c073041e1fa442187830fb207340e880ef01c21db448340ef80e603ac0e6820f03ae1a7c23180ee83af01cc07581cd0fd2210c10786010bde27fa0e8c1cd0fd2210c0758073041e074453e8a0c839b07340e9c0d3001601f20e6c7e9108603ac039820f039a2e040e8c00900e6018c6748c6500ca05f20e7c2bb143d0736514869f27f218020dcc9cd02864bd20abc7e91086083c30080ef8d52137a075c0d301de002c0754153895e12c2077c073041e03bc19e81fb27d214cca908153182e0abc6758d0b2f2a34320a9c7e91082210c30085ef2d8a33bc60d856b029903be07583130e9a00242fb833b00c603bc1e88091039a0b9418b82890fd2213439281570322054c987816d838e29ea0abc34f18d5054e3f488430f064bd43f4884d0e4a0d3c5f640ef81d60c4c3a685f70676018c352926b01de00646fc934505b632440d681cd08ae07648fd84cc81df17dc189959505c903ae039820f0fd2210c03e8c571606494c54b407381de034c3f4884301d60cecb6a806322b6011c28886a506260f441cf874d0032027c7d280731e5d03ae0a98809008e01d4a0c80eb2a421802075d58328be03ac9554153808e01d4668815329f218020a9d4a31fea2caa096c5750ae61abc21b40ef8012064406f81bb0fd2210c3c181d281d7528c27e949080c7054c09680570d4a19041cf867d0d0a034c03a86831a2a03bc03194eb2bea03aca1d8781295609e20a9c67d0d0a034c3418d1501de018c02b807529d657d456993a3025b19f434280d3176103be023805681d7015c023805700ea19f4342868301d63454afa8bbf1a6a026c55a405780ae03ae34280d38012003a031c56b0ae235da02bc05700c619f43418d150d0a2efc55a81e70cce002c69f8b450ae2530c2e68787197a1d2a031c0570cfa1a0c68a80630d0a199c00585cd01a62a9c1568f0b088603ac5828c4d0f8a530a075c44303ce03ac5938b65074e15c482d88150b5503ae22181e7055a070caa48a5509661e1c3c08f010f1a50240ff91e30ae20a2418b8a331b2a327a069ca6316fa2f94005857115de05343c0954880af015c33e8d0e80af015c33e8aa70cfa1a0c68a809b088633c204dd5270d52104a02bc67d00ad018e33e805f851e0df202dc65d2cd6596cafb403f9196026c8248f78805346840f5961c80371274144811305a6335c0f296aa8013006c04e801b008e006c01f80090052170406985cd2a421cb400e81bb16ea179ca8485032bda50b2014c029003500fe00d80d3003600742cb80090036007402d86630d4a00fca298d8d00bd00fe004801b003a3634188805b0cc61a9435e803f16ba03bc0d6405f8d4a06b4587917e80b7006c023866700ca006c02d820f0012548427b8db28037006c19c91dd0b1d006e2c7812d084203ac0ab805f001205240dd81b9062e006c333868300ca05b416f401b80be04b40dc81490036055c0a986bd00c506e68b081b91b29054e19b83c724d6564489e406380be018c004921d0292006c18896152b32093c0a98a0706bd04b609691dc839b10c420e8480825b017c00d812d012237cca31415384960522031d3450291018618882e92c29006e188806300360044030857b02c104b602f829b227a01cc02f831106c6044c02781492d120592075c1e900bf017c07581e12eca050c0964151948e10d2096c0650d16210c3c181cc81d7054c06f405fa5961214468860b0c261a0c06f858f24d60c3c2fb82a328c65d4c2df4009801203ac0a8812d1b9a017c36981db01bd017e032812d001219b46e6807500be291c16f405f80124d440f0815100ea51cc075800926a20784336868b10961c340968fa900be145c2a884210c522a5c2f68db2825b05440758517001201d410780df037604b418e81e10cda4f9c16f868b1096477438686d92979073697a929916ed054607585330a620024b2081510372075c02f41b9859a0a6a0a8c0eb0012143418885311b2a0d8c77e913d0b1e044c1d0412d8012163a075c96b03c2002403a80eb023a4ca40e7820f01be06eca3f8bdb137621d45dc877f02a103ae075800912d6078454b8075025a19043338065039a037ca3981bb037236ca0e6c50d2a5104b6075896b03c2002403a843108fe0c5c096860d110a143418b81e1001244f403983a101b213545bb866f055a1a3442187832e260b12096c0df28e604b40dd81b9a8fe1dfc5ed412d952e) (ReplayFast.packedGroup 6 0xbf407f8bb5016233fc34e85c71a4210b459d830f01862aaa07fc0e5016233fc10f820f0b9e021405f849d070e03c478d8c5d038e0ab452d40f18ec2171c50b40e5843e083c2e7808514262f0c0da8ce8815b172c5e240a78b962852052cb2d001633da036cd112556346a029c6df0d8e1124253804b05ad0146054816f085101161fb836907d1006e1ca84e921e1006600d805300da01140898dc1010a014424e8019052604348d08027015a393c6c880a71bc236e471280a50a8212840a294e2815b1aec036811300321adc8d086b902ca370412d86630cc2037c569406d810a01440368ebd015a3ad41dc92251d6502b60368d851d7901b6042805107760ef475a81d71d65014e00c86b72d2d014602280b707be069400c86b90cc61aec35b91a100aa096c01b8053023201b47308dab00a23902029c6b700321aec12d86b90cc6394c2ab8d9d1c5e01460b29642808b006c00c86b70c51006e0838045021a046400d83d51dca01446ff84951dfd01460838119021a006c02283d51c063b9200dc1070d6e1aec00d866303aa00e45e981130032169c08680af20c2084c02286410c92211c17a80f0803701141f0804507aa014400d80531126036402281070032198c35d86610d6e39841ef83d51dc62b4c12d8253015e043413f8e411bfe05ac24a8eff108e07942db968280a3011408386b9021a0144abd80fe80a7041c029806d823202b2029c045020e0f7c089806d01fe36e2022c0190d761adc6e0851d2342041c0898119010a006c35c86bb0cc219940b2804500a603947128d911cc2051470340e58036198c3308ad280a700646dc8dbf045a06ba022c0850cc219945a289830942374200dc045083a199403980190d76014c072801b2cbd014e02281cd01b2076c078810700a6043420e86410c92211c17a82130506027c0c08c9d01bd03c60298107021a046400c86bb0cc25aecb2680f083b7021425481070032198c33081191d4e17448d08dc10b3e16dc6d58e6103da39ea0e6c1070d7219940e680850232044c6e881530c36159a0e7c26124b507361f081070226374402285170cca01cc2fd86b925420f7c2b38240808b041c0e680450232076a056c1131ba1011602286b90d7603640b291a1020e04641da80450276073400c83df039e077c7538e411dfe3bd4056816f07f64cdc0c988630e91011602283df020e04640838045039a199403985fb0032073c0ed81df1d4e390477f8ef5015a0fec99b8ce901c2222451280810ea9077e33284650a9233a20edc1130cca01cc33186611ba2335c0ef91d90481073e33281cf0a92128c67441cf87b63b6a022c1cd0cca01cc0838663010a054c0ed81191dfe3bd40e793371db633a45cc80451ba2038410d41cf8cca054c3318ef5266e33a41c381ce83b702dc208843e839b041c35c81190ac1041e0e681db07b63acc1f08ec107aa3ad41ef8ebd0d721aec33286b71c5e153c67484650aae041c2478dec83b7186c0ed8c391d69076e75e80852cda0edc75941d78cc619943d841cd8c361ae40e683e103ae3ad42da88350ac5075e0e683e1010a3af43318665076e3cac75941cd8d72159a08bc3bd0109029eb258e6080db1ae46c5401b8d76198477b80df1295006600c806d0036021433186610cca2cac59b8b3107e62cd2036c6630446075403682230036021435c86630d761984332862715da46846d08da7170a0ef406f88671b5501b631380690446029c08b806d1d79029e111801b0d72198c33086650ace083c65a8d831cc208cc9ab8ad280db029c00d86610c3a088c0348665098a150408b81d71ca63b1401583fd08561f34380861f00d9045e00d86610cca1ae433186bb022e05941ca80df15a62e1472c401b83b6073417b801b0d760d745928e2310ba07a40a481db039a0bdc00c81d683d3010c11e41db8036076c2e481f88037073435c866307be0f846c5801903aa07a40fd8663039a00640ea861d0d720f7c6c583e107aa19043308359021a006c240805105c203fc56992691c8107ee331866503ae3b040f093e683d30bdcb16401b839a0d640868aed07be0f84089801b03cb37fc7208ef51cf63b447718dd105a202ac13683f909b9006e14486610cca191c7d580ff0036079461e41dfa7ce3f9a0edc29f039b073413a80192851073600c94290c82192413b801919b207320ebc6630cc2075413441cd996e198417f86630cca07547298ad303120bcc039958105c20c84757415d852636da07dc1152342099a050c3210f1e1eac43291c101f60d3c70c93c104de02a429284d8810b02842e380848247180434c886502450286656808519be028454596f70b02316c8a540c38b3e030a09bc1c702b9035e30088650f1e19c42b591811c52124c70c40a1814232cc04285cb01ad03be2b58327056619c40f385db0ea61e3c3c9905b0dd212442d540a18d5a021405085cb1956104c54540a181421ab404285cb195603bc09b8b6d15164fc440391730dc607349b3971a839b021427c86ad1c9a1a9c6058c030992507209bc0850b9632ac1578a8b0d5a4fc40e3927e81df02142e58cab0d5a2bd41578a8b18f249fc9f840a1814202142e58cab15164d34408871f044655240ea8b6d0d0203bc5f5920d01ed03be9a688110e3e534415580850816103418b81df1b3d0286545808519be))) (q (ReplayFast.packedGroup 6 0x4c6a0bdc17b035a07820eeca5103c106b627981ad211e0ee484941ad87760ef4846407180e205ee26080750cfa1a9401c81a50ace143c0d6926281e72a3407990bf0772430a079c3bb077a42f2038c0f3054a03cc33e84c1232e189c0bd85cf22b601c46fc40f38cfa03cc12881df03ba07940f4c4c10ac1079603a852f05d9077607981df098258fa079c1dd03c103be00a8013002e03bc15e845701e507862e7808483bf1af490c41db840e159a0a5c89718c9042e0a58d128033006408541d7803255420e6c01911bd06d600c91a28363006430b41ad803206b20d5c019188d065600c81b083030064865414f80323c420a3c0191991050e00c8c90828300641cf413d8032218209cc0192d0904de00c8c7e825f006499d412b80324d52092c0191025048e00c91ac820f00648c640ff80321b0a079c0190cbd03c61578c5081df005400b857e81d704ac18440d7946a0894ad540b1913210da052c40909b101e60548428801f003c0528c66801f003c03c838b01d6083c00780d7010a33d467385cb19ee02c41c38cff0ec204e2075c00f2a8601e2072c2f9017e0c44bc7923106b9035e2e7800e814b029400780b119fe035c072869d026e2a72072c139001d036e34e80fe81af003c0528ba726ce225c107810712ea3524052800f016233fc5d39367112e083c2e780850b8e339cab7876119f1030e15683210f0902b618d8402814b33dc2e5800f80f233f40078cff01d6052cbb680a50fd2211407995330bba0554b1840a5801e33f403c8cff01d65db49298b2c801f33f4061800f19fa029406d80ad0fd2210c40480d72555036e36280791a26029405680db041233f406193bd1901036e67e80ad014a17c436284ed00f20c8c0238155294502960528c13015a17bc67e80790d8a030c27680db159a0554a4940db99fa1b1427684f900f22cb418987e9108623c43c1806a815b02b406d80c319fa03948508b0c81cb33f405680db0cd2039446184db15f5039667e9253015b1b1405680db19fa1fa4421878301862d2c6408c2f2a924bd415780ba81b7304c67e87e9109a1c94420917310921ba442188f10f060b243348079027603940ca8a352b2e4a7c054816f0512099420480db040a5b2465d40e58186319a06dc31b2b560c2c31d82b7056a049439987310d8e10bc21e8607009a16aa06bc1c51539030e06b8cfd01860784211807881af33f431680c399fa002467b80ad9a2601e2053c78122e64b2470c407981b6011c06180d71aa62aec9b384c1015a171c1568d4f03ce19e40538cff00f219f45ce915b076a0ec41d395331aa243142b885ab102a206c99686fb05b9029e06d80470186035c6a99367015a13042e38d4f0cf22aec0f382ad142a039405380ef064204cc2879185028e299a06bc0db01ca029c06180f115824d9c0588a5b0b8e33fc1b28abd2ed6035a078c0a70186071c07881231a2a104c2b58bcb025e01e434e902127b5048e091812f0b920212097c0f10186258c05380db025e5d046af9021229504be0618a1b13b212fc692412381e2030c5e597ad239e030c053812329d61772091c0c3204103c607280a701b64d9c05885c719fe1a740788bc7142e5cd409140f1816233fc34e80db26ce029c2099751229503be50a8bc51a3e353c07081e70265029e06180a7025e321c5f880f1014e036c0618c8726ce2e1c0588cff0b8e29fc0778c82825f04bc0618cfc825f172c09781398b8e33e2097c139153a036c9b386a9027a04bc50a8137136d04f63548b73026e30ba09cccff016233da097c0db26ce2e9c338831b055e3ecc0f38133027a461208dc3870109030e4fb80c301be06ec0978ce68187036c06187e91086037c0dd878310123d5c16080d90c76161469540bb909a1c9442188f12bf228d405d95aa81871fa4421878301b6037c0dd92f5018503c62e58c8081b7036c07885cb19ed03c607280db016233fc07888970b8e173c1078085020e046c5028ce9031a28f4610411b81b602c467f8387080e284c3b08a16820f172c1e040f181b602c467f869d01ca041c3c387810e3e1e0c37291730f1a1eac08d8699061a11741568e192382086c0f380f10b8e351a08dc1070f061eac3c0878d22e6036c0588cff0d3a03942f785f3174e0ab419086751c324f0471491c106a20d3cb02840902f209bc0548053085204dc3034107974e036c0588cff01ca5eb44c48ab90a3e57c207fc0d7024503c60588cff28da296c2e393f1178d036e06d80e5814e319a06dccf519fa036c4fb8cfb0b021fa442185ff0149036e3f4884301b6272ca908c33084a30ba06dc0db0376050467e40db81be036ca4b80e52316354c2f78d5a81b7037c06d80e59436170468a80e519fe356c2b881ab029d03960c68a3c8187011c61740a7814e33f40048cff0cd2050c09c40a781ca087c10785cf010a030c05f849d05f2041c0538581016233fc6ae85350b8e0314078851f1556348459d81c7074e421c88d82db023503c605f849d043e173c04280a7016233fc0728107041e0e1c078846f080e29b2053c0bf093a039410f85cf010a041c07f81812a7e038405341818b9630ba083ca1319d230542e596a91a8903969b380c381ca030c67e40e581be06eca3f8ba6818702fc26085cb01ca030c07f8bc5286a285207fc21f0b96347a061c21f041e) (q (ReplayFast.packedGroup 6 0x274159830f054617dc66e8205198608f4004423fa2e210cc21d87a523b9017e18b800f041e5984110805f2cee058211ec541047e027411e869f056e18fc6e6870b001e132c0a942b7847e08c402f96ec835706340d540098012591a15ac0091a590ace0048d0e83bb00240ee41438012050a078c00901e10ac60048488854300241f5429f8012579a14dc00919a90a5e004899e851f00242dc428b80122862141c00906f509fe004898284f3002468a427580122b4a126c009049909ce0048cce84e300244d7426d80124082135c0091e7d09a60048b8484cf00247854263801253aa12dc0092909095e0048d7084a70024a8b424f80125b32125c0092abd092600496ca848b0024aba424380125372120c00928f508fe0049478847b00249fd42338012252a118c00919e108be0048bb0845b002459b4225801231c2110c0091a0d084e00489928407002450041ff8012288a0e9c009135107060048aca8373002456e419780122d120c8c00916a905f60048b1682c700245b44161801234720adc00918a1055e0048d7282ab00246a14153801230720a4c0091609051e0048c2881cf002457740df80122742069c00914e903260048a368177002455340a58012293a043c009156902060048a0e80ef002470d407380123462019c213006501b6226800e80d70edc840406581520994052404581520202020d1a103d6021a00ec0e701c24c6a004c065003a01b4020800b001253fca0080e122cd0026020800b003a1fa4004806d2a12173404285e700d6537c3568045001d0196004920900810076344800900da010403b801d00ca1fa442187830d1213b4300937906d601ca032c10b041d00760368041003a06ec0ab84df00ca1cb2039c6370d3e53445b3406d808e0102035c041003a06ec032c59b0405011642091731086328403281fe808300240398041008a037a032c52309ae1754a6740458376002490a806d108501060208c1700ca0114020800900ca02ec03b80c906261fa442188f10f06144403540c98082003c3f4884122e6210c3c180d31746032205dc04100ee002403286a7028202ec18880d30276305c3f4884d0e4a21048b988430f06150402080c9146a565cafc929f0da20a2c148840902de233426c40d39af22d7c622815b192d03260209549162102ee03287e9108623c43c185110012010405d8c1700d734440358c6a81771a9c0a0858e80e70104688406580ca0c4c00480410fd2210c3c188f10176359c60a8435037601cc0a484f900d6322a05dc7e91086002405d81bb00db202403640bb80ca00240208149182e010463580411a221fa442188f10f060c4c18d939d001e14340354073801201046b386691642058c920406d808201b4ace8c1680cb163c3f488430f06054442091730012010459094190c02344460b854318d5002603987e910861e0c00481d300ca5db40a8807302aa01960e980d300e601940e080de80cb1184004c1d300e602ec03280d300120104bb680c918d5027e66081b7013d032602087e910861e0c342817d037102ee05d80770fd2210c3c18041182e552459840bb80ce01ca03bc04115421fa44218783068629a2022c1e50b1d010605d8077008a12b406483130bee01040308c7318da48544209173028e39ac634851f0d9631ba0a3c6a718de003c29186ca80c30184b3f40c981be06ec3f4884310124aac2078c1a817701dc02284ad00125db42078bec80ef01dc05d834b008a12b4bb6866d01be06440dd8fbf183501de05d8077183d02ee03b840f017619b47768aa8817712b4bb6804480ef48544209173108620240228077017617bc2b6898125560e0c0dd80df008203249c094c91829032633493fe817734147d88c1a80ef1b14112921510861e0c4048045095a17bc4c092ab070606ec06f83130bee051c0a08041001e1954b0d882101b24c1c60c404598fa01143f48843101206ec955878325ea306a022c2210fd2210c3ec8073008a0214064800f077e319403b815319d233ccb5e8c1080ef08843f488430fb2011404280c9001e0efc6328073095a037c18988f10f0601dc679806b1821011606f906d019201cc1da87e910861e0c2c0800f02c217bc0228aa9251e307a022c7e904422134392884b0e1a210c05d8c1114d230545f696ab12a610040cb8044817708843f488430f064bd4b1b82af017629ea112cc1b1a3658dc55240c9895a037c18980c884430e5c25642098652003a103d329001d07fe42087e322e6210c65094cf0a4607fc138920a83ff111cb4892030c62135a022c045181d07ee1648dc92eb90586039800f09da528c27e96571535057e2e58d6080c30c4435886a50d66018415182530c8a0d7c1b18d8f0bbd0186359831102c21acc353831106be018412283630d62044c0af9255013a32e20b0c24b07b205820f6c4bd017d079604e906d2342340a0f0c4a1010906ae0d58ed72949077609d814283571ab411893a70e721bb48e787af058e08bc1a9417b81c213520a1d6cb019317dc0a140718982173c03880c900e2143ca024107a11a08b47c940718cfa1a9403883d526ce2d2430881aa80e3465c05f80710d4a05ec1ef82930226468400981dd0212186c3109431062a041a0eec67d07e105ee2b385110aca01d40bd8071219a465c08996c303b905ee038817b0b96) (ReplayFast.packedGroup 6 0x25e031801f0d4a06c42d88314803f018c03e84f9012e173c039801f0565025e35e806306761a1402f809f247e4d4423f833d012e242c05c808b023e02d431440b980be0aa4add409780be14dc8d780970241027e30e861b00c61a1405c809d00fa174434b8ef100be027c08780b3067a1b6406584e50279027e04e806300fa027c2e840cb83aa4b7c07d803f13424c6cb7540b9813a018c03e868524021742059c33b013a1a9434b8946813f017c44b851480c7018c342801880c7018c00c4075937626340f38a2680c7018c059800b00ea0aca031c0b30d3e0cec005809d00be1a942e78085112e0bec8cb849d00c6003c7498195021e03ec17889fd13f227ec4fa82ab0a3237c2031c5cf019e171404f890b017202dc04f808d00c6002c17d9197067617dc04e86a502ee043c4a386d924a20fb401182db23e102e644b800b0d821d342e785f700be145403180c68167002c02f8073001b02cc44b800c816701cc6218d631452225c66d8d3280af01cc159822d00ae054a04fc68512160cec04f4095982a291c8c54093982a291c3b14063854a1a144858cc1036e37e202dc3d31069013e2e78802803f09d49ee4019803e19f402f804f00321a9404e85cb00b603bc5eb85cf00a9016e00f95ad003e12ec00f867d0032017c02d954b03e24db48d7809d0b9e27742e5922900c5016e00f80cb009e30ec2e7801900b61144a7792290cfa02742e789dd0b96018ea62808500be0e042e281130532015454782d5035a005435e86c106e64c6a02dc0cb00b6044c169405b803e013c61d85cf2451013e00f80bf0976007c05f804f00b60464b78405b8032007c33e8e930166172c02780bf013a017c3528697128a5b3c07a861b23420e54042820f022a05d2027c01f0166006402f86a5054e188c30e91df067204e428a91a100aa00dc0b84019803e173c00f801900b6172c04e805f010a277404981d5009e02342dd81f10a6635341ca83a9035a468402a80370a1a048a027c01f0cfa024c05f8103042a02744ee805b00c6172c04a91df0c36033c6f9861d03aa021435291a1009e04340eb815d035a03cc179818905a20c640948af6812b007c33e8093017e095402d85cb03aa040c04e801913ba0214031890b00be025461d821109ce1af435f80b9089a03546a08395035a468401b929b02470dbc98d40b9865a04f47a191a100aa00dc9c34093803e19f402d890b012602e48ef8095024647347564123803e1a5c05c91df0cfa017c065812318762514b67412380be027400f867d0032172c1ca820f00b607545ce80b923be0254a18809313ba0214031890b0422139c35e86bf024603546a091a1006e4a6c0ba4123865a219c09e40cb8976007a05cc05b003e172c04e81d500c6187434b8b9d2342000401f8a4108722cca049c09d003e19f400c89dd010a016c031890b0b96017c049808d0b7607c42998d4d1f8e083c1ca820b0752143408181d52546350401b8174803319f43528019084d016e02d80b38b9e007a02dc05b00be17dc031801f0cfa242c10880b910ae02ccb0e81230c36215202dc05b003e19f404e86a5026a173c07a80ca80b7007c33e85cb013a5db4226850b0b7604f4af083e300b63ef207ac1b524b1032e00f85cb0bee018c33e86a501ea418416d93452342109c14c8041005204ac065808d0626035456d41358bee007ca318629053a2152065c01f0b964d1416d9061072a017c1078085013a17dc33e86a5008204ac18980cb02e903d603191a1026a007c128829d0c3a2152031c01f0cfa242c2e5809d00be1a940c08ef1059e5c3422a8453089a17dc29c80150352085c107806323be4db429984e101aa0f4440080f5048e0e7430d85cf010a05d6547806793ea261c4fd89b3045227f2031c01f0cfa060402f8ef12e1a085cb3c8855082a3a5461d85f708a6109c1d486c10a1a18740cc405783964bd43c387810dd64b1c157822a803f027413c80bb02a608bc00f817505fe001411694c30f0e1e04372878d269a515c159831700ce01cc031921b0789007e11781530176027413c805f269257bc0fc81f70502007c0118481090601cca728057114a0474b0982e71f665db46ca8b0881cf070c0ba80e682f7017c352820f2cfe0902083c10721e9047e42b95c8813b17042e3807f856601cc03ac0bb2d5e054a030c4fd11e9017e03a800f00e20184223805f045a08cc02382b300e615b4350954d2e8208ba030c07100ea091403180470566017c11680730ada17bc0a982a1055e3d4a02fc075001e01c402f84470a2e1a940a08203008e0acc03985ef282e054a02fc6a5028201d40388203001e017c18b8153023e05ec192823080bf01c47d682790d4a050403a826d008e0acc03985ef001e4fa41178447125900160028021861e0a8c04e85f723ba008407f91a124e5008618780c6800b0014039400981c2080a002c0050bee0a8cb4a9463086610ec004807f0842008403081dd00be365203fc30f22e2080489e923d00fe1202010c2a3061e17dc00294630876337410296950482172404e82b31d3209e42fe82572d5e06e2004d171030900168ee828522e2001404680911c8d00162e4823f23ba00145b582a32e060bdc18b809d056617ec18785f704f24f2440a89c710d245c43d2860d004216a4141800903ba003cb6381608013)))) (q (q (ReplayFast.packedGroup 6 0xe3407986e7008e0014159827504fe07542f9839504d2164c83f881105ee1c7ca12829a81ef0a5c10940f5832e070c04340f381b22f340f290cc81df006c96740ed838e0aca036c06d01260f9206ac5230a32055a068c22d02c21a7406240cf8a3e028c8714085876e0212065c3bb010902e61dc808481670e9c04240a3894a0212050c4c72439003e1f1800e812f143400740938a16003a03ec509001d01d6353800e809f172c027406b8cf2478a033c5cb02150186006811080bf14040f74057801a0d12020c047001a056c2e0829f04ae4ccc14540279bba02ea00fc8050e4a298405d401b849e09b449e824080270c843d580a106a100460e9818d02f9001e05b8421001a489400c80130b8e16cc30d862707be0a4c0d28085234200540088017006e006c05f80071a565314b6e843f19363534068820d1b4629444d68c2a800f108491280190026171c2d9861b0c4e0f7c0d28293002a006c05f81f7004e468404285cb0082001c00f96bf021a015c83d8ff9208e43e48548f7d1ff6067417980a3074a0e8c0f1816b01f212da02bc0bf00ae017c14691b9070e324a02fcb59292a0e1c848405798ca0a345a0401f810a172c250801f18c9001e05f83a700ae30b42508c65051a001a02bc3a7214e2ba483c400795c6001c59f4041810a01041d380570942290c274810680af425486290f9039e3e62020cacf14962ac41c384a12371007e5a08d31038a0a344879076803707dc8d08085093a1a5c08784bb0982006c000801f2dc60e9c0c3401f841e172c006801f17b2057c6988d750306067c18b83611925007e107801f168234f45dd8ce9038a59940c1401fa6fa0e1c1e1401b83ee02142e5800d00362b5c5678ab116162b1a00dc0852dc60e9c8748f81223a099492d4013844600642e5800d0b8e186c31383df052606948d08021002a00440098027006e077caaa97911c9a007c2a692250b6600d41a091a1010a006c1078d4d02623ba40334035810a06845b892f30365006e8d0801b0a82468483e810d0ac2584c0b98ee9006a3d9c41d9040806b021403a803514b2001c4874035a11607f4878401b89d2006c899908b217644b43048f8a803f0a4c00983df09821a5c25d85b3244a000401a80fb2c26007a01ac341010a26b42258074803f0d046a6813101f6086c4d6910680331a042e3862707be0a4c00c81a52342005417d82512aaa085408784ef2c65006601b80350b96075434082c9001a171c30d862707be16cc44b936705f6083c10a810f00320264532804105c2007c7e882eb06c23b840c4803f23a20c6c7bf401f801a0b840878099010a00dc01a8013002a07542108317191209f4178803f0556007c084811d0306024a020d0811fe21254843401f826203ec4d5801f2636269c18f89a280330bec3408215021e12749b38897041e021401a8013002200540ea81f52c660bc49a092912b9204bc01f801913b61914777813106ea03ec0079005133a269c03089a2803300dc01a817f1b1203ec98d899728fa462a006c00d003201f42e59418801b01f4020952f0122173c006805501da1332020c07d0d4a00347268313003217b42e785cb0082468406382590c3a0a948ef8c632861006600c833b00fa173c33e800d013a1a9402b85f706265db4ac782fb232e065408780b30202468408a960280af01ac03e85cb00ae225c675405780fa015c351805f012e452c44b820e812f01f42e581d500d6025c44b8a42812f01f402f80f680af01ac03e85cb013a017c04b8897041e308c6128af914d6015c9a64097801a5db4608406b80fa173c04285cb00be116410780b900d6056460b406b80fa017c04e806b001a1a9404b85f70626563c22c820f067619f469482fb062e06542b4954a8173017c03e85cb0b9e003404b85f70626563c0078459010a07242508f5e812f017c22c820f00fa173c04285cb013a02540ac84ab012e02e457f81c314dd02e616486a31f863c1c2ee87e501c603743ed80cb14922d6446681bd0171032e06e80e3037e070c56788af017319dc22183a72406126c8df80fd070a46a4245409780fa173c042805f0b961164107809502b2075404e80852316310417d89dd1db901f600c809700fa0acc04e82790496027e0a984670459025e006976d0462003409d814304c6002c159809d04f2054c2b5817b00ee0534594406b80d608940069641003101ae0358097050e006204bc00d00d65db435285cf010a018c3678c651c9a13e48df87e10e3e2fb40b692f480d7173c2e5805f00321df40358097062e0624a24809f1d0e204438f81510312512474388110e3e203c3798085058218f4a2d814a813f2fd45888c95055e20aa04bc0190efa01ac2e5923f0bf6025c5fa8b1115060f1464a40978032172c3be818900d6512474388110e3e48fc2fd85cf010a4bd410e8af280d702746364063844a172c635405790221c7c0e8401f934a289ca9b8a2e801b0064031809d00fa025c006861d003e0cd411385d0803f007c352800d0362018c18a400d80c601f4342805f00ae0034352805f013a1a14031807d012e48fc00f9351062a015ca0c8125062e1a7c04f81d5010a1a1444b82fb072a420c5a4806b20fd027e52381890f4e4c6a04bc06300fa027402f85cf04f201cc1598275012e48fc9a893dd062e09ac12d840b04e1) (q (ReplayFast.packedGroup 6 0x4554042915c804f001428788970126001405f800d0b8e172c00f8029004e2f3c56296d108f6359a013c6a1088e009a014c11f1ada2b1c23d8bd0804f2ea4a938a9e803f1a846458a81171227bc646401b8036001400f80930a1e00346518513017e225c35e85c70b962a440ea8519021a001484b909f0196001c84e401f800a024c287800d1946225c35e85c70b965e8402e81d5148e5b44834401b801a001444b80930a26143c05f801b0be6390c1718b151b5a266c28d80a31cf9006e00285810a2602fc44b80930d42143c27c810d1fdd002e16582d324be003c00580090f761b0435e862706ed002e00282cb1cd2006c00585cf000a0854340867f0126465c65181bb017e0a640148091068e08141d880eb000a465c05f827b0342028c88c400b800a006c16982cb0d661a5400581368037004416586c10d7a003c00d864d1632464c063401b85a60b2c007925f0d821af435981cd007900462e78004801f00ec01b82d28013172c002c005001601fa002c005044a01fc023800d02c208b4004800f000a08841478203003e033a007c5cd00fd0026083807e800b00340078009000a006c13a80730566009c00892ab10221c4c150823900d2107a00dc01b000a003c06882b2801f17040074027800a003c2e0824a80230014116400f800a003400780591e6e00442e685f500863634700802701d207acaed40418c2a18a2013c00d001e011c00480590022173403380bb0bea488c1d782791a9a2994733820701aa01040134059801e00242e685f500de0ebc13c80bb00b202cc13982f721010166004800f0b9a011c2fa97a100de0ebc13c805901ce02cc840405982260042013c0d519460162008c009001e17d42e6801100de0ebc013806d023209e405982732101009e004800d001e011c65180d50b9a17d4008806f075e09e405d802705ee016613c97a1045e02cc29f404185ee009e059911a8023003c0dd80610036090c8c58040801f001413c824b0566001404f4009801a0044129800f041e0024002807705ee08b4013822e80230044007800500b243345e6405982260022008c047001e001413a80f3001a094c03b80ee8013017c02c80110376002202fc011001e001403081d480b3004400780050656083a008c011041e01640078005001a01dc02f81c301ea058c0c8869d010209fca89812a8103003c002808080bf021c72a8011041e01dc02f92ce810f0044107800f001a01dc188918b02b6259c60a405f841e01dc8c58108802308c402c8073001a011c076800f01e60b1c3c082b30ada058400882af02a501660078005001a06e434e807700b2011c079827501de001405296f10512034c11b807280b3021c221800f001a06e434e8077041e07047d58e0912ce0c4407b40118d3a110c339859c801f0894007805f00b2004403b820f0d462ca49638fc30f560abc006918b012a055406b8196812b083c03b918b0d4618fc3798b29258e3f0c3d582af001a46f424f82b101ae055a02fc225001e083c006807704a6017c0a34059844a003c107807704620164006825300bf1804432815b00be305202cc077044a003c107800d04a617dc15780590626231c201824d001603b202cc23102620892007c231002201dc007871f02a6011c15986a30d32006c27e8075028208b461f8072801f011c159800d00b24a3c0dc8225008e0acc02c928f0d4615040088077063602b400d8601165218fc34c87ab258e1bcc42c811d001e03840908094801f11b41f384410c5e01f4aa3800e815b011c159928f0d46150409d92f50396025434c84fd00ea05041164095855e1c9439195f9146a2164ad580a902d2097c14a877b03250166112804705660044006807702b6016405681490396025416088111cb902b6023869d0566050403980750ada13f409787c0812b1c4c392804702761a7415985410396507c22f80e304760a340694059802201dc02c80de80230894118800d002201dc04a85f706260304107825302c202b40a940c1808e0acc836811a812b004403b80c100c20acc08d906d00ee083c04a40c1801a094c280860110ca0204463805f01e1020603082748023003403b801b010208c408180c1002203e406492cf0356070c10940c98d3a18dc0dc80c9093e288207cc01b001a01dc07c869d0c0221940914011801a058c13f80112515048600680c901be048415780d68247006c09180c900bf527c02f41038102011c13a801b0013002403b8267259d030600681570d3a07fc0c8801b00ee0ad428396f501820aca040c01b001a01dc129810302aa051c093808082070034129801b00ee040c2ee87db0262042470b413180ee006c783800d04a617dc00d80770269040e00682530bee006c03b8131020604d607c80e1063609242014131801a094c00d8077021230542ee8047239e0acc163812f838e034a095c00d00be058a094c1e70d9901de03b824b00c201dc1258047044208c4004953f02a501de0058076824b11ac80984ea824703840d54121a5ea042416340ff8622025c07f411f8a465c3a004c009046103e607c815482230ab433a9184821b062452382e105e609744c2410b9af22d6c6218c950b062b42084c0df01c2051a083c00d1a25040e00d8f0681f3038406440f381f207b41c6823101c203cc07c81ed040503f623c86fe81f3) (ReplayFast.packedGroup 6 0x3cdc9118d8d007200640124045a10a032c08b9081244e41fa018c5170a4600c2014c011013a010c015804f00520112027c00900c2013c0034061853200e400c81d8809f010c8d081df0acd008e008804f004601a40468044809f008c02786270055013e04e80230053045c06580b524560154538910a8047008c0468068804700240528023155235d4034809317c654e46be4023814a2aa40118029011e00440348093060900a601481f90077024c0344029814a2aa4011c00103ce029455480090022010c034800701262f7403080b3027e2bc42fb862918721594050855a800f029400180430056003c3479163007601a43278009072a200cb07800700162bf4104400f8196045c0348093014a442c007875b0045001e0528ca30006010c01580cb00d2024c04e80090d1e020c91a911b0ab6151c0034003813a0294004801100d2024c02290ef0052186c61c8f27005644641fc804d010a443c347803b003248d40ec9053220a5afc00140458022189c01580b5245601548878017010a2d1a014d129002202948d080430c5217dc1ad92dd005100d687f90e7069a412a011c0cb2216106c20c911116c6151c68440198046024405b80b5015e0034004809d075a031491a8035022601141cd8018808b00d4089800b009e0b5201ac00900d2193c01a800b10060b2a01ac09d012202dc062800d246a008c1d68009073600d405c4019817202ec00c81e1228e3f8c8a290f720be3e5402683f9028a011205cc0b9226e44fc04291308173033489a80b9225d033608b80cb22590316049809500d102fe06680c51765007e0108a0a803302ec08d80be800f001c00f400580320012031c00700c5013e0278004806b001c01a40cf800e042a066c00703f503260038b7e818f251c00240c5800e3722060ce4d0009015e0038056817f001c0d940bd800e062205dc00716e102b6b198004814b465c00240a3800e5772050c0070fbd027e00391fe812b0bec00240938d020012046c67f000902260038c94810f001c5c14081800e2a0a03fc00718c901f600389d680ef001c6364073800e0d02038c007150d01be0038a8480d71a5c0024069842a0012033c007161101860038b9280bb001c64b405b89860012023c021141100f601089b4806301f42af402b800a173c0158235000a172c002803d0002012c01580470976392c16d81d5221a0eac111911706ce043c08a91a10072400c7eb8f8520a2076405e803117be066c07e403d800a00ac2e3835b034d00ae00285cb210600ac01e4059801a2aa201ec005008e12ec234803c8057420c0238223005643b48d08f8522920944087811520063f5c8288bfd1ef60b2438381f30dea00041308088805700ac8d08f84805700141119083008e00ac2e382a5053a043c08a922b00aa400c7eb9051221a005400b80bd17be07d41d786ff0002445c1b38498808f00142e38047001e0ebc0488fba808f445c0029121017244348cb85cb042a583c3478681011a02440ed853d020a448c2469002806f12ec002402789820012010c021004e00dc0038ce90d8a31940c6820f0022028c5b88e7e806f0034002800718ca009c674818d00422f041568ab70b9633ac0e38b710f09009e0028071004e2adc0028007004201c40138b71000a01c45e0803700d6171c69e4037800a1e3c3c197ad0b9633aa013c027006e0074003800518ca11ec291807d0a2e07a201bc0271536001c0028c6508f65eb4291807d0982029a013cba50043001c0028c650042003455b936719d2063451e8a6a80430014010936719d1008600380050022028c63285cb0b8e008487187fd0ffe1e0c3a380a319d6071c94782c1184a02cc9544021801a147c679401d800a172c5574007800a0bf40028007004e1b9c10780bf093a007402c8ce90886049200ec0050b960014023800d000e253401386e7041e173c04e8037017e12740108443003a1f5c3f1805d0ce6147c02d8497018a02cc567405d932a4bfc53b405b800a1f8c8b98007013a02fc24e92850ce6147ca208a3b14961684a044021800a0274003800d129a009c373820f0041011e0028037000e00344a680270dce083c2e7809d0f121bcc004801d00432ac45579285085a290a00ec005017e12740234007800a172c00280210b9e027401b80bf093a009c03085d3003a001c1c19227210202cc5138f1b1a61001e0028061013a173c01b80bf20fe001c08a90831f9a021402e908100b65baa00ec0050dce009c29480270039018694281d4804300142e78021000a071c2e78061004e0e5483f4061800a173c05f811b00c204548d0810f20763f347ae969f1fe1018600285cf004300840ea405f8236101202ec0f3004e0334674405981e600dc0138aac808f46f49bf811b1319010e0038004807b0e54274910c806f001418883630c4602fc34980110b8e00dc072833301fe00f4750810101424684ad9403d800a0c441b182a7076602fc1988115112100de002831106c60ecc13b8011001a02fc1a491a1022a3622014c36d1671009e10f80048037444c89280852239003e00285c70761002e00285cf000a1b0435e801b0b96009c10a864f001e002c1cc82db0345009e00288970b96009c00d86b30d2a00a400781d7001500a600285c70d6619740a7800508e6024c287800d1946001c28c80a31d8e))) (q (ReplayFast.packedGroup 5 0x8a014c0010042284200cc321238604cc3c0878322e61e343d593c11c3238a41a78351002610241328179015212e402994330c0d002e0ce80b08003004401b802900160004914808b00321532014c00b00020b52012c1c7004a47a200bc09d002e004c685401780262a8c0098077002e00961908013055a5eb40e3847b0f02030c40e84090f1a05bc13280a900a654d4303400380de292c2f981cb284e036c061954109f215140018ac6803702745ec4017802602745d640138bfa004c00a8bae8027180c30286710d3a0ab4009856b0036005c19080290096079c01240178026005c04d85fd00e1005e00b8441088601fc005800107c900960158e29006200943d584932659009e08d856b03c2110c2eb86ad1df1006e00d801380121b1400982230bfa033a009c2ad0bfa180c30285fb0026079c013832108f6566c088878f0e7e05bc3c188f10f5a50941a781bd05120a44004802d0bee010c314402d919a3c8c4168afe804f0024044401380260024040402586a200b41a7401386420ab430186050ce21a7400488af0056470471485a30062147c2918493158a4cb401380132762036403680248063239493e802d82d601e2015c6fb0e7e21b43d691eb06a201441a740298ad60ab4190867102220b643a9816f0f1e1e4c39f87830dd21eb4bd685ab069e013403c401b8ad60862000c1130001005e0358000802b0254000400780fa0ab44c3800701865504a1287a323d220740c5818f0a8a14843c0804904ca1124724878d0dbe4fe4acd8606801f261c0e389fa800f030caa087a323d220740b7804900c9000e01380a68003003400180270001001608d8d10800302740038003021e016c8d080290126000405682ef1d423b8432b82b90762031c98a9555011e00fc91480050056005c0334001805a028c001805b019210fc01591a1000e043c9148055002a3224000804b0762027c08a82c900ae02640b3817f01f6003c7f480ab0082187400d8b8b04de136426e84d2805b00a4001805b2342001c08780a300aa00540498c8905e2045435e86bf02ca274c2fb862301f6493401f899a80530024003800305b6024c8308032804b03840104023812e030200bc55b010a00d2003c09d000600dc02d8009072a010c015800d0046015400b83af00e6001a011c02b012248d41d88007817e001a007cfd5035e00b47e94007a1fe0214880400380860274004802b0022000c0148025008a001c01d8023014a0bcc05e83211ce613a41ca90ff221e1d6c06583b12215001e008802b0062000e00380032456003a018c02b002200a401280450076008c00482f3017a00c423d40258532) (q (ReplayFast.packedGroup 4 0x47a40fe94128003005400b8001004e046c001802500262eb2001c69d002a004c52f88b3055a006433a94cb278247a4a09800301c6037413088650046002c27e84450ade0afa000c027002600140068015000e0274000802b01c2017c00f402b8026263c4de80251461000600091d6805300045dd4021800234c200ec0011561003e0008d3c800f000400a80210052001c01e40058002011c0138015001e003400d94ab003a1e040029173002e4f0200dc0130035007622183cc801f00544dd801d000f003c003401f8002004c00f8aa9131e297c0708018804f004c04e80768027004c013806280270024009401d801a28b2009c015003a009c0158013005a2eaa015c027001a344200ec031004e007402c80090056005452e402b801222bc040801304464f048f488650f0652ac8e1898d005e0374011812d088a00aa018c015006201640138009001a2d7c02e8c2717b900c6013803100122a82018c0090062009c00a8baa8063004c01382ad03ce504c031402d855a0c84094401d80020074013c001004e01fc01680130ce200c40e3807b182100c60008027153500b60138001001a33ca013c015001a009c5d980130ce200b40e38027010e01ec5b7402d804e005452b4027802219e41568443004e026cbb1402b80261d44abc402380ea) (ReplayFast.packedGroup 1 0x1100120274013801300020084006800f002a00740128028800300340098d17002a009c009801700022b3c00d82ad2996)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38473 : (runProg 6 (evenMask 217) (s38473,get4 s38473 0) p38473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h43 h64 h68 h76 h80 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s38473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R Z7250 u28 28),(R u1 Z3 1)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R Z5010 u38 38) u102 102),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R Z5522 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2839,Z6220,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4080 u38 38) u102 102),(R Z7524 u28 28),(R u7 Z303 7)⟩,⟨(R u71 Z1172 71),(R Z5120 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,Z5626,Z2185,Z2185⟩,⟨(R u121 Z3048 121),Z6448,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4383 u93 93),(R Z7734 u28 28),(R u76 Z522 76)⟩,⟨Z1459,(R Z5230 u93 93),Z1459,Z1459⟩,⟨(R u62 Z2360 62),(R (R Z5732 u38 38) u102 102),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,Z6692,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),(R Z4720 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z5431,Z1706,Z1706⟩,⟨Z2560,(R Z5871 u117 117),Z2560,Z2560⟩,⟨Z3563,(R Z6994 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R Z7303 u80 80),(R u65 Z32 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5038 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2030,(R Z5543 u93 93),Z2030,Z2030⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6284,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z334,(R (R Z4135 u84 84) u93 93),Z7563,Z334⟩,⟨Z1222,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1222,Z1222⟩,⟨(R u43 Z2244 43),(R Z5649 u117 117),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6508,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z615,Z4443,(R Z7759 u28 28),Z615⟩,⟨Z1560,Z5252,Z1560,Z1560⟩,⟨Z2409,Z5763,Z2409,Z2409⟩,⟨Z3424,Z6896,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z823 1),Z4930,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5452,Z1765,Z1765⟩,⟨Z2625,Z6070,Z2625,Z2625⟩,⟨Z3596,Z7024,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7414 u80 80),(R u65 Z68 65)⟩,⟨Z1105,(R (R (R Z5062 u38 38) u84 84) u102 102),Z1105,Z1105⟩,⟨Z2083,(R Z5572 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2949 121),(R Z6334 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4215,Z7608,(R u1 Z396 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5170 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2287 76),Z5680,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3209 126),(R Z6554 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z656,(R (R Z4532 u38 38) u102 102),Z7788,Z656⟩,⟨(R Z1601 u93 93),Z5272,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2454,(R Z5785 u117 117),Z2454,Z2454⟩,⟨Z3469,Z6925,Z3469,Z3469⟩⟩,⟨⟨(R u26 Z873 26),Z4964,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1842 u4 4) u52 52),Z5472,(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6128,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3658,(R (R Z7072 u28 28) u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R Z7465 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5098 u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2147,Z5596,Z2147,Z2147⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6386,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4328 u38 38) u102 102),Z7682,(R u26 Z459 26)⟩,⟨Z1372,(R (R Z5211 u38 38) u102 102),Z1372,Z1372⟩,⟨Z2322,Z5701,Z2322,Z2322⟩,⟨(R Z3261 u128 128),Z6636,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z702 u80 80),(R Z4636 u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5305,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5838,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3517,Z6955,Z3517,Z3517⟩⟩,⟨⟨Z919,(R Z4987 u117 117),Z919,Z919⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5501,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨Z2735,Z6178,Z2735,Z2735⟩,⟨Z3715,Z7141,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,Z7258,(R u1 Z13 1)⟩,⟨Z1032,Z5015,Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5527 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2849 u56 56),(R Z6236 u80 80),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4093,(R Z7530 u28 28),(R u7 Z317 7)⟩,⟨Z1182,(R Z5125 u84 84),Z1182,Z1182⟩,⟨(R u43 Z2193 43),Z5631,(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z3071,Z6460,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z575 76),(R Z4399 u93 93),(R Z7740 u28 28),(R u76 Z575 76)⟩,⟨(R Z1470 u30 30),(R (R Z5236 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2377 126),(R (R Z5737 u38 38) u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,Z6884,Z3380,Z3380⟩⟩,⟨⟨(R Z754 u80 80),(R Z4913 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1734 u38 38),Z5436,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2579,Z6034,Z2579,Z2579⟩,⟨Z3569,(R Z6998 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,Z7337,(R u1 Z40 1)⟩,⟨Z1082,(R Z5043 u117 117),Z1082,Z1082⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5549 u93 93),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6300 u80 80),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4159 u84 84),Z7584,(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5147 u38 38) u84 84) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u43 Z2250 43),(R (R Z5656 u38 38) u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u62 Z3181 62),Z6520,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z625,(R (R Z4469 u38 38) u102 102),(R Z7765 u28 28),Z625⟩,⟨Z1568,Z5257,Z1568,Z1568⟩,⟨Z2430,Z5768,Z2430,Z2430⟩,⟨Z3430,Z6901,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z843 65),Z4935,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R (R Z5457 u38 38) u102 102),Z1788,Z1788⟩,⟨(R Z2635 u52 52),Z6084,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3614,Z7037,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R (R Z7444 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,(R Z5067 u84 84),Z1112,Z1112⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5579 u93 93),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u121 Z2953 121),(R Z6348 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4227,Z7617,(R u65 Z421 65)⟩,⟨Z1341,(R (R Z5174 u84 84) u117 117),Z1341,Z1341⟩,⟨Z2297,Z5685,Z2297,Z2297⟩,⟨Z3231,Z6572,Z3231,Z3231⟩⟩,⟨⟨Z667,(R (R Z4547 u38 38) u102 102),Z7809,Z667⟩,⟨(R Z1605 u93 93),Z5285,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2461,(R Z5819 u117 117),Z2461,Z2461⟩,⟨Z3475,Z6929,Z3475,Z3475⟩⟩,⟨⟨(R u26 Z881 26),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u116 Z1847 116),(R Z5484 u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6142,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3668,(R Z7077 u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z247,Z3884,Z7498,Z247⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u58 58),(R (R Z5601 u38 38) u102 102),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3019 57),Z6404,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4340,(R Z7690 u28 28),(R u76 Z470 76)⟩,⟨Z1384,Z5216,Z1384,Z1384⟩,⟨Z2334,(R (R Z5710 u38 38) u102 102),Z2334,Z2334⟩,⟨Z3320,Z6652,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z707 7),Z4651,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5312,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,(R Z5843 u117 117),Z2507,Z2507⟩,⟨Z3524,Z6965,Z3524,Z3524⟩⟩,⟨⟨Z935,Z4992,Z935,Z935⟩,⟨(R Z1894 u38 38),Z5508,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2744,Z6188,Z2744,Z2744⟩,⟨Z3722,(R (R Z7192 u28 28) u80 80),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R Z7293 u80 80),(R u65 Z20 65)⟩,⟨Z1046,Z5020,Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2868,Z6252,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z322 71),(R Z4108 u117 117),Z7542,(R u71 Z322 71)⟩,⟨Z1199,(R Z5131 u84 84),Z1199,Z1199⟩,⟨(R u43 Z2200 43),Z5637,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6476,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4415 u93 93),(R Z7745 u28 28),(R u76 Z582 76)⟩,⟨(R u126 Z1542 126),Z5241,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2390 126),(R (R Z5742 u38 38) u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,Z6888,Z3386,Z3386⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4917 u84 84) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1752,Z5441,Z1752,Z1752⟩,⟨(R Z2585 u58 58),Z6046,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3575,Z7005,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7358 u28 28),(R u1 Z44 1)⟩,⟨Z1092,Z5050,Z1092,Z1092⟩,⟨Z2061,(R Z5561 u93 93),Z2061,Z2061⟩,⟨(R u57 Z2941 57),(R (R Z6312 u28 28) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4167 u84 84),(R Z7591 u28 28),(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5152 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2259,(R (R Z5661 u38 38) u102 102),Z2259,Z2259⟩,⟨(R u126 Z3197 126),(R Z6536 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4515 u38 38) u102 102),Z7772,(R Z646 u93 93)⟩,⟨Z1584,(R (R Z5262 u38 38) u102 102),Z1584,Z1584⟩,⟨Z2441,Z5774,Z2441,Z2441⟩,⟨Z3446,Z6911,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),Z4954,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z5462 u38 38) u102 102),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u116 Z2643 116),Z6102,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3619,(R Z7058 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3868,(R (R Z7448 u28 28) u80 80),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1123,(R Z5072 u84 84),Z1123,Z1123⟩,⟨(R u121 Z2119 121),(R Z5586 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z6360,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4236,Z7639,(R u65 Z428 65)⟩,⟨Z1358,(R (R Z5179 u84 84) u117 117),Z1358,Z1358⟩,⟨Z2308,(R Z5689 u117 117),Z2308,Z2308⟩,⟨(R Z3235 u64 64),Z6586,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z678 u30 30),Z4560,Z7822,(R Z678 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5292,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),(R Z5824 u117 117),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3498,(R (R Z6936 u28 28) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z909,(R Z4977 u93 93),Z909,Z909⟩,⟨(R u116 Z1852 116),Z5489,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6154,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3692,(R Z7128 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z273 u38 38),(R Z4051 u84 84),Z7508,(R Z273 u38 38)⟩,⟨(R u7 Z1149 7),(R (R Z5110 u84 84) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,(R (R Z5606 u38 38) u102 102),Z2164,Z2164⟩,⟨(R u57 Z3029 57),Z6416,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4353 u117 117),Z7697,(R u76 Z481 76)⟩,⟨Z1391,Z5221,Z1391,Z1391⟩,⟨Z2344,(R (R Z5715 u38 38) u102 102),Z2344,Z2344⟩,⟨Z3324,Z6664,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z716 7),Z4667,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5421 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),(R Z5849 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,Z6975,Z3531,Z3531⟩⟩,⟨⟨Z943,Z4997,Z943,Z943⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5513 u93 93),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u62 Z2781 62),Z6200,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3739,(R Z7205 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,(R Z7298 u80 80),(R u65 Z28 65)⟩,⟨(R Z1070 u93 93),(R Z5032 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2021 71),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2908 120),Z6272,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4121 u84 84),Z7553,(R u71 Z330 71)⟩,⟨(R Z1207 u56 56),(R Z5136 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u43 Z2212 43),(R Z5643 u117 117),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3120 u128 128),Z6490,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z4427 u38 38) u102 102),(R Z7750 u28 28),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1554,(R (R Z5247 u38 38) u102 102),Z1554,Z1554⟩,⟨(R u43 Z2402 43),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3413,Z6892,Z3413,Z3413⟩⟩,⟨⟨(R Z783 u12 12),Z4924,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1761 u102 102),Z5447,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2599 116),Z6056,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3591,Z7018,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3839,Z7382,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1101 u30 30),(R Z5058 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2074,(R Z5567 u93 93),Z2074,Z2074⟩,⟨(R u57 Z2945 57),(R Z6324 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4199 u93 93),(R Z7596 u28 28),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R Z5165 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2283 76),Z5667,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3205 126),(R Z6546 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4527 u38 38) u102 102),Z7779,(R Z651 u93 93)⟩,⟨Z1589,(R (R Z5267 u38 38) u102 102),Z1589,Z1589⟩,⟨(R Z2450 u107 107),(R Z5779 u117 117),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3454,Z6920,Z3454,Z3454⟩⟩,⟨⟨Z859,Z4959,Z859,Z859⟩,⟨Z1820,Z5467,Z1820,Z1820⟩,⟨(R u116 Z2647 116),Z6114,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3637,Z7063,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R Z7456 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R Z5092 u84 84),Z1127,Z1127⟩,⟨Z2136,Z5591,Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z6370,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R Z4315 u93 93),(R Z7648 u28 28),Z440⟩,⟨(R Z1363 u28 28),(R (R Z5188 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2318,(R Z5694 u117 117),Z2318,Z2318⟩,⟨Z3257,Z6608,Z3257,Z3257⟩⟩,⟨⟨Z687,Z4587,Z7834,Z687⟩,⟨Z1637,Z5298,Z1637,Z1637⟩,⟨Z2482,Z5831,Z2482,Z2482⟩,⟨Z3505,(R Z6941 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4981,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u68 Z1859 68),Z5494,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2726,Z6168,Z2726,Z2726⟩,⟨Z3708,(R Z7133 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4064,Z7515,(R Z295 u102 102)⟩,⟨(R u71 Z1165 71),(R Z5115 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2175,Z5612,Z2175,Z2175⟩,⟨(R u57 Z3033 57),Z6432,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u43 Z509 43),(R Z4371 u93 93),Z7714,(R u43 Z509 43)⟩,⟨Z1427,(R Z5225 u93 93),Z1427,Z1427⟩,⟨Z2348,(R (R Z5727 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3333,Z6678,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z723 7),Z4691,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z5426 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R Z5859 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,(R Z6982 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5005 u38 38) u102 102),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1984 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2816 126),Z6212,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3756,Z7241,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R Z7252 u28 28),(R u1 Z4 1)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R Z5011 u38 38) u102 102),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z5524 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2842,Z6222,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z306 7),Z4083,(R Z7526 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5121 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,Z5627,Z2186,Z2186⟩,⟨(R u121 Z3055 121),Z6452,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4391 u93 93),(R Z7735 u28 28),(R u76 Z525 76)⟩,⟨Z1461,(R (R Z5231 u93 93) u117 117),Z1461,Z1461⟩,⟨(R u62 Z2364 62),(R (R Z5733 u38 38) u102 102),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,Z6698,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),(R Z4904 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R (R Z5432 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2566,Z5939,Z2566,Z2566⟩,⟨Z3564,(R Z6995 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R Z7322 u28 28),(R u65 Z33 65)⟩,⟨Z1076,Z5040,Z1076,Z1076⟩,⟨Z2035,(R Z5545 u93 93),Z2035,Z2035⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6292,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4139 u84 84),(R Z7568 u28 28),(R u7 Z336 7)⟩,⟨(R u120 Z1223 120),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u43 Z2245 43),Z5652,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6512,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z620,Z4447,(R Z7760 u28 28),Z620⟩,⟨Z1562,Z5253,Z1562,Z1562⟩,⟨(R u43 Z2413 43),(R Z5764 u117 117),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3425,Z6897,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z825 1),Z4931,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u43 Z1767 43),Z5453,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2626,Z6074,Z2626,Z2626⟩,⟨Z3610,Z7026,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R Z7419 u80 80),(R u65 Z69 65)⟩,⟨Z1107,(R Z5063 u84 84),Z1107,Z1107⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z5573 u93 93) u117 117),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u121 Z2950 121),(R Z6336 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4221,Z7613,(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5171 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2288 76),Z5681,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6560 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z657,(R (R Z4535 u38 38) u102 102),Z7791,Z657⟩,⟨(R Z1602 u93 93),(R Z5273 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2455,Z5788,Z2455,Z2455⟩,⟨Z3470,Z6926,Z3470,Z3470⟩⟩,⟨⟨(R u26 Z875 26),Z4965,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1844 u4 4) u52 52),Z5481,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u116 Z2694 116),(R Z6130 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3661,(R Z7073 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R Z7473 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5100 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2149,Z5597,Z2149,Z2149⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6387,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u26 Z460 26),Z4331,Z7684,(R u26 Z460 26)⟩,⟨Z1373,Z5212,Z1373,Z1373⟩,⟨Z2323,(R Z5703 u117 117),Z2323,Z2323⟩,⟨Z3317,Z6638,Z3317,Z3317⟩⟩,⟨⟨Z703,Z4644,Z703,Z703⟩,⟨(R (R Z1658 u80 80) u128 128),Z5306,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5839 u117 117),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3519,Z6959,Z3519,Z3519⟩⟩,⟨⟨Z922,Z4989,Z922,Z922⟩,⟨Z1885,Z5502,Z1885,Z1885⟩,⟨Z2738,Z6180,Z2738,Z2738⟩,⟨Z3716,Z7148,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,Z7261,(R u1 Z16 1)⟩,⟨Z1038,Z5016,Z1038,Z1038⟩,⟨(R u71 Z2007 71),(R (R Z5528 u93 93) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2856 120),Z6240,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4095,Z7531,(R u71 Z318 71)⟩,⟨Z1187,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1187,Z1187⟩,⟨(R u43 Z2194 43),Z5632,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6464,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4405 u93 93) u117 117),(R Z7741 u28 28),(R u76 Z576 76)⟩,⟨(R Z1471 u30 30),Z5237,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2380 126),(R (R Z5738 u38 38) u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,Z6885,Z3382,Z3382⟩⟩,⟨⟨Z768,(R Z4914 u84 84),Z768,Z768⟩,⟨(R Z1735 u38 38),Z5437,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6036,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3570,Z7001,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7338,(R u1 Z41 1)⟩,⟨Z1083,Z5045,Z1083,Z1083⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5550 u93 93),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2938 57),(R Z6304 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4160 u84 84),(R Z7588 u28 28),(R u7 Z343 7)⟩,⟨Z1235,(R Z5149 u84 84),Z1235,Z1235⟩,⟨Z2253,(R (R Z5657 u38 38) u102 102),Z2253,Z2253⟩,⟨(R u62 Z3182 62),Z6524,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z626,(R (R Z4472 u38 38) u102 102),(R Z7767 u28 28),Z626⟩,⟨Z1569,(R (R Z5258 u38 38) u102 102),Z1569,Z1569⟩,⟨Z2431,(R Z5770 u117 117),Z2431,Z2431⟩,⟨Z3441,Z6903,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z845 65),Z4936,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z5458 u38 38) u102 102),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R Z2637 u52 52),Z6086,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3615,Z7054,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R (R Z7445 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5068 u84 84),Z1114,Z1114⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z5580 u93 93),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u121 Z2954 121),Z6352,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4228,Z7623,(R u65 Z422 65)⟩,⟨Z1352,(R Z5176 u84 84),Z1352,Z1352⟩,⟨Z2299,Z5686,Z2299,Z2299⟩,⟨(R Z3232 u64 64),Z6576,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4548 u38 38) u102 102),Z7812,(R Z673 u30 30)⟩,⟨Z1606,Z5286,Z1606,Z1606⟩,⟨Z2463,Z5821,Z2463,Z2463⟩,⟨Z3488,Z6931,Z3488,Z3488⟩⟩,⟨⟨(R u26 Z882 26),(R Z4971 u93 93),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1848 68),Z5486,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6148,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3689,(R Z7078 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z268,Z3885,(R Z7502 u28 28),Z268⟩,⟨(R u7 Z1145 7),(R (R Z5105 u84 84) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u58 58),(R (R Z5602 u38 38) u102 102),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3020 57),Z6408,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z473,Z4343,(R Z7691 u28 28),Z473⟩,⟨Z1388,Z5217,Z1388,Z1388⟩,⟨Z2336,(R (R Z5711 u38 38) u102 102),Z2336,Z2336⟩,⟨Z3321,Z6656,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),Z4656,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1668 1),(R Z5418 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),Z5845,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,Z6968,Z3527,Z3527⟩⟩,⟨⟨Z938,Z4994,Z938,Z938⟩,⟨(R Z1919 u102 102),(R Z5509 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2745,Z6192,Z2745,Z2745⟩,⟨Z3733,(R Z7193 u80 80),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R Z7294 u80 80),(R u65 Z21 65)⟩,⟨Z1047,Z5029,Z1047,Z1047⟩,⟨(R u71 Z2016 71),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2869,(R Z6256 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z324 71),Z4116,Z7547,(R u71 Z324 71)⟩,⟨Z1203,(R Z5132 u84 84),Z1203,Z1203⟩,⟨(R u43 Z2202 43),Z5638,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u116 Z3105 116),Z6478,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z4419 u93 93),(R Z7747 u28 28),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u126 Z1546 126),Z5242,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2393 126),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,Z6889,Z3388,Z3388⟩⟩,⟨⟨(R Z780 u12 12),(R Z4919 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1758,Z5442,Z1758,Z1758⟩,⟨(R (R Z2586 u52 52) u58 58),Z6048,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3577,Z7009,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R Z7359 u28 28),(R u1 Z45 1)⟩,⟨Z1095,(R Z5052 u117 117),Z1095,Z1095⟩,⟨(R u120 Z2062 120),(R (R Z5562 u93 93) u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2942 57),(R Z6316 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4169 u84 84),(R Z7592 u28 28),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R Z5153 u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2279,(R (R Z5662 u38 38) u102 102),Z2279,Z2279⟩,⟨(R u126 Z3198 126),(R Z6538 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z647,(R (R Z4516 u38 38) u102 102),Z7775,Z647⟩,⟨Z1585,(R (R Z5263 u38 38) u102 102),Z1585,Z1585⟩,⟨Z2443,(R Z5775 u117 117),Z2443,Z2443⟩,⟨Z3447,Z6916,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4955 u38 38) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z5463 u38 38) u102 102),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u116 Z2644 116),Z6104,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3620,Z7059,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3873,(R (R Z7449 u28 28) u80 80),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1124,(R (R Z5088 u84 84) u93 93),Z1124,Z1124⟩,⟨(R u121 Z2126 121),(R (R Z5587 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2958 121),(R Z6362 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4240 u117 117),(R Z7643 u28 28),(R u65 Z430 65)⟩,⟨Z1359,(R Z5181 u84 84),Z1359,Z1359⟩,⟨Z2310,Z5691,Z2310,Z2310⟩,⟨Z3254,Z6588,Z3254,Z3254⟩⟩,⟨⟨Z683,Z4564,Z7826,Z683⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5293,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2477 u64 64),Z5826,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3500,(R Z6937 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4978 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u68 Z1853 68),(R Z5490 u117 117),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2720,Z6156,Z2720,Z2720⟩,⟨Z3694,(R Z7129 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z287,Z4055,(R Z7512 u28 28),Z287⟩,⟨(R u71 Z1158 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2167,(R (R Z5607 u38 38) u102 102),Z2167,Z2167⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6422,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z484,(R Z4355 u117 117),Z7701,Z484⟩,⟨Z1392,(R Z5222 u93 93),Z1392,Z1392⟩,⟨Z2345,(R (R Z5716 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3325,Z6672,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z719 7),Z4671,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R Z5423 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),Z5852,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3533,Z6976,Z3533,Z3533⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5000,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1923 u117 117),(R Z5514 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2790 62),Z6204,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3741,(R Z7217 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3792,(R Z7299 u80 80),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),Z5034,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6276,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4123 u84 84),Z7557,(R u71 Z331 71)⟩,⟨Z1210,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1210,Z1210⟩,⟨(R u43 Z2213 43),Z5645,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3124,Z6492,Z3124,Z3124⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4428 u38 38) u102 102),(R Z7751 u28 28),(R (R u76 Z595 76) u80 80)⟩,⟨Z1557,Z5248,Z1557,Z1557⟩,⟨Z2404,(R (R (R Z5749 u38 38) u102 102) u117 117),Z2404,Z2404⟩,⟨Z3415,Z6893,Z3415,Z3415⟩⟩,⟨⟨Z811,(R (R Z4926 u38 38) u102 102),Z811,Z811⟩,⟨Z1762,Z5448,Z1762,Z1762⟩,⟨(R u116 Z2602 116),Z6060,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3593,Z7019,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3840,(R (R Z7401 u28 28) u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1102 u30 30),(R (R Z5059 u84 84) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 Z2075 120),(R (R Z5568 u93 93) u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z2946 57),(R Z6328 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,Z4203,Z7597,Z387⟩,⟨(R u121 Z1277 121),(R Z5166 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2284 76),(R Z5668 u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3206 126),(R Z6548 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z652,(R (R Z4528 u38 38) u102 102),Z7781,Z652⟩,⟨Z1597,Z5269,Z1597,Z1597⟩,⟨Z2451,Z5781,Z2451,Z2451⟩,⟨Z3455,(R Z6922 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z864,Z4960,Z864,Z864⟩,⟨Z1823,Z5468,Z1823,Z1823⟩,⟨(R u116 Z2649 116),Z6118,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3641,Z7064,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R Z7457 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R Z5094 u84 84),Z1128,Z1128⟩,⟨Z2141,Z5592,Z2141,Z2141⟩,⟨(R u121 Z2962 121),Z6374,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u26 Z446 26),Z4319,(R Z7649 u28 28),(R u26 Z446 26)⟩,⟨(R Z1364 u28 28),(R (R Z5189 u84 84) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2319,Z5696,Z2319,Z2319⟩,⟨(R Z3258 u128 128),Z6614,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z699 u80 80),Z4623,Z7839,(R Z699 u80 80)⟩,⟨(R Z1654 u128 128),(R Z5299 u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2485,(R Z5833 u117 117),Z2485,Z2485⟩,⟨Z3509,(R Z6942 u80 80),Z3509,Z3509⟩⟩,⟨⟨(R Z915 u90 90),Z4983,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5495 u117 117),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨Z2729,Z6172,Z2729,Z2729⟩,⟨Z3710,(R Z7134 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z4067 u93 93),Z7518,(R Z296 u102 102)⟩,⟨(R u71 Z1167 71),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z5615,Z2177,Z2177⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6434,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u43 Z512 43),(R Z4375 u93 93),Z7717,(R u43 Z512 43)⟩,⟨(R u76 Z1430 76),(R Z5227 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2351 62),(R (R (R Z5728 u38 38) u102 102) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3339,Z6680,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z725 7),(R Z4713 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z5864 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3548,Z6983,Z3548,Z3548⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z5006 u38 38) u102 102),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1986 7),(R Z5519 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z6214,Z2825,Z2825⟩,⟨Z3758,Z7244,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R Z7253 u28 28),(R u1 Z9 1)⟩,⟨Z1023,Z5013,Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5525 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2843,Z6224,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z308 7),Z4084,(R Z7527 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R Z5122 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,(R Z5628 u117 117),Z2187,Z2187⟩,⟨(R u121 Z3057 121),(R Z6454 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z4392 u93 93),(R Z7737 u28 28),(R (R Z545 u67 67) u107 107)⟩,⟨Z1464,(R Z5233 u93 93),Z1464,Z1464⟩,⟨(R u62 Z2367 62),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3376,Z6700,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z749 71),(R Z4909 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1714,Z5433,Z1714,Z1714⟩,⟨Z2567,Z6030,Z2567,Z2567⟩,⟨Z3566,(R Z6996 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3809,(R Z7333 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1077,Z5041,Z1077,Z1077⟩,⟨Z2048,(R Z5546 u93 93),Z2048,Z2048⟩,⟨(R u120 Z2920 120),(R Z6294 u80 80),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4148 u38 38) u84 84) u102 102),(R Z7578 u28 28),(R u7 Z337 7)⟩,⟨(R u120 Z1224 120),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u43 Z2247 43),(R (R Z5653 u38 38) u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6516,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z621,(R Z4453 u117 117),(R Z7762 u28 28),Z621⟩,⟨Z1563,(R Z5254 u117 117),Z1563,Z1563⟩,⟨(R u43 Z2418 43),Z5766,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3427,Z6898,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z828 1),Z4932,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u43 Z1770 43),(R (R Z5454 u38 38) u102 102),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2632,Z6080,Z2632,Z2632⟩,⟨Z3611,Z7033,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R (R Z7424 u28 28) u80 80),(R u65 Z70 65)⟩,⟨Z1108,(R Z5065 u84 84),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z5576 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2951 121),(R Z6338 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4223,Z7614,(R u65 Z415 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5172 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2289 u107 107),Z5682,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3211,(R Z6566 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z663,(R (R (R Z4539 u38 38) u102 102) u117 117),Z7799,Z663⟩,⟨(R Z1603 u93 93),Z5275,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2458,Z5817,Z2458,Z2458⟩,⟨Z3471,Z6927,Z3471,Z3471⟩⟩,⟨⟨Z877,(R Z4966 u93 93),Z877,Z877⟩,⟨Z1845,Z5482,Z1845,Z1845⟩,⟨(R u116 Z2695 116),(R Z6132 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3663,(R Z7074 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R Z7485 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5101 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R (R Z5598 u38 38) u102 102),Z2151,Z2151⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6392,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4332,(R Z7688 u28 28),(R Z462 u12 12)⟩,⟨Z1375,Z5214,Z1375,Z1375⟩,⟨Z2328,Z5707,Z2328,Z2328⟩,⟨Z3318,Z6642,Z3318,Z3318⟩⟩,⟨⟨(R Z704 u80 80),Z4647,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1659,(R Z5308 u117 117),Z1659,Z1659⟩,⟨(R (R Z2505 u80 80) u128 128),Z5841,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3521,(R Z6961 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z924,Z4990,Z924,Z924⟩,⟨Z1888,(R Z5504 u117 117),Z1888,Z1888⟩,⟨Z2740,Z6182,Z2740,Z2740⟩,⟨Z3718,(R Z7173 u80 80),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,Z7262,(R u1 Z17 1)⟩,⟨Z1041,(R Z5017 u117 117),Z1041,Z1041⟩,⟨(R u71 Z2010 71),(R Z5530 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2859 120),Z6244,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4099,Z7539,(R u71 Z320 71)⟩,⟨Z1193,(R Z5128 u84 84),Z1193,Z1193⟩,⟨(R u43 Z2196 43),Z5633,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6468,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z4407 u93 93) u117 117),(R Z7743 u28 28),(R u76 (R u68 Z580 68) 76)⟩,⟨(R Z1472 u30 30),Z5239,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2384 126),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,(R Z6886 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z774,(R Z4915 u84 84),Z774,Z774⟩,⟨(R Z1737 u38 38),Z5438,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6040,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3572,Z7002,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,Z7340,(R u1 Z42 1)⟩,⟨Z1088,Z5046,Z1088,Z1088⟩,⟨(R Z2055 u56 56),(R Z5559 u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2939 57),(R Z6308 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4163 u84 84),(R Z7589 u28 28),(R u7 Z344 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5150 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2254,(R (R Z5658 u38 38) u102 102),Z2254,Z2254⟩,⟨(R u62 Z3191 62),Z6532,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z629,Z4488,Z7769,Z629⟩,⟨Z1574,(R (R Z5260 u38 38) u102 102),Z1574,Z1574⟩,⟨Z2435,Z5772,Z2435,Z2435⟩,⟨Z3443,Z6905,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z847 65),(R Z4952 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1814 u67 67),(R (R Z5459 u38 38) u102 102),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2638 u52 52),Z6092,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3616,Z7055,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R (R Z7446 u28 28) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R (R Z5069 u84 84) u117 117),Z1119,Z1119⟩,⟨(R u121 Z2115 121),(R (R Z5582 u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),Z6356,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4229,(R Z7633 u28 28),(R u65 Z424 65)⟩,⟨Z1353,(R Z5177 u84 84),Z1353,Z1353⟩,⟨Z2300,Z5687,Z2300,Z2300⟩,⟨(R Z3233 u64 64),Z6580,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4552 u38 38) u102 102),Z7818,(R Z676 u30 30)⟩,⟨Z1614,Z5287,Z1614,Z1614⟩,⟨Z2467,Z5822,Z2467,Z2467⟩,⟨Z3493,(R Z6932 u80 80),Z3493,Z3493⟩⟩,⟨⟨Z887,(R Z4973 u93 93),Z887,Z887⟩,⟨Z1849,Z5487,Z1849,Z1849⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6150,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3690,(R Z7085 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3886,Z7504,(R Z269 u38 38)⟩,⟨(R u7 Z1146 7),(R (R Z5107 u84 84) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u58 58),(R (R Z5603 u38 38) u102 102),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6410 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4344,(R Z7692 u28 28),(R u76 Z477 76)⟩,⟨Z1389,(R Z5218 u117 117),Z1389,Z1389⟩,⟨Z2339,(R (R Z5712 u38 38) u102 102),Z2339,Z2339⟩,⟨Z3322,Z6658,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),(R Z4659 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z5419 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z5846,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,(R Z6972 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z940,Z4995,Z940,Z940⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R (R Z5510 u38 38) u93 93) u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2772,(R Z6194 u28 28),Z2772,Z2772⟩,⟨Z3735,Z7203,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R Z7295 u80 80),(R u65 Z22 65)⟩,⟨Z1049,Z5030,Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2877 u117 117),Z6260,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4119,Z7548,(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),(R Z5133 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u43 Z2207 43),(R Z5639 u117 117),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u116 Z3106 116),Z6480,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z4423,(R Z7748 u28 28),(R u76 (R u68 Z587 68) 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5243 u117 117),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2396 u102 102),(R (R Z5745 u38 38) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3390,Z6890,Z3390,Z3390⟩⟩,⟨⟨(R Z781 u12 12),(R Z4920 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1759 u102 102),(R (R Z5443 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2589 116),Z6050,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3579,Z7012,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3835,Z7364,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1097 u30 30),(R Z5053 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 Z2064 120),(R Z5564 u93 93),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2943 57),(R Z6320 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4187 u84 84),(R Z7593 u28 28),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u57 Z1253 57),(R Z5155 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2280,Z5665,Z2280,Z2280⟩,⟨(R u126 Z3199 126),(R Z6542 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4523 u38 38) u102 102),Z7777,(R Z649 u93 93)⟩,⟨Z1586,(R (R (R Z5264 u38 38) u102 102) u117 117),Z1586,Z1586⟩,⟨(R Z2448 u107 107),Z5777,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3451,Z6918,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z854 65),Z4956,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z5465,Z1818,Z1818⟩,⟨(R u116 Z2645 116),Z6108,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3632,Z7060,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3874,(R (R Z7450 u28 28) u80 80),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1125,(R Z5090 u84 84),Z1125,Z1125⟩,⟨(R u121 Z2128 121),Z5588,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2959 121),(R Z6363 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4251,(R Z7645 u28 28),(R u65 Z431 65)⟩,⟨Z1360,(R Z5182 u84 84),Z1360,Z1360⟩,⟨Z2313,Z5692,Z2313,Z2313⟩,⟨Z3255,Z6592,Z3255,Z3255⟩⟩,⟨⟨Z684,Z4567,Z7827,Z684⟩,⟨Z1633,Z5296,Z1633,Z1633⟩,⟨(R Z2480 u64 64),(R Z5828 u117 117),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3501,(R Z6938 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4979,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5492,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨Z2722,Z6160,Z2722,Z2722⟩,⟨Z3696,(R Z7130 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z290,Z4056,Z7513,Z290⟩,⟨(R u71 Z1161 71),(R (R Z5113 u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,Z5610,Z2171,Z2171⟩,⟨(R u57 Z3031 57),Z6424,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4356 u117 117),Z7705,(R Z491 u90 90)⟩,⟨Z1393,(R Z5223 u93 93),Z1393,Z1393⟩,⟨Z2346,(R (R Z5725 u38 38) u102 102),Z2346,Z2346⟩,⟨Z3326,Z6674,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),Z4672,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R Z5424 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2522 57),Z5856,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3534,Z6978,Z3534,Z3534⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5002 u38 38) u102 102),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1977,(R Z5515 u93 93),Z1977,Z1977⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6206,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3742,Z7227,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3801,(R Z7300 u80 80),(R u65 Z30 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5035,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6278,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4124 u84 84),Z7558,(R u71 Z332 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2242,Z5646,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6496 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z599,Z4431,(R Z7753 u28 28),Z599⟩,⟨Z1558,Z5250,Z1558,Z1558⟩,⟨(R u43 Z2406 43),(R (R Z5752 u38 38) u102 102),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3417,Z6894,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),Z4927,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u102 102),Z5449,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2611,(R Z6062 u28 28),Z2611,Z2611⟩,⟨Z3594,Z7021,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R Z7407 u80 80),(R u65 Z66 65)⟩,⟨Z1103,(R Z5060 u84 84),Z1103,Z1103⟩,⟨(R u120 Z2076 120),(R Z5570 u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2947 57),(R Z6330 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4211 u38 38) u102 102),Z7605,(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5167 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2285,Z5670,Z2285,Z2285⟩,⟨(R u126 Z3207 126),(R Z6550 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z653,(R (R Z4529 u38 38) u102 102),Z7783,Z653⟩,⟨Z1598,Z5270,Z1598,Z1598⟩,⟨(R Z2452 u107 107),Z5782,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3456,Z6923,Z3456,Z3456⟩⟩,⟨⟨(R u26 Z866 26),Z4961,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1829,(R Z5469 u117 117),Z1829,Z1829⟩,⟨Z2658,Z6124,Z2658,Z2658⟩,⟨Z3645,(R Z7068 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R Z7458 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5096 u84 84),Z1129,Z1129⟩,⟨Z2143,Z5593,Z2143,Z2143⟩,⟨(R u121 Z2963 121),Z6380,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4325 u38 38) u102 102),Z7656,(R u26 Z450 26)⟩,⟨(R Z1365 u28 28),(R Z5192 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2320,(R Z5698 u117 117),Z2320,Z2320⟩,⟨(R Z3259 u128 128),Z6628,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z700 u80 80),Z4624,Z7843,(R Z700 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5301,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2491,(R Z5834 u117 117),Z2491,Z2491⟩,⟨Z3512,(R Z6949 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4985,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u68 Z1862 68),Z5498,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2731,(R Z6174 u80 80),Z2731,Z2731⟩,⟨Z3712,(R Z7136 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4071,(R Z7522 u28 28),(R Z298 u102 102)⟩,⟨(R u71 Z1169 71),(R Z5117 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2180,Z5616,Z2180,Z2180⟩,⟨(R u121 Z3045 121),Z6436,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4379 u38 38) u93 93) u102 102),Z7729,(R Z514 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5228 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2354 62),(R (R Z5730 u38 38) u102 102),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3341,Z6688,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),(R Z4715 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z5429 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R Z5865 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z6988,Z3550,Z3550⟩⟩,⟨⟨Z971,(R (R Z5007 u38 38) u102 102),Z971,Z971⟩,⟨(R u7 Z1987 7),(R Z5520 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2836,Z6216,Z2836,Z2836⟩,⟨Z3759,Z7247,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R Z7254 u28 28),(R u1 Z12 1)⟩,⟨Z1025,Z5014,Z1025,Z1025⟩,⟨(R u7 Z1996 7),(R Z5526 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2848 u56 56),Z6232,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),Z4091,(R Z7528 u28 28),(R u7 Z309 7)⟩,⟨Z1177,(R (R Z5123 u84 84) u117 117),Z1177,Z1177⟩,⟨Z2188,Z5630,Z2188,Z2188⟩,⟨(R u121 Z3059 121),(R Z6456 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z4393 u93 93),(R Z7738 u28 28),(R u76 (R u68 Z574 68) 76)⟩,⟨(R Z1469 u30 30),(R Z5234 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2370 u38 38),(R (R Z5736 u38 38) u102 102),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3378,Z6708,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,Z5435,Z1726,Z1726⟩,⟨Z2570,Z6032,Z2570,Z2570⟩,⟨Z3568,(R Z6997 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3820,Z7334,Z35⟩,⟨Z1079,Z5042,Z1079,Z1079⟩,⟨(R Z2052 u38 38),(R (R Z5547 u93 93) u117 117),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6296 u80 80),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4151 u84 84),Z7581,(R u7 Z338 7)⟩,⟨(R u120 Z1228 120),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u43 Z2248 43),(R (R Z5655 u38 38) u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6518,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z623,Z4467,(R Z7763 u28 28),Z623⟩,⟨Z1566,Z5256,Z1566,Z1566⟩,⟨Z2425,Z5767,Z2425,Z2425⟩,⟨Z3428,Z6900,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),(R Z4933 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u43 Z1773 43),(R (R Z5456 u38 38) u102 102),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2634 u52 52),Z6082,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3613,Z7035,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7440 u80 80),(R u65 Z71 65)⟩,⟨Z1110,(R Z5066 u84 84),Z1110,Z1110⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z5577 u93 93) u117 117),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u121 Z2952 121),(R Z6340 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4224,Z7615,(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5173 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z5683 u117 117),Z2295,Z2295⟩,⟨Z3229,(R Z6568 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z665,(R (R (R Z4540 u38 38) u102 102) u117 117),Z7808,Z665⟩,⟨Z1604,Z5276,Z1604,Z1604⟩,⟨Z2459,Z5818,Z2459,Z2459⟩,⟨Z3472,Z6928,Z3472,Z3472⟩⟩,⟨⟨(R u26 Z879 26),(R Z4967 u93 93),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1846,Z5483,Z1846,Z1846⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6136,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3665,(R Z7075 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R Z7491 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5103 u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2154,(R (R Z5600 u38 38) u102 102),Z2154,Z2154⟩,⟨Z3018,Z6400,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z467 76),Z4339,(R Z7689 u28 28),(R u76 Z467 76)⟩,⟨Z1379,Z5215,Z1379,Z1379⟩,⟨Z2332,(R (R Z5709 u38 38) u102 102),Z2332,Z2332⟩,⟨Z3319,Z6644,Z3319,Z3319⟩⟩,⟨⟨Z705,Z4648,Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5309 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u80 80) u128 128),Z5842,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3522,Z6962,Z3522,Z3522⟩⟩,⟨⟨Z926,(R (R Z4991 u38 38) u102 102),Z926,Z926⟩,⟨(R Z1893 u38 38),(R Z5505 u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2741,Z6184,Z2741,Z2741⟩,⟨Z3719,Z7179,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,Z7277,(R u1 Z18 1)⟩,⟨Z1044,Z5019,Z1044,Z1044⟩,⟨(R u71 Z2012 71),(R Z5531 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2860 120),Z6248,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4107 u117 117),Z7541,(R u71 Z321 71)⟩,⟨Z1196,(R Z5130 u84 84),Z1196,Z1196⟩,⟨(R u43 Z2198 43),Z5636,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6472,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R Z4408 u93 93) u117 117),(R Z7744 u28 28),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u126 Z1541 126),Z5240,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2386 126),(R (R Z5741 u38 38) u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z6887,Z3385,Z3385⟩⟩,⟨⟨Z778,(R Z4916 u84 84),Z778,Z778⟩,⟨Z1746,(R Z5439 u117 117),Z1746,Z1746⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6044 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3574,Z7003,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R Z7356 u28 28),(R u1 Z43 1)⟩,⟨Z1089,(R Z5047 u117 117),Z1089,Z1089⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5560 u93 93),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z2940 57),(R (R Z6310 u28 28) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4165 u84 84),(R Z7590 u28 28),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5151 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2256,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2256,Z2256⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6534 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z632,Z4511,Z7771,Z632⟩,⟨Z1579,(R (R Z5261 u38 38) u102 102),Z1579,Z1579⟩,⟨Z2437,Z5773,Z2437,Z2437⟩,⟨Z3445,Z6906,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),Z4953,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R (R Z5460 u38 38) u102 102) u117 117),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u116 Z2640 116),Z6100,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3618,Z7056,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3866,(R (R Z7447 u28 28) u80 80),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1121,(R Z5071 u84 84),Z1121,Z1121⟩,⟨(R u121 Z2117 121),(R (R Z5583 u93 93) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z6358,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4231,Z7637,(R u65 Z427 65)⟩,⟨Z1355,(R Z5178 u84 84),Z1355,Z1355⟩,⟨Z2304,Z5688,Z2304,Z2304⟩,⟨(R Z3234 u64 64),Z6584,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z677 u30 30),Z4559,Z7820,(R Z677 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5288 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2472,Z5823,Z2472,Z2472⟩,⟨Z3495,(R Z6934 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z897,(R (R Z4975 u93 93) u117 117),Z897,Z897⟩,⟨(R u68 Z1851 68),Z5488,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6152,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3691,(R Z7097 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3898,Z7505,(R Z270 u38 38)⟩,⟨(R u7 Z1148 7),(R (R Z5109 u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u58 58),(R (R (R Z5604 u38 38) u102 102) u117 117),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3022 57),(R Z6412 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4347,(R Z7693 u28 28),(R u76 Z479 76)⟩,⟨Z1390,Z5220,Z1390,Z1390⟩,⟨Z2342,(R (R (R Z5713 u38 38) u102 102) u117 117),Z2342,Z2342⟩,⟨Z3323,Z6660,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),(R Z4660 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2515 57),(R Z5848 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3530,Z6973,Z3530,Z3530⟩⟩,⟨⟨Z942,Z4996,Z942,Z942⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5511 u93 93),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u62 Z2777 62),(R Z6196 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3737,Z7204,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R (R Z7297 u28 28) u80 80),(R u65 Z23 65)⟩,⟨Z1050,Z5031,Z1050,Z1050⟩,⟨(R u71 Z2019 71),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6268,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4120,Z7549,(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),(R (R Z5134 u84 84) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u43 Z2210 43),Z5642,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u116 Z3117 116),Z6484,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4425 u38 38) u102 102),(R Z7749 u28 28),(R u76 Z588 76)⟩,⟨Z1553,Z5245,Z1553,Z1553⟩,⟨Z2401,(R (R Z5746 u38 38) u102 102),Z2401,Z2401⟩,⟨Z3412,(R Z6891 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z782,(R Z4923 u93 93),Z782,Z782⟩,⟨(R Z1760 u102 102),Z5446,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2590 116),Z6052,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3589,Z7016,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3837,Z7379,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1098 u30 30),Z5056,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 Z2073 120),(R Z5565 u93 93),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2944 57),(R Z6322 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4195,(R Z7594 u28 28),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u57 Z1254 57),(R Z5156 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u76 Z2281 76),Z5666,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3204 126),(R Z6544 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4524 u38 38) u102 102),Z7778,(R Z650 u93 93)⟩,⟨Z1588,(R (R Z5266 u38 38) u102 102),Z1588,Z1588⟩,⟨(R Z2449 u107 107),Z5778,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3452,Z6919,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z856 65),Z4958,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z5466,Z1819,Z1819⟩,⟨(R u116 Z2646 116),(R Z6112 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3635,Z7061,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z194,Z3875,(R Z7455 u80 80),Z194⟩,⟨Z1126,(R (R (R Z5091 u38 38) u84 84) u102 102),Z1126,Z1126⟩,⟨(R Z2131 u107 107),Z5590,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2960 121),Z6368,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z436,Z4252,(R Z7646 u28 28),Z436⟩,⟨(R Z1362 u28 28),(R Z5186 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2316,Z5693,Z2316,Z2316⟩,⟨Z3256,Z6600,Z3256,Z3256⟩⟩,⟨⟨Z686,Z4584,Z7829,Z686⟩,⟨Z1634,Z5297,Z1634,Z1634⟩,⟨Z2481,Z5830,Z2481,Z2481⟩,⟨Z3503,(R Z6939 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4980 u38 38) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u68 Z1857 68),Z5493,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2723,Z6166,Z2723,Z2723⟩,⟨Z3707,(R Z7132 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z294,Z4063,Z7514,Z294⟩,⟨(R u71 Z1163 71),(R (R Z5114 u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2173,Z5611,Z2173,Z2173⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6428,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z493,Z4367,Z7708,Z493⟩,⟨(R u76 Z1426 76),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2347,(R (R Z5726 u38 38) u102 102),Z2347,Z2347⟩,⟨Z3327,Z6676,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z722 7),Z4687,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z5425 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R Z5858 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z6979,Z3545,Z3545⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5004 u38 38) u102 102),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1981 7),(R Z5516 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6208,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3754,(R Z7238 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3803,(R Z7302 u80 80),(R u65 Z31 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5036,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2024,(R (R (R Z5541 u38 38) u93 93) u102 102),Z2024,Z2024⟩,⟨(R u120 Z2914 120),Z6280,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4131 u84 84),Z7561,(R u71 (R Z333 u67 67) 71)⟩,⟨(R u120 Z1217 120),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 Z2243 43),(R Z5648 u117 117),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6500,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z609,Z4439,(R Z7755 u28 28),Z609⟩,⟨Z1559,Z5251,Z1559,Z1559⟩,⟨(R u43 Z2407 43),Z5762,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3422,Z6895,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),Z4929,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u102 102),(R Z5450 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2613,Z6068,Z2613,Z2613⟩,⟨Z3595,Z7023,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R (R Z7413 u28 28) u80 80),(R u65 Z67 65)⟩,⟨Z1104,(R Z5061 u84 84),Z1104,Z1104⟩,⟨(R Z2078 u102 102),(R Z5571 u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6332 u80 80),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4212 u38 38) u102 102),Z7607,(R u1 Z392 1)⟩,⟨(R u26 Z1296 26),(R (R Z5168 u84 84) u117 117),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u76 Z2286 76),Z5671,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3208 126),(R Z6552 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z654,(R (R Z4531 u38 38) u102 102),Z7787,Z654⟩,⟨(R Z1600 u93 93),Z5271,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2453 u107 107),(R Z5784 u117 117),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3458,Z6924,Z3458,Z3458⟩⟩,⟨⟨(R u26 Z869 26),(R Z4962 u117 117),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1839 u52 52),Z5471,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2665,Z6126,Z2665,Z2665⟩,⟨Z3656,(R Z7070 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R Z7464 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5097 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,(R Z5594 u117 117),Z2145,Z2145⟩,⟨(R u121 Z2964 121),Z6384,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4327 u38 38) u102 102),Z7657,(R u26 Z457 26)⟩,⟨(R Z1366 u28 28),Z5210,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2321,Z5700,Z2321,Z2321⟩,⟨(R Z3260 u128 128),Z6632,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z701 u80 80),Z4632,Z7845,(R Z701 u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5302,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2501 u128 128),Z5837,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3515,Z6950,Z3515,Z3515⟩⟩,⟨⟨Z917,Z4986,Z917,Z917⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z5499 u117 117),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨Z2732,(R Z6176 u80 80),Z2732,Z2732⟩,⟨Z3713,Z7139,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z4079 u38 38) u102 102),(R Z7523 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),(R Z5119 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2183,Z5625,Z2183,Z2183⟩,⟨(R u121 Z3046 121),Z6440,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7733 u28 28),(R u76 Z520 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5229 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2358 62),(R (R Z5731 u38 38) u102 102),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3372,Z6690,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),(R Z4719 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z5430 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),Z5868,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3551,(R Z6992 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5008 u38 38) u102 102) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2838,Z6218,Z2838,Z2838⟩,⟨Z3760,(R Z7248 u28 28),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38473 ok38473)
