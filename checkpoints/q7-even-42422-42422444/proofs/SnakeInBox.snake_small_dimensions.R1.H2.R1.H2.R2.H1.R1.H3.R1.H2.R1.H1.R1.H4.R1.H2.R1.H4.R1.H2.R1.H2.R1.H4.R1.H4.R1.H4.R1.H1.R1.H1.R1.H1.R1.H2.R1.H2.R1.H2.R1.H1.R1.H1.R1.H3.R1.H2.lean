import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s36649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227993) (lf 828747003898052630) (lf 57349)) (node (lf 14966579351) (lf 109957874253835) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 9150449846254446313516) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1117019159478976612) (lf 1892455) (lf 1892455))) (node (node (lf 9731907717) (lf 3383707) (lf 1044942876427452448) (lf 9731907717)) (node (lf 88859811120682653817520134) (lf 1053968763756265483) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 1035937872303685684) (lf 128106595131529) (lf 128106595131529)) (node (lf 974931) (lf 134702523793446) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 136348770959400) (lf 127556906319946) (lf 3288604689)) (node (lf 3288719399) (lf 7822338307344378200092) (lf 3288719399) (lf 3288719399)) (node (lf 630801) (lf 9150593966940080570422) (lf 630801) (lf 630801)) (node (lf 3416479) (lf 693629115311538184) (lf 3416479) (lf 3416479))) (node (node (lf 101165808402580) (lf 954863185889493046) (lf 101165808402580) (lf 101165808402580)) (node (lf 101167352135830) (lf 1035933474257109032) (lf 101167352135830) (lf 101167352135830)) (node (lf 999920078253867162) (lf 9150620994035402981440) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260715) (lf 693631314334793740) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335429) (lf 3440993) (lf 6272613645666841002010) (lf 1335429)) (node (lf 15100813469) (lf 1117004867103031372) (lf 15100813469) (lf 15100813469)) (node (lf 55531042054213) (lf 8043735273822407524396) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071984270166999206) (lf 1103512759717183496) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 24740957888517) (lf 864776894657298443) (lf 792723700276658212) (lf 24740957888517)) (node (lf 1333091880732491784) (lf 85768618180636) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129207314784459) (lf 1008926169741606964) (lf 129207314784459) (lf 129207314784459)) (node (lf 958549) (lf 1103512762401538096) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 1008900883859898412) (lf 12013707411) (lf 12013707411)) (node (lf 26941189365801) (lf 9150638988642703196188) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 900822186766958650) (lf 14698569923) (lf 14698569923)) (node (lf 3326221) (lf 7305658325498614562824) (lf 3326221) (lf 3326221))) (node (node (lf 120409073885339) (lf 864793392365174842) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399583387) (lf 1117004865827602472) (lf 103916399583387) (lf 103916399583387)) (node (lf 1576312652513886286) (lf 981894676641169480) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3522869) (lf 7453250294686092181516) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 7453232287984164061210) (lf 4630585349)) (node (lf 11476983971) (lf 1117009265149542484) (lf 11476983971) (lf 11476983971)) (node (lf 918844288368394372) (lf 864791188308672564) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407411962059) (lf 1103489670777962516) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980976582794) (lf 1116978478555529244) (lf 101166210334758) (lf 7527046286980976582794)) (node (lf 129205167022243) (lf 1035913683047710748) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793800333) (lf 7822257256844736544822) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153058410180968632) (lf 1103512763877933126) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10182981059645083369476) (lf 109960223064116) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 864788446912544912) (lf 109955995041832) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 8634085135074296856634) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293463) (lf 7305793433487435923464) (lf 3293463) (lf 3293463))) (node (node (lf 1279039888305586188) (lf 900825483422728199) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356211759) (lf 136347495727144) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 8634058123372137234508) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 6125012668180596998164) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 84668301426714) (lf 13221798021)) (node (lf 55528894275589) (lf 1035951066443415563) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503843527) (lf 1035930175722176564) (lf 15503843527) (lf 15503843527)) (node (lf 7449960495) (lf 1103490771094913056) (lf 7449960495) (lf 7449960495))) (node (node (lf 1433739) (lf 116557292929064) (lf 1044942877098541098) (lf 1433739)) (node (lf 97318390292645) (lf 837755299309240348) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 918834386253217846) (lf 6375989319) (lf 6375989319)) (node (lf 2097374) (lf 5903624711100845686792) (lf 2097374) (lf 2097374))) (node (node (lf 1302679) (lf 126450682724363) (lf 1302679) (lf 1302679)) (node (lf 837769598262853778) (lf 100062269456424) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248486494280) (lf 8265096213702441074752) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3326241) (lf 7305577262904345001996) (lf 3326241) (lf 3326241))) (node (node (lf 1302559) (lf 1035933474257109003) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 7527091331768779194412) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778806307) (lf 1117009263874310228) (lf 6778806307) (lf 6778806307)) (node (lf 3342663) (lf 6494001592850987663380) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548869) (lf 3391835) (lf 6493992586751244533782) (lf 548869)) (node (lf 53330676293661) (lf 1117002667811340360) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 8265042159511796252716) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 1103464381204840456) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1138699) (lf 102263909990407) (lf 7305658340891777351716) (lf 1138699)) (node (lf 127005875364007) (lf 1117021358502264843) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556839325832) (lf 981896874993221684) (lf 127556839325832) (lf 127556839325832)) (node (lf 679987) (lf 134701315194918) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 819749699509993516) (lf 127556502716478) (lf 10805715085)) (node (lf 4228243499) (lf 8265096193911231774748) (lf 4228243499) (lf 4228243499)) (node (lf 12396644405983100600336) (lf 9150639002936354357302) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3383707) (lf 6493974564656153624584) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 1008906381418037302) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 981894675969933352) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 8265060189303468556360) (lf 15101305051) (lf 15101305051)) (node (lf 3440941) (lf 6493974566855176880140) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3391845) (lf 7305631313796454940698) (lf 1597575)) (node (lf 15100813457) (lf 1008922871206674443) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 8634031084182186917932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16644907238) (lf 1103469879031496716) (lf 16644907238) (lf 16644907238))) (node (node (lf 81000833945388945089052676) (lf 954848888546885643) (lf 909828290805055524) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 774704901304713244) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 1117012562409111604) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121147495) (lf 134703731900490) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 1053936877918584843) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605737) (lf 864785690750451752) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972369429) (lf 918836585276473402) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260687) (lf 765686707604766728) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539944263818) (lf 981886979388424203) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103366643761306) (lf 1035944469373550632) (lf 103366643761306) (lf 103366643761306)) (node (lf 15101321435) (lf 1008916274405441608) (lf 15101321435) (lf 15101321435)) (node (lf 3522871) (lf 792710504392294412) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 765696603209416730) (lf 2483200005)) (node (lf 15235113123) (lf 119856096378970) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 981884780365135924) (lf 1630279) (lf 1630279)) (node (lf 1071986469458690250) (lf 1103478675795738646) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 253969) (lf 9060122664) (lf 101166210547750) (lf 253969)) (node (lf 8633913991695749628042) (lf 7084369465202851627036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062962225558880396) (lf 7379562420672666271798) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105565) (lf 16443572312) (lf 2105565) (lf 2105565))) (node (node (lf 10537312389) (lf 116553870114827) (lf 10537312389) (lf 10537312389)) (node (lf 3691421747) (lf 123151745187880) (lf 3691421747) (lf 3691421747)) (node (lf 14161600663) (lf 7822320312737077985344) (lf 14161600663) (lf 14161600663)) (node (lf 3244315) (lf 1044943974328483848) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230805) (lf 954868683179196480) (lf 121506572230805) (lf 121506572230805)) (node (lf 96111964126363120197550110) (lf 819749693805723692) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510288929) (lf 1053954470105088076) (lf 6510288929) (lf 6510288929)) (node (lf 3522881) (lf 7305604288900155785236) (lf 3522881) (lf 3522881)))) (node (node (node (lf 319495) (lf 3473785) (lf 6493992592248802672672) (lf 319495)) (node (lf 11544076450) (lf 1117015861950873696) (lf 11544076450) (lf 11544076450)) (node (lf 48933166964805) (lf 954868679756480564) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943847) (lf 1103473179177041956) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433759) (lf 119856096297000) (lf 127555698294832) (lf 1433759)) (node (lf 130303739125901) (lf 8043645193033766928412) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 8265096208204882935862) (lf 14966972619) (lf 14966972619)) (node (lf 2105537) (lf 7231790284410349322248) (lf 2105537) (lf 2105537))) (node (node (lf 12282224791) (lf 136347495333899) (lf 12282224791) (lf 12282224791)) (node (lf 1387172460461588500) (lf 900822184887795752) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909840411) (lf 8265123235300205346880) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 1044916486805815308) (lf 3162407) (lf 3162407))) (node (node (lf 6375612447) (lf 1116998270033264704) (lf 6375612447) (lf 6375612447)) (node (lf 869298094524989600) (lf 8486322023603420708908) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7181459523) (lf 8634085152666482901082) (lf 7181459523) (lf 7181459523)) (node (lf 3490125) (lf 765693306419363860) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3539291) (lf 7231916392896497319958) (lf 548875)) (node (lf 87046201075363972919820304) (lf 981896878281670732) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 9150485875051465343020) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 1103473177297993736) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 614411) (lf 85771235426332) (lf 828755800930730020) (lf 614411)) (node (lf 1035927981531652230) (lf 819740897712603164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 1053954470104891444) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 134705745051690) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 918828887084204043) (lf 127556502880324) (lf 11879587985)) (node (lf 7449600047) (lf 8486484144393913319452) (lf 7449600047) (lf 7449600047)) (node (lf 6107586579) (lf 8265006138411358617658) (lf 6107586579) (lf 6107586579)) (node (lf 3260681) (lf 6493992579054663139336) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 1053942375476805639) (lf 50031738740763) (lf 50031738740763)) (node (lf 136352328261814) (lf 1053952271081603112) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 9150503904843137646664) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 720652912099065868) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3539301) (lf 6272631660065350516762) (lf 1335443)) (node (lf 1335331) (lf 116557561495636) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 8486484153190006341676) (lf 117111478853827) (lf 117111478853827)) (node (lf 16644907208) (lf 134702523580428) (lf 16644907208) (lf 16644907208))) (node (node (lf 112711552868493) (lf 1008892084880637959) (lf 891802892078989348) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 837755296490618908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996997) (lf 1117015860944044084) (lf 5167996997) (lf 5167996997)) (node (lf 1693419988264583256) (lf 16443572408) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 29139004465171) (lf 100064618266676) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288670225) (lf 981879282806915112) (lf 3288670225) (lf 3288670225)) (node (lf 12544308436063486623764) (lf 954865382295502906) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195157) (lf 1044931879700398088) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236565) (lf 102261292744715) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 119853479051304) (lf 12685107373) (lf 12685107373)) (node (lf 15101321423) (lf 1035937872303915080) (lf 15101321423) (lf 15101321423)) (node (lf 3506491) (lf 882806691430170636) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 792718202718519322) (lf 10000343173)) (node (lf 55528088969251) (lf 1053962168901124186) (lf 55528088969251) (lf 55528088969251)) (node (lf 12027736546106405347334) (lf 1053942375476805684) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1071985919098699946) (lf 1103472078994309146) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647199) (lf 100064886702120) (lf 891803991590617126) (lf 647199)) (node (lf 24741897609229) (lf 819740900799725596) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 9150449851752004452406) (lf 1695823) (lf 1695823)) (node (lf 2007229) (lf 5682227753418909384712) (lf 2007229) (lf 2007229))) (node (node (lf 954848892909928580) (lf 119856096297012) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959873587) (lf 136347495333928) (lf 3959873587) (lf 3959873587)) (node (lf 14094483606) (lf 8486403099391829803072) (lf 14094483606) (lf 14094483606)) (node (lf 3440925) (lf 5903624713299868942348) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638221) (lf 981890281211904064) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356162593) (lf 954857684640104492) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095008) (lf 981901273710936148) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227973) (lf 6272613642368306118676) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368199) (lf 3219847) (lf 747685504979615776) (lf 1368199)) (node (lf 11544076420) (lf 126450683117579) (lf 11544076420) (lf 11544076420)) (node (lf 48933166964745) (lf 1035933474257109044) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 1103489671851704356) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 9060515880) (lf 1044943977012838448) (lf 1187857)) (node (lf 6936768500368374268044) (lf 9150449837458353291292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 9150539923744552026166) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 7305586267904576503816) (lf 3162371) (lf 3162371))) (node (node (lf 10805764233) (lf 864791188308672523) (lf 10805764233) (lf 10805764233)) (node (lf 65425170161687) (lf 1008908577555300392) (lf 65425170161687) (lf 65425170161687)) (node (lf 1558295504352788506) (lf 1008911876358930496) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 6051225687487578062860) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 954873081225707592) (lf 4228112407) (lf 4228112407)) (node (lf 1153027619828400288) (lf 9150422824656682041388) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504007331) (lf 1117012562409193562) (lf 15504007331) (lf 15504007331)) (node (lf 3260753) (lf 101165002375188) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 999900282413105174) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 1035940071326973963) (lf 12953329823) (lf 12953329823)) (node (lf 55530505150531) (lf 918828888695078956) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143526567) (lf 1103490769484300296) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 85765396856843) (lf 828759099465662500) (lf 1663115)) (node (lf 26940786663433) (lf 918820090991149084) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 116554944118836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 134155586912434) (lf 1103490772168654896) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1812111379) (lf 954857688331354156) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 1035913683048103964) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 7527172404258653405242) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 1044925282630533128) (lf 3195149) (lf 3195149))) (node (node (lf 102815008792731) (lf 1116992772206690358) (lf 102815008792731) (lf 102815008792731)) (node (lf 32439015923739) (lf 1008918473160097832) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832803997) (lf 8486457146985404858440) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 738667310608580620) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3457383) (lf 7453223280784909303834) (lf 1089541)) (node (lf 11208532131) (lf 1053958870366240852) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 8634085127377715462188) (lf 117111478853765) (lf 117111478853765)) (node (lf 1630363545429098538) (lf 1103472078591655956) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112711552966797) (lf 1035913683047514123) (lf 828759099599880230) (lf 112711552966797)) (node (lf 102815948431523) (lf 954848888547082268) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495237412451287052) (lf 1053968763756265524) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 141303956185273) (lf 134705745264708) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46731190509573) (lf 105557411659783) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751766673) (lf 1116987273641295912) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330671253) (lf 981886980059775034) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162391) (lf 127555697967112) (lf 3162391) (lf 3162391))) (node (node (lf 10477894764999764770828) (lf 1053944576715079738) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12684992669) (lf 123152013983784) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 9150639012831959007304) (lf 14967070879) (lf 14967070879)) (node (lf 3277119) (lf 76971720032268) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 101165405241370) (lf 11074117765)) (node (lf 55528357437477) (lf 123152013983751) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893181639) (lf 954865381221548084) (lf 13893181639) (lf 13893181639)) (node (lf 130307833036972) (lf 1103473178908606496) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1302673) (lf 109960223064104) (lf 1044931881982099498) (lf 1302673)) (node (lf 11068262641749675245580) (lf 7379535384781250838556) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 909391) (lf 900819987743703094) (lf 909391) (lf 909391)) (node (lf 1153055660864929980) (lf 6493884492663606050824) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1252030384766599174) (lf 123154631229492) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12282388643) (lf 918834384642424872) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 8265060184905422045248) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 6493920523659648335884) (lf 3178785) (lf 3178785))) (node (node (lf 8117414157133615939732) (lf 1008911878976176192) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926222913568) (lf 1035922479140732972) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 8486511196778003169364) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 7305631310497920057364) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061023700435124228) (lf 3441021) (lf 909828290536620064) (lf 9740061023700435124228)) (node (lf 56628540153895) (lf 136347495727111) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286921) (lf 954873077803057204) (lf 5973286921) (lf 5973286921)) (node (lf 958563) (lf 1103512761596231716) (lf 958563) (lf 958563))) (node (node (lf 139277) (lf 126453166161960) (lf 909834889216999492) (lf 139277)) (node (lf 8707709974640019669132) (lf 8265042150715703230492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510190665) (lf 9150566945342316298294) (lf 6510190665) (lf 6510190665)) (node (lf 3252619) (lf 6125012661583527231496) (lf 3252619) (lf 3252619))) (node (node (lf 12416458901) (lf 918834388870463542) (lf 12416458901) (lf 12416458901)) (node (lf 101717107957927) (lf 954868679756480552) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 1035933474257403968) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522857) (lf 828747003226963980) (lf 3522857) (lf 3522857))) (node (node (lf 10805829783) (lf 1008916276754251848) (lf 10805829783) (lf 10805829783)) (node (lf 5570601027) (lf 8043645201829859950636) (lf 5570601027) (lf 5570601027)) (node (lf 1603345245797105732) (lf 1035951066443448416) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3490133) (lf 7305793440084505690132) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 90117) (lf 3277145) (lf 1044919786011836438) (lf 90117)) (node (lf 1318945) (lf 109960491728968) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 7527172396562072010796) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780423) (lf 1117021358502264932) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 13490004101) (lf 9060024331) (lf 6272640672762163413028) (lf 13490004101)) (node (lf 88859811120685952352403462) (lf 1053968765970890854) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514207752328) (lf 1053952271081603124) (lf 110514207752328) (lf 110514207752328)) (node (lf 974899) (lf 1103489671985922086) (lf 974899) (lf 974899))) (node (node (lf 270353) (lf 94567060111404) (lf 15570763864) (lf 270353)) (node (lf 4228259887) (lf 8265060165114212745244) (lf 4228259887) (lf 4228259887)) (node (lf 794697) (lf 1035927976699265078) (lf 794697) (lf 794697)) (node (lf 3449251) (lf 6051252706886319079432) (lf 3449251) (lf 3449251))) (node (node (lf 101165137297544) (lf 981884780365135883) (lf 101165137297544) (lf 101165137297544)) (node (lf 828762948696850582) (lf 1116998268757737512) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999920078253801626) (lf 9150639008433912496192) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309867) (lf 6051252709085342334988) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597573) (lf 3490145) (lf 6493974574551758274586) (lf 1597573)) (node (lf 106113677893777) (lf 981901276059746388) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 8265096202707324796972) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 666609718516678668) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 42334217674757) (lf 864776899690758172) (lf 1044931881579446308) (lf 42334217674757)) (node (lf 1400875) (lf 1035913683047612444) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 119853479051316) (lf 129207314800843) (lf 129207314800843)) (node (lf 958517) (lf 16443179070) (lf 958517) (lf 958517))) (node (node (lf 14161191059) (lf 94567060504620) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622121) (lf 94561490010152) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 8486403096093294919738) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 747672310840082440) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 954865384644313146) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 981901273039798312) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393756454942) (lf 8486484168583169130568) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359031) (lf 765688908372852748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3506539) (lf 747682206444732442) (lf 1409392645)) (node (lf 12013854883) (lf 1008926169741606923) (lf 12013854883) (lf 12013854883)) (node (lf 954873085387358340) (lf 900819985864507444) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407411962027) (lf 134700107235348) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7527046286980775231620) (lf 1116978477548142603) (lf 882806693175001126) (lf 7527046286980775231620)) (node (lf 6862972516324592599178) (lf 1053928081825628188) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 8043618185729653817398) (lf 130305886822541) (lf 130305886822541)) (node (lf 3113076) (lf 134705745313866) (lf 3113076) (lf 3113076))) (node (node (lf 10537312403) (lf 109955995041803) (lf 10537312403) (lf 10537312403)) (node (lf 105564995960976) (lf 112155286732840) (lf 105564995960976) (lf 105564995960976)) (node (lf 1098999269653250196) (lf 9150593969139103825978) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3326231) (lf 882780299661443080) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397525) (lf 900825487650652224) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211743) (lf 1053968763756265512) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338137) (lf 1008918473428697164) (lf 6510338137) (lf 6510338137)) (node (lf 3440961) (lf 6272586620770541846548) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1044942876024799258) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 1053965467167572064) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 1116994970222805044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927727) (lf 134700912541728) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695883) (lf 116553870016523) (lf 882806693846089776) (lf 1695883)) (node (lf 97318390292621) (lf 9150422815860589019164) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 8633995060882726027318) (lf 7449731143) (lf 7449731143)) (node (lf 1949918) (lf 6051198663690790535176) (lf 1949918) (lf 1949918))) (node (node (lf 1499287) (lf 128649974415371) (lf 1499287) (lf 1499287)) (node (lf 1387172460461703204) (lf 1035927976698888232) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549304248956297288) (lf 954868680830386240) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3195173) (lf 7453151215494289850380) (lf 3195173) (lf 3195173))) (node (node (lf 2214846491) (lf 1035933476740448320) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 7822239236948668891180) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181492323) (lf 9150639019429028773972) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 828753600833699860) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155655) (lf 3440987) (lf 7231862349700968775702) (lf 155655)) (node (lf 53330676293649) (lf 1117002668079775816) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161600707) (lf 900814490185564204) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 1103466580228128776) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 106507) (lf 116557561364487) (lf 747687704002871332) (lf 106507)) (node (lf 819750800901554310) (lf 1117021359777448042) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 1008918473160097844) (lf 1663051) (lf 1663051)) (node (lf 13651122103079349665842) (lf 134705745018918) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879456909) (lf 864785690750451723) (lf 891820484265033796) (lf 11879456909)) (node (lf 7449468971) (lf 954848889621086236) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 7379562422871689527354) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 828750301493461000) (lf 3178761) (lf 3178761))) (node (node (lf 50029859676187) (lf 100064618643510) (lf 50029859676187) (lf 50029859676187)) (node (lf 136902151184567) (lf 1008916274136809512) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853205) (lf 918844281857867848) (lf 14832853205) (lf 14832853205)) (node (lf 3457325) (lf 828750301761896460) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3424613) (lf 7453205266386399789082) (lf 1204363)) (node (lf 15101075617) (lf 1008922874092453972) (lf 15101075617) (lf 15101075617)) (node (lf 97926681115941660810297348) (lf 9150539918246993887276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638249672) (lf 1103472078054785036) (lf 15638249672) (lf 15638249672))) (node (node (lf 81000834017446539126980612) (lf 954848892238331932) (lf 101166076330020) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 774704904525938716) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058123378647646346) (lf 123152013983796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147447) (lf 16443179096) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1053936880133685292) (lf 14161240211) (lf 14161240211)) (node (lf 3288703017) (lf 900814488306286632) (lf 3288703017) (lf 3288703017)) (node (lf 46734814781461) (lf 9150503897146556252218) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293455) (lf 828759097586614280) (lf 3293455) (lf 3293455))) (node (node (lf 8043618171440365453450) (lf 981886982677020730) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 846779546229620890) (lf 1053958868151468072) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321435) (lf 8486511190180933402696) (lf 15101321435) (lf 15101321435)) (node (lf 3359035) (lf 792710506137124876) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 7453250302382673575962) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 1035947767908483083) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027628456416746422278) (lf 1008906378532012084) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1071986469458690218) (lf 134700241453078) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647185) (lf 3489988619) (lf 999900283486847014) (lf 647185)) (node (lf 1417261) (lf 7379517370382741323804) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 8043645207327418089526) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2105533) (lf 134706147213400) (lf 2105533) (lf 2105533))) (node (node (lf 14295474325) (lf 116557561364532) (lf 14295474325) (lf 14295474325)) (node (lf 3959857203) (lf 6711312424) (lf 3959857203) (lf 3959857203)) (node (lf 14966907031) (lf 8043681241621995257920) (lf 14966907031) (lf 14966907031)) (node (lf 3277083) (lf 127552476348424) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186381) (lf 954868679756480523) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732417495893667069982) (lf 864785690750517292) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315872) (lf 1117004865827799116) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3547567) (lf 693635712381304852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3506553) (lf 1044925284241145888) (lf 581639)) (node (lf 94569074278532) (lf 1117015860944044043) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 981890277923356724) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943823) (lf 1103478676735262756) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695903) (lf 123154362794024) (lf 1071957878195994672) (lf 1695903)) (node (lf 97318390243469) (lf 8265006121918684200988) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 954863183272247350) (lf 16040714443) (lf 16040714443)) (node (lf 17249018081) (lf 7305577260705321746440) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805764245) (lf 136348770959412) (lf 10805764245) (lf 10805764245)) (node (lf 1499191) (lf 918836583665713192) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 981890278594658368) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 8781316788803793485836) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 918844280247222279) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620096901296) (lf 9150404810258172526636) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181459491) (lf 9150593986731289870426) (lf 7181459491) (lf 7181459491)) (node (lf 3178833) (lf 7231916391796985692180) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3162463) (lf 7305703369191469744150) (lf 286739)) (node (lf 10625756967207516225552) (lf 1008918475777507404) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8338874188302428700867) (lf 7822338316140471222316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 1103478674856214536) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155211) (lf 774704900767711243) (lf 765702100767555620) (lf 1155211)) (node (lf 8486322024707295297670) (lf 837755296490520604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 1117004865827602484) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 134702523875376) (lf 1859795) (lf 1859795))) (node (node (lf 792721505079361672) (lf 918828891312324652) (lf 1044957172494745668) (lf 792721505079361672)) (node (lf 11879702699) (lf 1008892085149630492) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 864793389747929146) (lf 1745107) (lf 1745107)) (node (lf 3293449) (lf 828752500516749320) (lf 3293449) (lf 3293449))) (node (node (lf 50031738707987) (lf 1053942375476805643) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 1117002666804314152) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 8043735289215570313288) (lf 15101305037) (lf 15101305037)) (node (lf 3260721) (lf 6272631652368769122316) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597587) (lf 3359079) (lf 6493992588950267789338) (lf 1597587)) (node (lf 2617548835) (lf 1035944471588290644) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 9150566939844758159404) (lf 117111747289283) (lf 117111747289283)) (node (lf 1925227) (lf 1103490769752735756) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 1008892084880637963) (lf 6494019617145101828134) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 864776894657495068) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167996941) (lf 126450683117620) (lf 5167996941) (lf 5167996941)) (node (lf 206716307161204) (lf 16442392638) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46731190509587) (lf 100064886702132) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362477585) (lf 1008900880973791272) (lf 4362477585) (lf 4362477585)) (node (lf 12544308434414017740820) (lf 8486457139288823463994) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227925) (lf 891813890416492552) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236557) (lf 1035930175722176523) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107357) (lf 1035947767908483112) (lf 12685107357) (lf 12685107357)) (node (lf 15101321375) (lf 1053952271081832520) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 909828289194442764) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 101165405028378) (lf 11074084997)) (node (lf 29140078338083) (lf 1117012563415990362) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736546106338197510) (lf 1116992771199516724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726093) (lf 765696606900404250) (lf 15906726093) (lf 15906726093))) (node (node (lf 81605370723245044590002182) (lf 102263909990440) (lf 828759099868315690) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 8633895967397272535068) (lf 26941055082509) (lf 26941055082509)) (node (lf 647243) (lf 7527172402059630149686) (lf 647243) (lf 647243)) (node (lf 1941725) (lf 5903588682303826657288) (lf 1941725) (lf 1941725))) (node (node (lf 1237015) (lf 123151745187847) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 837769590141796392) (lf 3959840803) (lf 3959840803)) (node (lf 14899789974) (lf 8633977051981774651456) (lf 14899789974) (lf 14899789974)) (node (lf 3473693) (lf 6051198665889813790732) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682637) (lf 1008911876090232839) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926223028272) (lf 981879282806980652) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564941984) (lf 8486484175180238897236) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260741) (lf 6493974571253223391252) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1630343) (lf 3375485) (lf 1044931881311010848) (lf 1630343)) (node (lf 1368103) (lf 126453166162020) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 1053947873035026484) (lf 5973286981) (lf 5973286981)) (node (lf 1076488969238724782) (lf 1103490771363348516) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 6711214091) (lf 1071984266475061296) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 7527172387765978988572) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978770998051014) (lf 8265123229802647207990) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3187075) (lf 675614716802023432) (lf 3187075) (lf 3187075))) (node (node (lf 12416458903) (lf 864791193341919286) (lf 12416458903) (lf 12416458903)) (node (lf 11437512784544503578662) (lf 1116994970222805032) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765570287405265141786) (lf 8486511185782886891584) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326247) (lf 6125012663782550487052) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 981894678989979720) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 7379562415175108132908) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 8634112174264247173210) (lf 15772442819) (lf 15772442819)) (node (lf 3342673) (lf 101165002588180) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 127555698081814) (lf 1106053)) (node (lf 123708011454623) (lf 1053954470104891403) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042021443) (lf 8486421102795223040044) (lf 55531042021443) (lf 55531042021443)) (node (lf 127008828350631) (lf 1103492968507588616) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 85771235524636) (lf 792723698531827748) (lf 1155085)) (node (lf 26940786647049) (lf 954848888546983964) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 1035944469373550644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007157) (lf 1103492971191943216) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 981879282806915083) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 1053928081826021404) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 7822320309438543102010) (lf 1794259) (lf 1794259)) (node (lf 3244301) (lf 6272640657369000624136) (lf 3244301) (lf 3244301))) (node (node (lf 120407194837147) (lf 1116992771199516683) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629418) (lf 112156897542184) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832738461) (lf 8634031099575349706824) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 1044925282898968588) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3359083) (lf 738675007189975066) (lf 872488965)) (node (lf 11476967587) (lf 1117009263874179079) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 9150593961442522431532) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545428901930) (lf 1103473178103300116) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 6346382602072256233604) (lf 1035913685531148316) (lf 7305703377987562766374) (lf 6346382602072256233604)) (node (lf 129204227498147) (lf 981870486713958428) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793849541) (lf 1117019159478976564) (lf 121509793849541) (lf 121509793849541)) (node (lf 140754200461544) (lf 1103512763743715396) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 46732801187861) (lf 105562176487476) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912544912) (lf 100059182432296) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269653364932) (lf 9150566947541339553850) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3211543) (lf 1071957875511640072) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305635348) (lf 1116994971229945914) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356244535) (lf 1035951066443415592) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 954875277900152908) (lf 14967070927) (lf 14967070927)) (node (lf 3309887) (lf 6493929535256949604372) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 999900282681540634) (lf 13221601413)) (node (lf 55528894308389) (lf 123154362826848) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486189767) (lf 981886979388424244) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 1103478676466827296) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 112155286634507) (lf 101166478770218) (lf 1433745)) (node (lf 1351106279510458380) (lf 7822257242551085383708) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 8633977046484216512566) (lf 5302214727) (lf 5302214727)) (node (lf 17248936159) (lf 7305541231908302716936) (lf 17248936159) (lf 17248936159))) (node (node (lf 1252030385236402182) (lf 9060515892) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12282388627) (lf 954863182198259752) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 918839883811356736) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211553) (lf 828743704692031500) (lf 3211553) (lf 3211553))) (node (node (lf 8117414157133615939724) (lf 105562176782400) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171377) (lf 1053936877918650412) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 9150593983432754987092) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 720657310145576980) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205138888510980100) (lf 3473789) (lf 101165807894560) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 136348502524004) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147973) (lf 981894675969933364) (lf 128106595147973) (lf 128106595147973)) (node (lf 958547) (lf 792724801734443046) (lf 958547) (lf 958547))) (node (node (lf 2214731785) (lf 128652189450280) (lf 127556503666756) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 900805694092541980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 630857) (lf 1008906378800791606) (lf 630857) (lf 630857)) (node (lf 3260675) (lf 6272586614173472079880) (lf 3260675) (lf 3260675))) (node (node (lf 12416360585) (lf 954863182198259719) (lf 12416360585) (lf 12416360585)) (node (lf 101717107859607) (lf 981890277923356712) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 1053947873035321408) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 693631312589963276) (lf 3162411) (lf 3162411))) (node (node (lf 14966595743) (lf 1008916274136809483) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 8265006130714777223212) (lf 5033746499) (lf 5033746499)) (node (lf 1603345245797105700) (lf 1053965465221365856) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3539285) (lf 6051225692985136201750) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 6493974572352735019030) (lf 155653)) (node (lf 35736342749213) (lf 1035937872303685643) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161584323) (lf 7822320301741961707564) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1103458883646619656) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13490069641) (lf 100064886702087) (lf 6494001601647080685604) (lf 13490069641)) (node (lf 100617059360931) (lf 1117019159478976523) (lf 100617059360931) (lf 100617059360931)) (node (lf 1044945627757707400) (lf 1117002666804314164) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 811091) (lf 1103490771497566246) (lf 811091) (lf 811091))) (node (node (lf 401425) (lf 94561490010123) (lf 127558248497246) (lf 401425)) (node (lf 7449485359) (lf 918820092602056732) (lf 7449485359) (lf 7449485359)) (node (lf 6510157841) (lf 1053942375477182518) (lf 6510157841) (lf 6510157841)) (node (lf 3482023) (lf 6125039683181291503624) (lf 3482023) (lf 3482023))) (node (node (lf 101165808402568) (lf 981884783653765174) (lf 101165808402568) (lf 101165808402568)) (node (lf 101167352037526) (lf 918844280247222312) (lf 101167352037526) (lf 101167352037526)) (node (lf 990912328639266970) (lf 7822338331533634011208) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375405) (lf 6125039685380314759180) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204359) (lf 3514795) (lf 828750302701420570) (lf 1204359)) (node (lf 123708011454621) (lf 981901276328181844) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042021381) (lf 954857685714108460) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835915977) (lf 1103463281961631756) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217805837) (lf 900805696441352220) (lf 8781442902787499622436) (lf 42334217805837)) (node (lf 32438747504683) (lf 1053928081825529884) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043708269824413548682) (lf 1035947767908483124) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 134703329247300) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 94564711235595) (lf 10403111059) (lf 10403111059)) (node (lf 3288719401) (lf 819749693805658152) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 8633977048683239768122) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 6494019600652427411464) (lf 3211535) (lf 3211535))) (node (node (lf 6862900449933387776138) (lf 954865381221548043) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103366643826858) (lf 1008922871206674472) (lf 103366643826858) (lf 103366643826858)) (node (lf 12913153249393756454942) (lf 8634058121173113978952) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408183) (lf 1044928581433901068) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 6494019610548032061466) (lf 2483134469)) (node (lf 15235080355) (lf 1008926172627337306) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 918834384642424884) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407411765419) (lf 134705744871444) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 139275) (lf 1116978478823964700) (lf 891813892429758502) (lf 139275)) (node (lf 8633859947400709554314) (lf 1116978477548339228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097464516) (lf 837769592960401462) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2105589) (lf 1103512764146368586) (lf 2105589) (lf 2105589))) (node (node (lf 14295408787) (lf 112155286732811) (lf 14295408787) (lf 14295408787)) (node (lf 105564995944592) (lf 116553870114856) (lf 105564995944592) (lf 105564995944592)) (node (lf 14967005383) (lf 1116994970223149114) (lf 14967005383) (lf 14967005383)) (node (lf 3162395) (lf 1044942874816839688) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397517) (lf 900825487919087680) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148527) (lf 1117019159478976552) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018337) (lf 9150593979034708475980) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473729) (lf 828747003763834900) (lf 3473729) (lf 3473729)))) (node (node (node (lf 73735) (lf 3424633) (lf 6125057710773940551712) (lf 73735)) (node (lf 88255274378863047984037892) (lf 1053965465221333003) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 900825483422728244) (lf 1646665) (lf 1646665)) (node (lf 61030076833839) (lf 1103503965234642976) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302663) (lf 116557561364520) (lf 891813893100847152) (lf 1302663)) (node (lf 130304007577771) (lf 7379562406379015110684) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 9150503894947532996662) (lf 7449862223) (lf 7449862223)) (node (lf 2105593) (lf 6124985639985762959368) (lf 2105593) (lf 2105593))) (node (node (lf 100615985488019) (lf 136347495333895) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387172460461703188) (lf 1053942375476805672) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12691900407449987481672) (lf 8634031095177303195712) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3227941) (lf 666609716570521612) (lf 3227941) (lf 3227941))) (node (node (lf 2214846487) (lf 1053947873035026443) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695649) (lf 8264961094718503436332) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913024067) (lf 1008926170010091610) (lf 6913024067) (lf 6913024067)) (node (lf 3195211) (lf 747678907909849108) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 828753600967917590) (lf 155659)) (node (lf 10625612834976808796176) (lf 954875280517398604) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 8486403088396713525292) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 1103469878763061256) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 221195) (lf 136348770959367) (lf 1044926384021225508) (lf 221195)) (node (lf 1035923583015338118) (lf 774704900767809564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081294923) (lf 112156897542196) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 1103512761730449446) (lf 2007267) (lf 2007267))) (node (node (lf 10805715081) (lf 864785695783780396) (lf 1044943978355015748) (lf 10805715081)) (node (lf 4228243495) (lf 9150539909450900865052) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 7822284280641524072506) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 6125057697579801018376) (lf 3211529) (lf 3211529))) (node (node (lf 50029725442067) (lf 100062269456395) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622839) (lf 109957874253864) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 8486421118188385828936) (lf 14832853197) (lf 14832853197)) (node (lf 3506477) (lf 720652910354235404) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335435) (lf 3457381) (lf 720660608680460314) (lf 1335435)) (node (lf 123708011454609) (lf 116557293060180) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115943860034904068) (lf 8265123224305089069100) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136355080093896) (lf 1103473177566429196) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95118293082253) (lf 981870486713761803) (lf 127555698196516) (lf 95118293082253)) (node (lf 58827831861283) (lf 9150359765465805717532) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478159274122) (lf 1035951066443415604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798647) (lf 134705074077790) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 1116987273641295883) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 918828887084204072) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 8043735281518988918842) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 7305703361494888349704) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539877081226) (lf 1008908580172857402) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816283967642) (lf 1117009263874179112) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843423) (lf 8634085142770878251080) (lf 1843423) (lf 1843423)) (node (lf 3391803) (lf 1044931879968833548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 765696604954247194) (lf 4630814725)) (node (lf 1351717) (lf 1035947770391609434) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 100062269456436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458493610) (lf 134705744887830) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 385035) (lf 100064618266664) (lf 127555698212902) (lf 385035)) (node (lf 26941055131685) (lf 8043600157037493141532) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 864791190724673590) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007277) (lf 134706148212846) (lf 2007277) (lf 2007277))) (node (node (lf 14295408773) (lf 119855827861556) (lf 14295408773) (lf 14295408773)) (node (lf 3557187619) (lf 126450682724392) (lf 3557187619) (lf 3557187619)) (node (lf 14899888326) (lf 8265042170506912530496) (lf 14899888326) (lf 14899888326)) (node (lf 3375389) (lf 5534689831825006821388) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230797) (lf 954868683447631936) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732412989545260630046) (lf 900814488306352172) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345490593) (lf 8634112166567665778764) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178821) (lf 6051252713483388846100) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122439) (lf 3539321) (lf 6494001599448057430048) (lf 1122439)) (node (lf 11074289796) (lf 1117015862219309152) (lf 11074289796) (lf 11074289796)) (node (lf 5973286983) (lf 1008911876090232884) (lf 5973286983) (lf 5973286983)) (node (lf 16040943791) (lf 134702523777060) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695919) (lf 123151745089547) (lf 127555160490032) (lf 1695919)) (node (lf 130304007577765) (lf 864776897073512476) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 8486457137089800208438) (lf 14966972615) (lf 14966972615)) (node (lf 17249018049) (lf 6051207670890045292552) (lf 17249018049) (lf 17249018049))) (node (node (lf 10134659209) (lf 837769595577647158) (lf 10134659209) (lf 10134659209)) (node (lf 34638307680279) (lf 954865381221548072) (lf 34638307680279) (lf 34638307680279)) (node (lf 1558297154224275482) (lf 8486484164185122619456) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 5682272791614206427148) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 918844284206678088) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620096901280) (lf 7379535393577343860780) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15772475619) (lf 1035947767908565082) (lf 15772475619) (lf 15772475619)) (node (lf 3211601) (lf 7305703368091958116372) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3211615) (lf 792716003695263766) (lf 548883)) (node (lf 10625756967207516209168) (lf 112156897542155) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1613893) (lf 8043699245025388494892) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 134702523547656) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1269899) (lf 774704907143184412) (lf 765702102512386084) (lf 1269899)) (node (lf 26940786663461) (lf 864776894657396764) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979607107) (lf 981901273039798324) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 134701986070576) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 954857688062918700) (lf 127556637098054) (lf 1204243)) (node (lf 11879702695) (lf 8486511165991677591580) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 8486367067296275890234) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 7305649318299359805448) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 1053942377691824182) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576115739) (lf 954875276826345512) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101304989) (lf 8265096218100487585864) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 828752500785184780) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3408231) (lf 828752501724708890) (lf 1597603)) (node (lf 2885984291) (lf 1035944469373550603) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 1008900881242652716) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030076604459) (lf 134705744805900) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 1008892087766876188) (lf 828755801064947750) (lf 112710479093893)) (node (lf 102816082665643) (lf 900805692213329948) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 128649974808628) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693419988264583256) (lf 16443572286) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46732801122323) (lf 102263641554996) (lf 46732801122323) (lf 46732801122323)) (node (lf 91880723694654925561987088) (lf 94564711235624) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308436063486509076) (lf 9150539925943575281722) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3277077) (lf 909828288926007304) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 1035930178205564986) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559213) (lf 1053962166686400552) (lf 12953559213) (lf 12953559213)) (node (lf 14967070927) (lf 1117002666804543560) (lf 14967070927) (lf 14967070927)) (node (lf 3162431) (lf 101164465717260) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221568645) (lf 3539313) (lf 891813891624452122) (lf 13221568645)) (node (lf 55528894275619) (lf 1117012562409111563) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490512067) (lf 864793387331960884) (lf 13490512067) (lf 13490512067)) (node (lf 15906726061) (lf 134705744920602) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187979) (lf 105557411561483) (lf 792726997066711082) (lf 1187979)) (node (lf 11068262641749675245580) (lf 9150404801462079504412) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 647239) (lf 7822320307239519846454) (lf 647239) (lf 647239)) (node (lf 1941693) (lf 6051162634893771505672) (lf 1941693) (lf 1941693))) (node (node (lf 10256632915856606773254) (lf 123154362794036) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959840787) (lf 864791188308672552) (lf 3959840787) (lf 3959840787)) (node (lf 122059885166742) (lf 9150485886046581620800) (lf 122059885166742) (lf 122059885166742)) (node (lf 3490077) (lf 6124985642184786214924) (lf 3490077) (lf 3490077))) (node (node (lf 6936696433977169445004) (lf 1008911878707740736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175926223028256) (lf 1008900880973856812) (lf 175926223028256) (lf 175926223028256)) (node (lf 140752589668512) (lf 9150566961834990714964) (lf 140752589668512) (lf 140752589668512)) (node (lf 3342661) (lf 828750302298767380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 3391869) (lf 101165807681568) (lf 1122313)) (node (lf 30239724216359) (lf 128649974808587) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899512329) (lf 1116998268757737524) (lf 4899512329) (lf 4899512329)) (node (lf 909361) (lf 134701180977188) (lf 909361) (lf 909361))) (node (node (lf 2214731789) (lf 126452897726504) (lf 12348751934) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 7822320292945868685340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 647245) (lf 981884781036519478) (lf 647245) (lf 647245)) (node (lf 3195139) (lf 5903651732698609958920) (lf 3195139) (lf 3195139))) (node (node (lf 12416376969) (lf 900819990092513334) (lf 12416376969) (lf 12416376969)) (node (lf 11437512784544503578646) (lf 900825483422728232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350219) (lf 8634085138372831739968) (lf 122610379350219) (lf 122610379350219)) (node (lf 3408169) (lf 6272586616372495335436) (lf 3408169) (lf 3408169))) (node (node (lf 6375858207) (lf 981894675969933323) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 7527136367765052981292) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 9150621008329054142554) (lf 15772442787) (lf 15772442787)) (node (lf 3391829) (lf 127555698065428) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 6051252716781923729434) (lf 1138821)) (node (lf 10805813393) (lf 1053954472319729740) (lf 10805813393) (lf 10805813393)) (node (lf 46734412161093) (lf 8633995055385167888428) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 134699301928968) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 24740957921293) (lf 819740903416971292) (lf 7231916400593078714404) (lf 24740957921293)) (node (lf 1333091880732508196) (lf 981870486713860124) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410416455883) (lf 1053958868151468084) (lf 120410416455883) (lf 120410416455883)) (node (lf 991349) (lf 134701986283568) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 981879286095626284) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 1116978477548732444) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 8043681238323460374586) (lf 1728707) (lf 1728707)) (node (lf 3260685) (lf 6494001586253917896712) (lf 3260685) (lf 3260685))) (node (node (lf 102814874558611) (lf 1116992772475125814) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629402) (lf 1035940071326973992) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8265136760400524181660) (lf 9150539933640156676168) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473717) (lf 828753600296828940) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 6272640667264605274138) (lf 1409359877)) (node (lf 12013838499) (lf 1117009264881107028) (lf 12013838499) (lf 12013838499)) (node (lf 954875284611965122) (lf 1116987273641754668) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1630361895557480490) (lf 1103478675661520916) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7526974222789667537028) (lf 1053928081825431563) (lf 792724799788285990) (lf 7526974222789667537028)) (node (lf 129205167038635) (lf 1008892084880834588) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 1117021358502264884) (lf 112713566560397) (lf 112713566560397)) (node (lf 140754200461496) (lf 134703462678598) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 46732801122309) (lf 105557411659787) (lf 46732801122309) (lf 46732801122309)) (node (lf 105564995961004) (lf 102258474123304) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098999269653364884) (lf 1008908577824047162) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227927) (lf 891787497708175368) (lf 3227927) (lf 3227927))) (node (node (lf 1279039888305635340) (lf 1116994970222805003) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244527) (lf 1053965465221333032) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827023) (lf 9150539935839179931724) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 5903651739295679725588) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3473779) (lf 127555698114586) (lf 11074183301)) (node (lf 29140078338053) (lf 123152013983755) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503794375) (lf 1008908577555300404) (lf 15503794375) (lf 15503794375)) (node (lf 7449960551) (lf 134702523744288) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695889) (lf 112159514787880) (lf 101166478983210) (lf 1695889)) (node (lf 1351104630041640972) (lf 8043618171436002656284) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 9150485880549023481910) (lf 6375989323) (lf 6375989323)) (node (lf 17181819102) (lf 630578720528236552) (lf 17181819102) (lf 17181819102))) (node (node (lf 10256632915856606773254) (lf 6711312395) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824099) (lf 981884780365135912) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 9150503900445091135552) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244321) (lf 666609714825691148) (lf 3244321) (lf 3244321))) (node (node (lf 8117414155484147122316) (lf 105559827677195) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171361) (lf 1116987273641361452) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181475939) (lf 1035944469373681748) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 6125057704176870785044) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 999900283084193824) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 136347495727115) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 1008916274136809524) (lf 110514274869385) (lf 110514274869385)) (node (lf 958515) (lf 1103478676869480486) (lf 958515) (lf 958515))) (node (node (lf 3288473609) (lf 136348502523944) (lf 108863999901766) (lf 3288473609)) (node (lf 1433647) (lf 8486403079600620503068) (lf 1433647) (lf 1433647)) (node (lf 5167980561) (lf 8486511180285328752694) (lf 5167980561) (lf 5167980561)) (node (lf 3318163) (lf 828747002958528520) (lf 3318163) (lf 3318163))) (node (node (lf 12416458889) (lf 954863185621057590) (lf 12416458889) (lf 12416458889)) (node (lf 100617327796375) (lf 1008911876090232872) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 1116998268758032448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 7305604284502109274124) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 109957874253831) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 864785693166534700) (lf 5570617411) (lf 5570617411)) (node (lf 13134604253569890156580) (lf 1117015860944076896) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3178841) (lf 6125012669280108625942) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 6272631657866327261206) (lf 286725)) (node (lf 53328528777233) (lf 1053952273296474184) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235326147) (lf 8043681230626878980140) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 1103463281693196296) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 900799099506311300) (lf 100064618266635) (lf 828753601907441700) (lf 900799099506311300)) (node (lf 127005875298467) (lf 1117019160754192486) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044945627757707400) (lf 954875276826345524) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 811059) (lf 1103492970520854566) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 94567328546860) (lf 130857454469230) (lf 9731940489)) (node (lf 3154468903) (lf 9150503880653881835548) (lf 3154468903) (lf 3154468903)) (node (lf 794641) (lf 1116992771199893558) (lf 794641) (lf 794641)) (node (lf 3547567) (lf 6272613635771236352008) (lf 3547567) (lf 3547567))) (node (node (lf 101165808386184) (lf 1008906381149601846) (lf 101165808386184) (lf 101165808386184)) (node (lf 100617260679318) (lf 954873077803057192) (lf 100617260679318) (lf 100617260679318)) (node (lf 999919527894007962) (lf 8043699260418551283784) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391789) (lf 6272613637970259607564) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3375461) (lf 720660606935629850) (lf 1335431)) (node (lf 12953329809) (lf 1008922873824018516) (lf 12953329809) (lf 12953329809)) (node (lf 97926090784102505085681668) (lf 8486457131592242069548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355080093896) (lf 1103466580496564236) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 80999653353768227677749252) (lf 954848891969896476) (lf 101166076117028) (lf 80999653353768227677749252)) (node (lf 32438613270563) (lf 1116978477548240924) (lf 32438613270563) (lf 32438613270563)) (node (lf 8634004080183119200394) (lf 1053962166686400564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007253) (lf 134703463465030) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 1035922479140667403) (lf 12013723795) (lf 12013723795)) (node (lf 4362477615) (lf 837764092583575592) (lf 4362477615) (lf 4362477615)) (node (lf 48933972369477) (lf 9150485882748046737466) (lf 48933972369477) (lf 48933972369477)) (node (lf 3244303) (lf 828755799051681800) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 954865384912748602) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103366643826842) (lf 116554944118824) (lf 103366643826842) (lf 103366643826842)) (node (lf 1576312652513787934) (lf 9150566955237920948296) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3424567) (lf 828759097855049740) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 828755800259641370) (lf 4630618117)) (node (lf 12013887651) (lf 119853479051275) (lf 12013887651) (lf 12013887651)) (node (lf 954875284611965060) (lf 954863182198259764) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 129207851638955) (lf 1103472078725873686) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 139271) (lf 94560953106443) (lf 909828290939273254) (lf 139271)) (node (lf 8633913991695816810634) (lf 6863008536317934354460) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 990904631520952460) (lf 9150422830154240180278) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105581) (lf 134705073340504) (lf 2105581) (lf 2105581))) (node (node (lf 117108525670547) (lf 116557292929076) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 119852807651368) (lf 1466419) (lf 1466419)) (node (lf 14967005335) (lf 7527172407557188288576) (lf 14967005335) (lf 14967005335)) (node (lf 3195163) (lf 891787498916200456) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 918839886428602432) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148511) (lf 1117021358502264872) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510338081) (lf 1035940071327170636) (lf 6510338081) (lf 6510338081)) (node (lf 3506497) (lf 693635710636474388) (lf 3506497) (lf 3506497)))) (node (node (node (lf 188423) (lf 3449251) (lf 6272631663363885400096) (lf 188423)) (node (lf 94569074278532) (lf 1053965467436007520) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528773) (lf 918839882200645684) (lf 4899528773) (lf 4899528773)) (node (lf 13503516619794991923246) (lf 134705744969760) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433735) (lf 119852807553035) (lf 909828291610361904) (lf 1433735)) (node (lf 95119232770189) (lf 7822284264148849655836) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 8043735279319965663286) (lf 13893198023) (lf 13893198023)) (node (lf 2105569) (lf 6493920521460625080328) (lf 2105569) (lf 2105569))) (node (node (lf 12282159251) (lf 136348502523956) (lf 12282159251) (lf 12282159251)) (node (lf 11363716796102272647188) (lf 1116992771199516712) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 9150539929242110165056) (lf 1794139) (lf 1794139)) (node (lf 3309861) (lf 8191020978444014092300) (lf 3309861) (lf 3309861))) (node (node (lf 4228128799) (lf 1116998268757737483) (lf 4228128799) (lf 4228128799)) (node (lf 141300197630113) (lf 819749696892747820) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913024035) (lf 8486511200076538052698) (lf 6913024035) (lf 6913024035)) (node (lf 3457357) (lf 765693304674533396) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3490139) (lf 747680007421476886) (lf 286731)) (node (lf 10625756950164884652048) (lf 981896874993221643) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 8633977040986658373676) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 1103472077786349576) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 352267) (lf 85770966990876) (lf 6494019616045590200356) (lf 352267)) (node (lf 1035927981061849222) (lf 85765396955164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50032947060803) (lf 1035940071326974004) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007251) (lf 1103478677137915946) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 900814488306286603) (lf 1044946177378304068) (lf 11879456905)) (node (lf 7449468967) (lf 8265123215508996046876) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 8043645209526441345082) (lf 6107586627) (lf 6107586627)) (node (lf 3227913) (lf 6272631650169745866760) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 1035927976698888203) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 1035937872303685672) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 8633995070778330677320) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 7305631306099873546252) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3506533) (lf 6125057707475405668378) (lf 1597579)) (node (lf 8265006124671624773776) (lf 116554944118795) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 112713432342723) (lf 981879283478380588) (lf 112713432342723) (lf 112713432342723)) (node (lf 136355080093896) (lf 1103478675124649996) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112710479126669) (lf 981870490002604060) (lf 127554355183652) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 819740897712701468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1053965465221333044) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 15570763893) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1116987274916986924) (lf 1220629) (lf 1220629)) (node (lf 4362477609) (lf 954857684640038952) (lf 4362477609) (lf 4362477609)) (node (lf 12544308436063486623812) (lf 8265096210403906191418) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178773) (lf 792708307113869320) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 1008908580441292858) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 1008926169741606952) (lf 12953559227) (lf 12953559227)) (node (lf 15101321375) (lf 9150593976835685220424) (lf 15101321375) (lf 15101321375)) (node (lf 3440955) (lf 101164465504268) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 7453277323980437848090) (lf 9463472261)) (node (lf 29139809902627) (lf 1053962166686400523) (lf 29139809902627) (lf 29139809902627)) (node (lf 12027736542807803314182) (lf 1035927976698888244) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1062978719843958954) (lf 1103469879971020826) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 385055) (lf 100059182333963) (lf 1071957877524906022) (lf 385055)) (node (lf 26941055131661) (lf 8264961085922410414108) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097415308) (lf 8633941017687197483062) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007261) (lf 5460866824533992112136) (lf 2007261) (lf 2007261))) (node (node (lf 117108525670533) (lf 119852807651339) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187603) (lf 128649974415400) (lf 3557187603) (lf 3557187603)) (node (lf 14899888278) (lf 900825485301841984) (lf 14899888278) (lf 14899888278)) (node (lf 3391773) (lf 5682263784414951669772) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 981890277923356683) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 918828887084269612) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 8265123246295321624660) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195205) (lf 6125039689778361270292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 3187075) (lf 828753601639006240) (lf 1237127)) (node (lf 94569074278532) (lf 126452897726564) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528713) (lf 105559827677236) (lf 4899528713) (lf 4899528713)) (node (lf 16040911055) (lf 134701180764196) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 123154631229480) (lf 891809489148756016) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 8486367050803601473564) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 8634031089679745056822) (lf 16040714439) (lf 16040714439)) (node (lf 17248821441) (lf 6272568599774962565128) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416376981) (lf 864791193073483830) (lf 12416376981) (lf 12416376981)) (node (lf 34638307581975) (lf 981886979388424232) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 9150566950839874437184) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260711) (lf 5903651734897633214476) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 918844280247222283) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620096835744) (lf 837764095402262572) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15504007363) (lf 1053962166686482522) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 1044931880505704468) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3244383) (lf 1044931880639922198) (lf 548899)) (node (lf 10805829789) (lf 112159514984524) (lf 10805829789) (lf 10805829789)) (node (lf 55530236715075) (lf 8265060173910305767468) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108608413863) (lf 1103489669972656136) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1400971) (lf 85770967089180) (lf 1044928583044513828) (lf 1400971)) (node (lf 22542605918217) (lf 900805692213231644) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 1008922871206674484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 1103489672657010736) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 954857684640038923) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 9150593952646429409308) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 9150449853951027707962) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 738665111585325064) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 1116992771199516679) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 981896874993221672) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 954873078876897352) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 738667308863750156) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 738675005445144602) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 1053958868151468043) (lf 2886000675) (lf 2886000675)) (node (lf 112713432342661) (lf 8486511174787770613804) (lf 112713432342661) (lf 112713432342661)) (node (lf 1630363545429098570) (lf 1103512759985618956) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552835717) (lf 85770967482396) (lf 765703200279183398) (lf 112711552835717)) (node (lf 129204361732267) (lf 918820090991247388) (lf 129204361732267) (lf 129204361732267)) (node (lf 5167947789) (lf 136347495727156) (lf 5167947789) (lf 5167947789)) (node (lf 206716307144792) (lf 1103490773510832196) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 29139004465157) (lf 102263909990452) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751783085) (lf 1035922479140667432) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 8265123232001670463546) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326229) (lf 101164197281800) (lf 3326229) (lf 3326229))) (node (node (lf 18143888187405) (lf 1053944574500093963) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 1117012562409111592) (lf 12953559197) (lf 12953559197)) (node (lf 1827035) (lf 9150620998433449492552) (lf 1827035) (lf 1827035)) (node (lf 3244351) (lf 127555697999884) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 909828290133966874) (lf 10000375941)) (node (lf 29140078370853) (lf 1117012563684425818) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520195) (lf 900822184887795764) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906480301) (lf 1103472079396962336) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 105562444922920) (lf 792726998811541546) (lf 1187975)) (node (lf 1351106279510458404) (lf 7084387479601361141788) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 778319) (lf 8265042165009354391606) (lf 778319) (lf 778319)) (node (lf 1810621) (lf 6272523563778688778248) (lf 1810621) (lf 1810621))) (node (node (lf 1252017190627065862) (lf 123151745187851) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12550856883) (lf 900819985864507432) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332425) (lf 7822338327135587500096) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522845) (lf 6272559594774731063308) (lf 3522845) (lf 3522845))) (node (node (lf 8117288054694580748428) (lf 1008911876090232843) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1441187619047604256) (lf 94564711301164) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140752589652128) (lf 1008922871475208276) (lf 140752589652128) (lf 140752589652128)) (node (lf 3162439) (lf 720657308400746516) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 891813892027105312) (lf 40134926016521)) (node (lf 56628003282983) (lf 128652189450340) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166948361) (lf 918844280247222324) (lf 48933166948361) (lf 48933166948361)) (node (lf 24696963120) (lf 134705745002532) (lf 24696963120) (lf 24696963120))) (node (node (lf 3288473613) (lf 126450682626059) (lf 15570763838) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 8043681221830785957916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 794703) (lf 8634058111277509328950) (lf 794703) (lf 794703)) (node (lf 3227907) (lf 6051225685288554807304) (lf 3227907) (lf 3227907))) (node (node (lf 10805747849) (lf 900819990360948790) (lf 10805747849) (lf 10805747849)) (node (lf 11437512780695877238806) (lf 918839882200645672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350171) (lf 9150593972437638709312) (lf 122610379350171) (lf 122610379350171)) (node (lf 3457321) (lf 6493947545257412608012) (lf 3457321) (lf 3457321))) (node (node (lf 10805829787) (lf 1008916274136809479) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 7822284272944942678060) (lf 5033730115) (lf 5033730115)) (node (lf 1053968771877191842) (lf 9150639022727563657306) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3424597) (lf 81369766543380) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 6125039693076896153626) (lf 1204357)) (node (lf 12953329821) (lf 1117004865827602443) (lf 12953329821) (lf 12953329821)) (node (lf 55530505183301) (lf 9150503889449974857772) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071984270166999238) (lf 134705744773128) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 42334217707533) (lf 837755301926486044) (lf 7305703376888051138596) (lf 42334217707533)) (node (lf 1333091880732508168) (lf 1008892084880736284) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 129206375243971) (lf 1117009263874179124) (lf 129206375243971) (lf 129206375243971)) (node (lf 958565) (lf 134705745100848) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 1008900880973791243) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 9150620974244193681436) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 8265042167208377647162) (lf 1728659) (lf 1728659)) (node (lf 3293453) (lf 828753600028393480) (lf 3293453) (lf 3293453))) (node (node (lf 120407060603027) (lf 864793387331960843) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 1053954470104891432) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 8265123239698251857992) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 765688906628022284) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3441003) (lf 828753601236353050) (lf 2483101701)) (node (lf 15235063971) (lf 1117009263874179083) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 837769590141796404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407546245291) (lf 134702523645972) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7527046280383705464964) (lf 1053928084040663068) (lf 1044931881713664038) (lf 7527046280383705464964)) (node (lf 129205167055019) (lf 85768618278940) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793849485) (lf 7084387493895012302902) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905574121656) (lf 134705745281094) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10182981046450943836164) (lf 105562444922932) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97318457409680) (lf 105557411659816) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098995421161226388) (lf 8486511182484352008250) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277079) (lf 74772696776712) (lf 3277079) (lf 3277079))) (node (node (lf 1279038238836817932) (lf 1116994971498381370) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244511) (lf 1117015860944044072) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 981896875664425036) (lf 1826975) (lf 1826975)) (node (lf 3375425) (lf 6051225691885624573972) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 909811792090742810) (lf 13221666949)) (node (lf 55528894341157) (lf 1035951068658057312) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503777987) (lf 102261292744756) (lf 15503777987) (lf 15503777987)) (node (lf 7449960527) (lf 1103489671583268896) (lf 7449960527) (lf 7449960527))) (node (node (lf 1302667) (lf 116553870016519) (lf 127555698245674) (lf 1302667)) (node (lf 1351106279510409228) (lf 8264979100320919928860) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 7822338321638029361206) (lf 7449731147) (lf 7449731147)) (node (lf 2097390) (lf 5682263782215928414216) (lf 2097390) (lf 2097390))) (node (node (lf 1237139) (lf 126452897726516) (lf 1237139) (lf 1237139)) (node (lf 12550824083) (lf 1008906378532012072) (lf 12550824083) (lf 12550824083)) (node (lf 1549291054346960968) (lf 8043735284817523802176) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3277089) (lf 7231790286609372577804) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615890572) (lf 1035933476472012864) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557105825) (lf 7084369473998944649260) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778806339) (lf 1053958868151599188) (lf 6778806339) (lf 6778806339)) (node (lf 3293511) (lf 6493992585651732906004) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205152083120300038) (lf 3539325) (lf 127555698163744) (lf 9740205152083120300038)) (node (lf 88859811084653856798556166) (lf 136348770959460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 109957874253876) (lf 128106595147913) (lf 128106595147913)) (node (lf 974947) (lf 101166210785318) (lf 974947) (lf 974947))) (node (node (lf 139273) (lf 136347495235595) (lf 127556637884486) (lf 139273)) (node (lf 3288719403) (lf 9150485866255372320796) (lf 3288719403) (lf 3288719403)) (node (lf 794701) (lf 8634085132875273601078) (lf 794701) (lf 794701)) (node (lf 3350935) (lf 7305604282303086018568) (lf 3350935) (lf 3350935))) (node (node (lf 87970997764232) (lf 954863182198259723) (lf 87970997764232) (lf 87970997764232)) (node (lf 101167352135846) (lf 105559827677224) (lf 101167352135846) (lf 101167352135846)) (node (lf 999920078253867210) (lf 8634112159970596012096) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244331) (lf 7453178237092054122508) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 109960223293512) (lf 14966579355) (lf 14966579355)) (node (lf 6644359235) (lf 8486367059599694495788) (lf 6644359235) (lf 6644359235)) (node (lf 1603345245796859940) (lf 9150639026026098540640) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3211609) (lf 6272586621870053474326) (lf 3211609) (lf 3211609)))))))
set_option maxRecDepth 524288 in
private def p36649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5b42a8526b847209b2394c45d0aa1034e0698729108a20642d15201a4020aca163c097058d49a60368053010d499e39480d2a46f11fc04347698ed202aa39ec31706851cd642287348e4f019406980650e4e217c39e923702a949961e8820ca4c7023c8fd47db81a61c9c42f87db247d49863eb870a8dfb019404886fd2481497e3e587c907b1497690c821289370fec24d51bd860e46f292dc7d90fcb21c43f25259812e0c4c07744a9813212a2391c0d30e461c9c437885f0e161f6c03d80090895495e0859254895b0264256525580e20c54077525388ea1422928c07f249f47fc109524b83da0234925524d81da0cfa3b8c36f0ee1492e08d924986de47ea923c03b0155491606e8342a483134c03283fb2481490e032924188de113291ed23d01a548fe032846f08a148f6393870f00f91cb639680d2a4770b2c19f415780ca055a91cc0d901d20cfa24dc63509350e561ca9132a46f0dac14543718e1e1fba1b6c37106da44ca91ac72301a509c6138827e90b321dc42c868aa467019414b803f00f1479e0f080d901d20f2c8e5c3cf06851dc603291e710361dc413e8013000e472a8f3c0650e261d048f3523180ca056a3dcc8450f71473e06991cf042548be06c80e90685474e00c80d323a61bd23c1c81b0f051f4642f87d0a45b08ec17b47e18f7a1f823b4c76901a548ae02c922985ce489e11d82668e4b1c94069514981a614248a48722a44b042c19d5223a3fe0832910c06501e6029c03d921f8e1e1c6a157c397055d46e603891b8a43b023c157521b86520f623d6c8770f5948668f2875c8f0321143c0521782220d0a90ac7f30f7a1c8238fc78310361c7a909c10b05d60cea908c315068547ce049810b05d647ca907c22b0bad483643287c2a4170c5414552098d6621d6361886310ee21d23bbc79d10a61dda903c17907dd46e618a91b8901321dc40451a3865e0f4a3d5d1a30f55219643388648e571cac06947f590ee1fd2902c6a306960d92384c7090f55480e1a583628e631cc4438870c8dff041c37f51f98d460d2c8fc520181a6474c3be477b90de1dea3b6c85f0ed947fe3ae870f90be1c3a8fac069053247d28fec06702ad47ee033815ca3f30d8c8cd839ca3ef22043d551a58d460d8c8d286b2a3eb00f403c471990e21c62899c68b0d8644cc42b51c18d16470441351f380b202ea8f4c08f00d208dc8f482b10ed647c6438877ca3c701a48f447698e4621bc38b46ff8126013c05d46fd8fc2034c37f872c8de71da43b886f30dfa1c2c3ef91e2a3df1c9c06951e3a3c601f28f6c0d3089a1c9c8f5c85f0fb547a611b827ea3cf01e400281548f2321c43c846f98df2034a8f2c85f0e791be639e885f0e4d057606987270df21cf40ae47958dfa1e528f1c00908991ce64378738a39b019c8e651e180ce00fc07d91df80f246ee06991bb0e154776422874aa3b705d42a851c7a38e1da28ecc1eb02a9475e43787688e8f21c43a347d790de1f5a8eac0d30e4e1be43ed844aa3a721c439251d18eb2083a8e7d1bb0eb106a604a81a8a39b046c3b7c0d30e4e1be439e81568e7f1cfc422876ea397055403c91c98e72471e437870aa38b1d6c8e1c8710e6147064408856a2c302648b051bf8dfa1dc241ec877107909c63b880d30dfa1caa134c269004209c20d6c095035946f611b827c835b04940d651bb90de1c8a8dcc2390515214633b87058e0a2142439c8730d8546de04a81aca36b11242a851b38712058c1ac83808f531a9c21a85970a751c1e38387a8a337466c3d546bd8d4e1af28d8c243048a1a628bfc3b70b3645fa8d7c6a50c4a1aea8d6c163070546ae05784cea3531aa435851a7831e06ea8d2c8630f3321dc3cc470390ca1c0c3e183d28f7f458c01b47098e121efa8d1c7090f7e0f528d0c3d506ea467e3df87a391021e8a8cec6a70a2616640a5853ca33722043cb516586ca1e6e36191650f3546661ea91978f821c0638088750d85216e42d868a8fef219c3fb4807900e22043a6519580ba09aa8c9c881100d4646403888110c1463e11285d6a31b1c0c3d38374a3170e9c1d4835d058946268c18698a30f1d448c2c8670f35460e01880330bed4606124831b058945fe11180af03b544f6346913ca2fb0edc36c517b86320b128bcc50d0a2245de21380190f9a21bc37851478812451a8bac09909ce102425646c18dd61b021d5c3b107551ed643787b4a2e71ba41da86d8a2e311b47a440018012001400084d508da112c0ab916f8fba45b6422873ea2d7118c3078698a2d31a7c2ff91678d8620ac8b2c86710f1458e11e823f0d31458627484aca2bf164c265515d8d26153a8adc6ed0d81204e4378812a2b3035c072822ea2af30041d88d16a2ab1a9435e515381d208ba8a8c06d021e021a8a7c06d0902021a8a6c11107c20d0a8a5c5090fae452643787eaa28f026427384a4a28b1b0c1e9887510ee1f028a1c6570d1e45062cd83b90db144fe347913d876e44ee2cd86d8a273124489bc56b226b1b0c4039133910221ca898c63f058f0c6c163512f84820b0a896c69d0d6617ec895c863105321dc414512985ae449e361878b10a621ea892c4910ae1448e09581a6a2431a742ae86b68d6b1a7435586b4a23f145c28c8036a23b0d441dd839aa2370cb416b511984f20a72358c69d0d61445e27d85031b89) (ReplayFast.packedGroup 6 0x29c65408a71267f02440479334a67b2104538869f10b94cee43a86b0a67302340459337841206f299ac5dd0c794cce2868570a663024426f87e2a65f024c08480eea65b1b5436b84c4a65716342c2468b8c1220e4345532980b602f2993c05d04d94c9638c87d8a6471134990d26100f94c7e0db80a6a63b0c0c1e883c8a63717b432453198b2a077a235c04108d6113498bd26100f54c5602780bca62716d4988c51b0afd4c3e0fe812503494b5632b84cc8bab15ec89145d18baa1b242e8515b814e4b5410746c1a2b61b04117530d821e453e02a914ea61707c41b78154a613146c2c485a90afd4c1e07c8047096e02aa982c03f00f94a0e2fa9282a60717dc34c52018b321b62206c5ad0b9d102e206840b0d310f9e0478309072e48021efc3e707be1b62980c5130a754bfe286856aa46708cc91991c704f94bf623d8462a5f7135c3f143db87b61b6297cc6e70b5a1b8297bc03b08ea12dc03d92f5a43e02a2979c6530c9d4bc68cf83d2a5df19ac36e488189c222028e8c73923a14bb61dc81dca5d70c5c19f527180de49c2974c30b23dd4b9e37486dea5cb165c36c52e3872e0c243a2877b25c2004c15952e1872e07b40ca5171846a0ac48b88264a5bf144c3d452dd8b92142296dc3f508954b6632a82f8a5af083c05492d58e321d6a969c7330e354b463a281968e3f00ec079871ea59f0d2c1cd52cd896e02a2965c5970a794b2601d8078a58f1c2c39c82f4a58b00d413652c386c61e643e083d2a583172410752bfa2c609b239fd1fd0e7e0a0a95ed16d00314aee101817ea5730d441ce92b7a3ee21ca95ac03508814ac63f1872d0e161f8495852b388f201fa958c07d255f002422552ad8ca64a52955c7cf095e10a290cd21923f94aa63f191d0a54f14b409f52a5835e05428f0d1e10e5d4a8e40c85a6a3d347a403f52a18726065294fd16304dd4a76387807ca53713bc94cc40108c54a5e1fa844c85eb07ac08d91fc85e30bd436a82f0a52b099c11f864ea527100423d8442a5231fac284528f83a202ea946c6530db14a2e8b385fca4f7464c2b5525382461a62928c0a70e361c3c03c524b8802110a923c65505ed1c7e053871f0561490e2c9822e880f101c202869885df016417784c3017d48de0f787e2a46b1b948aa52218dce16b436e51e98e16478639c91fca2f31e8c3cb51718eca1dfa8b5d1e502a91c9e0388726910307bc8e6487f80ca49423b4c08b0ed109c6034827090fb143c8bc487b80e645aa37ec4db0df91bce03586f290ef07948f042af811e0aba438c0ff24a5126e048849a90df0c3492548678116488242fc1e524f5216e039923682af07940ab485389aa490a424c08b248d211e18391e8908b11e48b8407d80ca01f203cc06500f101ee032807a80ff019403f45fd8d3e17f20cac08d032909f6034827c8157022c05542b1811e0ac20cbc08d032d113e035844e889b01ac22640a78116029a24cc0910931112e035844a88a701ac229445180d61142140c06905010a0e034828284ff01a413f415980ce05620adc06702b505560338154892f024424b40a9811602a21b3c6a306cd0d96351836486d31a8c1b445358d4214d2299c6a10a6514c6350853086c71a8c1b142b3811e0aca359c69d0d651ade34e86b68a5f1a8429745ff8d3e17fa2fcc69f0bf117ee34f85fa906f219c42d482b90ce20da3d3c8670f4d2096433882a8f0f21dc3c3474f90ee1d3a37bc85f0ded200642f88008ecb217c3b2473390be1cca3f1c86f24691bc643786f08f9721bc3f147c98f961f223d9c7cb0f651e863e587a08f1f1f2c3c747798f961de23abc7cb0ead208e4128822901f209440747f9904a1fe23f4c8250fd11d5641287549083214c420483990a620e23f3c8530fcd20b6429882c8df7220437d483b910220ea419c88110651ef63de8848903b1ef440e48058f7a20123f9c7bd0fe51f563de87d49037206c423476790361d9a40cc8451031200e42288028ebf21143af46f590e21bd23e7c8710f9d1d8e43887628d8721fc361487990fa1b0a42ec87b0d85215e43c86c28d17217434546fb90ae1a2a00cc6fb00311bde37b80188deb1bd400c46f18de20062911c0fb00ca488a944c39703da0c241e451bd80d246f28ecc11b00ce4762905c0712415480e3519202a303025c8c0517b812e45ea360c6a50d81456e352915aa50f01848a744a581321292061c093018502fe04980be851701c414544a78132129a255c09909550a4e0388292851f01c4147428d80e20a32148c07105210b2604b82c88587025c16142c5812e0b12897c097225d1aee35286ba8a7b1a9c29e5131812e44c2231c07308c502f604980bc8177024c05d40c1812603022a1c6a70a8514fe353853e8a771a9c29d45418d4e1502043c06d010d1afe35286bea247025489141a7812a069a0d2c095034906ae04a81aaa2a3014c8a852858dce1b62911d22300f149462e4847924a14a0e2f98036a3eb1e743c5c8530f15075e07e91f483ab075c36b81d4a503195c1794791860604041e883348efb1e443be527f8cae13123c0c3b107511d2e3c0874a8f77206c3dd43f18d921b5c1f543e987e21b2c1f4474590de1d1293ec08b01ee0b4c02280a6a4f7045c0aa527985f249de0858342a4eb00cc222527384b644b2938c1f901dd49be01a8444a4db)) (q (ReplayFast.packedGroup 6 0x166c2c791551442295c520896b0a1a48143cf87f9134314cc2118a7e913f024c04a89a1113e26bc0b7816b134e26fc8aa86c90d96076a4d3c9a1113e26bc49b896d069204bc8ce89a706ca1e8443686b50ab24f6a4d7c9a1113e46744d386a112da024c04a81d502e608844d793e70d9645549db89bea7cf024c04a81dd0d924f9c8aa89bea7cf1a849dbc559276d4f9616580e101aa0cfa9f1c70510b94f862ac850d140b281442b53dfa6da14ba9eec093012a3fca785c69d267526864d08f0b136a41f64df896d20f71aac7c549b58dda45524d0d07b137e0e3c4da89a0a0f725b43558937069205d40b980e1003a00b404a88d3051641ec83e9079036a3bd480f829704da407283ec8d3012600740168ed31f0a0a5c1368f82a0f724dc83d81b120f141ee469893701260074016809520f206dc7b98ed1052e09b47b8507986ca41de3d0886d0d6541d67e381b71ef53fc60d881b31eb93e460da8f909f171a7490449b5805605bc0b9896d01c2024c01680950d4a234c14583610dca1b7c97c86e10d7626bc2a382090d3218344da82791f0a407c0da8fce9e173c2c91a89be9e1726844b68099012a3c2c0c585878a3616dc2c34f0b835e037c06a92f9045d26ae8298faf036a3fc20c5c09327ba22241dd818b135522267d781b320e9062e9ee818b11120264049808907824be44d782091f1641e40da85691faa41f40b6854b1e1641ec83b80f30aba0fec26d91d4a7bb0254812905304120eec9edd2f9135d3fce7f98fb5a0b206d47da53d98632090414653d7a39205529eac31527a50e6e154887323ee0e6a124c24704921a629e9c23905194bf620092fc867704441f0833aa7a3181422853cf812213743f153cd861a07d48f753cb852e08cc13153c98b86169a9e3c10b05c602fa9e2c111278707ec07753c186260cfa9dfc31305c208ec16153bd8a1a15b2895c5ff22561aca9d6c06f27594eee2ee85fca77312cc2588f5ea76f21d435a53b5865a45129d9c6770e0a21a298bd31708954ec6328865309494ebe2b188050e294eb60398552a75713bc36e532189aa11bc9908450a75300ec25980a8a74f15a424b504380f201ec23c90510532410a9d2c82310f14a9e02592a6a74745d48a393a18ca6192a9cfc52d0abd1cc623b852d0e6201ea9cec11702363d3a398c731027d4e6e2d6854ea73304a48db53978dea1c329cac7c107a91dbe033876ea7270184136539180c200da90ec5ef0d311df617f83350efa48729c7c2ff046a0b34158537581da03741468021010d1be62739374868b079437c815a867b0d1406d833ca71b46143e1538b86ae0e929c4c59b0172077a9c3c5db0bf54e164198826a70716542e953818b2214ea9bfc11f03494df634f8878a6f7145429d53798dda4dde1c79154a6eb10242315373904a20fa223c6a310b910f621e8023088d4dc602d84bd080610fa9b7c3490f420d8a9b6c7f910f14dae2c585150a794da63fa88290bf21a1429753678a2a15029b2c08b011e4d629aac873107618ea9a5c5130a7d4d1e37785cea68b2174420863ca67b144c29e4a8582c60e02540c2bd075529c62c684a10afd298620a853a9497058c2a74a358ff221ac3584a19901628163fb85309043218c358481f903e20843fa88b990ca14c434086b08cfb19f445c91f70dca2a1434e8872931f19fc2fc48b99172263c2db8a4a931f19f445c859f0dca2a1434e808d012244d42b748b98cfa1b9454286e714c2023404888b91496281451a93330ab2202c432898e940b22e45258a190cfa1b9454286e714c21b24046809114e2218c4c7855d0a7614f450281450a9e15348ce843502c205bc8a381a720ad29c633e86e5150a26ce34e8700931f22e45258a190cfa1b94542869d0d961b1435a898f14e21a6499e89b30dc60e9432d864315024d749b2533d811a023c1cf86830d6129c6046808f068e0d5c9aa4a198cfa1b94542869d011a024428591350ae122e645c8a810a3619f43738a610d9215fc2508a1893c314542bf48b98cfa1b94542869d0dce298437489e10d920234048808f10f221cc3aa883b267218f445c8687073e26cc493c1a111ef146c2c0467d8cfa4cf4406884111ee29c233ed33d101e19f45308591146a1a8443c48f7a67a203440887b30f16203c9a288f70caa249a9a2c08d0116023c9a586d9268a249c16d832d268e27829a2c08d011e0ec49a248f7a67a20343c5808b011e0b6c19588f6a6cb0244047863aa6c70ec436c520da41a0f529b0c14b0a794d6619682daa67b4d6499e535f827606fa9aec84110b94d6633e8a6126b20234048856f26b7167c2e75359811a02442c4859114964ccc51a5357857a192a9aac39f13654d4e3ab86c2a6931a8c439834b23ee0e7a33ec67d267b292c4b0c5b70dc119f69a4933d0cfa22e4046809112c21b6434d86a710e628d48c9933292c3023404893530ae2203c43c86a312c14d4e046808f0cf61a2443986c323ee1d5c1cf933913660ebc4f0467da6924cf404680910cfa4d462b7934f8b3e1b8233ec08d011e20448c987b310e619f434d839f0db20ecc4d9534d857a0e929a5c69b10f14d26370859f2692292c2c68a1989fe28629a4c08d012215bc407887909fe1a8450c859714694d1e1d79345936625849a1c34b073d4d0611d82c4a67b4cf427f8a190ca6) (q (ReplayFast.packedGroup 6 0x93412b889512670d0c17848bb8d4a1ab445d86e50dbe1b8435d85470c1a1a62451d2351146231246bc18f0b0e295a451c0950b0e295c0c7905291171a8c4b543c781be035444e899d078a455436486eb27e608bc1e38984878b05cc0b7888a8683062c4d3889f0056037c07080d5005a02542c38341078a063c45192f9045e43d44e886a50dca1b7c37086bb22aa151c2a5817502de4fec14583610d3218344f4806911ae25cc49982091f7a3bd481484711edd235e1dd88d704f2278a4f4c093012a407c7e081b71ee527464ce83bb13d1228e374889f0316161c1a089a7078a063c04c809326ee26741a892f9114627444978a1105522a2c4e38e538ca6132a4e3c9c714d9284604b8095073e394c95b49d194da243432b89c789fe2882486c3b50126007404b802d115f09b417c48a3a6ee1b7c810831f0cb6062c53f869f10a3214442e43c5913a23141dd88a327de4dda1a0ca57130a4a541dd9155071e27420c5c9a7113e1a740c583c51fae3fc41a08397031e24342c392f9115e3e348108fb9063e21749f5878b0b2e0b6c0528a10921b161c48e434181be038406a8093012e025497c9027068208bc4e38597234241448268f81205a0b3c1e8890c938f43d427f89c6a04f038406a833f2041409642e882d0bf1408636b86c907e205cc1f74fc38126025c04a8f75204206dc7e14ff7908218e24e3c9c7077625e27f9c2f701c203541a14ff183161b4c04b80930dae0be47f4c01d005a09b27ebd07b11393f1e9ae8638878b269c44f8153078a2274355835106ea1c1e38386b2878b0f1444f4a35831e29421e2c3c50b0e054c34e87010d861e943d9839d031e28d44c24587813202542c34f8d8dae1b240b7816b07d926ae0498095135528d63558374929717742fd488b812602547c6888a915f4fd44a543c7812a22744b98989031e082481343c586a20d2c499418ba7e6269c44f818b078e22bc4a593f3130a4cf451a92f9148a4fac7dc83c527f53ee60498097072e3e8c0da8fe8946b024c51a8f8d04564fac7fb81b51f713e367f88fd7036a3e3251ac093012a41847e38f7b27d606dc11590269297227c4d388af130a1aac1a88153012627441dd90a706ea3fc41ce87ad0f490f1e0c5933d134e227c1e3894b25f2037c06a822f1469252e4a58ff325f246827f9c1531fe6063c04980951f8e3dec0db90a721b53fce35583510d3a228c1dd83750e021e924a5c6ab06a2054c4a588a307764ffa4a5c18f27f605cc9ee43c7878e22d6377920e911741d481343c783164cf44d3889f012602544a58173116a0f1c4ec8ff2878f4cf40b988b528021aac1a8818f02a646341e2c09502e205cc99e8099012602241e283c727ba15642ae888b0dd21b842a58efd20ae3de47e29055007a03cc03d84db237522d69f688b49297062c99e89a7113e28d4374894a946b22744ec818f27f5252e1e7933d02a60384049802d012a40940ba828b276e063c9fd894b145625642ad813b1e9e3b7c8bc8fbd007603cc03d83c7249d252e0c793fb0d560d4499e8a351116252c370854b0aba41e47b7c0990126022404b8095026e04c49fe8f6f1efe3dcc7688f751efa081c9cb53fd8132022404b8095036e40848158ef5203e40a4079939780f608dc1fd9396a7f7024c04a93fb1f9528d62ac8a3527f94ede34e88b5276e22aa812d40127da063c0498095204a3de40db8fc4a803025445a8a2b12b2063c09d8fc4a7ff0dd435887078e0e21b28c6c39d231a1eba9fec093012a14342ac853127f740b40db8f80a7f300ac00e8150a7cf1ecc1ce45d38b5a174a0c5c12f27e61a7444f818b130a0d448b289508317062c44f812f27f1062e44f89a702de4fec0c793e702d604bc0c553e782de227c1a893e7025e1a741da9165012a025c82380931ef20074016890705a209bc81a53fb86a204bc34e916511354f9e9f389a702d605bc097889f02a60fb49fc818b1136228c1dd917883170d449f9869d0316459449f53f98d3a24cc9fbc34b22c94fd60b5816f134e2614457818b13a14a561dd9294a7e7026404a93f18a3616129f7c6e911454fb6455855921b94f9e04c816b005605bc4d3801d012a0544289858527ce24cc44d818b0dd224fa9f3c12f1f5e227a94ac6e913a13ebe1a5869d22c9273601d807b243e21224d3c89f02a6024c04a9295134e4f9c4e686c90d963eba9f0c94b12b24f844a851798d560d441b2917906e94fae51285591489299e51c855914cd27364e683b727d3087c1f653e78126025436986d51f5f076c0b581dc939b1a748ce8093012e43747d783b905ee4f6c18f91a1228a27324ecc9810ab226224e6c9cd0ab227629edc093012a165411081da9f5f43748ce93db1f5e436e4e6855925f227627d7c6ab06a2024c04b80950776429c86d8faf06ea080c3d287a703aa1e643e1812f07a60d941678906a7b746744c0855925f226228d0d0f50ab227341dd8980a1eb27641dd8988a1bb025c04a905921ba0e5c87a50a78d560d441dd91a0934f4a5444f89a70daa1b2c1dc83b7214d4a56049809502e605bc0ea50a78132024c00e809722aa26744f4892f0776436c7d782a905a22a2c94a90a6934f467444f8093012a269c101821f02d605cc0ee86c922aa267452089e90d4226be1dd9198934f4674049809503aa076c097816f0d92) (ReplayFast.packedGroup 6 0x143436188730eae464c41d93330ada02744bc80a5091e3dd47b681bf037a0a9c09c8133257a217a04ec4dd031e22140498089012e02542c9848d132a0aa424a8f751ffe284404e80a103e61a1c1aa83530c721bd43308724915725cc4c2818f0132024c00e8097012a411c7bc82a9014a0b444ca8979255a40d244ac5132735123604c80931ca50f7e21185f8873708944c4839b07bd0f163fc852e87371aac11283b7012602542cc81dd025e256483b920484d7024c04a826b078a12341db839a891b09ac7eb43c5878a12342e083de8b0f166c265448d878a1aac34e891d11550f7e1a8869d012602541db821f03b607542c7812f22ca3ef21e2c5c10d3a024c04a889d076e0f144ec898110f21fe410f81db03aa163c09789a0878b0edc04980950737166445d426b86821a74133818b012e025444a826b13021b0c4b98757130a063c289839b078a41341548994878b144c3538093012e02547c0904d014a0b3c168897920a240ec2cb87a90ca60f7c8a88184873715744bb87a912f202940df81bd025e080c0c0426b912a17041a0869d04ce1c04431839b078a1ad42c393eb031e09aa1e2c18b04ce0d0444a839b0d3a22fc43988330d861ecc1a886ab078a0e740c789730a261ba424643c592e6062c1338341112a0e6c34e88bf10e620cc35583c5031e4a54289848d8aa21b7c224865b0cd229342ed8606878b099c1a08895073609ae1a083511422062c0708093003a00b404a86e90dbe19a4149826b07890e6e34e88bf06a21aac2e0890712e60e6c86e855d09190e6e439883b06a20aa42ee839b142218e40c7865b252a1b7a483c6c30f1e21cc04c809514720aa42ee8a110df6063c2858a252656161450683f1014a0c7c16d48bf8d561a7404980950e02218c358855d1462280c4b9851314921ea40c78a17014a3de2246c1af012602545338a0712e6144c45f87a9091a3de244ac2670ab2024c04a8fb511710d0613389090682246448988950d56024c015801d012a269c490890702a204ec1158fd51f8a06cc7ad4eef8b12160a4d3c69d123b156499d49138d560edc112892112261434777858f1239244e2ac80990126025435888630fea14c4297812f03ba166c48984b709623eca1a0c90904ce062c0708093005a02544b9891d0516269c1a0890906a21aac0c58095031e400481f836f1469269e4b9891d06a21a7404a8599112a063c800903f0d860dbc9f34341912a0edc0a581dc84cf0e3c1a08267134e41ec4844eef81320254285850d0b0a247250ec81f0b95269e477831f07c61a74380884d0cee25b632d86de91df024c04b8fe905e123a6416879c91bb0d241b24267871e0d0413388dd12d908961db8093012a0892472c6ab0d65237646986ab126e095c468c349234922462c8933c891b029450e43c79f9a06cc7a9433b891a123c8e94267871e0d040c58093012e02547d783c7134e099c448833b1f0e4fe44b9859711d223740c780a51ee90cee44880e1005a0a2c1f0817d11a2063c474858b0b124fe447288ef1f3e15647dc4267805a0b2c00e82671dde0384016828b0596025c04a903121060cec7bb908e8677025404b903101c200b4145833b1edd3bbe070802d05160b2c06a809704ae3dec7c98eef1e360a6c19f90b29ddf03840498097052e3ea47778ed706763ca4783836f036622727c9c17d02f63e1c44d4f7b8596038406a8093012e02547e88f749eef0a64787817d1eed269e07082cb01aa0cfc4d343c59ef60b441e290369ef73db47b9836f1ef53bee3558351146b28d41ce49a78596024c00e802d134e0e5c7c982671f2d269e165801d005a269a468c0e1005a0a2c04b80951ffe40f482290491df60dbc4684fa9852e0a5479248d1853223427cfc093012e3f9c86a90b71f3e3ca40da829911213e4e16882cd1f5124063cd9202878f0e3c1a08faf12020f1a7bbc097211e3e4c19588909edf3dbc7c9889c92034fcc7c586ab120222721e3c2cb003a00b41e393e5134f3ddc13389a6878f038416580d50126025c04a8f75078e40c47e8c2d3067e41127bbc093012a0b441668f769f2f3e5c167909a9f870aa45084583813202542d585829f0f025c7e18f87036606d47e84f879f86024c04b8f5703623e1a7c9c093012e3e4c0d99066946b1ebc43286b2917f28d445f42258b2a08940ed48b98d3a156443c88570ff222e27d7c3b70126025410f93db03aa076c097814b0b1e3ebc7dec69d27c13e361a489e993d20d927b7d093200e0dbc84149e98d461e6a4f1c4910ad527462868530934314c4286898492e7026404a858b12e524060c7898491af4c244c24341831626fc1a0890111ae2312480c093012a24042cc859b0b1e29045108a570d424db44d0812f043e07524d0c50d134126ae29883650ff71e843fd49a78126025c04a8f7120620b3c81949738a2a1612480c3b70126025445dc21f03b50f1e00e802d04cd0d064ce835101c200b41a0828b120225ac35183c7049a22263cd8362878f025453f825b078b40bc1b78ffa868324044b591f904b629fa0c5c9a703160d041e383c5136a222446248a38dd21b8244fc59f0ad9222604980951356414c0b58888878b0e3c1e288c4878f0d040c589a7113e00ac0a980e101aa024c04b802d078e0d4445183c5118a22441b0889b11760dd43d2879906c6)))) (q (q (ReplayFast.packedGroup 6 0x140c46c8a69144e156c20a85350d6d41862378902a0ab119431850298b2e4c02481c50312063f5c46c8a6900e601b40138a270ab640a451950538d060d92814cf47264e40a48264a3380e601c451990d0a09b11e4858504788f24452481cfd7120640f62328f0c8a6b218c3fa8534a0530a5c4754ff98fba47ac8b691ef001a47f27f8c6930aa13f9e2ed85f89fab0c343b84f97a3ae09fa7c7c79906d13df62cb933c9e1b00a400d844293b706dc4ed4ef59dea40a40da8f8e9deb06dc0d88f7c9dd70dbc18683449dd3195c05c84ce9dc30fec24b4edf83d64732769c8631da31e641b14a2d84b6480a4ffc9ff1dc23b3c0d98ede93ff27fc76981b51de927fe0db81b11da1277e12f85fe93b702a4969813e9317140c4c3496f802e001c991495f84b60d8a481c073120611bc23a8ff8920701cc0368eeb08ce3ba247ac70b0fae112a478d3250151236647a807300de01b42a88fd7246a142c1c789031192238435188f112be2364241841527bd257e039806d0052006c232842108863d0c237910a9207039c06b807100da006c013826d12063c8c78b82951fcd240e07380d700e2006c013826d1206422c14d8ff09207039c06b829705320d0c85048f5920648d41c688f492074de44818931871a48d2481c07300da006c013890312de1224312826d1262257c4c5825b0d463f542e480d701ce0d0c039806f00da427c788900920d2426426a80ff02f23ddc7ef916d022e4c2c537815913be270e1a492c292df240c07380d700e601b400d802704da25bc23684791e2a0a541a18f2c92df270c4a089f912ea27fc2e4834904b60d8c491c7990f82244e19783d8920728b4786890301ce035c00d802704da0d0c82349038a4a1abc07380d700e601c4037806d0052006c013904d0912120c312844504da0d0c7cb86b91246255449d85c9065e41b4842855122b2244c8a189029247006c013826d124625bc4ed89df207a41461a48ffe9247035c073834309aa03fc519807300de15447bb88030ac61724197807120da42148ac9143124541363508a33138627e4824c5c9065e3c768cb83d888d70fd42354f0d80da01c406b80e706863c7400d802704da3c34197903d9276096c4ed4a2d80e601bc036903d091218942a8850b1459411e039807100da3c84822d089053642ea81eca331fae27c2519c07300e201b423684791e4128b67eb897d1466251c516903b8d5a176c3519037869244ca818c07300de1542813c3492043096c7ff48f58dca1aec039806f11d6233446483490d46408446c862511e223d42ed86ad0aa2142c89950218aae3f5c4704a6fa2ce4e1a4c5c98b04f20cbc4ef498b865e25ba4afc98b04f229ba498c93104f2257a803c295052e3cba7ffd3871ff723a41b14ff1868642f27f3c3431e5d3f5e039806f0a2615427eac98704f2297a7e8c7cf084d3f161dc93889f87045c3b74fbd8dca1aea7dcc0e701ae0d0a7dac3af07dd248e12b825b12453ebe2c786d89f531fec9024f9f80e201bc1ab83869f2f01c40368f1f21720a6c8434f9385320a5c84c4f878036009c1364f7b80e201bc1c248af8da222ba7bbc7110fba11bc2258f6f801201ea7b6c1e726393ca6379827e9e37467c1ea424b8d261a5c1254f0786ae3bbe1d883a69ca70fd4234844a950f08cc533c30f04fd295e2cc853a949b142494e87ee949313bc2314a318bda1942512c61727a5285e18c82e5067d284625e8a0d88061292503c119036a065a2bdc57b236d27668d8828a936b0ecc89d49ab83ea0c441e649a180ce07cc395499d8212071405d44118a3a104434c49958afa451a4c4c307050526160f881549303041c0434979a41a1ada4bbc8950d3125ce08f91b6912b13ac3208411094d174e37388910ba605ac44a495b90ba210431b49219082203248ec3af27152466037806d045605fa489c91311e2095c4ad491384be0964464490980e20a3401680ee920f218c41485f89203201c0de48d7875e1b6245fc5130d3122ee31586ba91571a1c1b3488d8842222e2ee85f891131a0434189aa910b107c2fc468b8cba178c31b45838772195c05c82f6891f007c93a435380b6030a19dc6a312010a9e85a90c70c6a433a152c825109d09ae12682258d46222204ec09d06a641f2051c69d10e9027e86f8fb7059e43a204ec267013e1bbc8aa809f044a09ac04e8267125e23140518593054a160c52b42a5925e08944628351031e0a947e18a8a854b0264049865322bd028e049809514420294777888514ad027e04e835304ce09ac1a8848f0d1628844b98a57125e223404c80930112007404b802d012a29fc4b5826f04be40d47ca90a9212206440c980a3013e0a94153833a910b063c7bc468b8132024c2cb868b1ca62a2a345c92f11160aa44b98a5710ba28443c586e9031e23141db83eb063e25ac53f825f05ad123e04e8353125e09ac1a88a410d42123c345885d1082221454582a90dd21b7c32d86390bba29fa44ec6ad0bc644ca442c099012e194c32785d90bda44cc3568a868d17026404a850b0a1a4cac52b448f813a0d4c4e3448d84b217fa1cdc6ad04f21a2a1aac5db0d3e44ca1a9c6ed04ce45521a0c02d051509ae04e8267136a267209cd3a50b950276133818b01320d04135839b20f622744c488ab11ae2604442869d0126022404b8095031e) (ReplayFast.packedGroup 6 0x21cc3f3919309fe12e42b788db082a108c48d92a3122d4a5631d859f107e023404889e50caa4a543c291930ade13fc4e785ab11b528a651482d8a52b022c047890b142a2772514c63b1452236c36986c70b9d28a627f883e942b097c16e4925924a258e32a8a7491b720fc36980910116023c5328655123e297412f82dd0f121e143c6918523261fa425c8415084628a446d8541025e0da246dc08d0122142c28a8571148518ee41f86a30d8e024404788db267e18ec31e865b0d0a1b742cf9139148e13fc2d58a5c922308e414548db8d464d7216dd12705b520fe41f86a30d8e28543298a7526ba4a7241fc9631222195432b8a1b267e177441f88251086236a4b1c08f0116097c16e89458f1e1a8c36149119222194c494933f0bba20fc4128843118d250e1ab837e9087096c2fd42d985b24b0c42189430cae13ec4a2484392ba258c4a284ff1086255a4b1c2d90cea1a7c048808f0ca64d544b1484390861b4c3639294a587241419588caa52b16a42e7484392ba1a7c43c8843128a1b4c048808b0fd2203c94a84b890874b4c4ab894f2586252436986c7011a024432987a912ba258c28585cf267e167c421880f0ae54b0e04680912666203442092c3011a0244999880d0fce022c25c842312b94b4e4a7808d01224b4c40692d72666252296bc94f011a0244969880d0ae2142c3d484ff12894b4e42084ff25872514329895d267e258a94ac08d0122105421189490a76142c28a8571129d0b6646586c712da022c04792950cee2414426878705b14ab636386dea54714549c042d992ba096416c529d8122023c4b6863aa52b19544ae8963267e20f44268676a51f09649c35275862a0a420a0c52d02814946018801f04d91c8e391800300224c5a921c109251d48ce1f0822ea42708e414751f98022112a8f1d3b10c95478607e8f28a39b1a5c1c151a58e1601ea8d0c3f5089d1e461668790a31b13ac18d86450ce53ca64b78f28931308dc4c4517b8a3616dc2a651798b6e23da8b2c6e70dc1457e02e8150a05b4404883863521bd3e4621193ba881b10347c8902ca28704442e84dcda70e17ec2ee8dcc9de311bc7785047821e0d0a422d047108a3d2a88acc7f1b2e04ec57d504788de411a797c03b1e5d0a9615286768af704ac2bd510d84660c3413e50ef820e4c52858c2e1244d420e28a8580a09b07fc9bf50458d32101c81ec5f1006d3e061fb84b1092d3cfe3098a489e6f09048bd4f2f81e649424e4d04505322722786c6530be6127c3244f019e023c34554825b15553c3612b8259157d3c065468aa104be2a3a779c2bd05e53b7610f83b70dd20fb276dc68d0d2646c418a828c94cf023408d81eb23a5289e8f5844a920f1aa42ed89070d65075e3028a6680c7075c031846f00de01b42368ef29427166c0ef47658e361d94132498b8b2e1502447c1c5034d14be286852e910f010c88a453583be069a282c57d034d13f6470888f02762322031c1d708de018a206c1b703623e02031c1d708da14d4097806f00da018c0bf43e38dce175a031c06d03ae018c23284671e86420c0aec6e70819018e0368535025e3cdc08b81d709aa119c7a18f3f00da039406b8887045e3b6c70e80711e46018c186836f03e2262c0ae850509fa04145098f2f144e0f8a76dc08b011a3b740e28f00910f01c40368f2300c60f847978f3f060204141b781f102ba0e24443498b88ca01c403786d31e1a14f44c58697070d28ce0f288a7822e47f2177c1f323f9075e17780732162229c17780731db6075c23c90ee83af119429a82ef00e640f451982990602075c38591d71f0e4134119827f0c0218aa81ec073208d3cf69b5843e9e6707cc0aa4eff865a0f62778c47522193b6e1f08fb8944f039406b859b248507460e886d893930a5c84f48a7939214d2177c07300da14d479982ef1e8d0f960db83e48b9b023c11b86f487cb03d405442ef85de1494039806d0a5a40f47a042ef80da01cc037812f01ca00945138f3d1db60bbc77f81a7038a05fa177c06d00e604bc5138f3d1db6386423280d700360bbc05e80bb1392229c778865700e601bc2a98f7d1446063c4d183b10db20f942e691589de301cc03684c108e63d02453cf7d114d2726036806f025e05fa177c06d00e601bc778811703d647f439d91c31e7a3b6c09781af027e012c0248f411e2a0bbc0bf49158b324cf2177c0d705de01b40398e1901ce00a400d81d303a21b641f292131e5a4cf44e4843f0172245279ec06d00e601bc77881171e7a3bfc0f591e122753cf6021806d00e601bc778811700e23c840728025034e06bc09f872f0e723cf2513c07300de4dac2a985a911b2289c2ae8a3ca277010c0da813ea10700a400d859121053cf69858f3ca22b06dc96b49db808603d44ed50fd8b2e150a87ac2d30155437643486b6a1b7168c40e8742a1ab4a8c3ee43e39f720f6e1f183daa1a308cc13e50bb8552447285bc7a106d142ce8fe8743103a169a79bc0731e6e42c6237847921f942a611b8270a14f097c849c369212323a42ff508f860e478a844c2972465272619689c8a107164c21f4f3780e601b4799846d1e6d41f62899380a0f307941095077a0ee237229ac53520eb16b49d650678cd21b7a830c1a112070d5c1d345359fae240c28188d914d201b4513855b20c214d42338f428a6b)) (q (ReplayFast.packedGroup 6 0x2e8aa86c3b3074d17ae9a7856c832b1a8c42b91851f2201241a48879101e40dc2f581948bd317141ec4195a27220dc89281ef0bd204640ca550ba9c215aaa84c6ab241106560ca91dd0031541e89a93bcaa0b058c1c354c9a9924e2aa81c50d224954062a38698a9ff124446d533b8d861e841b186832675249e2db89268e070cb438154fd82c65222a7dd1750a9953e619582d6a9ef0d741d254f59a02155c66e4d499a923582a79cdeb0a1a376a991d323190a32c42ab8c9ea64753cc991855d18f153ce63e855b192d35262ae8d48a9e333a42ad8cd6a9df024c04c84caa9db536c1d254eb812a0e9aa74c4a929cf13a427594aca9cb1a7499254e3874e0ea404b94daa9c3167c45154df812a025c1d454dd8766536c01b819d074d536e1ae835f006d536604a809303b9535e1d480970dd2462c1d494d586361b7aa44c35729120e1aa69c3a51e521a62a68c13f238a083aa67c873232644929aad3550ad9533611183eea997095c1b154c983120a8c46d54c78b324c02a62c1890ae1530e09d90b6a9831a8c42b885d230a1e2c7c8911b19de52fe151938aa97b155ca2f54bb84ae3e42a14c6ab285152e63e083d8a96f526c0e054b58d524822a59c65b0ced52c601b835d20894dee2c5937aa95f0b4c1b454ad8dca1b72a55c5130a99270e196825f138544b689688630d0e3b42a54c6831ff5529e02b80baa94b1b243704f8f9f1e1adaa51c25f26dd528610485caa93f04bc99e549da6a64db2a4dc6a326a552664749386a92f097c12d8b32a92b30cca1f8cf8a927097ca3d45f18be21a62a48c25f291f096c59c54899e6e0e92349c693291152360e38540a917097c5985345a68a0ea2a44c2870c454d161519344a90f1a541d2548586ae4bdaa41c2592845520602f8440a8ff095c5dc547d8b161454030805d0a8151ee351936ea8f30ca48a254778d463774a2c8c26a8eb46147c854738d461c025f1c6a319d651645f147038e061acaa38c3570759511e18f9446a8df096c4e1546d878a222a417c421111a0f161e2882ea8d7097c12d8b28a8d3103c2a651ab8b3646aaa33c1cd05f151968b3888aa8c7108c2108d8ea8c31a8489a545f8a1a4f7aa2ec0310589516e2ac8cfaa8b3097ca115457821202eaa2ac257174d0dfe1ab891d07163cdc1bf54538042482aa28c83310c11bee1a486ad0df5313e3548c4ea89f1564656544d84b62cbaa25c8e906d10e0e1ab8382a7bf1a849ef54499a0250fc61d544784060f62a22c69f2411510e32d8636a8831aa4359543f84be3e461a483628fd314b49dd44b988461a8443c885726561fa441284b905a23e4285bd0b70d8550f612f8368a6df4dbc361543b875e240a16ed12705b950e62ac888982762222a1bc209233150d618f82f2a8671564567535d8ab22226444935ca863108c09d88790f360d943fc942f8d1214caa16c25b270d50ae04d82faa8531a8c99d54278812139c25354258cb6256aa11c5dd2843459c2fd495b8bba256a662d20506ca0d246625191a32215c2a0fc0330959507634e869f196d506e37286e09413018c50454198d3a1a8c4b3541786260b22a0ac03100660b2407684aca68706249a154138ab24c92a08c6a50dd61b62a07c21701dd503620a888aa7ef1a8c9fb540989d60c6ca0448db91b619e433d863d124215c246dc873268a464c46d540ba26a4ccaa04c2c9006a12b2a03c51f006d50160b18552a807057c01b540183fa4ffe09281a6a6bb1ac443187990fea4d72769ced30d6d4ff643186b6a0a71c0442b8863230a414c35953fb89d64fe620884aca7eb08240e053efa6a607029f6c5db20493e3e7c78862a7bb04ec9ee53eb806e0d7c9f3c51f0d314f969b48862a7c3059c28f812ca7bb08249edc8dd271b4e341ec53d1804609b29e6c45d22f54f2e19c82fa87af465c1eb53c9a686466c90153b7886e133a9d8c69d0d42327a9d2c1f701dd4e6e12d9168868b019c1a2494180c625029cbc5570ab22bfa9c4c5570ab236d29c1d18706d1229603188a493e3018c4f853818d3e4caa9b6c20903754d96120831905913b1e08f81509ccb3b1c2e185c91cc94d7629893558d120d92995c5dd26894c9643a86b69d8f398c2e38ec6a647155c2ac8c84949b03fc526515b81ea456a1f3c1ed07cd21fe07f887e8283012c0a0488781ea221a457c6cd115d3dde07f8f76a643146c525531f80d24f3298ec0fb041d4c5626b93c8a61703fc99046fd81fe1bf2919c11124653bce32a8ef2a277046489d50f5808a43d22e6c0690b994bde35388bea5af08849c152d3807e4f2a966c4e327a14b0e07c92cca547010c98f529d81f24bda157c309055d126e26d849a90cf00ec43350b180c242c27c0c4d31f014a560ff850487cb010c1f24ee98b363ba2493c58f124d217e033885e90b7043c42d484981e62122907c3af074d15ee0ff857a9db7184476d51818dd645524c0c04f130144be0ff85d49e53190c8c04a298dca1b7a4b1c319225d24963028f2891b71a142b8483f811a023c9a147e789da03ba31dc4f1063603ba16cc6c70da60b6441f8a290fce18ec27f920f11b51f9e31d859f107e1a8c04680910116249432a896310ba21cc3f3919309fe12e42b788db082a108c52792a3146d25164a29364924b4a5431d859f107e1a8c0468091011625149b2892510ba) (q (ReplayFast.packedGroup 6 0x21e440794831ff6196c2b5953d8b3e1b8aa99cbe3292a14341d994d7114606242cf856d26fb203c9be4cd1832a0ecc63a825f0d3e215c8c294fd1f223342a4ac195124e0ecca7e9494a91f523c7c854958d3e32a43cd9494aa4f07642e3950caa47324ca1f8ce4aa3b464c9de550d83124ef286ec82d21b9378e2de86dc97c70ecc6f194fd2a1a311c5f18ceeaa1b1a7ca8454cd8d021acaa60c59f28b3196c3714de38d3e06546158de328b2327aa5ecc1b0f2d5226a6680eea4f7108c2108d889aeb49ec413437f8692215c8c294cb17710656352948906fe065467d8d751bae166465594a3869251dea4f89e89aeb0dfc0ca8c350d42215c8c28cab28fe3e421bfc1950d3e51dc61c8caf04be35d41bf936f19fd35d60ca94771aea30e465783b304be1a7c42e947b0f1633fca5f911aa8ef4de4a3b54838d3e3fec4ad5477832a177434f947717aa21744169482854b0cbc152894aa91720a42e6548390862ccaa3bc69f28b254ec6365475816a284aa21c25b2915503612f9474a65706240ec44b9892212e27fdc48b065a1a7c361878f05be026c42e882d277610542634ff78e021f0477f4dcd8e4a1f947c04dc18bba18e2653c25b1b9920be1c691548a1f052405a81dc858b0cb416d4195a6f21a94a448195058a143c4178ca71b82140c6054ca78a06353a417c82f0a061a8c60785dd10ae20944218b2a905f140c12f86a30d86215c65387a1104a17747c8884316ad143e287850318fd143e2878ff7105e46745e84ff78d3e54ea287d19d0a1d0b161d981a12a1a0b141d44dcd9f2223a44a54dc9892612548e94dc18d4654ea6bfcffb12953596351825f182b215c8c2882517eb0d8c34385fa905f2f6c5e98bcd0a1a20bc5eb495f8e0217364269538858b0d741624511863628a2287cc6518e631ac6378c690aae1084286946c886b21742ee8ff6832b065437286a529120ecc2328bf5083a3ef43128435031206846e08a290dc2196c18d859f074a0d1c28785110d4621e442e880f0e0a4ef4a9386768a2314446bd8d7f2a863ffa288c6a32a0e3592287c6a310ae143c8c28bab12be377a287c6a328ee27a442b885d17c6178c8c2882b108222747c886ad0c72305430486070c6e144428780490b9a136c3ec844a9acb1a8c5fc94591ad510d67de86e522aa166c1d9843497eb2fd45ed8cb50d3e3ef43128cb9169e459c9474bf5832a1b945fa818903421074370859f1b921a84a838d649b9332645e88b450d3e520a6e0cc1d1f7a18943398a289853178c356865d184309e43044c1d8dca28a4609c4f10dc12fd637281950b360ecc7de9155086b249c21a950d0d2e0d741af855100e6115423d9175098e024c05a8036886b05bc0b981d8883b10d4a63439b8b7a11642a94195883a06541cd86a529122fd460984f90d463702609d19d19312fd663f8c0b19b21a8c6e6441d832a0e6c3529489083a2fd434f8c1310ae46144128c1d083e277c8ce8c28983b3074a1f8ce29827467464e4bf58d3e329a20ec1950d4a522420e8bf5083e196634f9464883b0e6c0ca841d0d3e215c4128c130cb251646024c13924e31ea20ec6a52912107427c8bf58d3e215c8c288250cb2321c66f943f18251966a0694c6883b1a7c3529489076621cc42b918518421244a91932b03120a8c1d4419587361a9437283b317ea06546e48db3083a155ca2f86591bdd06565fa86a10d4a52240d78393032a510c49384f91b7d510e352948918fe302c66c8dcd90ae46147c8825717190656350850d032a13e46468dc199c23064a9e8856832b31fc6c58a0113fa33642488349227221cc4f4859f10760654a56867f28852fd635294890dca0ecc5fa8dcd0cb237026e6c6a5291237346f9c6a110ae20944464dcd8d42215c8c28825184233de211888a8cb3163c32c86d897eb1a845fa9463297a329e66d8c0f2946320a5facbf50a1a1a8442b91851842108c89c85c328bd30866018cd3287e31da5fac5570842517a417c557105d0e6e9bc86a529121b941d98fbd0c4a196436c85990b1e2fd4653839b192a3084aa28dd0994f37cc5da8ca71bde409c67b439b8d42359427f839a9acb328c5e99483168d2fd65fa8dcd1756377c64e8d651852096ca604dcd9b9a1a8ca3b951d0735373627f8c8697eb1a845fa8c9110ae209427f8b9f1b92096c6e64c9189fe32425fac50d0d421b945fa953307370e6ca2c885719c254f65cd918529752fd635084ff2a7a2fd2aa2c69f28b1550e6bd946b18e52fd66ad8bf528b2319aa11c69f2845548e8c9883b2a450b16514831b0589550638287c4aa7f1b94a99553d979e54ee380884d065a54e6a598a28aa6f196c2cf94acaa6b202c406886510821acc33f8638aa674d3c89c44138a3a11542095531865a0cac5bd552f89d212a2a96c32b0ced54ae28e8698aa53470c3ec550f865a214260dd1930ad93056a878c2087371a8c6098c1d17c230545968c1b0a1a0d242f1865d0735549e1969525865e2cc2a91c491224a15bc342859f0c6e548632d94ac9b83370427c8da4aa3f0cbc59b551d89221a8c439883b0bc618dca8dc65b145154661c686beaa2f0cb433b55018b3e506aa44c6e507660d5ca44938b0dc228a47949500909720cc42555158a361a62a89c4e9094d544643488390c115386a7093bcaa1f339c1a4836304ae) (ReplayFast.packedGroup 6 0x10d2ae2c60521fd478618091e083a3074c0e855c3838e069a91ec065247957068d8828eab7f185c97e554b807a04640d880fb032e552c03d55bd83e6229aaddc4e11ca556e626a8e52ab6f025c18c80eeab6b136c1fd844aab6704640f18196ab6317140f4931cab5f049494a4731807a1cc2ad6c3f508d256ae29684269ef70e247bd4a6994d21f02841c58b2105172e9a785caab53079c52d55a781fa01f2a43c3bd07a549ce388807aa2fb17b487843c9861a0f2252fc3bb14bd3e7e32284a694d31eb452f4a638276237252fc34b0739296e07d820d23fe01ea4aac59922f91556039806f0a3616dc2aa48eb92aa23aa4eac35107760dca4d6c829107a4e1c4c3cdc1049a0a8c179495592aa23645348a5b04b6275453185dd129649cc41886ab0f42261c9018f9f1359275652f866913a94d361d8934c94bf297c4aa8a5b0bb6096c42188310f42480c4d68f9f1f22261a9abc6a91f1543ce87882bd290d43c632a935693ab4b9c038807313aa188c039806f1fe142fe34b855093ab275446c8a6893ab297c06b80e70686275419790bf0d5e18a285fc07300e243cc8788605217d569630e955e9eef13547bb558b8dd2562aaa6c0b92a994d862cc9360a8131914a044ef387623bca87ac0f721e94a8e07a92a2833f163c0cf541d8d4650728f3c6eb105d410e07f90429ff30c448f34eeb80d23baa264c0671ff1131e26486d3098d4c5e23a804100f5055e7bb846f22da055c00a8005262d568e0468edea71b4e3490254af8e02215c3e09185295e0f62ad0c69f0e01567e19c833701dd174e2c885d2ab3b16b42e847bd8e5a1ef4333559b8ce21b7aaccc32f2289565e09d9204ab2b017c21f5593a34e461e8c39204ab231b7c18d903d075204a40d3520da41a1aca24ec49d0afd563e1f5958d862e4f12ac5c3af07d956260b18182a79702b49e55587aac24f9aac2c1631496560e34b8380ab03041c05f4fab8316061210ec0d9043a3eaa6a6c58f1a99552e3a3870ca62714342994d4daa96161498981ff01dd335666a8d4caaff16640a594d8aafb07dc8db49f993e2018c2ac89f8aaf30aa416b5549a15a3edc16890dea1af144c82250958d96077a7d5d1b703b53e8e04c95789f333e6486b8fab05a242827cccf99059a0b4c7d14f999f320b3c84a419f833e5522abdc313062e192a961c047258555e62018036aacf559c68f855b1a5d559e2ac9566aaef2e9413c8dd8aaeb47f400687e2a80705fc0379402aac7558c5ee55738c6a0ac2a78c40f09493356a78855d19a94ec635193b0aae313b4231556f870e0e420cdc19b0b01335666a8cd70ab23372ab6c03f261555aeab08698aaa300f403d4f9383ca1dba789d5511e263e4c843556984ae0a72ab3c55d1a35559612b9202aac7318c1548cbcaac30d64ab0555d982230ec2ab8c2aaaa35574aa8556186b600daaafc31d0519557614d82951e3d556e79c90e92ab30a6486655578a3e0d6c34c55558b32447c01b81470a79085e0ef81dd042e46da769c34b1da5554e05c8586a9eb058c1c24d4da9ea33c26a4cd491aaa359c2ab8d769a9335242ad85591a99554685c8f931e55553e1b084068e4701ac39154118b2a5042929c12124a5503e10e940eaa9b166c96a554b8b1e15fa093c699024e1542aa4c5230b0144663bb9118aa8f1a8c428554398ea0cbc5a855338b2a4a12a93c77b0eb100a600d802900da01cc2228482aa4706542ca94d4a12342441b1463d854618f2797c2d31e5d18f6245863ca9fb177431b54e184b2446aa6ac22107c5513612f944ca5af1bac2d692d6a9831244a12c69f284a488250cc50d143215b260dcc1b10e552a63f287eca947080c78e54958dd646ba9bbc6eb26ed524e1d98199074d523e210848ca87b107c246518b884610846c3503da9aa0e9281bd07b19f53fee2cc853c9bff1664a514dc98d3e04e2490c637124215ba61cd4a90bf52f9634c85ef8bde40f25f1c6890ad912e609784b8832b46740ca44b9882a150a1bfc061253d094e28e921c832b12e4129819519560ecc1bf94fd19f50dfe34e837f1869094e0ca84b904a61fa62ac94e484a70ecc64c825329fa33aa129c69d184a215c8c294551f21065625c819507663784350825329ae06240d08df1226a5382129c195196e37f41d994fd187a380c35089271be21c043e08857230a21e44078d7d14fa29e453f8d0706923e444f4825d04a604bc09a832d276a0f641e083c30406082c3f481891b924cca3f4c3b303b2462c1d486c929a912e65f18dff124e12e434f83b30fd230e45ea8c2d0bba1434a7e8be50d5640da3f4c4b917c637fc49383b30fd232bca4994fd19fd1fa62ee869f0e02215c4319185104a1fa4650850d1ff64cee4728c4a8fd31a7c12f943d0fd24ceaa41d2150a11512634f91449bff249c25c81951bd653cc0ca8dff076632c42ee869f10ae4614a248ffb92064e2c0c482a310f221cc407883b0ada530431c44b997c612e4668c5590a631a7c99244b98d3e06541d984b917ba215c8c294fd291e2faa25cc19517c61a7c1d994952a66334442b9185097232f4a1f94fd1a1112e634f885d0f16215c8c2850d076612e4298825f22360a8c9c595230b363fea298c4b9065a1a7c38087c10766324c1ec859b0d3e21e440788570fee143410185c90a6204bca934ffb8d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1e09d95a90e0e5a7c54f55a98d4a4be458b4707825e05fc0b083490d4a061c1c883cf2cca04f409d806f02a61a3436886c50d1e156c355870706ee09cc13c83ef2d3e39bc58a968b2aef09a422e86232cc2567aa19c12f1c8e058c0bf4a2b8d36391c352812f030e0e441e7813d02761b3c36886c50d4e0fbcabb969f19aa28ac5af8cfb08ca50caabbc6cf0da21a942e085570ab228ac5b38d072867077c12d8e6f05d609a2737ce0f1cae56a47374c238d0e0d8a515d43315a91a6e0978e4702fe01bc0c386a50d1e5a7cb518a2b0d36308c0b183912cca05842a686a716b633ac12d957698471a9c0b18c468d3704bc723818702fe5a7cb518a2b00de1a94347836b0722599434d81610a9a1b1436883ef0d4e32645a285bd0dbe567cb4e8c228d3704bc723817f030e5a7cb518a2b0d361a943538bad1bc2096c0b0836b2cca0e44037868f0a9a55de36886c507de1b7c611c4f12b3e09a42e48e568d371aac35988630d361c02515c06f02a61a3436886c50d4a1a9c3478a2b1bb6375c64b816102c615341c88ce906921aac383837704e655dc31183ef09e2567c9b48c22ad471b14370812f1c8e152c0bf569b87de0e4272fc0fb00f5391e36786c50d1e391c2968e5f2d363ac475c81751c9a175c51981e523ca1d7496081af2d1611f42a8569b9c8e14b434796a108fe12048ed8ea4ad171a94353932302764e5c58b855b2d15397e353868f1cba399c72f817500aa4a4c2a84e478d4a1a3c7238e5d1cce05d42a8847f0c61391eb4f8e470b925a6ab50c6a50c61391eb5196a11cda05d4723811714661cec3a191c3100a5a944c08e2b008606dc09f56a588ca5a92b50d6a908ca5a8475881751c9a28cc3a188052d4b17242af56a1ad52014c136823b04d25a84b5256a980a609b411d82690da21b344c0915105ed5a9623284812d4a05d47528ea70b9213542af8e532d4f1f5c3fe56a58d1e1542b51c68f1cba399c72b817504d2014c136823b0aa25a8636886cd08fe216c4c082f6ad3f1b3c36285d6ad3b09645e8569b8d4e375c5d2825b192d5a6622e8628a913567ca4456978b3e15320b4c68f0b7205a42a751c1a38217e2b4aceb900c259b2b49c30f06023a82b48c2332d1f0c0413f568d8e320f92b45cd9502762be2b44c7d70f995a1e8a595b4ad0b12f422256698d4a59a458e48f181f256d425988f0ad07387c23d8e16ad0307c4453567f9d6211ec752567d82220beab3dc0ff262d59e609d8afea41b1aac9065677962e04ec6ed56758d4a1a9c991955d04be59ce6f093891bf959be2ad966eace336a49c48d96acdf15746eb566d8d4e492ab35c68f03f607e42a756698d4e2c2c2ac8b12accb1a443689664accf1a3c8185665a9d6062ab31cb4902762a7ab30c4f10a99597e36786d1281e03bc08581deab5b012cad6492189222482b2ec34b05520e7ab2dc6210c46117431856598caa17b43254c218d5a3082b2bd0cd20360dbc87b47778eee55a2ac5cc1d283628a41d786e92b1559561d1912f29a5563e4198796ab17563cac5565389621a2ab28c5ed0cd2192aa1ac3bb223a0f4c1519434ac9f0eec8a2564d863e261ab25c6a707724802b24d5db0c45591e12c894aac8b494c01b5643a09a15fa9b4c25f187120869b4882087570ae41d556418cd2187a95ac021256958fe02b80c2ac3f587c99e563d84b630e2b1dc66925cd561eac38036ab1b13c4ac656398cd252b2b1bc5bf0dc158d60ff83a6ac6719a431056318a3653c2b17c32f165d58b603280fd05fe499ab15c035005a009c01083b329d958a6289962782c61542b12c6a70b161b62a68c11703ca5342ae5c5992b9556060279580ac4705bc99e56218a26292a6bac50d0bba108c2fc84911ae9587e02f853aab130e34ac4561d8caa0af41d483a50d2a04a494a864eac370b4c00b80090ed61c643b190f504ca177c20c90248247047c0918580ac3316642a056178da21b3c0ec4f73836e06c47b9492589c62492b0ac3e10e79584e079807c9fb7079c081872c9827304c3394fd986360b22727c6ad04f22752714c6a10e01389e7148e4f036e389a714c1b5036238a27e4cfc91ec13f067e08f549f973d947e581b31fb53f267ec81b31f913f067e081b31f9d58465e08b5104be2ce2b07c25704b232da5e4cbc9189a095c5f34bc984b609645e4560d94fe24bc12f896a8ecb0114169876521e90d061a080eeabeb00fcafa560b807e01ea3c9c75f0f2558260178440ac0f458c9935605876e076ab01c24905855806274857d141957fe2748a0cabfb090430a828cabf7159c0d355f98d5e18c2afbc303239d57d614d8078abe71d7c10955efabde1c42af8c30d0fc557be401855eabdb0fec26d844cabd700ec03d55e98b22175aaf1c01f2bc5579e1a8839cabcb023c0468f74abc700cc220554f806a00ccaa7525d83ca49740aa55e18faa1c82aefc05304d950461dc86552821577637585d6a583040c96055db84820c6414555d9821e4842aebcdf91bba156470055d58a26153a96ec46d25b957462019512a57b0ddcae880672579574e18e8290a25b162c8bc4c39a25a19fc61c512da25a1aca937c06124de09baae8c37306ee07c48fe55cf89d21292ae6c6970a9d572e88f853aab93147c2a849878bba20b442089870bf553ee8b094faab8f01847d144358d3e) (ReplayFast.packedGroup 6 0x47ba8e5d1cb04255bd698693b90206134c7b292dd1f0a1fbaafec2fd05fe0c041828f571eaa57f47b556f3adba3d64082829b007e01f438587d72de23dac27595b51ec55bc633a8f58addf043476796dd053600fcb7056ed84860904b5656eb89b23daab73d6e700425ba404356e781ba5b9cb74c47f1ed15b9e01a84632dcb185c7b456e387c23d6ab70c0ff00f95b7e0be8f5aadbb11b47b256db86f63d6ab6cc4e308a1514ea298086adaf11f4a4450a9811e42a2b6ac105061e0a64492c46f12495b4e2be9174ad970794b6556d19e9a5b3e2a58f66ad9b5aec7a856cb8a963d323b8c7711e995b26b5f8f5aad8f0a6c7a956c587a23d72b61d1eb08a15b062388f64ad7f5aecb5c56bd8cea3daab5dc1e71eb95ae60b98f50ad6f05d47ad56b588f63cfab59c3b9015a077a7a1c46708de3d0ab57cd710ab2358aa28d44128a25abab58c54523615abe2ed860a841b03ec10656ad87620e92b55c55918da156409d8aeaad4b359c578813b18e92fee5fb8bfb0ab23002b51c1610305066e2c7819a898b166c262569f896e12c47b1569d9c2e599470d569982da5986b308eaaad2b008c231568b822e47eab42c1cf2cd559fe0f2815aaceb018422249cd81e62732b35c05702a1599602d86a72cc959a63f687e5093159962019684acc72e4c12d8c84acc3085471f565f8d4a0e4470a5641a7b24f5417c56178d4a0e4475855a980b659b2abbc76f099255be00a844aa9b307fc2bb81a8a9af2cfca358b7ea92f11bc2338f44a913015404344bb897615d4aff547f806a110aa17c13b285e27a28a0c209234d408e1d794d69f9704ec4f4440d881a3f2a80ec32d1fa71a7478e4fcd8126025c923495b8d3e256a7dfc657228128c604c809714613e267e98f89036a408a1e3c3c71f7d3e0e7c1901d036a3f327e4c2091e393e168f595b49deb0d5ca754ed9836a3e1276bcef51f913b5676b947f1daa0b3476c547f859e0b4478854338366083a9ffd1eb08993c9604b80951e1d1e0604b80950f013c3e1d783a89daf3b5c78782d31e494e5e2f69640a58b00d40198360a4af0ee4a4451a18762468415c94eca34300dc0d194e29de70af41d88ef322570be482ac10b01793b462db86dc9d5b0d3c09883649d4f1a744284e718d4e3a5c9498e98915f22bc70f4e6fa43e2122316c62d193d398623784751cc1399609d8a909cc35a5475f48af88de3afa316c4231925027634886d1005a025c00e809329d622bc04e4215825e1a3c3168e6f042a060c7588e4788fe154210ace6f0c5a4be410a812f0d1e391cb35855108b23982723ce471cde18b4352868f2d321542723c21502fa391c3168e1f1c9a3a7c01e80fd1cc939be10a88d102fa5a847378e1e9cc31b3c3689233022253647304e6f807a18b47238e4d01fe399603d870b0e725a0475a4e618d221a941f092552add391e10a846511a205f472384791c3d396e08b8158850308cc14b828091a31a943188eb08c5b08540b98eb11c8e08540b981711c2a00f475880ff00f61c2c38887d71006234420a852d0abe170c756862d1cb3152c241462d8d4a18b42a5860123423a9a468c21502e605c470a803d11a1391e352905491a303fc03d870b0fae3ac435286312cfe3a9c26a84510d37180431445b58d56234210ad69f025e391c0bf81630d3608542da8e6f1cca1a6c10a8e590ab241ec6254e598d4a085435393231c8e04bc0c383910d3616d4737846519622d4492b82970536172472d8e59066e0a4430085c901fe13dc730960b24c21142737c6a50e0e156465b8b5104b22f72383cb49195609645ea45b5842a1a6c296812f1c8e05fc35286a702c616d41348e0f1cae39dc738803d01f65a7c991846508f601ec739870b0b9213543eb8cb11956241c22845b58d9e1b142eb812f1c8e1a940c382150d3614b47328e6f0b6a32c46558c4b0d5644aa2dac1af025e05fcb3286a5030e0e44296806f0da21b14347855902c215347688e2727fe16d43834ed18d4a2d440d79257258a39c48f9805904da3a5c11c8ed0a58b1a945a881af00b6172472b91f304da396c11c82991cb1495e2e48e0c9cdf14b43528e6f157a15645624e6f8d4a0e4409786cf0da21a9c0ef8fc5016639bc01e8e171c1e4b142224e65842a04bc723817f0d4a1a9c9919665030e0e4403786d10d8a058422c8707ab3e0fba10ac69b0a5a04bc72381870d9e1b44352813b027a50cc1c883cf0e0e077cb4f8e65042a3f140598e6e9da30a647414e6f8da21b147378e7105d60fba737c3cf0d4e111421e803508ca09b473742158d4e09a47078e571cee39c407d805b2526172473982150ebe3dda732c17f2c2e07f409286d10d9e077cb3286a5030e0e44037868d0d8a1a3c1f78ed114561564b3a8e650a9a4e5cb2f9257062e188c3148488a72f1a3436685b509d213c48db8649032939962a58e649da31b3c34886d10d1e567c17183a5236e16d42bf84e70a9939967328a2ba92e51fc61a4707a86628ac723869b0e0e4be409d8ed12cd2096cb314ed18d4a17042ac9669163f096c5534707825e05fc0b083492cca1a940c38391027a04ec296806f02a61a4438385c10aae15649cb96691da21e94abb867f0d5a17f458f8831279a1e84a009203241e2b8aabbc6a5154e0f3c34686d10d8a1a3c1bb827304f20fbc7379577163d)) (q (ReplayFast.packedGroup 6 0xdb406681f91ea201dc7aa806903c20c34933875f10ee3d341008f670b8e084c593c0d901d20f3c1e883431eb121de03b8f5502ca21be186970c819b059403b8f55011a03347a781fd1e9a0ffeb868f5c83f3059403b8f5503c207e40fb8f4d1e9e4e747ae808d061a49220b2c0ff020605921b6c60107fe3d841b68ecf2dd25b7c7a883ff1ec201dc7aa86f91ec602440b083ad1e990db61b680770f773d543c8c30d1eb90db630083ff1ec203ac1b687479ebe4bf47b4436d80ee3d5403481e100824c5c1b6870b04f21ce43f1808d001a3d3c0aa81fd1e990ffe03b8f5507fe3d347ae830d03c207f47a7808d03f23d4408182011ece01a426a926710321c9e2e385a688a7119c96d43ff9eca135403b8f5507fe3d44b6f81f71d9e3d3c7ae80ff10dd0ffe23684d500ee3d5403481e1020617241ff874323ca1f84402844b259a158c00891ef06023a9a1ffc0771eaa4ee4b3f43ad9dd63d721b6c0771eaa01a40f091df011a3d3c0fe87711eb90a4608080fd02cb3d44b6f8ece80ef0db403b8ecf2db60a4203bc16506da07e47a880fb03fa3d3c7ae807701b203a403c870b0e261dec3ca83ad0516576c11882391eae3d4c3c882af24763d621d6d6db06d905961b680e901ca037c712803f00823d4c7af823905160df40b2939086db01dc7a683ad1ed60db4767845310ee0ffa272c6170519114e7a6807703c203a476783ff01f63d940ad916d0e2201fc03c8471007e3da47b08a251ea50eb6b96836d257608e41208f57048601dc06c8f5103ee3d3c1d68f5d1eb60e5cb0a8f571ea63d6417882cd164d0ffe7a88f5d03f63d9c0fb8f4f01d20ffc145972d06d63dac8ec84e506221d0439387bb01fa3fe21ffcf511eba07dc7a7807701d603a407280df1c46090c1208f57075a0e5ca0793ef15250db614896df1c4a06041bc836d08165bca1b6d6df03023d34148836b1ea259fc39d87410e8e1eec2a98f6105220de41b596df1ea201dc0ff939d06da0904b9696c11ed50db60ff8f4f1eba3d5c1d6839725124b8410485af16e10a4603b81e101b203a47118e2505220a2caed86010042091412196e71eae021c7b0846502c23d3422981ff1eba3d3c9ce83ad072e47f45a98743117e16e43f08b6d16de113c28683ff06d9114e074828b2dce05842a9407788a63d34b5b807688a7568c2298076ab4703a4145803500ee568cb79d7051ed1568e07482912b463d84074828b0042036403b80872bb63d5c04781e11ed6138c18584652dbe5c947a8445388a63da430a86171ed63d84b60c36b2dbe3d4408197271eb9114e06c80e9051a0a4401a836b08a63da296cc4e31ed5114eb6f8f51229e5c147b28f5f1ec259fc8b795b880ef07840748ecf00ee4f4c14693d905223d4c96c8f5706d65bdc7b5808f06163d34b608f512de603fc0fb939d23f501de7b48ecf00ca078406c80e90c02185430b8f6b1ec2138c03b8f4d03fa07e47ae8f4f1ea20c4404680fb08d61c947af91f108a60a2caed82311eae0abc165832b067e3d62229c0e501be389414396f706fa05949c88f5280ef3da430a8f6b0c2e3d842718ecf00ee3b3c06c80e9051608e47a9829b1eb20d0c7678f5b05363d641f096c11ea101de7b08f6b0c0207841b5815b0e861f84228845300ee004400a91fb2e5f0c447ae572d81d25caead1828ca5b33d4c14d8f6925b23d62b94c7430fc2114286ad0d52b753fe67fc8f5890ef0dacaed8f570616023c074828b04723d4c010829103c2036443b80872dce11947b084e32e4b040cabb48779d9e21dc7b484e30c2e3d82b60cf691d9e03ec7ae81e101d20194b92836b1222576c1488f531eae185c30a8f611ed6138cb7d870f2d82582ab92cf691d9e03ec7ae80e91c4a5c947a9829b1eb24b647b583112e4e3d8430b828d27b23d5cb58808f1ece13941a252d981d60364074861525d60d0c33993d9076a4b62b93c1e10622138c2648345011e00447ab84530c024f62b92cf691d9e03ec0748239144a4f4c7b086010c2a3dac271846b27263d7ab91d5db011e3d5ab90c2e1067d1c9e08d808d03c203a4393571f81fe48f2b8ec601247d5c6e2748f66ae330c549ea82912dee3d4ab8bc11124e15c5626983f709315c4e18e84ef0ce5394e26a87ef23d6394ab88c00d02a95c3e2058462ae1b07c4033836f0e7e47bc8fd876d00260a0a39fc00d001e1cfab85c3d10fc61d6439587bb06d60dec7b692891e9a0e4c7a791fb041a0454b7f570989aa5b3e26b96cf1ec1471e8e3807cae0f472491856f39c4a135426b8f612d623d9ab18c1f303d23d347a881712de63b3aad1c6151ed155d630d8698a7730dbc7ae514980a63d4c14a8f592d6e3d6c087817d1ea23da403480551ebe008c79f8f6b061e3d340f28f650206452423985c909b23d8c27395a31e9e4ee428484af132a58c42a753b98fde1fac8f29574a293134c048810308fe453c0438f5f2772008c79f8f6b2e0a3d54034830f1eb605d47b28f4d0b9211cc0f29148ae0b11fc30b937508c55c0e00e809901aa3d8c7b4808708fe5bd47b0570180da043c07756ff835e0692b7ec1e706061f8ab7dc08f061247bab7cc27d238e01fab7bc2971eb60dec7aa5391880e4e42afac0711c4a57d403c8f53007208e40208037080e3d7ab7ad6dd020601ac26980912dea3d64afe8f852d76) (q (ReplayFast.packedGroup 6 0x488e2688071000e00e40208f5f1edb3e8cadf8f6309b63d82106c3d10e1608343da83931ed9234e23b8f64841b001c03b870b0e221ed43af9289041a5bfc7a747b7ad760dac7ac8291000e01dc7ae83d111a61edc7ad837b06f23d34afa922327ad234e7ae8f57012a3d3ca38839711a51ede1b58291000e0e4c1ab8f6d0f6e1c3cafa5273a4ea498e7ad916b86d60dec7a692bb1eb93e4e01f80f11cbe01f47a8829b02223d6276fc29905221c3c03f47719eba3d340f887709c470c7430a89088f771004b5a4611adc63d421ffc65505f5068e0f493ce800f389401980071ec23b7c7a781290256068c26884e309c2136c7b58f671ec615f49d184ac8347068c7c98f508347001c7b096dd07fe3dac30896df1d9e057c7a687bb00ce45ac0b281a30e7e4ac2308c3ff1ed618447aa8e231ece00940158f931ea25b7cac68ecf05323d627c9d16b07fe3dac0d1816502be3d343dd81151f250ffe0af8f4d0c223d540b287bb000e0ffc7b0516b8c223d540038f6102be3d343dd816522d60ffc7b5516b8c223d540af8f4d0f76045418d8f5d1eae07c41b7926287ff18141ff46118c223b7c7a7812b02524e72308c611062a3d64148815f1e9a3d740f883191eae023c9ff46119dbe3d3c0958033003e009401580311c4a0a2c14686112ad5068e76f8f4f006600c404780911eae3d8c27586450592068c2564edf82be3d3404680071ec21eec0b284d51dbd03369208f62800f001c0af8f4d019a4ee47aa40cdadca057c7a680cd0e7f07c47ae40cd8066057c0668ecf02ca3d3408a91fd0e7e45b426c87111ed64c5c7af96b51ed1033601980cd27dd388e28f815f0e83167c2a7473f80660334231846502be3d343dd811523fa1dbc8b6800324e503360af8f4d0f76045426884ed09ce3d9c7b181f3012205943b7400782be3d343dd8115000e134427684e71ece3d8c0f9809102ca47ea003c033019a118c30087bb02ca1cfc7b38f6503f23b3c71193d508f23d643a0916d22d646fc3888f5500f6001c1414e239eca1eec9ea874122da46fc23c87112c2a568c7aa473f82ca00cc06684630c02147c0af8f4d0f76045471281f309ae47ec046873f1e9e3d540949574819b4f548b687111c463b3c0668f5522d63d64b0ac291262e3d7cab9d5bf1ed145ae018916b062a55ca066ce231d9e4f548b687110e8246fc23287bb2b4603347ac80cb22d5388e9ea87432dbe11f47a88f651c463d648b587df2dd503367b4847b0199568e14c90d5000e09f29eac15f1e9a04540ac516b82be3d3403387bb022a4f541898f5d1eae07c4047916b02ca47ba9eac15f1e9a1eec08a8033004a00ac03b8e2501de5c0407881111d9e3d440f2815523f645b404680030e223d3c03d812902564f52ab9c4d91ed6187414653ff8f76045401891fb06d60a3a9f7d6e908c54f56232887b1ed14e8e3208698a73b389434c86118c223da23ddc7bb2e5e3daa3ddc7bb05fa00c4b9546198c321a623a3c4e70e8e4e74767481b88ca170c0b293170e2a1fcc40d939d8b86135c0b293170e161c5440987f310e212bc8a385670b4136b671296b11ece09147b285c31ed609047ab8035004236b423195bf08ca3d7c9ce93a30a3646c29cec4d91ec65a7c40d863507ee59a26d6cf6b1eae037427384591ec6194431a8dad010e3b3a6d6c5c308f248846d652e18c523da2349c3590d2617c296dc31701de0d0c27888a2a447079408a8005273a5bfc91152bb83e24aecb8381e182ca078403d52bb83e2019c0b280030012001401f81551ea61d0c8f293d50fc218044298f610c3a3dac92ec4d9062247ba924c0691eae023c38587e324773d6c8eccf5d03e23d340f396b8a1ab0a64ad34ff98b8e07a47b084d521aa3d92799cf5f1ec20fd426a806b013211940b2807709d23ccc7b58ff91ea2120c036810f24aa49647aa8f571eba18140f393ff2df53fe6b6f84829e6713a403b83172e02120a711c7e11ebe388cadc8f609dd7142425787db228d388e7b496bd0b92080c0b284ef08fe184c97e8ecf1ebe4c5c388875f2d9a5b14109481b82ca3d8cb4f84d30a111f7e2778077062e5c0400e885b1ed10eb604884d702ca5b7c1d68f508fb7159c2d147b98f7207d47ae47b988de0594271806b0616023c93387e30e5a45b438587e10f721f6c3028f5527aa49d47a9836b007e01f4b8c8f4d2ade3cca3edc08f0616138c03581650fb51ee603581650e5a1f84b8e4667862a0cfc26a84e907163d8c92087df10361ee47ab830b0c6a199a3dcc4e91ec649043f0871508de059417095db1ea600fc03e8f5d2dee0c447a681f10df90f9e1859572871718041f38f55062a49d41a1862907163d6a1f3c60109aa059403580770c0a3dac27883170ce618cc7ae83cb24b203bc7ab8095046e0f9c7a743cb861a01bc7a681f106de3ee41e783cb0f6e1ee48f2971124cd2c9e264844a83f307e47b488778046216c7ac95fd2dbe3d4408084091ec602442008f5f098e5a7c2698f650b9211cc28489eb0fd65b2c3f141f9aae207e4b728f5486db01dc17e830506d907e62a58f4d2ae218040fc81651ed2184c7b5830f07fd0db6b808f5883f313647b58f3f1ed1078623c8f64819b4c5c7af40779eca01dc7aa80cd09ae3d9c7ae82011e9a0dbc0fd8f5103fe4e740b285c9164e4972066cf5d02ca) (ReplayFast.packedGroup 6 0x3340b28f55060207e476782990522019404790a923de1804387830f1ebe100418e8a492d790c760fc8ecf019a05947aa84651dbd0c3e02084752dc10bb60f881f52da109c606681651eaa0c0414881f91d9e0a643b896cf041b112406681651eaa0c040fc8ecf05320a4403b96d51b5a11bc26a8f6b041a3d5c04b831b01de01bc7a6873f110609c2106c20d1eb90b962bb81a684e30194958420d82ca3d5404784d503f23b3c23780cd06020a641488065256207c41764165819a059418e96bc83af08e49c941659ed203340b286152d7905960b28f61019a0c7c03b96f1051a234c48441658c2e139430b807709de2422066c1f91d9e3d647b480cd02ca3d5430b927282cb3d64066807300ee08340b284d909a63dac7b18317013203ba0b2cf590716075c7ab830702ca07e476780652476023c8f7876d13121cb440e80cd1eba0dbc7a6854b1eca4c547b3420d83ae3d5c11b830703f23b3c7ad81651eb2033403280ed09a213b427384ef1ece3d8c7b5820d2d7e07cc7a6420d811e1cac3c187de83af07e476781d7052e3cca0ebc1651eb20334039838b00ee3d6c106925903ae134427684e709de3d4c7b38f631ed608cc0488a87061e46fc1a08270841b3d6c0b28f59019a01cc1c58f6903f23b3c03280771eae023c183908f0eda46fc172820d01de1344276872b1ece0d06b5f89a11e9908367ab809911f208347b142e59eae023c0b281f91d9e019418b8f6b1eba476492e420d8c1e184c3288f6b0c6a23ea0ebc8771eb103360668f61071601dc0eb8f63041a3d5c04b925924aa3d540378f4d03f23b3c39f87910df908367b0838b03f23b3c0eb8f6305ca08347aa42edad923d32172c2e505463d841c581f91d9e075c7b192410fb21f940668f6900ee01c476d83150682388c92a8651123a3dac04a830b0c6a126c7a786fd032226e2172c1d71ec63d8417292111ea90b961c581f91d9e0836183923b0df9075e7b084d503f23b3c2378165019a0e2c03281d7041a3d5c7ad8f5d23b25b0cb7d420d80ee3ee492c41d7819a01dc04c92551eaa3d8426a816503f23b3c03281d71ed60c5c07783cb1eb9075e26a81f91d9e11bc0b2838b00ca0c3c17282971ea63d6c1f08f511eba079c43b8f5724925bec8f58f6f089903367b080ed03ae0d0c92684d1071607e4767820d1eaa5b8c7a880fb05da3dac27884eb019a3d9c7b191eb01224c7c7ae42ed83f23b3c18782e5052e3d4c7ad82e11eae47643dc86fd07590b960fc8ecf02ca2492066c1f91d9e13ac066420da49a1b5c3698f692c8218541068f6a855f576c8dc82f8841b3da40fc8ecf0cce3d9c3dc8f5724c6576a0ebc0ed03ae0cfc26880ed03f23b3c032800700ee0b2c1ed86d505ca0bb47ab8f53011e08d414b8f551eb645347a881df1eba03ec0f3820d06121cac90587832dda0abc8ea43db81da0d0c71283da83af0e2c7b081f91d9e38940eb92eb0e7a13ac7b192410fc21c54302803f1ea60bb41ed41d789a23d840fc8ecf0716059423786f312de03b47128f6b03ae3d542798f6309d23d9c3dc8f57142e0d0c1edc3db1eb513ce2688f61071607e4767846f02ca25bc3798f6b03ae3d547b4848b0cce13ca302c46f2dc10e2e7b4838b0e7a3dac8a48f550c0a3d84300862b08ca45247aa8f6907161cf47b5830f08f63d7c308807700e649640fc8ecf008205948a48f5509b2492403d461189da206c7b3438ba2923d543008f6903f23b3c1c592eb067e3dac07682fd062618147b092fd1ebe01043088a290c5d18460fc8ecf08ca059426c92491cbe18421c5d1491eaa3da40fc8ecf00ca01dc19b816522d60e2c7b0807308f63d7c02091c71eae0c1c11b881b1ece13b4077809501323d3c7b1854b09a60fdc5338f4c903711ec7af8f6503f2206c76751c780e601dc22c9258871718047b4838b28364b828b5c3370c023da4317916b1ec20e2ca0d4265852e08cc01f96e104ca1d9e3b38712a2d73da4300862f00ee45ac276952109de3daa8b5c07301de00bc23151498c0207e49398ece85030a0401f91c683f307e47b44ff9810e4dd4b4a4f339eb23d4c43bc3132e411f7e19f82cb07cd0eb6b8d8f6283f35adc7a687df1ed607e47b0847f0c263cfc37c803510ee3d8cad28f67075a3d520fcc1f91eb257f40b296df1ea25adc7a68f6506db13540f2846d06da0044abb47df83f25bc21b6c46d22d507e6b6f8f512e060db40fc8f6a86db5b7c7a880770fbe488c7b096f51ec507e69868f5f021e5b7c7a897031e66021c0118f650b9211cc1b68f6103f25c142e8914886db3d9423984d902ca5b7c7a896b71e9a079422496f507ea2c9c1b685529e674c347af96df1ea211fc7b08ff92dea3d9c7998f6286db3d8c274836ca2932e2c8a48f54a44713ac18b9700a3ab06947a7516b83ca2c9a7b6c4d508ce4a5a6d6cf611eaa0c04035816509a219d47b584eb09e23d8c7b3809107f65b748ea81e91ea25b7c76795b50fc21c5403f48d3863e3dac2758f6309e23d9cb6e83fb012201ac0b284d1047209047a98f5705fe58c48ea44e59b5a13923dbd27309da38947ac854b2d623d34b0a870b0e720a3c1b5873f02b508367ad820d22d63d62106c3090546023cb5d80fb06d601c4032800700ee0c7c3db829b1eb63da47a9970b04721344106922300f6234c7af80611ed9)))) (q (q (ReplayFast.packedGroup 6 0x794107491186964242484c5b10cdf19bc36e48fb8dd20fb41f5958d0dbd23e63d6880917c60e72308c4e90c21234e0d281ab03fe15fa467c38927d1032e2af87fd10021f5c3ae844b01a2032c107488389c2171422596a70abd21de23b95b123fe397a40dd2c1238a4a9a3efc1190e611ee626e93a68f6f017402c81dc81bf035406f822e8f23590c9f84783a6a6469a3b8c11f034d1db608f81f7034d1d1e084873f80ae02f239ec64f05f213ac508472d8e5a1cf4784829720d91cf614d82951e091cb68348f0305324192395c655057a0ec417c472399462d1c5e9928f19491bcea1d891d024a4f641c346718876262a317c6c9099d183e24d8baf194258f46f245fd8a264cf4b14853b029a051422f95612089126e24d92208aef0ee40ec44e591d217f224dc65b0d564be4679860f1b3e126c37486db1ad215dc43486b70ab658846e7449b893619c427292f90cde37a432d86f30c5e35a2379d6370d5633cc34e86f28c1f126c27292f91bd21aac679866f0ce2196c34e860f0db616fc3178d690de7217452288eb01de19fc42087050c7219dc151831f123a34dc1548c2d076a199e11383ee8c5f1a742bb885c8c23100c256460f89364be422e86ab280a33ca2bbc7050cee0cbc5d7454984521742279cf37070d126e354849a89cb1aa4334849ba5f2379a228cc3b09fe307a226c09909d24f0a0aac1551f5a3e6c1668fa487b71b1c36a83ea879b07fc8db43cbaabe192a1e4cf4308ea3d1a1d6c5ed0c4d0e2e2f9952a86830d2c12f965d055228540da836685bb029416e431d84b63172176c79b29750b8612693ba8523195415e864e84fb035c8d595c7099509ee3298657032909de1d986a7240109d6350950684e3195caa941f989ae07d43f141e1823e570a0b2c3b707dd05560aa90d905a2428a0aac2d3059e425a066c6c9212901de08192fa800f03340fc800702fd003e35d8390800f001c03b81111eb20c0c7ae4007819a01dc07881f91d9e001c00781550ee23d52007c1651eb207e476782991eaa05947ac800703f23b3c00796c682cb033403b81f9022205fa0aac4d51ec207e476784d709b23d9c7b5861d0f6d003e11c807701b60a347b48a250c2a4b647b04007819a3d3403b80f101ba07e476780651eba07c40078f59000e3d541b790891ed205547a94007801e3d640038f5d03f23b3c8dc8f53007e01dc0668f4d03e203c403295db1eae5bec38781e0801f001c0fc8ecf001e0a6c14c82711ea608e47aa400f80ee03c40fc8ecf00ca03347a68f5d03e2003c8f7876d23ca05947aa836f04ea004c4c24165800e07e47678165007e3d4c11c8077041b036c1454165819a3d347ae81f103f23b3c032807701e2477c007c0071eba03347a6807701b6023c001800f1eae05947a9823b04e2083438591d704ea24447aa427586de09f2138c07701b607e4767829905163d52106c07701e207e403c8ece82cb001c0668f4d1eba07e4767829b02ca3d541b788ce82cb5c8c003cf5d02ca3d5413882771ebe001c0478f57048202447b1807701ae571c7a9800d06d603347a681f9041a3d6408982750e161ce44c2427580ee037413a427784e20034001836b019a3d340f8807701e207e4767847527ae01ea138c0cd1e9a07c403b80f101b607e476780650fc647bc38591eb041a09c47ac8f5f061e0a6c7b48f53144a4f4c7b086011ed909c60668f4d03e207e4767806500ee03c43f1870b01ba035c06a80071c4a08347ac81131eb60de41388f5304eb5bbcab98f6084e308e49c8420d83f2498c767416586d603347a68f5d03e201dc07880dd03f23b3c0328fd521120a647a98f691eb205560aa87e323de47ec385876d000a004c98b807b05063d7c237860125fa3d820aac077019a3d3407881f91d9e023c0068f5702aa42c48b68f5f0e224c5a066c2711eaa5c24066807702ca04447a880f103f23b3c032820d052e3d4c7ae81e7061a1f8c0478f57277e09dc1e7827484ef09c47aa81f91d9e083414b8f5302ca0b8419e420d84e23d54106836b019a1ed403b816502223d4413b83931eba079c18683cc84ef09c47aa80cd23ae08341b591bd1eae05949df8f53221a3d7213ac2711eaa08341b580cd0f6a01dc0b281111ea20e4c7ae81e7079109c6b6d820d84e208347aa427180ee05940888f5104e23d842a58f6703d2135c7b285c903f23b3c23c9143019a03c4032827704f611745c58cd713f609d213dcbbb19fa19f413ac2750fc509de03b816502223d441388f611eca17242a591431ece033407881f91d9e019430087471ec6068c13b827b16bd09c606687d700ee059408880f103f23b3c23784d5259a56d42288f6b1ec618048c68f57060e1c8cb5f8186841b03343eb807702ca036c0fc8ecf1c4a49cc30089d90a923d84b84923e819b3d9403b81f91d9e05940668f550e1603c406b80d5000e389423c8f93262e3d4c7af91b904720df49c840cd8ffa1c2c03b816502223d4407881f91d9e033414b8f691ea63d6c7b284790b92397c98b855f00723d7c29290b11eae4a4c1838f6109aa476439140cd80ee03c40fc80cd1d9d05960fc8077022605cc7ad407780ee3d72066d2b31ec901de03b820d05da3d8203bc1651eae025c1068f6100e6033403b827101de0c6cb5e4271819a08347b084ef2d790596138820d1ec2) (q (ReplayFast.packedGroup 6 0xee4964cd691615139691f83b915b61fa454f94e50a5a26cc43186b30cfe2c4c12d84e524054aee36590668b971adc43588230d96172a959c6cb04121adc43588230b954ac63e0874f10124cdc2b791ab81f246aa534ca6907a94a5e7e4833b0d864d2418f824d0eae0a8c178809b266d4a4e36b933c95b7539436b83b507620ee4686923f025e4cf493e8d2f15b608245b69289865e3f4a93ec55915be04ec62e4d0d825e2b5c62a813b267a3432939c18f1745498e1c88180a38f318c8e38ae2a4bf2d6c5ae90d7152149561978b5ca49b0cbc5535249831e375409d8ca8a47f16b491dc6cb0dc148c66b48ae0a4471a0489c51bf8036009403691bea4234bdc90095609fe355c47f85201880258a28ffcd6323f735a45bc50d7831e04ec86b51df831e52f490251bda37a1d728ecccbf14c631528ead14729e215424b7c96f18ea35bcb528fa8a38f04ec69a4ac7987e2b1c09d8cc0a38b018494951bf82a2060a3c9c101066a1e4c10951bda3ca0bd28dcc0f3259146ae25984d30ed1469e0dd87510e9a46148c993549f533ea44e8519fa93616e28c7c209135d45368c2914ca30f46c4a82516b81360c7c178514dad4a481463a514981ea02aa8a1c3bb2bcd44be35086a318d135fe1a5825b1afd449e1048138a21b04ec9fb510b8d421a8c5a250db99562afc1048c6ea1b31b2c4b050d7a30e16e247bc51b0b6e23da858c6bd2c461542854c30d061242d284bd33d212b3f5c83248f791ee4246987854ea1132bb409d8d6298bf317c6988d3d15c250e46a2506d868e04bc0a689e92ac21a74380886329ca1acc3558c4b0aba310a469c5bd275516164698584a0cb05140a6803685cb078c1724ed18bda3b425a7cbf7169d1bce1ad86f2a04f078caa54877808221da1b6c10306d93ffe0f292309fab0ec4b0e4fb9811e58b27d6c3b727953b8626d8ee09f4b12c4b8a445389aa114a24dc5c109353e4e30e97129edf043ca294f6b8bda58ca7b4c0f32bd53d9e01d96129ecb06c4ad94f6380e256da484c6e712111d1e0e787468edb070c3b64f61811657920d6c1fd03593d7e35390d69ebb1024a344a6780ce299a7adc5930bad143e2cd850e8be30d642f84f4fa1b6229a7a1c10926513d0634e86a319511efe02e87be85cb03d4a1941c983fe047c0e482e49e1715f48b04e25863619149a04cbd8b4a204c3ac43c9879211b47a143c9879211cc23c8f4087930f248854147829e051c2f74cb98d3a32d642e8701105a218c359867f0d0617e44f48415025e14fa410c4230ab2208264ec69d0ab23272657c69d10ae3c2c412867f11093276286887928be203c258856a992315ac24584c499071ac465e92f9195e3d843f48c9c98e74f9435b4bdb8d523c2a4f0c3270cc619da428c5b70b1645eca1389e08deb214435e46b18dca4be46578c910d62320c97c8503195d1ac63588cb50d3e1aec3128cb910ba4fb441684150dea3ba45ed4b4f936a0652561c58d22f11ac63588c7325f232bc56182091c4a2d3c19783d90f8a1c1465a869f29663d7a712c6b118e62d3c19792f91c4a32ba4dac6571369389665a869f17c5314630986728d634be465786b11eba320c6288c9d25be3242628c6b125f232bc2ac8f5a8d633d3c43192f9195e140c9bc8c83197a1ac48d486ab197231441c481631c493d8697c8caf1ec24b7c2818c829ec34be46488cae9ebf1b742cf81389ebb4be4657855d1eb74de465e4f598dca46ba7abc78b05bd233e1db88ce9eab053421c853e9ea74f641d24f51a25e15427a7d5a119693d36218853a9e8f164c9424f33831e306a784d3b30d653c162ca918e9e0714344e8856d025e4caa76fc45d2955353632b93628ec7176c61046f58c4a32e49478b4e8b7304ec0dd434f84be3ffa131c5fb11d20d9a098c295046601a4169804501161dacb0d87190ec61bd493e8263069e04c44f444a39a9a128c077819b8b72066a76dc0a5224e0b7a768c6692636194432a89629d9f1a7c3508d969bd3165c29d4c15a58a102a602d17b1da21eec9bd436786960d9a5ffc25b2896210a5fdc32f24bd2ca62ed83de942f1a8450248518a264cf429d805f088210040b78550888f140c50b8851088e1a849bc8be316510dce8cf837296532fcc3128b2917fd2fde32989b4888f21442818c050c4a30945978c270bb62f44421882d088d28961ab8a8490a328942ac869d142e2fec4288bf691f723ec4514bfb944a1a7460a4a258b8228945fd8c2b0d42305650b8be38e021724a5c48ab84b61a8442e885722d220b48c2852d1156210a512cc2b0d42285c428d2e70cb6214250bc503144a2f8c2ac85c12aba30545fd8de917d60e240b18a171c4b560c3944de98a0628945f185c1182a2fec2ac8bdd0dd237a2711c5b7114537a61a4831f13d204ec5568dad876e087c1f74d6984b62622616c35110b1305651285590a062f8c1978b3897eb16dc9904be397c618949bc8bf3065e2caa5f1d37917c6547c5ff4be396520cbc3508b35246a0e345928b2322ce0d242ed85f9177714b44f44a718b6e146c5384b29a6f22ff4594923526f20e345ef902717952896b178bf726f2268250bc38925ce53d48d9955e93f7196c97349a1984a30ac597963d17a1262e02384272bc202a24c4c6a31829261612f88290f322fd24b7c82f1acd055e26a8156924b) (ReplayFast.packedGroup 6 0xcbc10483d90f861e9c6268e4f19652abe1978c5d18b208241ec8e290f81292e23d957094330ec41dc8ab10be22b043b386cb151e0cbc4178aaf129b0eec9788e4e927f0eec78d8e4e91f331ac559818f18a922e6289893e8ecf48fc86c83b9040e0ec43b38c63158a32a40c78cb10a0613fc6428c9325be09d464f47678b3e48ea2f8c6cb269e081c3b383b11172318c2f890d91952063c1da8c75247e32c4104894d11f24e524a8c1ff035125366318ca9031e31d44b589670776314c13a8875193d22e610390d90ece17c41da86cb05961a8c45c91571ade063c4a68d67269e541a3c1c50d031e09d450285c50f0525361da82070ece0b2c45c91570be243646b7818f247e35dc35186cb10f2203c37086df0b3e19a42b78d830922357496f85031aa924ee46e919b228522e645c923f040e1d9c2f883b127ee350c10494730f820f641978b728bd74db46f594f30bd522e6351923f040e0ee486c87670be20ec436b812f027622e494991c724924a5a45cd33d1bb51d9e2f8923f0dae22e449d93f7025e04ec99e92d90dae0ed42f88767117224ec4a6834b13d204bc09d933d23fd25360c786a3252d24ee45c923f07621b2c49d91af0a062da46b48d20927f1af4b11854e92772dc46b48d3c917348fc1d886cb117231748d7850318ad22e63b385f1031e1b2c8d7923f076a22e463e8c6504121eac4178c42917348fc1da88b918de0ed41dc923f0be21b2c3b3818f1172436c3d5882f189922e645c85030d3e2d2449bc32f12bd22e62818c6c8f570eec3d591428ecf43641da876718d6227e5bd8d691ad51d9e91f86cb076243642f88767235e20bc44f8d3719e62ebc6f2881f8776207a44fc6a3113e140c68e489f9f9250dc44dc3bb24a91d9e3658c5b194220bc62483bb19461a7ca1b45f1840e48fc1dc86cb0be21d9c4178b168ecf1b2c1d883b9040e17c43b3889b235e2b8c58e8b1f0675226e1dc82071136140c57f489b8d9620bc2f848758dae1b442fe4767905e2b122f8c3b507620ee491f85f10ece2b7c55e8acf07762a7c589881f865e51ba3b3c3b507620ee42f8876715622abc1dd8a8f157e0cbca244767876a0ec41dc82070be21d9c5718ad507761a8c92691448ecf1b2c1dc91af0ece207a434cd6915a1207e2818a968ecf0ee46b4850315f517c655985cb952a35a457643758a2614ecb1483752c41139628685ea840f081c272839d8d3a414a1bac4012ae1081e272869d247e0ec41da86d70da21b2c1ba820718ba315449a893704120e7462c8513267a051429d85cb0aba315c21890650e021b0c3e0875707b207043df824922d5172e49b893515b630fc35a886b0dc2208c2cf94a0873b156440f934f2941081e34e887321b248fc1da8375040e31b41ce8ca1192e14340c7869d232647dc2b691430b3e312c43a85f10b9650122f8c6af26461ada2e5c45d0be10e761ba923f21b2081c650818f12b20ed463688eb0dae1b44289933d028a14ec0a685cb073a218c3b3921126751d9e4ac88eb0bde17c6a208cac873b1eb440495e7073a312c344889f1495172e4ac88eb07762b6c625420786ea48fc86c83b9076a1b5c368820718d608243b385f118f615742e545f18a2614ec20a933d12a2253434e8431194641944838ca5233217c41dd8c488ecf436410384e511723252103c375076a1394365818f10d208249a7820718d2156450c4207876a0ec4272837521b20ee44348209127e24ec103818f0dae1b441658513267a051429d81ab11362b6caa790650f7e46c45ed85512c4605b482c9035207e3bf42ae92d30ece582a5edc6d10a260ed449f86d7267a24ec29d83b915b60ec4aa786cb0dc21b7c62090d9028a06ac0a6923f0892152c3dd8c6f17b62fec638845d20d92fee355945106de400a5edc415127e24ec822890718e12b6e0a685132c5248442008695230e419244dc5130dae14ec20a83b5127e24ec34e86d1113631042fe8c7127da31ba44dc375031e3bea434c69d0f0521862ac89d086eb48fc1dc83b50d3a0ec436b86d115662ac455e889b112e21842ae8559156a2ae499e8145260210c455f90650e021e9420a85131eaa225c44d8907158217c43948f5f155e054c1a386ab07760dd2430d3fd0da21b5c1da83b909ca0ec455890d91576218444b889b0fea274455c85fd17b62b02430cab3151e1abc55783910d560eec35a886310c221b43fa87a30f9227444ea83d315720a54289933d215620e60a692be8c0f19a498d4529821a49a2272c529247e1abc94984e5264653922e5cc6b25663282294c5cb252648fc86c83b909ca0ed456d869d0d9653949758607192e2af4294852d031e20e4a208cad1956519495d8c8290733b4c431460782c615646348ab9168a1b7c370865b17f6142c3428681299a154439488690892326c41c860697f7167c104818f0ada2fec40852eb9942156464a52b3a5662aea2e5c4e520f60ee45579293188e0ed491f8c41189608242ac85caa5c3558401b85f525ed422600e96089da720242f544e589ca2b6c91f83b9076a4b8429296ab0276422454a825b1da54b869709293825e4a4a970c3b509ca358cb1e8b7889cb2b6c097869d247e436436b933d09ca04ec96c9297031e3744b1e8ba2a5634ac448952d99bae35a45d252cd8412244a272c3b90dae04bc99e84e51536))) (q (ReplayFast.packedGroup 6 0x55623e80552cda1004557815508c603b41498243048a22fca3f415588fa2abc7b7805510b225bc036840108861874b36851315b605148d880371f46025c0498a3105e20554816892a95b7110c7be8440955f015423e8087080211f402a966d00da035406e956108c60a1c30d8aae95af12dc023846707ea3db4b448428802355dc0088b26959f022c0488f7e8af315e427494f0959b5ca48fe41a38b8e068a564c10324b92afe26984b30a1248540554ab18b22150a271c3f509c52abea9595869103023444044e380d6138c8f64a69a0ca14fa215c52d009610aa52fd0050b924052291c52314bd2986394851d280d297e29080369497019c035901294332ce41968b8292f71f748b6967e92df014c93544c189824ca249fc29109d643c2491c05904d908a61148112916719542fa82bb0c9522c61d882bd248d226e35194c290d313ac7cf485988fe5c1430b80351ff2036c1464621a2ba188231dc0970c7520de04692368347134c08181a325211fee23791e08f872cd4597842116551ebe2f985f520c91e9e35392e48ecf0ebc1d246099fe245722f8c55b0ab23022106c20d010d17ae03680512c89179e28d854e8bcb441cae290cc8bc71b7cac686e08b9745bc17a45ab811e0bfc8f745a796be2d9c2ac8b5a8a673b8492d95b487ab1ba40b243738af64134a6c853c84c732146938db71726096ca4c8a2c849f096c488420789d628320c6c5ab22c904f62cf9138826f06245344135826a0ee410381370ece2c746b48aa6826f48fc10390d9026a098c3b383b1026e350c36b818d027a376a0c6cdeb031e1b2c292813b2b2e1e5c3cf91930eaa17aa09bc20721b204d413187670762082409b824f031a248c5db424f849e063c1318209040e04d41d88b7312461d9c1d8824f031e081c09a8b73026e04ec292923f07720da412d8c5e849f1d9c09b82630412081c86c813507621b2c2dc87510e9a46148c984e5031b565c69d4137826e06341d88135040e26fc4dd85130ece1b5c368933d0a76093c1a48adb198d093e36b94770ecd063636b8767027b0d2ca3b413784c6082410390d9026a1d9c1d886cb0596375451d8d35175a063c53483bf077a172a09ac2630ece17c491f90d907720ec436b86d10d9622e409a813d0a6608242d391550bc634cc5b689a5105e33041a486ad04f20dcc36f85e50cb6063448982790d5a0d243e087c30f321e9c41588dd1f22182409b824f14950dce1b983d48bcb58dc36f86e10352574c2cf901f234e05cc0be9233026e3ff477c96812392410a2f1c6cb07620ee486c85f10ece098c36886d7117204d409e85330596169c4178209031e29a41de83bf0f56497c4bd85cb8dc2167c8d381372561169e10490d70d461e6c09d88dd06d220bc5a9825b198914ce09e826307721b2c36886d7076217c445c8767105e169c29988691521169e9648a9a8a670d2428685a70b9614cc91845cb9ad22c622d3caa30d5a0d54550413d84c643641dc86cb076217c409e8add16222a744178acd0a670eec72787a70f86468a09ec1350d961b4436b83b10be222e413190d9027a34b46e98ba304121b2c417893f19cd08166e88d69174504f609a82630412436436583b10ece04ec417813d271a565c3cc87c111360f5209eccc316de0cbc9ee4135a1b248fc1dc86cb0da21b5c1d885f11172098c3b382cb026a379c69b8baf161e373cacb87970f46393c4178cf2826b1b2c36886d7117204d456f8d2f1a7e04ec5b88d3d0bb62ffa09ac6cb040a2c2458a850d026a20bc5679205153e1e5c3d18e4e826b22cc458834b0d4604f409a882f159e1ab41dd8a9f1c9e1e943d387990f5a21643e18f91223a179c2f285e30dee1dfc9c783d2840b1b2c0c782051bb220bc6748a5f0f5e2e943d38e4e840b063c286813b21ae565c10287970f3e464c3aa87f9266615b49af853309ba12d402391490b4e204c38b42638ece17c4103923f07720ec41da86d70da21b2c2e58d1115d635dc6b988b91ac204ec6b885db04c62df22e5d0d9076a0ee43b385f1040e0ec436b86d10d96172c6b78ae91ada343c45c8d5f027635ac5bd85db04c7096c13145cb876a081c2e587fb1ace144c2f88d810dae1d9c3518d7d14c24fb23fdc5cb0d961b4436b83b10be222e41da91ff0ecd172e28683b507721d9c2f883b10d961fec41b8a1912de172a50ccd15105e32fc81d8d1292df063c86b95970b8a54743cb4837876a081c165915707722bc40c785250d964d3c9de914d10151fee3b385f1040e43641dc83b1076a0b2c41b87fb22ae063c57847fb85960ed41d883b921b2081c2f88767106e1b2c36b87fb031e20bc5648aef0d5a0d2c286835515d91fee41787fa906f149436b86cb14321e9441b882f12de455a41bc50d0d461fec1a58fa9027604f409a934f15de2b2445093bd0d5a202c54a883704f2179c525c5e525791fee56b8d0d23b21fec4e84a198a1a3b4a3b3c5f121b20ec41da86d70da21b2c3b388b9143231a46358c7118aa14344178c4106a21ab41aa8c6e94331b2c36886d7076217c43b388b9247e43645258a18917322e435d4a4b8d96292c4178b3b16922d1c59e8209031e1eaa525c6cb105e2aba45cc82f0a264c0485888b92a9e292a557c32f155e2ac43e083d907a608241dd8c4a95631eb4ad08ab11942312c0c791429563) (q (ReplayFast.packedGroup 6 0x22ec2e7c66914510e561ca914709163b3c4a38d871b2236142e786a912ea36322e7c50d134e44dc6c4859f0dce173a4bec9a7244236224a3c395228e251c4bac631272d251e1ca8947128214342458ecf11d6108c27f87e71b561b9c9ad913692cf24d42a646518fce36aa1cac3950ca201cc1ca86511192194421e8967128d19462f686690ca1259e31388eb1282108c87088d920c624d41cb9108926b349c69186a9104216b468f48c99b224d5c6c6463f9b6a4d5c6d84395872a1a943728a29049219b431f88c905850e5648c839511fb36446c28d8d0d52269c97c8d88872b0e5447e89198cd24ab430348fd91d6250421187e722d2303412f8c8091d7365c6da8db10d52269c97c8da8872b0a8c1ca88fd072a195430389470caa181c31382a3087a3b3c475813512690e5632a86070c4e3b3c48c8d871b2234646c28d8b15e6363428683b90d52176c4b38e55072a3ad24b3d285134e362248cc6550c0e24644a3cda11b26368c8c587e69233195430381350c4e10f47678919126b19543038935128336749ab8d98926b19542118eb911b21b6436d86490bb2459c1ef49198c4e365c6da8db115f61aa41dc89191d8612c475c4919a50a269c6d448fd9b0e34641448c7691d734841448c7e91c3108c3f348d9a226443c2b49062919b14341a586a906a9232609a86d891830ec442548b7aaf64892452c32f2915225e1d98fae91131a643fac01b25051b76b3c8d9c8be316dc2f345b18cd245f22aac5b125dd13f633686de888f3bfcaa09516880b19a436e422b8b6e506a09cc6550db1039e60884470d75039615c859b0172035c202840f25a9035e00d94dc80e718ac7de406f886637a2036c2bd0522018e34a96ac803741d446c801a804f0fd421340258dde08ac1f6401b804e17c4037806d0036087c0c2817f11fa23241c4812f119a018c83b401b804e23f40138fd7003600940a885f11232238447588c909fa4d72031c6ab1199009e0138a0920ea3f5c01385f100c601cc7bd897480e727c44fc93ad0be2250444488a5043e0edc35a886310121fd4031859f0aaa27cc286852f1e0615ac2cd84b113d9009e7eb802680530a547084027a75a251c2cf802720ea0394039806f00da009400d85550052154428580d702a23e1c0bf8203246622dca0c88eb112e039c799813914a6156451140e793762b1c4d1893524fa50a206bc06f004e46fa014c0e5004a15540d385f100e601bc85f920e804f17c410f802712ce00a44dd8a7b04b60cea038c257067500a62f890750dd2599c5a78028804f17c483a86e9128e0f5436f865b063e23ac0138559145625f2013c5f1076e039c06b802707de0cfc7df8028804f01c4036801b004e09b470e8e89052e39d245bc07100da2bbc45b8ee5052a3b9a45bc29705363f8244bc8c1116e58f444b4aef80e201b47ee8ee305323f7a575c6a70b224a12557c58b26cd28f61d99060943b475c38590d49333135422545f18be2251e038806f070e1a5c81848d7877202e432b82fa8be3235c1c885f08bf7176ca4585fa8be328f45578a1d133201cc038806f0be204bc4a38551239a25f456ec6ab20ed2abe07280d700de01b42f88185029608ba51ecfd7155d28764cc9235147a01b403781850be2052c2e99158933348d44cc8967143a23ac2928aae943b2b742ac807300de154c2f8859f025e287256ec20315b92666037806d133204bc0c14adf83d2083a557c06f00da2aba4ccd23500e601c40378adf0aa247347c6899895bf4eb49ae85ad11d52abe557818495bb01bc0368184955f08848df4a2b8d563c22495c5db2a21235e83a88d8917f17b4334862290b30a6c791484b857a0ea23f3c69f27d91c1e34c83a32c05186e1d794df11f517c6036806f030517ae324864f0636580a2c2cef1292e3d22230cc29109619da1ffc4b310910f1e445937329f90de6178813507fe4d9218cc051010d0a4e51587068487090c1e34289831e4d22143c63521cd091604a93a484873e0c0db81b11ee10556122861b02aa090c143816307021a44144818085173edc0db907e851301442f580d5010d0916121828902aa01b40868087003a11849e195848487055430e88591ede441c33a90e882ab18741498154841b1e3cabc41698be255720aac20d003e008442c8155048605a4aed83792ae9090e36a86cb0dae1aecaba837906c2235c1c8416982aa05f442c81690d8e55d435d83791ede5a6a0b4c98112de0be430e861b0c9605541068021003e05d40be817b2aea0de414580e90a9e05a498c81df0b1e09120b4c379051603a40b483a90b6e069a0b4c37906c105561068081003e00744c0817d02f625bc0aa885900da1b3436886910d9e077c0b4824305f20e940d5892a84872604368817d02f61b3c0ef86910d9a083400f81750c3a576c1c4824312c63cdc1d3931b252a153a121c6d10d9a25bcaec82fa82d31b3c34886d10d9a090c18c95db02d216142bf96350fcd05a627381691ec5090e30d861d074a192c2c284cf284d083630e806d010e035412180310a3e0834ab095750a6b1b1436f424382f6021c42c810f01b203544c0817502fa25bc03680370486090445f854f0b6e0bc4aba86d10d9e14d40ea892b9c8a389c10a8f011ce922fe30e82938a8a1b8a122c1d5032a46da0aac05508fa10040aa817b15b5) (ReplayFast.packedGroup 6 0x23f642b91851f222374126812f11ae3f1418f94a291f741245c942d78032249c6d3850d1d9e0b5a475c8cf11b34be41cb48cfa5f2006446489271b6a15a46d0850d003209ec767887910ae517c502880f10ca10540978c912352098c2cf8db1032a19a437148c9a5f2218445583979d9e23241cb932291933b3c99248bb8fea43c2430cda90c6f13fc6c542d7990a0ecc42b86c327be46143c784151dd2304412f832d287e0b5ca5f8cdc8c4f35345fb9522855b0934a114019803216dca0d80191d9e189c43082ad0c6d208632b91728c6f16dc439883b0b1a146c538857f1b72122c2ee94590c6d1f0e1e982a3063e160a156c0191c460ab21a8c31f0ced0ab63e1801910c2163415688bb1a9220848bc83510d560eec0c48a34917714c431348618f86006443088ab9b2213fc6d748619d9e41ec992882197ea33523e1c18d0031189e00c8e231b2e0aae76782aa878b108c410867f0d020f142fc421d8b3602bc10e4569a71236a2283cfd90dbd098e1dc80b92a9a077424594c4803300649bc82628033006424acd9718f235a45c3401984c6006476782ad092a141c2b48bf31aca31922b4c6c30f4254ec5e68a2d1655141e6a7953b1815125635286e51f7e125463d910d15ed125635286e51f7e125476785070a1a540479945078d4a3efc24944958dca353c88a8c7f15f6063c49d83f1905e3362106c20d12950ab66908c571ad22da2131c395055a098c19943df9b7219a46db4333990a35a45c942639d9e006413182ad06660f7c63d8d6917110f7e374850d10ba1c141ef88a325ce167c32d8f33226e19dc245831f092a0e241f583e907b60fc499684cb00b6490a24ac27109272a5c6b48ab487bf41ec1cc8cd50a610e662c988b48667349c97c95670a610ab613180191d9e36846908db50a1a28044fe885d10f21c143fc83991b660ccc33f88a325ce16b42cf865b1b5209d489b86771f8e15644308507092a124c17f82ad28be012c3134399a5ce19a419986a91b61098e13183959b2e367463c963d170d098e76782631b42369c1cb8c7a84c73b3c00c8263072a0aac1cc8db92846519420a83df190a2eec286856914091d0632b80b905f10e6600c8ecf04c60aac1cc8d5310ba3194aa28bf30cae04d431f865b24421ac66a485308c7f1c14b26867687333b3c00c826305560e64363865712da3b3c42e87052a1e19dc607832f0f8651921ccc39707324c94910932287330e5c42e87051082196ca878677063e320c5e6946529fa261c20a848b26590e5e42e882d072e263c7c54397873a14b499242ab9a9e0e5c6da865b055653921cbc85d0e0a19dc1978b8c872b098c00c8ecf1a42349c6858d25072a195c5f683972a1d0e566859465082a0e541cbc65b07310e5642e87051082508c126843529fa543c33b82a309162fb418f932d05e5098e76782631b4e4d5c6d18669072a504c3074395934e48846cf42638a1a3b3c00c83950ca6098c31f83971b6d18fe767863f1aa219a491086519a924c9231fcecf0c7e488442e882d264a4c8c1ce8f8b0a5a263a31fc85d0e0a196c3348677065e2e3a131c601296a098a2b4cc8504be1b747748c1087bf0d2c64243c7865e2e4a1cbc6070cd2122c1cb439991924c921cacda1072a36c43298607091619a42868397aa7a44da1cacdb50d520cce4d38da902bb164c0ae420d841a20c2155d389244236a200cc3950032363c6c58b852846096c63b4193803623ea00cc3951d9e064c00c8d93231615a200cc19300320aac248951b12b50aae0c983950032366ca31850d17224f7c45586b083270e5400c8ecf1b2e36cc6d0850d2a7d064621184911aea54dc1e34019872a3b3c1ef8d871b2234646c78d851b16143400c8d470dd206440c7833315e61aac4678cd283231ba49a78274803321cc8fb80190322064c32d863512fa1a0c1cf419390ba1c1433b832f1709064600c849328ca109420d89ef13d606440c982ab0cb648843f4927a8557217438284350cee0ab4155810523a50cce2ee897d2266196c1cc843480331434439919310ba2104a328425083627bc4f594fd266a4ccc2b5865f0cc20ab40c88193072e189c00c833310321c9c1eb43df872a0f7c6c98d9b1b2e12444ad865b244213fc6ca46278322064c8e94569a8ca36921efcecf072a15a442e8857105a2194211888b07be36e433f86b28ad336cc6d0850d2272167c8b284ff1b510e561ca856900e61a94b1c85ed0af607fc9cc86988ad322ec47e8941072a189c21e863f035a108c0c485690af604ac889957d22ca42042e386508ad31f9c6d1874104e90e561ca85690dca236448c88ea926b063c0528f7091d701cc2b4c569117718c445d48c9a442559a45dd3971ed6451c7684569919225041ca8627087a22ec364863f0ad22366a78857925dd22ee1ca86271176142c21e88eb0846418c3f393df1b4636dc2ac818f1b56535457e48bb887a348468d8d1d1a4e348c21186a9126a208446c8d1f29e219ac9104395872a173c0398395872a1b2483388c9072a2504313843d12ea122c8a389a30846418c45d842312ce063c3f3894693473b3c6d0850d2d2e44da4bac627087a18fc2b4c4230ad222ee3f38da28ad3108c831910f11b215a449a818f1175251e57e859509fe36aa45dc4230fce36dc57e8595193a36aa1cac3950dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15fa563c5e123592ad6146831505e50f2e9ec83ca952f0374075822e94f7460caab465188621942534d3d927a60bca533d08309d21e420cdc51b03351e4628a858b0f212986a218b4689e70d5c0ca943b123a50042794a5b831e533a529d61f006d28d62558437016e133a2a1c13505f110ce2cb85430a7a14ec21990948a87165c28b83f1212a10ec2a14a2d85e6248c17b4a2b914613c49734a2387123b7249dc4f11275282e22e962894130ec487949758a3a25d2501c3b9138b02e42cd81da84c7166c131495585ee458c4914937a8020e1a480c69f20491eae1d788a325ce595448e43df8d4e25521a8c415068304bc9a54169826a1e9a073c9010ae100660b4937902d21eac34f885d105a1b0c3d0878f10e647dc4e2801915fe039c66e8c850692598c1b140e7990a282c97383890c36280469383b51822039c1a0938707bd006600c81690f561a7c42e8705105a3e2c33f86ab0bf224dc20a92e70712196c1a886770dae0c7c29d854307d205acac14a018712064a49bc63718850d4637492e707d6196c1a8487598261b7a40fc827107637023d5cdb502d21a74380886314060064359907b0d5233646d8838910ea064a0b4c1690f550e5e32987a682d30e5c7de862b00321b944178169103e1a7c50086c310ba1e84382893716822374a1f812f165616c45c8946512fb10549a54937865e54e240fcc7f171a1a8c49b4397a83a207c0b480190d4e174c1cb83570a265414b109629081655d4ab8439790ae46141cb86371b5e0e5c31b897d0b2e13fc6c8497d872e144c4be4397872e321240fcdb502d20064353907b1f16336435483571b62144ca8295752c5105a60b487ab9a9e2dd46b48c648c6f144c65c43c78a2625d20b4c9c5078e05a400c86e5105e3ef440f86370f56301450447ab98fe36a466c8b8d04120cbc3d593db031e04bc9b58da094131a7c43991f714020eec8a19599031e2e22500cc431ad22d5a40fcad915f62ad4565881f152d18de6908b691a3e1a7c1978be314010f1e4e281690c6e1a7c5048daf078e2bfa504c637138a05a400c8a090a261a7c42b887919723e2c41287550cfe17e420a934b26f604bc63e8c57228231ea504c51319722ad231bc9c502d200646908afb1b52082431b8cd90f5606240c7912d1b4118de50180191412165c31b4a098d4e0dd62fe8374940b534c36f4a01841254046e443c7878e3f224fec0db22a527e60cc88c893e716f407745198b324dac29e8519042d27c637485e293df27bc25984b11f6127be87c84b71f6527b618b83ee93d716cc8b2466f8b7a19ba4e2d19d003126ee7c888dd049a269e097856892fb14f465c812f11ba33723a0c5990de918eeaa784408ad33f14a2388d681cf039c642439587721d02199d27905e505a62e9801881cf097c60840198032039c0b48f25071e25f20b4c3950032039c79283af0dd24be4199856911464b9cb1b85bd0c3616dc32d8389264618c431d959101de089c1f7831f119205a4134825f20d617244d38dae8c77039c97c8333003218c499188a30b7a1ba4b1b92e70ad23c941d783cf035e087c1f7831711925c040ca816904d218ec12f906b1e323e6c85781e70076296a199d4e5066636d24d3ca2b19ad18ee374810b09fa0cfa00dc01b0c75091600d82448a47006c291461b8036186a4d1c01b14d1263e00d8a608f5f006c3d74875803621d24c3c01b25c11efe00d87be8bc7006c2f1497d8036562a0a3c01b028d128e00d84a28bfb006c2fe444d803611322f7c01b0bdd25d600d8be492cf006c9c849478036571a4a0c01b25b524ee00d92569233006c8d048fb803655aa475c01b27d5236600d95ca919f006ca7648c98036567a430c01b2b191b7600d940e8d63006c7d14651803655522f0c01b2ac1177e00d94da8b73006ca71456b803652c224ac01b24b1124e00d93c4891b006c99740ef803603ba01bc01b006d0fc600d911e86170624a4e42ab906a3082073c4951d9e0aac37280e706162b94632813b10ae461441788dd19910c2e073830b1a9e0aac37286a500322d3c6a3842318ca4e6c5ba430b8036039c4e28d4f05561b9400c8c6525ae2b9409d91e723023ef46648b750c56329c12d8bff14c624246a986850bbe17843ce879709fa16c4b1c8669031a20b43c5919317e609a419e859f0b66352c246832b29f23f7c2b680ef02de15ac2129009214a0c2c07884df14cd039e07392f905563b3c1f88857230a124c2dc8651027635a446e9235071a2d5a328c2090e021f044898b408b7331f46b48b8a87e3039c15586e51d9e31fc88a8857230a23741f8419184123bfa073c2ab0d4a006437285b9169e19441d986af1d9e064442b86c3230a1e3c36e8423124e1ac48b4829317c60cb407346dd98ee300c12f943f223652fc669419185561a9400c86e50b722d3c3288ecf124e1aec31585b10dba108c4308c7b0322320a430cd6928ca2e4236ecc771ad22e12358c42328be13fc6cf46518d4a00643728b4f10c116e696b82aa85af167c6ba42ab9d9e4be415586511aa90aae46482d725f23b3c1558daf11f62bfc43c875510ae1fdc1048c850dba16e44e881891586369a155c8d905550e5e83d8c4285af0b5c2cd859511560b5c2cd8595072e218216bd2f9119e0b5c3588d5485af233c97c88c91d9e23ac6d788fb05ad) (ReplayFast.packedGroup 6 0x58dc973861b09e214fc46492068ccf2324333488b9f161aac44594e497df41ec6214b879faa1b824a5cb8725f22fbcb1e936912952fbe66b829317de13fc5a14bef99ae096427f8bce97cf41ec59d4b5386920d2c5a94b87a5f22f9c9738a25170e2ee427f8b9a970f196c5c38bef06760a4c12b84ff18312e1e5c38bd697cf1a747c586ab19c22d845688be71792354e1958eda9a4f41ec5b04bef97de2e1e1958ea6962f2c5c7c54063857a2e1c6938cd900462abc031893f852224fc25249f9857a01b47878a0909d627e26a8d5031905335e66b8f8a9a9f04ec8494c9b991e108c64d49df8d0621343cc94ca91d323a44ef4d4d883e00626a5c4230bfd349673b8e8b052e387a114c08504512ad61d9938a8a471ac42914285850a2ad255fc0f9157d015e02b8d249597162c66485b71596521444a86e29a43144c4d148f998ce23e4a818c6a939327246908f149a931ba443a4af7a5ce0e240b191b329ea560cad285508f232bdc9b5937b08061e4210bc599003e053c10b4d47863e3a9a512c38914491eae3d5943a9a7f0fbc19b887487bf1ba41ef4d3782760e72699cf570f3931de645855d18ed34be73791b88f270c0c1e887929a5b147c0934d27970e016c3954285a7b20a141994d2599721cfc06d82c8926f24dc7774cd383e63d3a2c2c585090a006239ec2bb0e7928666698a18891305dc2444d238cb610d2499c097012603540708932805f00b401785f69a43272479082951e59334e1978cd29a3f372c6f884911c05252e59684ff1665207e40f894a9a3b3bbc0e486e09a37458c9814d198cda19ac07749ad93e6228a4b6c2a912da3f1a311c5ed0caa19a44d68607228e188a685cd0b29c9345612485069a1b1ba4acd4d0b95fe3e2a682c5ed0cd226b4b2d4cd3865630024d6c6692bb65964669445b84b232d222bc45708b50aae2ee89ad0555340e6fe8b1d041235f267fc32b1e1133f66ed84231b8933ce3349220899b10442664cef8a1a44da676c31f285533a634f928a99cf351485d8c3c9607140c27d8b0295cb2b943274ce38a3e462266ec3bb17e10b1e16386de99b706a40ff86e099b32e1c02b872a8c0b00fc3024cd78cfe32d2669c5ed0cd2258c956864a95ff1aa43558afe999f16dca5288f69993162c47b4cc58e021b0c3e087b32869330e83d888a998359c4b379672997f0afc4224cb9a2560bca455d117115532d634f9420996719ac6f14c9d83e6416a422c49f25e5121e2188455090d116e22d85ed23c5102e2058550854f4a6c4224287850e0a9a58acb1513fd25d62f693e712ea00da648c5ed25ed3206640847308f23d12221c0330885321628184fb1731320688884751e952c561218297162931fe1e4801898f301842204c65a1f612dc7db4c5f86360b0a326c64b0c9a02643fa485990b2401c78b82992141216685e88592115315e02f8442981710f41e44ad381ea473a168d0871f3a0b4485a4287850e0a646054287a1a60a1c87547838d421e0a4c8c03d0076001a4bcc0fb042523ee79c847521f521ae18b867290cb1a8442e882d084217e434293de8bdf48742f788fa9047235c2c18ee904e208ec04b80610806251c06b819f2829070697c8c5f095e41ec4328cff18ae2b4c6678c83287233bc2cb81c10aba4b7c66d41c1a87233bc104899113261adc4bc886b10da208c3e494a107b2135c08281f506061c9438c949f0381317e432907b19c633fc68283c519de1a7464185131969315e97c907b10ca33fc8ce87e919dd219697c8864989f58f42d3486590ca2d5e83d86af29ca222c5b48d690b4d2196432907b29ca2d5c67d8659082a40a25abc55d25be00620e0c6b710c61d3c7c790f50381222ea2d8cea90cb41ec432888b29ca2d5c5b486591ad20e742968b5a911741ec34e885d105a222c20a934b025e0e74626cc4b09fe3112445c88b188733ec61fc4ff19c1219683d869d233a215c43286b329ca1a0c5b489e9187e337c27f8ce8987f1a7442e882d0ab214b444590369843025c0498ff293a305bc2f8452f93020bea131c9d10a5e04bc1314c11812e024c17c4c0f93023c7a606c3bb2345302e79a8f3b0c6a3c9a604c0ff00f5300e1d894eb212a2ffe1ae82b92d592fee097839c97e70ae44674bed84b63e425f2c2f9282e0bea5f1c27918e12f6e77486b104e12f36a3594d704b22f2a5c9cd570922357a4f9c5bf13e52e4608194d0878b15641e246278b36189a393c4d70e4d2e3e2328e6094cf040c533415781f6055a377c6ef1e092b3e0468ace971b1a8ca5a4b8b8d4652ba2fec6a70bf91cf639e864a84fb02bc13e40e981d25642251c51b09452e2608096fc80ef07a403b472783d21c9a140c29705012e1e32a8ef28df71a8c37d4a6789aa4b7248cc7811231233ea6f88ce8c7b0e5431e954c8f231e4425380eb26fe299a131c41504c51b2e36386cb05e52e162cf8ede96eb2cbc1968b7896df2d242ac8b4496d3312c2ac8c4696af33ec6758c4d28722b425a0cddf1bf650e458d4b2b8a7a3d3484a4b279956156464c4b178d561aa46814b159f823dcc76c901e96231aac62749e38a1a278a587d44f19352bfe67e855919d92bf602e803695f70d247e54af78f224daa579c6570f4d0f1e35383c695df042c39f4ae58cd6129255ad3d915692b6605c92ec959716dc98845238a46)) (q (ReplayFast.packedGroup 6 0x1a169ef868512011946530944304b22f4a0a7c651029e10e4b0c4befa596110429f4be7876e087c5934bd184be32d25c9c5f30c112e361248cb8970b0d5c9a64027ad12009a5a0c09701260bda595c51d006d236615c962a8ca3194446c4aff87e22caa49dc3b30b3624ea55bd2f9156d02d62cd80b5276d127e24f8036956f107ca72919d0942070432986af1f161aac55b8afe92772c9c49d8b4096f3127c21785f30825127628a849c96270edc0c9493b833a050c0ec449d8b7612723b3d41f236d130e2cd84c32919128620f85a70942087c2cd8657121a1ba44108691127602e47e29605023e1d9a49dc6e9076e524c81e88a312761b7a250c41f043e12824e8c9d1193a40024e8c1eb03de4062250c6e9083e169c1db83ef094202bc19fc33f062e4b9a250c41f076e169c37483ed16260fbc2cd8a132c0a050c2508195247227448db47678dc207fc8db857d099512863748653251a1a4436f9239099612843228767236d2da658287be93f327e44584b419e1a4e841608036964f0524a3a4b138b5a228a582c03527a12c0668c8a088a93152406b4acb8d3e097c8944ac187620af439580b70a2e233a55cc2a32ca1296e1a3934c8df7176c37d45498582233a20fcab90a92296c2cb841e95732ae452d85491f161aac96f8c4b00321574a724ab98ba6296e83d8a5b25f21abc62794e4956f3354539c5ed0cd2594422e964894b74be483d8b6929c928163e5929091f3196c15193a08c4700cc0d345498322093466b4191827a06446468623160a15246e194391b763e2ca7286a90aba371c31bca0b0031188e09e81910b4e356c58285491b8633840e094391b76082490683bb1a52018c80e8c188a93064409e8c8d160a0e74097813b112236ea09ec13d0a92188c31b81910b4e070427f869d1bf658845fa8f8b0b3e488c6f2463797f622422a4c13d032215243118637073a04bc56584ff2c524cf47c591470da61aa43038df88c6f064483d84ff19f5188e2a486370322169c86d837d12262d2a2a4c5d3027b4be42a485a703820644357869d0c462d0447c94e51f1634dc66086810d5237745fa845d1ba204f4a024623964e53922a4c1910c6e15241be88f90c460e7409d8dd70412244c5d348f983222c4c3f48b0a8c4713fc6554549832216b467986e71f1615243548a730c4518de31b85a7032223e40e08d7b2c42167c34e8bf51ad6488c7c548f98322169c31b8c6f073a04bc99e86c920ce4d5c6bc46378b4e06445768d631a6e31ba02bc05717c9188e4f58d190dbd12e615194e086fb1a748cb4191832212e41be86230c6e322c7c594e50d52313464744b98ba60df220fcc7709720e721bed2f9032231dc1be841f190e1fa4645441fac7a0e7409d8b9486fb2adc580839d0a5a53920c8c62318ee10541be819106ae4c0420f934b0d92347220fc6a706ae144c98086c90dae28121bec37d0c464da4b1e819106ae169c34e8c7708462cbc77796ad269a0624151841f25f22eac9c086c3096a1d5c0de8bf5172612441048dce883f58f454d437d98ee108c27f92f9192d06460c8863706f906461be963d03221a7463b84231a9a2db47c58b8d0d022eac5d493cd1536296c5d1437d8322188c641837d11f21a7432c8f8b0d86105420f86810d521d5c00c937b1572174c5058ac09573316c6308b85227123e634e86591f16108c6a686810d52316455c8c9b279a296c64a437d8322320c2d3837d18d21a7432c8f8b082a107c34086a9003231c49bd8edf027a31aa1becc8319ee0f144138c6d2326063447c419186fa58f40c88c77084618dc311865516da2e3454d8bf517525944151927326910df6311837d16f21a7463b84150846107c00c8bd117ce3e2c36187570ba62b0433486df0d924c025f3cf8b0d52282c6304bd198ee1a7455c87010f82218ca208c9b19e64b3464b4b7986fa06445bc8b3d0d3a31dc7c586c3082a1a0c3ab87b326f6174c56086692cb20a8c1cf8a8f031e2d1a560d37b0d522b046568ca5269604bc8a0419186fa0644b1e8bd12c7a1a7466b86c31e021f242e9891304122fba5e8ccd718ee09642118bd08323064431b936918ee108c597419186fa1a745f386c30f922a3c591819116912f9e2e98b7998ee108c5a2437d8c46169c5bc963d18ee3e2c211841f0d5231a400c8c710a26324422e872906fa22fa5bccb790b4e31dc20a8b3f06820e725bcc5a718ee108c5bc4b11884631da311cb110c4641ecb1e8c449623188c63b842319ae58f483d85a703821abc5e48c4700c63e2c6828b108c47188c83d8b588c472f9c63b839d082a108c83d812f26d2169c0e08b5b164a2abc0318623171a2d8a63bc69d288a19fc8124c4d98ee15645058c86988715746574bef957a0a4c6a98bd496cb43bc994848296a71a94a9547fb85321fea422c5f3197d145e2f9884480df145c03748b98d4a22e251ac69f23810e861d0965492fb008c51a494b8d4e55d213ec59b04f9039604b80e48ff713543fd461b8dd232ca2d3c5a725ce196c3748d471b59169e2d392e70cb6252c1da8ea7063e23bc50045a792961abc34e92f917de349c5f3861b16a6215c83d8f8b29ca27a4412867f0b4e04bc4be85f88c371ba45c3907b16be2d645b283c50cb2186c5ad4befa5f22fbcb1e92f920f6313230dc4151e4a0ed437488a30a26) (q (ReplayFast.packedGroup 6 0x1f6c50645a58076373c3878e5e834701ac26b8dcf01e2433c33a90b9022241bc2d290c707f612cc28481a30fde1fb44fb87e50cc9169686786752172043c088806b103e19d485c811120de07a426b8dcf01e203743318d27218627dc3f788170a1216942578567141927de6e791eb2db1207e78f803b20de022c6e780770e16397a214c123218a432c08590b913ee371c86383fb021241bc08590b9020e3c7c03590cb1b9e196c2148afd218510a626b80411a3a12c452687ef0fda068c14d87d10fca0bfc214881f1f492bf686383fb021241bc0f4810b217201ac26b8dcf01e22bf485a8a270b552bf602d90c70216041c57e92290c0b3c7c7898605210d2bf61fd84d71b9e23d24fbc10920de07a408590b900d6135c6e780f113ee1c2c38a870f0fae1fcc2d58afd0a1219d485a83f3095e21a486749f7821241bc0f4810b217201ac26b8dcf01e23a044fb85090cea12bc8678ddb216a16ac6ec91eb15f9376e20888689bb3042483781071e3e373c6e9c0091cbd2bf66e784d7089527de084906f00d6135c6e787ef0fd647ac4fb91f900ed27de08590b901ba3a0418282ff219e42d432289f70822129a4fbc10b21720bfc85a8305219e041c57e8f1e8247432c26b89f71ba6431c20481231f3a041c0858f1f21720c1417f80d3219e42d43f788690e1e2bf605884bd1c4a430c789830e8247432c4fb8dd3218e135c091871b0e421c3c3f980d3217204440878dd91e3d048e86589f71ba6431c20480d51bb63c7c087810d217241bc18282ff219e42d44348645095e45d487a83e50b1a421c7f1812304762bf26edcdd3218e135c6f190b90222376a6f1c4091b9e0c1417f80d3219e42d43f788690e1e12bc7b383211091376e6e990c7019e135c6e780f11bb21c2c38a88130fe63baa6ecd06f0076373c72f4dd389ae373c6e987ef0e1e375485c810b0222043c7ce906f1e3e00ec72f4dd5860643026e9cdcf01e2142425984b11f3a430c08590b9060a374a4fbd0cb09ae01f47ce81070216042478f90b913ee19d406990cf219a431c3dd8d1d218527de78f906f1b9e03c40fc40d39b9e03c428484af01a507e603287ef0fd61c3c03b800300f5034e8a38e810cea433c44a951480fb432c26b8dcf01e2022c03e900d00ce07cc069407d8116432c26b80f101ba036c06a89f720de0434b8b8f1f217201940fc807c9ba7433c3dd90cc80fb00ec6e780f10e161fac03e85090cea556425b90cf0f76430a6dccf1f00ca022c26b8dcf01e212cc28487eb03f307e486049f7a19607a404584d71b9e03c44fb80d38fc6034c3f585670a1212bc2598db893ef080c6e780651e3e02142e889f69b9f432423c847308da3c7c86190c5219a043c3dd8dc9a172371e33a90ce9b873f8c6e0c505218d36e68a390c69b6f204c3934db5836e47445194db38cea42e2220c403088136c691390b49b5f43343dd90c48a0b06bc0d9903f023e14126d6c9cd21ea0b2c16790871b57389485a4da987a243026d3c69f10e503f63ac80fd0b920cbc1094da59c8a1b623c3c6a50dca2d3a25cc7870972192a106c32b04b208326d1c44d04e136860ee82a326852716902879723ee0d2c1dc839511ae0a8c18f839f271a062410189c4826f0eec09b4ced84121f243ab83d919da4fd26cfc6e71eb52e2e5c594b6918306844604cbb85720b04a914bc5978a32ea3e1c6c90d8e0ee4056967d2d6504de09b812f240a1e5c3cc91f70f821f0c96741378b3602e41dc8fc503ba080c09b4d9d8dd22e1a05ac657016a2f6a699c32b2976095c6994bc59c0235a45e24c8181f64aa2605cc0b00310a9e1538c809b372b5409d8cf09b3315f4ae74c478d3e311a6cbcc6d065a2f52495c6a9125651026cac08f25d1199633284989287250c0ca4d9383663eda6c8cc1917b9250eb1d83af06ae3d4c1c489429b1f09a473b8d8dac22362cb07949117b9362e5e0960f1879361e357919d26451dde19582790eee52ea6c1c3291b0124fe582893e93bf33fc4ef952c90870cac6c0468784b653e43c49185104a532c34388429b03095cabc91f52ac9326e64d8b7f06562ff26bbc69922c604a44a34d7581f601fa6b9c301052a434234dc71b23d61a6c7b647bf823a101c3df462f8d8e18ba098c23302620a54b474313979a535c637825717f90be636b86d305f20bec18990469adf3094a2a8c989adb018402d8be49ad712840e0487b9bea33e413c8bb68a8b151443d49f98dd227e45c3463d8d3e1964a11885d082a0934420863c91f3313c47c91289acf2a0434a82909acb1774892880b104a17e26b1c423285d18fe32e863e9ac31a8c85b4d578a2637a420a8f7d1bfa2efc0978cb104b6424a6aacc292b1e23726a9c54522c5351e68e94a91f0134de95a93929a4f12dc8a58f6c81ef03dc2d54d1d89a612c44384d05a33a3df499444e18e721f5c270956f05dd33de15b82f899c303b492242f1abb649d41784443803e110a1f8c3f10a7d32feae98a28996727fc2378ed6995f431427090ca825b04b44444c9d96fe543c59a4c9b865e0cb459a4c9186523b6a647c981098d32368b18b8c98c358a422a909498b71a943728fbe98b30d6c9f04c4fa7c654b2626c6a31695311e35086a31931311619e863121450f5e18f83d6975b04ec5d64c19985604ec5564bfb8b3e3cca530c25b2845) (ReplayFast.packedGroup 6 0x44485c80d901b603742468f9d021a3c7c6e7805d00be3c4c84390c31ece0b4c053d21f260d01f600180d10d2e159c03e80a7207e160436986d70b1a033c7ce81b3036a41bc7f1810d022242e407b805d00be3c4c84382fb21860b4c25b8b2c81ef03442b3807d014e40fc0678f9d036a3f8c090800321064a92067c00301a2159c0539083207e01f40d7810920de06c47f181212cd5029e03e81af0006432c26b80d101b204a40d290c1074607d485a80a71f3a041c08581091e3e42e48378fb90b8e0f443af8978814f034403e81af218204a406c81a5074642d400190cb03ea135c07880a721720444087906f1e3e01942d296fa814f034403e81af025203640d283a3216a023c86090a90006432c0fa80f1063e0b3c0538f1f021a41bc2e383e907a2084a053c0032196135c06886950d2e373c0788e8100ea019401d971f23561da478990c7096e35dc861407d8006432c0d1821120de04341148f9d0006432c05380cf00fa36e486280f7218d029e0788dcf0006432c26b82291f3a0844837810d1e3e044485c85a30076205c40a870f0e323d9c19580a68423000c86584d701e20842214c4b729064b0a1f4c003219607a42e384d719790e8603590c48453000c86584d701e2042483782118b8e07a42d1881d0ec2083a091c0d10d2a1a5c06d8e8105960b3c091400381a2000c86182111e3e59ec38587110e2a1f5c39c87cb0ebe1fcc22990c50a96432480682f5218240fcb4081f102523f8c114906f06071db42b3857d1f02431a114c5c9263a34740d79295218d084600190c31b9e03c40878107021a084485c8f9d20de43142a590c9201a17240f28db50cea3f8c867805104521c6c38e91e510021d7c17a855f124a40fc29281af1d8d08a674092c3260e06bc0d982cb059e40fc85a83a12099084600190c3020e3e7402384b708a61f643f287190881000e00184d909aa36bc86741238e0e42d2001c0d10d2a1a5c6e780dd01b6035474090c100063e74091906f021a124c78f90b9060608440f681f1207e40342a590c51ed21c2c3eb89992b6a0fcc8638d991aee12bc30242119e3e00ec04580d11b9e03c491e8f13047a4e4a091d0c10406048c78f810f07d243240918f1f021e42e41e8830303ce000c7ce8dcf0b92022c56989d304522702091c1e700063e7404580d11b9e03c4032803b2192172407e8e5f0e161c4439c87e30ebe42a41e082e5263a056c81f81af201a0e8c98740039b9e03c4083810b02123c7c85c906f07a2079c864887f01fa000c06940fd8b92493c72f40d19b9e03c486482111e3e15e47ce810b021242e483785c901a2397c860871107a2079caf940d181a2430c2bc8f9d021241bc1088f1f024603547408005007a00fc7f1908701fa433c21490c502ae40342a387be8853034486185791f3a0424837810b04223c7c0918dcf01e2152c3dd900d2ab607948f440fd8af23e740858db281a701940f38b8901f9034686482111e3e15e47ce810920de172408590b9085259ec38887150ebe1fcc68e90c701a603446d489788af325dc861857901aa037409180db0e4241bc24990b904223c7c6e78f69139a1c2c16582d3059e1f2c84390b50cea4d0486786330c8a3e9486349778af2035406e812301b61c8483784932172084478f8dcf139a0b2c16982cf210e42d40309226903f134c863457981aa037409180db0e4241bc24990b91b8e12bc09184b3218e15e474089768e43084478f803b2192048c6e785c91cbe1c3438887150e321d7c3f982e5207e1c8486189f7095e12cc40f49f79b9e03c406c83e5015214247f184d31b811c861088f1f219200ec6e78e5f0e2a1fcc38687190b92048c06c84b7258634741f28dc2842343240918dcf01e20364083810d1f3a41bc2e48211218612dc39081af036e06cc7f1903f0a0a1dc4434d0c70ace134c5028f808e43041c7ce8211218612dc864810d20de17246e780f125861c74390875f0fe6142406892c08a8b152c80642118422431409180dd1d02100423e8545219908460838f9d01160434837810f2172432409180f101aa3a0443490c300aa27dc25784b3218e100c2bc95d12bfe36642b3903f0366078c1088197022a2222108c4d500d617248ee874524ce1d64193821093ef1354086906f2192048c6e78a670fde1fb48f587e50e324abc220c1071f3a043483783e51fc603c406c80a9088206bc0d98567128f1dc481f4869821a41bc0838f9d096e394c5334605a172421c302921f21e9212681f881fac02431a220c0f101b20f940548ee11b8510a60838f1f218a373c078804100f61c2c190c7d708a5048e86581230347170c8644123a196135c6e78123218a10a47ce844120de04340888f1f217200ec07b90c7096636e455f8321149903de0868f1f0076044485c81a309ae373c07880f70a1229343f68f130e32212416582cf1b5503de08890b9021a3c7c26b8dcf01ba12bc25b87db218642d420184a70c6603dc3bf86658e1e3da207bc2cf05fe01ac158938f0462005c8438947144e03dc0f781f3207e04948064441811601ac26b8dcf01e207a4332807723de1fac2d285091e3e12bc25984b7218e430c02a90cd09021102332c6651e3e043c6ea90b88fb712bc25b88690806430a332c1e909ae373c07880dd0b4a1fbc40b8509095e12cc25b90c72186)))) (q (q (ReplayFast.packedGroup 6 0x40fc0e18ec6864712cc7ce41f98422430c18182288003432411484650002017438581f918123c7a0fcc177008f08448618229008e061624090cc81a7411c85c405d8fae1ce4225801523f9011e837810301fa432c10890c3219208a42328f1f008e034c7ce8f69045e061438a82010fe6141486384d300b9034e08180030e7e12bc25e90c70122134c28487ef0e1e01fcb05908723e642e406990c0808f3c7c83780fd2196084486190c9045211940d7822f1f3a071c81f81e325821d748f281f9008d08be081803b1ed21c3438887190ebe02a49d482e5095e21220fcc1af1e3e03f486590c9038e40fc0f192c10ebe152c7bb90c481fb084486190c9045203f40d781f9201a05b478f8323045e41ba191c1f90a8d08bead8875f1eee0c820fcd0c90422430c11481f9045e3c7a0fcc1530b3e084486181f9045103f6864859f0422430c11480fd20de05ac806822f03f23c7a117c465045e0c86862830388f64332117c0ff03e6000427091a481fb0844861822901fa080c2cf818503f311f42a940fd83d2040c26b90c90b860844861822908ca000c0b68f1f00ca07e428484af26523e74045803b1ed203f438583cf045e01da0fcc1e902061fbc3f881f90e1e1d7c7b4807f2c1625e47ce8323210e47cc85c4211a19208a423282112196170c26b830320de0c84806816d1e3e59ec43b8715035e1fcc16188708643135c2e187270206206440e87f10ec2142419089248607084486584d72192170c0b5900d060607cc81f876d0ace168c0bb88171e3e1106387967a860705ac806822905ea0c648b690c50e2259ec2388f1e84231104837817704521054220906f08a6403478f967b0e161ce43e583030421110620a822908824034229c16d1cb1110686485c9020608a423284530586110481f811f03fe4a5443481a6888308a42208f1f06324314238c47f2199114e0f290c9035e4b043ad871925863e740e391bd207d11060a98203085301d40c24321835e0b0a18cc5cb08a50b0e00184af096e1cfc7ce422f85fa0c9c1a190b88453009c11490c9264604bc0138229219227a47c68347235a3352114c2c30d5e432411490c300064554376847308823c7cb3d870b0e221f5c39c880308a6158c86285c90a9641bc80681fb05ea08bc0e1903e85871abc00182c305ff0c6478f42c3a19643242e190c9219608a4861804108ee0bfc837856302d61ff480685e70e720b0a17fc5c5275e397a114c2ff0452431401390c906423c7c2388429095e1354246906f0af21f8438a8f692d0a3e722bcc229218a009c22583f318ad151e0b5900c891b13542388a670fde47ac3878dd3089510a611490c508e2009c00195950806431c0d195b51f3a1f743a39329038e1d7c83781af207e078c960432180be000c04342ff804e110a114c05f004e492a0dcd4890309009e09785252192009c190900d0852123478f80ff0452052c0c28c7d15f2080c2af87fd10061ce438882f51ed2582c9c181b8845308a486282ff080214e429b848d1e3e03fc8648027064240342148e810b92170c83790cb2ae2151c81f82f522da1c447b4960b1f3a421c0498d53212d151e02f80950386047c2b5904c85ff123478f90c9004e0c8480684290a4a430c9bd967b0e161ce42a385c905fd151eaf7967a891b009c220c003063110a6001847308f2430c78f805f010d0c86864832108f20fa60b68f1e8643432411490c50a4a152c86585c30abe05ac3fe8db720dd08a68648321045217240b5906e8643144c8da43059eee055c8b682ffa0de0b0e17a876d207d08a6864846d0a4a157c0b688031eee3c7a013c51326c2433411490c525be1194864852500061cfc7ce8027218610c42408f1f1eee068c8b68803218e157c2e485c320de432c6cc903f02d6011e17a900c804f114c02384b7004d08a696f84650a4a000c23f847b1e3e430c9bd94c7008259ec8a3873f0e1a431c4f787cf0451091eb3d84b107ee3f44386423d8e8e3e72114c3f7084d084617a903e834711c4091c3fb09b623d47b4412182ee41ba084c4b32d0d03de18b84eb24e10376257843c81a33fa45b440cf86421f32055c4d909ae433c43090ca80fb12dc4c5405d89661422001c07d1f3a041c78f810b2172000c865805d20de07a42e38dcf01e2033c85a80ab05960b9c78987932181033e03281e90b8e135c7dc85ab0ebe1c3c109832f1ae902ae03e8f9d020e3c7c032810b2172000c865805d20de07a42e384d701a21a5434b80f101b63a04383903f218202341e895f680fb000c865805d20de07a42e384d71b9e03c405585090fe21d7c10780cf1fc60174837807d01b206bc0d98946815712dc05590c2819f000c865805d20de171c26b8dcf01e2010c0db8429218602aca4180a8815701f406e84af09662834863405d8006432c06880dd01b2036c24681111f3a42e402e8fe3019e1d2405582cb059e048c85a903f03de091c16181b502324a82055c0cf0e36036406d80dd091a3e740868f1f007601f4078930707fe02ac86190c7095e2832067c0d901b603742468f9d021a3c7c6e7866480bb01f400190cb01a21db481f81ef00ba033c11e826c819f036406d80dd091a3e74045810d1e3e00ec08890b90006432c26b8dcf01e23c4c8438f672e3e0b4c386830505fe1c6486790b507fe02ac3ed90c680bb) (ReplayFast.packedGroup 6 0x12bc50685671e3e432423c80011fc600f403d870b1026170c26b85a08023004485c82cf1e3e01f40e7806103f2219c165823c80230b3c0fc82cf1e3e01f40e7806100023f8c0088119207e025408b900d0016045407c80430006048c7b484af09661c3c86384030d62366411d90cb216a135c117906f01ee433c86081f51b290b3e03e81cf00064a1c86641cfa19a073c03e8003229d073e0e78f1f03f2219a008c0011fc6010c03e82c300223c7c7b4870d238604fc29288670596048c257926f039d08f61678db0839f0b2c04d800305ce4f04168401180fa000cb6b8010830b100c79e9146802301f486481cf058600047f18043002212bc0c2813f0e5e1cdc3a28805047a432c2e1855e847b100c0008fe31b3257fc81f8567047a281a0c2c1cf00fa100c00884af00aa14940c2843e802301f40e780f900023f8c02180a90e361ccc09f8525030a00420e7d0c900fa00047f180430006431c25981cf1e3e0c142329488860b01f40008fe30086432486384b3039e3c7c00188f12dae43120e7c479024501f686181cf218600047f190c9002b4b0c38d873301f214b4953801500f90bfe2a5818085cf3c7c84390b91e263cba172c4bd00064ca40008915097a100c02d8444845f00047f181b70b8e08ba008d3711f3a03e40848403218a13540008fe300aa10fc25790c9002205c483783e5242a299a008d0c50002000c80685530302113417e801103e24302161c465000652240fc4287811600047f18003022e07cc3b788a705fa1cec122871907ca41ba11ec1ed2181081e18b90b9020243020d1c20300020602080c10124c9048608b90b2815756eca9492a680bf12bc259843f00b63e7202ed67b06e23472000c00102420174861805f201a0474161907d02da3c7c05581a280bf081c78f805f023e40fc02e90c3258e59ea103c00102ee56720e7c4732191017e02e90c32192000c02f846508ee0bfa02fc15300ba0484000805f08523c7c028907d02a1017e02f903f219200042e082f50e8645b440287110abe14940e781771e3d073e0908f69034759ac7ce405f80ba430c02f90cb034605dc78f84d7039d068e02f85d10001017e04a806700be431402e90c30242000c27681ff252a1dc407790c70ace0bf404881a320de079426981031b99068e02e90c3000217040bb8d471e3d03f60208e5e80bf000402f805d20f9017e090805f1f3a068c07e900c8347054c02f8f9d0892017486180010aa616a42d781e1063240fa08dc4690031017e864805d218611a409080010b82135416180f91ca6142202ec1210002000c02e84c10b2616247ce823d218a068c02f90c70976081c86585d1195e433c07c876d02d640fc4e8900d1102046c3318acc834708f4084d0c501a711b4864405f8242000c02e84c11f3a00042e084db07f6017c78f816d201a05dc837844b03ca03d43ee84c922da1d7cb3f90790782430202fc121000601742608f9d0346432202ec23d218a4324090800309aa11b402f87ef0fd61c3c14390c701a63e747b48f1f02da05dc806906f03ca0172069c4bd0e7d017e11e90c502120b94864846d09aa017c00085c101a63c7c07f8509095e1112069c23d218a432423684d5000217040b68177201a22d4837836d03ca040c17e805d0eb241e419380d285cb432423684d50242000c20190c7050e1fbc1728f1f291205dc217906f26520c8c53342e58002170407f830506461422143d0c908da3e12084d0c5219211b426a8121000217040018287080601bc86393291f3a03e408442878a6e149486290c908da135400085c10abe1ff440087d70fde56d4863854d0b5213a4ae78a11095e3e7407c8508847b08f41f48f1e847b0a1c7ce823d00be02ac25784b3218e1ac4866847b256902ae86484791ed21c543f987110ebe1c3438c80f3024200042e0850909ae136426990cb219e431c94a80991b5a40fc85c82e5015641ba143d0c90242000ca53873f097a12bc86384d307d23c7c07f8479060a1fbc3f6870f0fca582c03d807f210e00248f982e70932556c3dd828687d3017c001847d010d08f60018115023a047c806903f03d608f47ce830323fa1d0c3f9830529123c7a182c12100061cfc86480010b8203fc23c81b8847b0474806811f207e07ac08a90c9000217048fe91e522da1d7438882e520de05dc78f84791ed1073e09080010b820b0cb3d837110e1048600081211f3a073c2ca83e2845311dc86441c382da154a0dcc4af097a207c2844121800206bc2e081c32186048478f822920de06e4117c0f31ed208bc38890cb0ebe2b7a114c221000107e678f81b988f24322090c1210002070c86181f9000643240d785c1040617440dc90c508da1354108816d201908460f2892500ba1d620dcc47d0a9606e20fcc0f5044241ba0e1c1c301e603d40908f1e838706bc0e1900d253a0fa20e1c1af03861c7496141c3835e00042e0916d0ebe0bd4492903f038641ba091cf6901e64bd207ec11d2cd5011e17e80ee8003432400085c920de05ac80690c90002172483780fd21960844861822908ca07e4862804709023c7c1828f770ace45b417a903f0afa431c2998123095e08f2023d0c903f208a400085c9091241ba013c4f101dd000610890c30452011c0b5900d000213541904001808e0844861805f004e07e4862800103d6)) (q (ReplayFast.packedGroup 6 0x42a400d81ff207e06c4100900d2192080c2e48211008501ae865806b218a019c2a24077a196002c86784f12182079c864800d218e02440008fe300061f8c3ac81151f3a024c03b81b1207e07fc077831721720f442e4821280ef079c00690c701221f8c3ac92c08017002c08a8f9c80b3019402c400ba196080c023800a80b346ec72f400b8016430c86083112192432c101800105fe431403581e7001a431c0488003020617247ed92a90fe6004e0d781b92651002e860831103ce432400690c7012200047f1852d00b23c7c00980670016403403e8f9d00ee12c400690c707ee00047f1804b084e1f343e987cb0e6a125c09f8567035e06c4a00903e80fb12d44ed4013801a431c04890c92182079c18880591e3e00047f1801300ee3e7407a84b52d1a1c9203bc4651301004e86490c102060034863809103ce0c4402c8f1f07ee00047f1852d009647bc39293310e661f448f88759084e12bc25a8f9d009e43bcac081af0596040495390b900264f1c1f390b480b3019423b80fb237603f2023d0c9000211b4021c2ff218900462b384ac801b00040088f9d0086013c023800d218612f423e8184801b01dc0d78043001a40fc02c90cb03de00047f1811921924a9c39787392b7a403440d807c80ef00447ce8043009e0164865800d207e43240008fe3000602f425e90c308e6170c296855f00023f8c08c87ff0ffa470c39c92a72b7a06c405b404780223e74021804f219200047f18003218a01dc05e84af097a011c861407780b2432c86490c500023f8c006903f023200447ce81af01560b94861404380b2432c245804280b300047f180111f3a432403b84af097a430c02c8f1f2cf61c343e795ad03f2431202cc07700223e7425e90c3095e43240008fe300b2011c86240b7a01a01f60b8906e80b301dc0088f9d00b202dc20490cd08fe216c79f8dc880b300040088f9d00ee12f487e90c300063f8c006903f023212bc02c80bb035e031483790c9254e1cd4388967b1e3e012c239852d0e6e1f5421383f90e5e1d142cf848b1cfe44dc0cb817103d6403202cc0011fc64324296804b08e6013c02c8f1f210e59ec38687cf238610b4a26814080ef13a40008fe3001a40fc08c80111f3a43240018077218601f406080bf2b0206bc0118f1f254e1f7c252872f0192159c968407d80023f8c03b90c309d2003481f80111f3a432400182cb00fa008c0278059094a544c78f90870ace18cc23b902720de113417e82b7216a08d415884410efd01f603b90c309d200047f1800d207e04640088f9d2192000c05e81af254e1cbc3a280c520de074c03e84a90ace065c06481eb0e624034063c1711e3d03160008fe32192003481f811903c6206a03ec633035e40fc00080030aee113415b90b525c6430203bc01105ca3e72023c0cf2b5900360088f9d00060034865857d03fe011c0d792950352007c019812901764d347854047a19200447ce800d219613a42be8a11218611cc0008fe30a5a012c0ff8003013203bc023900d022e4a9c39787370ef61f5c3ea95b9218a451cb6984af084e005c03b8951038a41bc2e48b9080ef18cc17e8393057e0acc85a4047801a432c0088f9d000256bc0e2818700223e7400690cb2b5e071483781cb0afa06b42748a1121860264864804f008e12bc03b85491e1501de23980011fc614b402583f30812109c86287d10fde299a023c0111f3a432400690cb2b5e071483785c90afa13a450890c308e600047f1852d2b9e26541f980cb218900360088f9d2192122c0008fe30b86010c06280c7038a41bc0f480f30206083c3ae875923ca2004ade900d03fa049400690c3097a0b0c02384e7074201f2023c099000603bc07b84a6801b040c2e181e9041e1d7440087330eb2026424580011fc6000c23992a70016003403e804700ed031e06280111f3a122c021804f2192170c2cf80011fc643bc25e84bf218643f42968b090ba24d1c0b88ae71536403419781b72172433442d90c4818b00447ce848b0086013c86485c309ae02640008fe3035e43bc25784bd2186012c2968473018a14243f787d11002109c216856507e62b1c20f40c5a19200447ce81af0916010c87784bd218611cc0008fe3009612bc37f85c309ae062406380c50206041483790b902e20b8c8f9900d216a421c11a8cd310fa039a021cf1f01fe010a07bc63305fa013cac0803705960adc11888b3216a0ac4a93820681e717140008fe307e6100c20490c3218a14b423480ca802300047f1801101ee41ba008c0011fc603cc81f81b5002103ce245812101e6432c2be823d03f600440d791232b5e154211ec48b024203cc865822f800207e62a58182824304840e790c309ce026c0008fe30006004425b81b5207e05c4122900d03f2432c4ca96d30c5e13f20fcc0f909ae0a1a0f9c1f3252a179c0d341f38df20264018801f025604a42a789752da5073e00196d6836f56f48b795ba8243431486480011fc600440d781b5207e05c48068f512196170c26a81f3024104560008fe301ef06dc00840f39e3e03cc021d0c9218e00047f18f1f007a019423c85c300f61c2c388880300fa010c9cf90c280fb204c3eb84d70b86431c27384eb218a433cb6c86031332158c33186b30b420ff441b9190808743242e18f1f08f2135c0008fe3007a01ec38a87f30a12) (q (ReplayFast.packedGroup 6 0x34047838d4281f73e3468040f79a3222ea07ac3b5027103ce3748fb481a71b0c3e483d904065772067c763270a3f9a065c2031225032682e8d9320fd031e1ab8936818b366c62940c197922cec592825f16c102fe5628b21163a2b546538aa6816f3c041498209062502ae6c690ac81431b6434883a480fb01bc529407b842a39d203cc22d0436343448480ee80ef4ec47e3407594e233e2035c1350d4e4bdc9298a011b3a0d8202fc279000101767ac8cac80b31434131404d8b360ee405c8da10729012e1979546808f1a8c176403d974a325c6b48dd6802f19741978460802700f400b8cd7002500f601e92f9052500f6189803d065a0cbc59180170026334402e403d80260c4c1be83d925f2011c1494017a83a09a419e8c9b009618c400b805907220dac026906902f205cc0be8fdf20123c4401e84651cb645b43888c08809b507400b8c9b0099016664d8269067a4264026cf1d0625005e025863108ca18a4300805f1936004c134833d009a01d403b839100b23c4403c8e5f0e161c343eb91d70f9e01ac804837b02de42147ef909b061a0a0c00b842b213a11ec429909e80d711940358e5e80f3010401e909d1fbe11ec0b7909f02ae402202cc20304d21724149805907c501de300826921323cac01f80fb1cbe0a0438580010fae185430b90eb2db2439203ac20304d20dac35583910d6642640c38f2b10da0c4c0978065007e03ec72f87c915ba1c3c1e98b4b17ae25740f3925d19fd0136025863108ca18a43008c9b04d20cf4240847f009a0e441b58074809b426487190e5009a2b5c7b683f51f4e1f64955958080eb012c31884810406017c64d8269067a05ec0ba807520123eec8088a5f0a5a0a4c5588d6e80eb0cf4025863108fe326c0ba8a4b02f61204314860104d201dc42f87430fc201e403a831280f342747b6909e80eb217c8f281e5009618a464d8013283a01d459a88f3193a2b249da40779fd63fb44bd8f6c8097017c64d833d00ee012a03ac203283a054c0bf80750c021b0c8a28ea70ef21364081886f053d01de13490a325f21724149406b8e161ce47ff404b867a326c874839106d609a4851907302f205cc0be8fef202e3cc4024811702b245b4388804b01fe01e2025c33d193643a48398173202e0e4413490a306260dac0be8f3102f23fbc08b815921da07c48f2806700d64be4025406b84ae111c4ae80ff24b9017ea72801280b3164c2ca8190802709a450c8d8d188a5074009805f143201ac02c898916a101662e08465131231d44b2896900b101ae5ee8d691671017e50c82691b1a311400985c108ca507461e8bc114fa29e46be80598d8644a4a3c8c4f0f921de43c7830909b23bfc15082df01fe079c64080a100b1004e1348a191b1a3114232941d0d86010c02f87c90ef21e3c3d08c3d196e2f046fe8eff05420b7c1b484ff0412004a02fca191b1a507436191691312010c3e487790f1e2d445ee8cb11dfe0a8416f82092539017663b84152c7a0e741a08b2e809730d45fe8c3d19363f4c023c5c929c9010e5c18c751ad235f2009c03d0245003677b902f053240ca005c86b25cd000e46483ee8003000c00580010606430a000d0c9000611940008fe300863c7c01e800d218e14b4123400380863c7c00990c30452004c861800d218e12c400080131fc6430c864852d0086060c0af96a3001a431c02e90cb09ba0fdc78f803d000641bc21387cd0faa1f2c38a84970f723da42b3903f111e3e72009c04b008e0034863800b219a1eec86784df0802010c78f90c908f2017486585c31b12004c8ce805e80bb010c117800a8097010c78f80ff001a431c00590cd0f76433c26f80011fc600f425790c908f201ec38a87f30a12170c0fc90ca808f002c86687bb2441010e00581cf001611c40008fe32186003486384b1219214b42398043191e3612021c0012695002e084800320de002c02180ff018d010e00690c7218a56d43f08715000641bc00580011fc655440634013800641bc00690c700023f8c01e80ff00ba01ec86187150fe6142425784b31e863e72005d0c5001a431c806800b01a656d2005c0011fc61f748b696812181000e08a8f9d0026000c0328c0e8007002c2e38103001a431c26e81e9012200047f1804723de4aa40d781b1207e01dc02190c302060034863800b09ba07a404880011fc610040018fc32019000e00181151f3a010c861805b0176500448c930e808f04547ce80432186016c0098001008e4034025806b00ef4314069800d1f0a431a035c40115b5012e08a8f9d0086430c02d80930016171c08181e90b3e00340008fe300061d741078213035e06c419380bb098240fc85c82e305d60494a008523049615fa023c2fd0016171c08181e90006011c85c804b23ca1d748e5404b800228cc7f1404780023f8c08b800b0b8e040c0f4832704261d748f282ee8087004c08a8f9d0016171c00690c700ba303a009c00b0b8e040c00690c709ba00047f184650026430c02583f7096214243f787d12b564322009c32108ca04547ce800b0b8e040c0f4800d218e000c1fd8043218643244cc87dd23d61d7c3f780132581010e00690c707f6002c2e3810309ba12c428487ef23d62662005d0cb001a431c00584db218a152c0d1400ba196080c02380011fc6432c00590cf00064304081806b00ee) (ReplayFast.packedGroup 6 0x55fc06f415782ce0d641ad81d302ae026401b84092c51060e24981da82af059c34a835906b6060c0e98655026a144c35386490c9e025c01b81570a72100409c86db0a99055e0b3835b0306144c35380d10caa059c34a864f012e074c1ac835b006e104c3538157105e467483e828d032222aa146c655051a193c04b8432851b026424f41d3829a060a082c1051925060e9b5962902ce0d5c0c181d30d2a144c33888910caa451c324934b00c210e43dd8191029e22aa10bcae50c95074e00e8655026a592c059821728fa1f0c0e984a28307059c1ad83590caa04d40c18c11006e48040b38359026a19540c18c1107e10a16218934a8307059c1ac826c82cf059c97b85f50caa04d428986a702c64d2c8ce81c5005610e41368c111111059e97b81450be617d432a81350a261a9c0688c11212900ae0b382cf0a3e153c05e8c590066007c0158031055a060c36686a70d9e123c1428f0b09960a344ce817e851b1b3c3668c5900663c2c26586d10d8a07fc0b3802b016203bc2f880e919b50a160c181670062147c394835b0d1a1b341e583868307059c28f8729017a31642a781ff14f60a1499e83730d921b5c5c381830dbd0a160b395c908f60a34247925102ce147c3948a7b0ca60d6ca8c8013026a0a12167c47d2b910a3605e8c590a3e059c2a787290de6388c4a840bd806600ac0189095088600c400f826d02ce572423d9519005600c400f898f023e0b3c1c482d1051a4f6406d831528e202f41bc801285a30d6ca8242cf86b62a12161c6c313d21e841a5836916e6095c5f84107820e120a142c2852a090afe46c8194856f176c22d42b391464b9c33689f2855b1164ae48b2b0aa10a9671f86d8804f07ec013429f8d364c1a149c23912450a1eaed927505e50a0e474943e84cf3e345ac41c982de07242a7406980d257c205ec0bb017a04d49404263a9be099a125c031003e460c475411d823a1824929421b8436578a123c6a32861091634f8c4c847b48140914235865e2bb2117c317145108b63618ce90f42308a114c3b90da6519a10dc031005610cc2214213812610cc87742118bb62f42107c25f0bf508361dc8138840f14543d4879083fb4cf436486bc83f31a7c36141ef8bba18f20f5c55b18e5078ea5587bb2959074e32a8cf6839f484c17841c58bda2e4a07ec47701f906e62c6849c8363195439e41ad8a3a102a0d1c13b0a1a4d3c8ef41698cae004a0abc6c906e9053e99e86c90d75049e01f8a1d1ae504961ae8a2c80bb049c092805d076a25645004127995601742509379196101766558b49024e018c656805d190601dc6458c6d065e522c0ab412780ba320c03b8cb10382049c655405d80ee01740a78cb10322093466b8caa829f018c2e78cac824356843e0405d80ba32c48ce803d00ee322c5888caa80bb0484031805c824301dc64584fb18f901de092865718da01dc65886e516920cbc0b481a280ef01dc33f8f8a80ef1abc0908cab029e01dc091812119561a7c0318cad024a24047c584150d022fd40b1845d19423ba42a98bfb157901de357812119561a7c0318cad024a16c41d88f072716320c0c482a3035a4b7c01e80771202539432d8bf50a4e1b8c650859f183506b665581210d5e053e0d68c7d2646053a090ccab02422adc6584121824a018c65685cf18b631b40908b48835b165c0318cad12b217f20d1c03d1c5217320a0c24d14dd018e03193571961018e6558c6d246a0e345a48c4b065e050409283b116920cbc34f860129164e1c7f3824d082a018c01e8b291916195c5608197990618fc42e406387621b94579937b298e018c0acc0e910e905060a08c6c824b068c6cb8bd502b232b40928cb11692522c9478caa82b305643348125196217b40d6862518fa065c0d1c1251962068c91a41ad824a3ef465841979956365c6368159024a32c45ea8b49067a0a4c13481ad2142426423c86b90542065c3ba86d5097106b66cb833d052609a485141a3824a0e3c6584197969205645ea8cab05260a843ba8829287a523c6458397007905660ac8bd516920cac6418677109a20a40cb4159824a546c658414f90ca00f2092c14f195604942508c6d156e322c6b5863318961aac5ea860112a6255c6cb87031e120f041e184f50a021ef2092c6af19562f545a4801302b21ba40928c83041a048a0acc013196258ec0a7d357195904f620a8423298e00f2093cc8b0bba049c4ad84b11201049e32d8a29191632c40938c8b055a04f2093c65d195a196c2ee8959029e1174093803d17ea501416b8ca0824f11743538693024d053e63e8d8721ba2212093c513029d04861e7832f1896320c37286a503462f54514865b0cee213442788551c5220ac3e4803d18523ef42898cad0c2618340938159181a04820acd6371c5200f464183b102b20a8c5798851034e0ea20d1c32f2916065eb238caa83070d5ca6985d51205056641e86390cf21c020abc6e50bba22148d7801882832534091413f8d4623f2094d2c50715049636f88a30cd216dc27941239a7a31746b48b708243546c69e8d110b9e350418e82a4822b1e645f6410997d633746004105895e2f1465b81050c5a1f9a082c6550d4e04141dc953309fe32c2082cc63178a2b146648ca9031e32dca0e87e70d861d5c27f84b7037a32c410186e72bd1040665888dd240a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce01a86550a261a9c03985971582458ca77843280e7467401a82bd001604d42898b870d9214f429d83a529021a54201829080d700d42e7800b00e500d600581350a261a9c01293790dca2bcc05e85bf0b7a034436980350dca34547de813518420064315806b0dbe566c309970124ee0f2469b8542806b009437280bd0b7a3ef46029235026a2bcc00585130e8203a436f8035269605bc6288550806b00bc3538513004a1b947de8c05026a002c579874101d2034429c86df0f76276491a85d30aa205d4a008019006a4e4c9bc817301b649dc6598b0281b7321442c846d1391034609a8af300161bd205ecfbd246a144c0f1854f02de4d2a012c025005e46740e080bf017900968ce8135004a537c01285d3001600d421988aa817f04d437488a30b6e16fc2de94df01d223244f9822701e500d60058513004200d41ae8c0317dd00962e9800b026a144c35380bf004a00846468d5700b7140c00c4025805e034401280930016144c353821300b6268c60a8c7e80b7024c21982130d4e553c02d8f43212a500a068c5130d4e025c1248d150d9214ecaa79096804b02fc005802f0d4e150c012934b1efa034205fc657017d02f6005802f026a144c35386e915e6345405f80bd0a8620e4353934b01a3018431d40bd826a1ba457980bf017a0ce45778d05269502fe005802f0a261a9c369961f0c7614ea05ec1350a261a9c035c95505e5015e46786230751003e91682fa80174b7c09a85130d4e4674007930126961b4c0a2806b00162d0405e8d2117fe034402b40bd8da604d422a8b0505f6041c5b2400b817e117422c806b0016144c7aa92df233a415400793010da600bc09a82af017e117422a934b26f601ac05e81450d921a9c0e080db22aa03440e48c2100fa015a06dc391178a27bc5d0805f19c902fe289800f269649b424140bda28e54bc0e1848280d7003c9bd92df00d600d405e406b801e4d2c09a85131eaa4c0405f81010f5e467403540bf801e41f40178135017e036c04a809901c23f3406f8d67208e3eaa06dc00f26f64b7c28980db017a268a06dc00f2696144c22a926d001e115424140bf801e4d2c0a293010da6144c7aa919d25be00bc09a817b02de1ca461087af017e336465c82bb1a420d842438b530c5102fe007934b004b051428986a701a1003e2898f55233a4b7c01781350d4e10c40128655017e036c36485910b1614e405e81470e5257540b5800f1e862a5c4fe849303f6154445882fb035204b423d8fbd049a0d1c082841f162d0416a0e86c30f420d8c082400f82fe0604240800e82d702fc0128655026a30820a3c15f280200dc3588d67031502f632a85f50179036e99e81450d4e04d401281390caa10c42898f55233a4b7c06d87af212e0aec10b8919199d036e32a802f012a025c04c8d670c9a062c36d95d4817f036c01284310a263d548ce92df026a162c29c80bf020300b40b340bf817e089c15940bf8caa04d405f8cb9057600dc0af82cf02fd036e01286550d4e45ca05fc65504da08fc05ec2bb042d00962898f55233a4b7c01781350d4e02f40c880bf26f2040401280db028e1b4c5c64147a67a04d496f919d0a263d5405e8101005e064405f9379004a036c353814702f2588c394824919721b1c69f4147826a4b7c8ce85131eaa02f4080802f032202fc9bc802501b61a9c124813503224de40128cb90d8e0f6c1f68337067205ac10c839b01dd036e06d8afe804b098c01289c681b71b4c06d8cb88203467421885131eaa04d435394df0b72233c2ef891928020ae43948ce3006d02fe21885131eaa04d40a38bf30a2602fc394919d040e4b7c2e98147006206ac05e84151eaa04d4353824919721b1c36988b9267a507409786c30f4206440d640bfa33a081c96f85d3028e00c40d5802d017a06442898f55005e04d4353824919721b1c369933d2c4604bc35e941d0d861d5c3d081d3078e0d1c0218365020202fc654914118c5074e0c88415035b0a340804147817a10c40a38933212d051e05e84310a263d548ce92df026a1a9c3698539182232e40a3815f0e52092c06dc6d317ca0b2406d84c0817b144c7aa86a7257d01f601b85df075500be017807d017a06b4b14845f0a261a9c8b18fe924a2259c69041adac4258a427686a72e1d02f6b148163005e01f40ab85130d4e1ca422a8d1a805f055c05e851302c60b4439481d30d4e01f4017918718c102f605e919d02c601f409a85130d4e4d2c29d814d0da6304465c81ad04924252168d6212c5201f428984012ae2252ca8240bd82c6144c96f865720524b2c21d80bc851b2f143f3828589fe372a017c02f0d31074e96f807d02ae04d428986a7267a0a149a592f71ff61b4c21c802b18220f1c1464147826a4cf49a586d30872304401b40bd826a304403e85130aa2153c20095710a261a9c97b85ef028e02f202bc1d300ad0ab637286d8851b17dc68d81d380422e3206ac6c9105d01f606a851300fa295a06ac07d06b60d641ab8157026a144c3539029269614ec06886d300ad01f61ad835903a601f404980d480fb074c1ac835b00fa0356900803680fb055c1ab835906b601f484480e101aa055c28981630e5223bc6a4834280fb04d428985970cae01f47f48be483a70d641ab81570046007409a85132c3e1b4c6b68d2082cf1b4c1368c1081bf) (ReplayFast.packedGroup 6 0x234048820300ba1bac0c6894f266657a44a4404f80d6013c08388931142022445486a10309022602780eb011222b437282d921b25892044c107009e22840358089112501ae075806b25f204140278107011a02440458115129e24f444c805d1292143410480e6822b03ac372882f022a4be40828107028e04a6046808b26be04a43a88983230a298a0a3c03d1396238c09ed33904121d543e3891282530234048808b028d04563518105009e023404888ad281622a2082c22b01d703ac08389e7009e230c08288790eaa4ce40c68a6a820b1a8c4b440898116023c044935881d7013c461810713ce02340458a5501d64ce453581bf025e04144488a3e820b013c461808d011604f4075c10713ce0234048808b011e1d4c3a6878b23264d649998105125902263c29193011a02440c2867b0ae1013e02789690112295435180eb125a44d404680912666041601a8a3e8113013c044899b020a28f44de4105809e25a435192b7107d03ae0278969009e041c4a289e68113013c4b4804f011224b40278091011e03ac544938114f903ae02780eb137a0d244608a7d14aa16c433e86ad06aa1f9c4f4850b0a1a10540979619147d03ae027810713ce1a8c04683bb25710226027810713ce022c047811502fe1e72027c10725f203ac0948105009e1b943c380891486246c4c1894f141e13e44fa91af11ce1ddc33e408982521b94027808d01220b6413b816b0d460224a05897e82d70234048816b1291022609486e501d60b6413b8089122e011c47140898d460234048940a809f03ac0948195031606c4048808b009e0e347d9404f8252013c16c83b30d4a0734156404f811a0244027838d20ad013e046808b009e0e347bc404f838a1a940948357082203ac0ca818b0582022401b81ad009e56220e2c1ad0252067462c41ad825204140d6838d011a024404590571f6606640f041ad81d604a40ca818b0582022435283570822191c9298149006d062e55a8128820b04a41d981048253506c51481ad01d6062c0e28f6129ce1b943528089045658dc498812927f64b148b041299a3204a405784a4838b1b9416381b18c8a28a20d6c18b29ce1a94a0d857d03fe15ec9cc87670d321904514418b81d606b437286a5011a02440478a290316412c82f8963058e317c8988f29208208ec0e888b7207240ac827829507a223520c5c0eb035a1b9435281cb039a062a0d6c6e50d4a0244045808f1f422b3c163941b145215ec8988f290bd503aea0d81c5035a06c407581ff03f608045678a0323a906c60e281b1035a0234045808f18b60724ae78033079a3dd4a048a2883931a94048808b011e3e8456791b7273215ec01886990dca141c3218a2883631e1c0d6808b012206c40478fa105720af456783a303320ad404486a50dca3074514887501de01ac35d91af04a6184c06b8081181506c60e281ad039254bc0d841c98e56282444a893e838b0ee4082c6a50dca04120d6c3b90d4a1b9408281c50dca06b405c83b90d4a0234048808f0392074c2cc964b02720ba4a74904a83a7023404781d303c626a49a4894e83c70234048937d2665074e046808f134a4d244a441c9838a1b9404680911362291c4ae883f05b21ec4b25880f266628ba0e2c6a5035a1b940e483b910960234048808f038a291c46d8a7483930ee444b82e9075107161dc884b0dca02e40468091011e53a482582e92c961a7c0468091011e21cc9c09193146e4ccc52741c3933e20fc49e41ad8dca06b20d8cf5d095506b60e683b90d4a062e16c86d8830b022c04782c482ff1e2c9ac416ba8c24cca0a3d333100e4d7a09ed35f12d1047650a940d0f11041e97c8089011a02440458e2326f229540838a3f2666202c40891850eae04744de83af140225a44cd935f1186087c1ea88ff297624b4096c339066e26b208ec091011a388c9bc8a55020e28fc99988110f6620fc4b441079c464de452a86e9011a02449a8810726f21ba416c896910221ecc41f89bd075e1e9c27f8a1e822b52ec47f4107a6f229aa082c2d91f5d03ee20f919d156e041401e80fb24f607ac00c410581f600640828559084231ca082c0fb156e04146c28cdf0aba1ad44318cdf190e04545ca4105988603ec00c4101a23a2754606884681f71abc2508d6b01f604040058d0a82032adc06d8101179e2f842da825b1659040635784a11ad603ec08080db083e4d5c5ec8105078a309a082cdff17d1040655b841f01b6305c61b813d120d03ee53986550025036e06d82cb01bf1abc00940db95ee1282068c58d104101ce11e805c80a703ec02e4035a33a1a9c2898135006a034403980db19920414029802f0252002c06f811d020104168b185f5036104060948361028e071434c40df80a61a9c017803500e604a4005851317dd036e06880530d4e00bc01a807302521954005866914624c6c2f688b3006e494c21981851a5903460178073006a1a9c09480d10cd228c44598d2081a300bc005803500e61a9c09480d125ee014c32a81350a2640a49a58c8d023a0d82068c5ed0bea34840c5860880a7008400e8433001601ac01a802f00e6008400f83610d4e0344289869900320eb42e9805311560644030839111f5014e068851300a6015402890ef05f21502068c035026a1a9c32a9173017a0acc374861b2c6e199a05ec01d0201)) (q (ReplayFast.packedGroup 6 0x55a4139806719f221ec6538df70cd2115c45f40678d0e0a8c48e8d3b0696210c8108df72c762f1201cc0390ca230e201ccbb1185e27ec4ef401f802a31ec6548f41003e322427f860f2411007e00f8ca9168e00e455d8067195210743f48c9480cf32a45a3801f18d6183c359886d0f92032c00f8d9f00ed00e6635832f007201dc30786e70d6621b43e483d904063d6a01cc2092511007e6548f4115ee54246244015802a006400f803900c74de46354039968e328c19783cf192a1a847de8625194a00e44708c8918b62aec7e480630b26034a00fc0150032019c3729235235e0e3400f8ba317622d745d98349069e2cc44708fcb172e316c54e401f8dca46bc91a838d0d4a0cbc6b48ded19ea005c3bb894d1bde30bc69c83b102722e1c2ca89b5003d019e9bc889e80a354c4a928bf8802b00d4372801517a6301c8d78c2f26f230c4598942d114a2fe200ac0190dca46bc9bc953100724b7c2e980148073522c3914015aa6200545d8820f1765005600a801f29164a3a00fcde509fe36fa00acd691bd900261048ff6800b26047db801501b203c4087810d21d20144040803902da007c027907f2036079403391030b923edc7588005035e03243b881f30ace440426984b300121d6c392832720f100263f28719092e00248a4400583ca456c4928005243100e600a808100a2043483f810f13023edc7fa803905164a8c38d91e500d228cc80d40699f6e3fd4951871d0ebe440c96081e90a964412028d0ff220611b400c4039a1d23edc00fc2cb05a6027c91390ac802b021ca44805121f63fd400a9105003e43fc88183f50a5a11a40db8883203605c483f401f802a44140438051003e52244c08069035e00e2034d0fb1fea440c2968fb71d6201a40b8901b2b7a1cec3f291c3227641740fb81a703e6159c88084b507ee137424b40699fea440c7db907f03d21714632888680730054043805124d200e4011801d130201a42318155220642b47db8eaf0c02000409890e9220a03b483f818103d217140b0915b092a5522076c6dd02e20c5c3104015810e01447fa948921f649a48568023003e0074010898101f603b400a810521fe152cab886bf1a42406c0c091030c02055408b86dd0442000495382fd26463304119872f04b63e5a082d48921f6046c88140fb9fea43ec7db81af051606d40fd905d220606940d392950ace2abc88084b501f643fc234853281f707ec36081712ae24c240aa83832cae335200ac04f010e01447fa948921f649a4856803900460074010801521fe152cab88d212036440c0aa8067022e14b49538b0b00022bd43978233082e1bc2076c4ed01d901a60d78087291200844c0806901db43fc00ad48921f6021c0288ff513023edc2338015220501a602784d101da43ec7db84e709de13b48809107220a31941fb80f925861c5c3da87cb093218cc81682c9072643dc0fa89ab00d20dacaed800081d7003caef40e7975a2d4206dcd691ba102ee15e8ac10452167202bc1a9034e007c02b4091876e1ba44fc82bd0dc2282405683a903fe3462047ca5b1f950236097804c81170cac47c408999262b140528bdc80d7515c05d932d02160fba027c08b009e0224431808d0d661aa433e86b700d633cc06d8a5d0ab2157431b8a2e8117013c0448863011a1acc354867d0d6e01ac0458cf3123e15642ae89171416243a045c04f0112218c04686b30d5219f435b806b005e33cc047805d0ab2022a047c04f0112218c35b808f0ab228bc6b488e2811f29746b488ec811b0224431804f11ca0224431806b009e1acc354867d19e603ec4c6408b80d6055c4a4406ba5f2022c048808f1436013c03583cf0382036c5328929078a0232047c08f0115024604580e7011f0244047938081cf039c97c8a6481cf013c03583cf0382022c64193691252039c45e94390119039e027808b00d630e4126837d134e0e72046c02f146d022e045804f00d60f3c0e086b30d6e1aa433e92f9011a013c00c912114b902360278a0b14ba1564517406b809e022c359804f01ce01ac0468091011e1a04354867d01d6253c97388a32c76196c2cf8107190503ae02786a90cfa1aac34080e700d60234048808f01d6260c451859f25ce15cc32d86692a6a264a075c0eb00d628940358105009e1a04073808d0122023c4d489b725ce228c32d859f020f54d42b94105809e1aa4b1d867c81d703ac57b806a81d720fc3d8880f009e1aac34080e7011a02442b8898281cf388c035408b90c602264d9804e80d724f4035890b009e4da44ee406b8112218c41e87ad00d6070c5c289e5267e2772044c04f00d61adc97c802f13ae15644e5406b927a25c4044890b00d62772044c9dd009e25c435581c1011a024420f86b310c61eb440481c31182273c9998035139501ae045808f0239013e027810711aa013c083893d011225c4035890b011634ca044c93101d5013e0358089120a01ac04488c7009e01ac04480e7027a247a073c0eb0112013c03591e7031a04a42e989168113013c045808f0112039c101820911da04140bf8752820b013c046808b020a238c9af88ca820b03ac37595e881cf0cb402794b9011a022c3a781bc8113022412b825912b90226194808b011e0b5407389450111039e3c587c52435022602783290116023c16a878d0eaa4ce43c2919301d6) (q (ReplayFast.packedGroup 6 0x1b4436292f925ce258419f86690216015c71580af19b603240d98e50807701a40788ce10d9a1b4461082cb245e1a941c880990d8a3a8c37086df12c2178cacd86691cba5c0493b81e72cbe0abc71880650002037401d830d08ba46ac7548611090503c635283910d4e09a473680e381223632034c69100d20c54a824069a42e0dac04c834324ee411c078810d01c60064b508e67115e3ac430e837b1d9a3ad472684d9062201a2071c68f01c5043634780dd01c71174b1340dd8d4a004c16586a7003218c471a8e1f08ea2e3c75c8d2501ba34ba04cc6a50c521b14b1b80e301c2043c04c86c50219043e3528d8e81c70264362961706d6058c72685e31cce07940ad916d0e2214d418b904724ee041c70f8e3508ca3da2070c6a701210266367868d0d221b4435286a70d9a025c04c80e101c64fcca75864f1d223b0c3398ecd0c6a2a0c5458a39190626e452888cd14ed041e70f8019115e4a6c23a8eb8809b04bc02640f78242244a069d197259902ee01a809080db01b45d380911bc2326405d8c2501a60064a4a8ddd0eee03da05dc06d0122378405d80f7a3ce33aa05dc06d174e02446f080bb01b60cbc0698019292a377400b894d1bbe34c4a088fd522c9034e03680911bc202ec5d380db065e311c27d80d30b2636ea05dc09126f23782036c0911bc21b943528c9926f2036c07b801922aa46bc1c68ba71bba33ac19780170eee25346ef8c251a6219541d882bd26c6506c0368b87075215d45a780bb160a366207bc503007903ce1d494012b9902ce1d98093015a02cc425819d033203da048d2f901222d5a055c5950419009e01380f280eb01d468440278dd22584113821f1e4a0ebc37488a30dbe03a401340a1990a0062011c61525cd0016b1d9379000a008c05580030dd20fac75880a101ea02f44f840ab80060ed4050c2690155008e9bc8628800b4b9c1ee83890432089c1318d1880071ba4b1b85a70006087c71180030046041c05081950b36001425083b7015e043c0ec91b70256222c26183de821f000c0a58023000a128444540af83b625cc0ef40a1800a000c1db8e230dd2169c2cd928d0ca644fc89e809d16260acc111917f015e2f9c509811f02de0874050893b01be1544322866916f24a6c26241078006087c00186e9020e0594086c8c90dc213c436f4107876e0254016801d0126059c0ed40238dde000a002ca2300074be404884a1000653940028cc325be144c0658190800b12840058cc28007388c374810700460ed40018b870dd20562001d2e7020e57e40018005032214a45828a4918f21612002c003004657e400c86e90cae04341f0810f000a58dc46988c8821b008c1da8657168228040118107021a13bc37c8a49253249fc3678c14821b000c08395f9003200140be82a68007041c01183b50dd227b46a4810d004619ac0018191022a3fa4464411580460ed437483ee800719ac0118655021a1ba41da8003021f0ed4016801d02ce53ba086c6e92c6d008e083802309422c5a035c4070999008e51581072bf21ba42d3810d0046043c204929900d6131a086c0192bf2041c51584630219041e97c810680f301e4082c3ef020a2322083c019022a12840834115a5ce58ec0b181151f260e241c24115abf2043e00c810d8712001687f800508de3ce2083d4e50aba40da082c5b3114503ee04f8b3e8147314c13c8b508123028c04840eda5f200f206fc3b30a91036e8ff8c6881b327a43448a16813f2f8c620409195ee024401780de812303b435b92f917ea2bdc35986830d0219fc34e80db08ca117400a94050b3e041404f855901f6036452c8bb9065e44dc75391451fa63f2c26f831103ce024206cc6b70d661a0c33f80d881f70364b57409f8d6e1acc082867f0d06036c01e809f23f65aba04fc4650d6e027c07d8ba6813f1acc34186810cfe1a7461c8d691b4e098412a88df226e27a4480919307ee15b408c84ff013d041602e8b6f0ab231a407dc37d0b92244a06dc6af2646036c66040eda5f21acc35486830cfe1adc3578b0f2bae35a406c8ba881b7006406c855d00790246081809081b32eec48040cb8d4e458c1bf91950a7d015e37483af1146408c711819501d216fc0d3945d00ad03265568ac515c62c846c08aa6809f013cb45409f809e45da048c04f2551021e02784e28103013c8e94069809e0d12031c04f0e49014602786f68073484c143401f8072007c1028c94803f0054281801f1be601446b48bae80a300542328fbd0c5635a46798bb4803f014400f80150a060174210948b111a3f9c6418cf3194901469bc8063007202041348651002a1b9435284651abe31ac19e805108424274034843d0c4e021a031c06301032dec00a850326ee2eba031c03900c6005406d825b084217fc41887a117da02044988cca810f093c6874081802a140c9bb838f076a29140c940699a9e2ba201cc035007219444c44039802a48d49bc8c6b168e0cbc01a833d0ca209a4a4585ff09f6428420a8c8908ee43f40bd8f10803f0cbc5a3401580720054034801f006a37943f48dd0803f007cb1e8baf003e58f42988559006a2e8a03bc0911b39005600a801f176e35a46f8404d809a1c242b44039807200540094039803e005401c801880d3126c7c54067a5f2250c3d54039807230cc5db8df106561a1c15189850eea) (ReplayFast.packedGroup 6 0xfc0ba81710bae00ea01fc00f02ea3ac2011c17b00461b3c36886c50d9a0192011c03f1d96008c33a8e9c807f003c014804102f605d40be896f0d220e1c01f4041808208540708041025e001c014800f00461b4435286cd1cea3b2423f8d8d05e605f40ba831b1cc6392c0f2804f0c2a29a2020c0070052003c347804108fe476a020c029001e1b3c36886c50d9a05ec6d24007801e008c36886cd008214bc0034041ad52003a003c00f1302003c014817b02ea010407086cf0da2077c02a800701ba01ea003c0231c7238f4169800680ab006400786a50d4e1a3c61e8c2b1b221084720805524961542020c02902fa003a01fc00f005205d401186d10d8a1a941f792628077003c2408ea51d5611fc36786d10d8a1a9c366868f007639742e4803d0a5a49b4152402991a2003c758847f001e1a3cb4c8550801f010401186a500ae180401f800f0052384c7478e7d01fe423c8eb870b00fe11943188e9e8053003c01f8057008201a401480ff00c2006436680230da209a4516823100420bdc58292510c0201fc38591d72d1e021a030c6a508ca18c45c74029807e1b3401186d100d209a4516823105ee1a9400780570c02010470886752d1e387c71087730c62184c3f084650139003e01f80570c02010401186d10d4a1b34014826905ee018404c8e151c3e18c400780a708ba3862053c4150892120a007c465160a1a9c70b96832cca59d470c8e1d1c3612bc1fd95ed001e47ac70487ef02e6299c70640998d9a008c3688269145a008417b8b0524a21a9407f82991d1618c4043c4651d1618040438e832cf61c2c3eb8f6d08ba3a12043c6a7238a5994b3a8e851d0e02e492081510fc2021c71d4061807e1b3401186d1008200a41348a2d00420bdc582925100ae180435286a71c2603fc74f863108ca018474b8e712cca59d474d80b9248205443f08e3d010f1c54aa840618c02008c22e8e9909aa11aa01fc023007e09a411d922b059609b403080871c2638bc0538e96810f021c01f823b04da018413482cb2456010404c82991c5a3a0c053c4b708ea273204cc03f245608ec136806104d20b2c02b86a5014d021e01f922b047609b403082690596015c02086a5010e0264053ce051c2e19d49838e1f1c421a6c3098e188123024407340998c0219d404c8eb91d063aec3fd86131d6d0266300830f0e161c343eb87191eda4c1c71a8e370c2638ca043c0231c2638bc74b80a7061d00fe01180691d3e008c0348e6b008239f41198e13007e03fc352802900ae18043188465260a1c2c8eb827f2d26184c9858e9880d31a94020802900ae180401186d10d9a02640348e110cea5a4470f8e210ee618c404386130fc2119417d809d9c3257b47b6969c80d3015c35280410052026430080230da21b3407f80690cea3a2c7468631010e184c23282fb1d0a4c1438587d724823db474396651d0501a602b86a5008200a404c803f0c025a443b591d70e321c2c86a8465019218c4034830f2b523ae204cc6010082383c73487fb0cea39cc73b86131cf100a604c80291c1e0a647344029853600a204cc0231c2639ac14b8e7c810f015c30086a50c6211940208023010e384c7358e7d01fe0a049828d8d0d561c2c78491d7150d021e300867501ba383c7348e790ff6184c73940578082008c35286a70c52387c74f8e8b01fe0c0414c86751d9a041c2328057231a3b0c0438e77024e4c141b587132c2e1e541e783350596043c2d3839916ad021e134922b059638d47b3921f07fd015e352862900463a7c14c830101fe3a44043823700ae09340708bc517824e1c41887a101320dacb7c40998d4a2d440118e9f2c2e0f3c901877c80af021c0118e9f0da21a943668e7705e609946c6812700260dac250404180461b4435286cd04e6010431493d91c3e3a7c04380571cee0bcc14d8d8d166e2cd433a892a80af008c36886cd0472015a043c2cb04d2008c74f8e77059a3a42020c0870132027402080af010d032635284650c6222ba057c2690c0202bc30a8ebf1cee0a6cab640af84d2180433a8e79053600fc9858ec0813b021c30b861d0cea3b32020c0870082026670f86150cea3882020c08700823afc30a86751d810106043860100461b4436680410c2a22bc00c848503ae0bec73b9665007e026404e8ec280830b2c04386010d1a1a9430f863108ca02bc0648ebb00823db43ec87e10e321c5498380991c6e0a4c73c40c98cea021a057c0230da21b340eb82fb2cca19d473c8ec5007e026404ed2612481021e30080230da21b3474f8e130c2e185407f8e991d4211bc05780c91c5e038c17995db1d260dec74a8e49062207c404386fd013a3a5a071c0231d3e185c74c80af1cd6037635286a701c503260118e9f015e39ac36886a50d4e1b3404d82fb01c502be01186a503ae0a4c1348e971c5e0b2c14f409dacca3a6a04cc29b2b4d01a673b80231d3e1b4435286cd05f638d40098d8d0b4e12bc87a4065842a369202bca2d04d1003e928826900461b4435386cd042a113c70387dd264e457c8b6800f05ea071c705404f9c96398c7448eb31d7a390c1b78103061a1354027403b82ee5982011c05702c6008c02b8691070d008e01d80990046015c01d83891d61015e01d809d025a00ec352826901c2363473683e104d21a946c68e57247200ec04c831f0d9e)))) (q (q (ReplayFast.packedGroup 6 0x2d421a800e83af13fc0b541d3909a54b4075405380a606fc02e41d184ae04f20b2c16502cd073e7c6817082cb05940ad81cd86163c1a0e5c0ad13e504ae141812a83932b4455082791631071e1a58349024107164b68102838716dc00a41c1837232d206ec65701b904961d88124805304d404c4003800600a20dfc0032ced003e001800e80eb000c03a40a38006028a044c0030111031600180c4837b000c16140538006014a084c0030211010e00180428377000c5e241b9800636320dbc0032ac506d60018c188367000c31641b1800633f20d6c003115506a60018450834f000cb0641a58006550a0cfc0031441066e001896a8333000c4b241938006265a0c8c0031189062e0018a6c830b000c5204181800615820bfc0031a2d05de0018dbc82e3000c672416d8006307a0b5c0031925059e0018d5c82cb000c6e2416380062a9a0adc003160d05660018aac82af000c63a41558006318a0a8c00318a5052e0018c9e828f000c678413d80062efa09cc003187504c60018c00825b000c497412b80063402094c0031a55049e0018bf08243000c663411f800634d208ec003137d046e0018bea8233000c578411780062b8a08ac00316e504360018ba0820f000c5ee410380062ce2079c003158903ae0018b5081d3000c5c140e380062d9a06cc0031619031e0018a3a8177215c439918523ee023204dd22113d61b9c0c683571dde03a40639123013621d205ac003001e000c6418d69178d02be0cf8014814f00ec054409dabb658ac147406f930245440754069865e2f7a001c6af0176000c009406582922f6a011c65707620af40118a2c80bf0edc2cd80e280b315fc00a404d864e521a014cb1f1589003e97c800f1b9613fc6fe400fa5f229fc00781170b1a00a496f851503724dec037961f043623dc8bd806508c500a66f0805f022e340c58e858d196e04348bc400f80be32dc6be941d002a00a4026800f014e0ecc42b8873027e1fdc8c98d07057e040c481802f00b2067405a8cc0809b013458e8cb71bc204ec02f80f31c0603640348cc0809b017c6818b1d196e35f42cb8035267a30f40978b8a8053005402f8cb71a8a00a458e8d03009a435c0978f7d1bc100a66a2801500be37f465b8d7d14fe166c04e8653015e04d401481370172093468392030f2e1e7c8c987f9020e378408a805903123304501850f03ba058c5bc85e102f20e02083c0b9026a052c28c40af815e37f204ecd4500be32dc6be8e03013a0d2c1358028813b047461e405f813a046c02f809d9c461ba4083801514fe01dc1da8cb7283a215c4399185232600d46f0850d2a16347c500809d1a0e298c58e4107820e046406882848233351408c8b1d196e507442b9185006a565c6f04119802a1ba403f811f1a3e00d49a78118823f351465b8a7f0caa0cec1268fad0565045e0cd8cb70b1e29fc49385b722f235140c4834b022e27a419d9349025e093415189610dc61f0c4a086ca823b360c5e040afa33a02ba08dc1171a8904666f093b119dd045e65b8d8b0675043e3518872815f30f465b85c1276202bc58e80a71a8a0d2c42b918529962f02057ccb71bc217040d7813b015e340c02f86e91a8a1e0c4b08014815f378465b813b187a4ec4361875703760624057805f1a8a042e3c18ac3002902be0048d7c814f003c0ca405f996e30f40338d07008e2f02007c05f001e30f202fca7f0b6202cc5c289f9178a073c683839100be2f02007c00f25f21ba46fe80a70509003e6be83b3196e507405789031a0e1c043618f8d0f821e3c0978eff0752080c151800f03a902be08380af0509037e059872a815f03cc6be8cb7283a1c043e080af1a8a0d2c08540afa83a1c043e08a7f076606740878c3d1dfe080c59380df0fea211428e80af0a2d043e65b813f021d045605c8029049a480c9e487970f3e1e6415191930ff21f0417b93bd00b20c7c2f4410f970a341a079cd7d020e170465b941d163a340c0048c3d006a378407989610b6e146c3648581021b06248cf40f3963a32dc01a8de1027604d400a804d057a3f54079934c80d301a4083d2f91bf901a614285c11afa32dca0e84af25be378438086c30f821d5c0348b1d1a063f2c09d889b259a0f641a6876527e901a665b8d7d020e341c0b1839b17ea50742e087010f8218cc0858347069601a46a282710329042e4f48225025e09342b48012820f17043198d7d196e50741a4828525be378438088570d863f2c3e091850f662c744dd819519cd040e017806c81ff0c4c5aa8b7f167e41445c040f58792120c00c40ef8a2203ba074c3b101d102369019205049a0232035c18d0029001e003806a8157001c05540d1800e0342033c00700cd03c600380f481cf001c09c40e3800e4a32070c0072a6503760038f468193001c41040af800e1c1a053c00717ed027600389b48137001c30c4099800e4a12043c0072c0d01fe0038fbe80f7001cae04069800e4fe2032c0070ad5018e00389d880c3001c1244057800e458a02ac0070db1013e6b08f8d0181013658e8d03196e564c6a24041800e002c289929e807f163400a403b8e32018a014c04d1389005697c8014803f108400c4015803e140c00a401f9bca007c6f5860f1f15008e16094f6801f026c9ac40078076001c007868f1c8e003c01180288077001c00786cf0d8a) (q (ReplayFast.packedGroup 6 0x3c043808581e602140ac4087805e00b60dc802c810b097c042402d8096165c0178599001e03ac36b802d020e02166b08351014d00b6a0e802d120602940948f9507120454648817e805b063c7b8833b01110076025859701d6166436b802f012a00b400e80931dea09bc042812d023a067c0d389350321021606a804b9262012a028c139214e0172025c04b267a0514980962908020534017841500a2261c05a8659001d0146007811d034e24440cd404b805e28940094045820e0e4c97c8044804f009ca0e800f007a1b0c02587a102b605dc0b69597011e04a2025c03d021e215c8c987f7010a012c02880d1037502160ac8d631341014612a8261007a1b0c3d0885d0e0a20b408791930c661b2402581bb1fce23844f084190362036406380e51d5a01443bf82b105122e1c08f404b8d921b4c30384050b62122c2cf81a100964bfc08f402782ce00f408c941d001e1b4c042813104be009c16e8ab9037502160b3803d0232003c01a824701b5020e03c8035276101f608b813b023d012e97f856f031e036201ec59501de16649d888732326020c025803d25fe122c4f180b5002612c4043807d0cd6215c3fb9313025e1b2404286e0810f1b4c32485d91202003a01ec4ff0079021613a89e3031202d433686dd03960752025c59b0d9205ac0b386df0cb6012c08640838b3e529203ec4ff031500e66b48114802b005400092f9032a58ec97c8001128602740dd81b904d2003c01c8629211a0844051406f8df606ea032c0010ca6548a01cd2f90002004413d81a88023000400881bb001e176c0e04027826208440ab40158002004a008c001076603840ca963b0025000600080110766240c0c48199156a0a8c00a807d0cb61b8c2cf80350105005600081ef001d004600888a3004e0cdc19c878113e50046000803905460ad415c801105c60054032859f006a01bc0c48199010709d4a7f817680df0ecc01c80110f020a8c15a82e305720054032800f00021774012869f00de4d142488a61021901be07781a50305019603786e2802b003c00080151a461b8a00ac07f002a280c066819d00c900560888da2802300e415c82b50f02000431980830cae02e446b8015104616f44f9827d0b0e00cc00840158b36195c15c82b50f020ecc0cc83a714061edc1af827d1b460052041c039056a0a8c3c08001004a003c1d9806f0dc61b7c4f981c30d8e02b417d824d28f64e04248817080df003c00085dd00720a8c32d806e80fb003c21a800080df1a7c7e34039801e00042ee83b307520e940c481990072160c03786c7024901be37086df0b3e196c490814a80730ecc1d481990312003c00085dd004a00e436386570dc21b7c2cf865b124205c4653810c807358ac90583b3074a1a5434b83a9000200e41c88333208e485c0438186807318cc18b86e30722596c0dd8629205a5b4c2f2400185960ecc0d780b50caa16c406f8b85057a02cc01c86291fd222c403b922f0722000486f8fb7060e08dc38f8f3900de02140414015815e00540c6807c827b35a409e414b806a09d40bb4141838e0d92052c127014a04a2082cd69001d02460488162814f1a7c116408ba2ca01e408380f300ba082438087c1011501e6079807902ae1c043e0810522ca029a082c02902d613fc2d6805c814f029c02e4079805201e40b5806b028101e6374802902d600940aa80f3031e06dc0d98591029601e46418555033600141da86e9020901e61da86e903361244a81880d10821a2c0dd890900f106ce0128155031e1ba40788c83001e00d40b5814b036614346b241b7804a0554079818f0dd200a40b58873232600d40db814b01e23542014c02502aa03cc32b8873232600a437483b501921e9c01f814b031e1392014c02901e61c043e0805d02ae029e10480a683b703740e180148053195c2c98028830311940c0401988f200620ecc557003106de2b3859c8357159c0d540158b0200520d2c5bb002906862ba80148333068400a418d8a420052077c58f002903ae2c5801481cb162400a40dd8a36005204dcb850135025e04b80ee817b0ed405e40d7a5f21e1a068c69f14dd020e3c08b00804b0ec40c680dd00ba0094068803502ae052c04180f3041238a43e080a7922603aa041c927004b0ec40c680dd0cae029c05a819b004a052c0419323034a166c05c800f01ae25f47748415085e1844a7d819901ca209c170854281af5534217843701ae177c65d96ac834b0ec40c680dd00ba00949d880bf01e6055c10481a51e3906668c98015091645d4999854d03121a5c7774083802a00940a5850d27620ec40c680dd00ba029c0cd819901e6140c00c80bf02ae449c43993df0b3e464c20a81b7091645d499984830aa615340c4808302be103c03e41b78b3e529493f4199804a052c0c680a7002a02d400780b90b36195c28684cf082a51b20c6c18d03ae01720c6c16b014e02d40c68015092250940074025814e00920a0c4ff00b9029e05385b10caa0ec40b581bb001e1f9c27f81b315d60172053c5b103762b04007941d0281022e90d80ea808b01140dd800f056e03aa022c045059617b4a0e80eb0372022a022c1d90cb64b9c0ec80b50cc2197c16581b702aa0174257819902ae0cb40ed93b10d8644a416d87c9008a4ed40048eff077e082c05341dba5be016a0ecc2cb036e) (ReplayFast.packedGroup 6 0xc19e402780062df2012c003179500860018bfc803b000c62a401b8006344a00ac1c301ba153a009cfbd000100460048a9a801f48d4000400d8002000c1d886e5057a195427e8332801301b407680030002036c104869f0dca001407b800916b62d14597805b09fe26244af89af026a1b8436f91af172a093418f8b6d1faa304c15a9280800b24c40004003a6f200060058001001a0014022800280030034000800501924ec42cd8028801b1a8c3cd80010022003c0098127076a0474006807d14020502009c01d001a02fc00040118596003c00686a3002201f40de401185960072007c00d0d461b0c3d0839300020014007802f076a195c01a85bf0b7a2324025824d05f60bcc058801b25cd003e4518000801b1a8c00080050dd2017c03f800f016a17740068d7f03890036000800500221ba403f812700be02d4aa2800e800700740aa400180024ec400180790019000e0008003020a0242003c1d9003e1a12001c0071ac20004001800e800f4ec400080430d861e843ab87010f8200cc003804100724b348a08114800f4ec4000803300861b0c3d088dd0e021f040038053259a038a003c01d006607340134001800a00440188169000200f40098157008a02e49d8887323ee1c043e0819b002a093446b83950ad20c7c151814302920f641018a0303120e7c1a380072a0a090401b4015802a10547744015a2d2003a009d3b10176004a008c0650021000600a8005008e000401080db028e0eec09b89a11386003a010c001000a011c35188730d8647dc3d08021004a023409840258042011c012800080430004351804710ba1e2c43991f70e021f04016802b0076014408d82a90042446a01dc04f001d00ae28680010d461b0c3d0885d0f1621cc8fb8005095e00f40d78049032600ac1519349259e06240f683bd009a015c08d832d04ba0b6ca8780f90152136401d40578d461b0c3d0887323ee0234002404d86ce446c0978ad9023500ae002833b049a0e540154049800a02d432986a30d861e8443991f70e021f041dd947b181a447446e804d276a012415191712ca201ba016c0010d46011c36187a110e647dc002802d00ea0eec95c947b223a23748a291991eca1d2c9c7402d805a003a028cc0d2176040a016c001008e1a8c01e804f005a0cb41548aca809f00046b48005026e038a016c11b021200b495c4047800205fc090804f024e011c08a404f827e0012000c04f02aa013c00880650001013e0ab815107764ec443992b923ee062488e82a3009e0014501858304060f5a027c15702a24ec41dd93b5020d012e901807d06d101060df80728073001401f81c301ba42440ed40358066001404a81910316061408e813b021500ce0ae8004805f4ec442b91850372480a002c02f000a0414086400589fe0012017c1d7000b001405a802f00d6003ca60800102d635fc0864005800a00be02e8027827a003a002c6e7005e02ac04186e7005e0014165800b026a009c0734005805e1ba407880bd000a0ed4159833907dd00be01792f900b900be97c813903a20cec000402580e203a2000c001003a00d2000c0330062009400080be804b002c012802f284e03740e1854c805f03740e194a500b1009601286a3000202d40258039092200bc0b2804080730004012804f00720102027c3b129923c1a01cc0010071012e0008025016a026c00794c1008300bc0e740338596195401a8025076200cc00580410b82009c04c40418caa004401285b103761a8c5c2885d105a003ca16810d007313fc0294035a5f204a427f81228067195448680768063003c01c8154805b06240ed401d802a004c033801d005a0032017c1770276056a00ec00d001603140da804701210036006810700164ec4973865b0e02074a006c00b01e6041c9d88157011616b4004805c801700d40068031001e002c00e80331122016c017403380620034007800b025e016c2e98050806300340058513082a41f46f481ac805f017409581388017144c00e802f001600340dc8013001e11746868063117e508c05a402f801a002c0dd800f0bb600340e0800e805b1a8c3cd836911ba00ae08d802184ae038a006c01d0a264de40068891267a053c0fe934b1ff63df407584150042002c312843908f612040208353067a01ec2a8815f02c205ccafd802b1e0202dc58a89ff1dae3e244c8930b0fce326a015c24322d20cf464d81c921090086006814f0c5600347be934b2bc64cf40fe8d3701d61b242898ffb26f200b42a8816102ea05ccafd80350cde0d4c19e80210226025c0158aa9151a35a4555402d801a4d2c0a787bb267a1b2436f402b80563e62006c513001a48d43728fbd02de18ac2a886130dbd00ae00c8ed4801b04bc9bc801d0a2614940059361028a0cf497c92350dca3ef40b7817902f646bc2a78551197e070c2df847b2bf6003412280ff2a76013c591400d84d2216439681810ffa200c39c8711016e003417a900b01fa3bb2010c40d003227fa00ec04b0d9220bc0178013003a00c40108513009600bc2cb85990186015c030800f01d624740d5802d0109007601785130196012c2cc80eb0dae021c04483572c420074b1a95fa803b0074025859900663484015821a81131664a6c9620810f012c2cb802f0b32021c1a9963f269502162cc802f0109021e025802f0b32))) (q (ReplayFast.packedGroup 5 0x1d8c0678657106a149c1558c2d1906008c00e4011904e20cc33a8762801b001c0088b230026011c1268b4b0016001459d92f900ba2d1401a910b004e007c211802f16862d340358657151e463c59e83b1001a065a013c00b25f201745a2802703b200bc3f38b4c804f002c3428b448023001c0058035221601f2003c0050016009c88580470026001c01e8011009200bc060807d10e63e3459b8b350fce14ac37d40498016442c02d80848023002c008807100e900f6005910b004e001c023803d289a01b201ec013007a00bc03e8b35165a238459b403da5f20282003c00b008e09340098053000e00440368b5b077201fc5ca8873107600f45d5800d0caa33145b6403d80161964b298d4d005e2ea2003c04f0026011c126803d25f2014c03d8007010e0ee403f8b5916d6012432a8cc4810f2a445498a990cae04d46624007a5f22174023824d00260ec4006804900d6195c5508a9f154a18fc003802f154501260098b591736099c0248b9f0692001c32c802f0a5622745ce404f8026011c12692f9009e108c32c8087001a2ef44708007005e2f0a043c2cb25f2004c2118659095e1c0443988e112021e943e091f70cfe021c0808088810f2d7c5b1802f000d013e97c804e807b4be401e8247009f13fc5dc403d827600f47c68b60807b4be409d8afb16be2d6409a865719da07e2013c00b25f2004c029804b009e0d24043803d09fe009a01ecfcb0079021e02f8047811a011ca3d8034808f023402392f928f60172023c013008e016c0178b4d01a22d2a023c047011e02341b5806b010d023e046808f011a51ec5a1408f8016442ca3d8b4510ae20946a58b4a808f002c885808d00fa4dbc591403d807a01fc023408d811a001459d408d800a26245b040878016004435186c31ac21e847c88086801f05f4007405380a6003a045c32f00f5022609184ff16d5018627f804480030004030406f80de21aa043ce65167501265cc832f0091021697c8b3300fa009a03ac04b16b62db403a964e810705d4007406982f6003a000c22f0001000e001806880fb54ec000407b92be000203cc003013d01de00180fa80eb000c5ba4073800608d2038c0d7000101be0018ce080d7316c0004067997e0002032c003225d018e0018bcc80c3000c823405f80060c4a02cca290001015e001893880a71ae400040518dca0002027c00316a901360018d7a8097000c06d404980063562023c00316ed01160018c668087000c6ad404180062aca01ec003152900ee0018aec8073000c6b84037800631c201ac003167d00ce0018c6e8063000c6bc402f8c4a0002016c003188100ae0018ccc8053) (q (ReplayFast.packedGroup 4 0x13fc4a68d288033037c059824d11623e4418f91188013001400581af0012000409d800d00224be47c686a301a633ea001c005001a0004001877700020044351807d0055000e00680010d460064001807a803300343008067005200440108279065e003a008c0011ad20032000c00d001600041978c4700f5003e73d807a8003003c000802f0025000601a803700020094019928f10621de402f832b053a001403c400f8066002c01a804b003e000401280630bfe20c43bc826900520cac85080190541000601a8005002600b40198023005e00dc03b85db00221ab400084490c1620ac42780270ced000600592f900ba012c0008135000a004c01a8033004600bc03b8067006e00b402880650b9201842e1806b0cae010402a803f0a1a3ccc00e803d082a14b407a8069001e3f3a01ec50d0d5a176c0678fe7146a197441383471906464ca868a808003002c01a80330026012c011802f006e0044002807700ce42f400080f5082a1a12011d2f900b60172008c00b0c02176c195802506620c9418f805700964be4002806700ba00b403b8023002217e49c38b29083610941268251008a216403580690106003c0208fe5201e41c409981e509ee0202013c65b00b1008e005832b004a4be402e804b026a001401686ad0bb60c7c032867500c2) (ReplayFast.packedGroup 3 0xd0002000c351808a8007000400380031ad20002001c00300624be401c8013005e016a001d2f900a200240088003000a01fc02184ff007100160058051000a003413c86ad00020d24004804b0006004401d813b14c61e5c3d1837702a635540268b870036068c00a400580220024002802a80134be40288005001200340018011001e2b440398017129a2c6c5c38ae0801f0044002800d00061804000801d19f6019c197800f129a0064091401d80220014000800d00061804033806b187e0074007c2790c020cbc007806f00b100760358019065e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36649 : (runProg 6 (evenMask 217) (s36649,get4 s36649 0) p36649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h52 h54 h56 h61 h64 h76 h84 h90 h95 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3727,(R Z7178 u28 28),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),(R Z4491 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5245,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z5855 u114 114),Z2613,Z2613⟩⟩,⟨⟨(R u76 Z178 76),Z3881,(R Z7466 u52 52),(R u76 Z178 76)⟩,⟨Z941,Z4695,Z941,Z941⟩,⟨Z1860,(R Z5358 u90 90),Z1860,Z1860⟩,⟨(R u57 Z2940 57),(R Z6410 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4184 u84 84),(R (R Z7757 u28 28) u52 52),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5002,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 (R u40 Z2046 40) 56),Z5492,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨Z3331,(R Z6775 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4332,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5122 u84 84),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R Z2344 u125 125),Z5645,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3522,(R Z6928 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3760,Z7295,(R u65 Z22 65)⟩,⟨(R u76 Z797 76),Z4548,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1726,Z5269,Z1726,Z1726⟩,⟨(R Z2661 u123 123),Z6026,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z264,Z4071,(R Z7518 u108 108),Z264⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4915 u84 84) u114 114),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1905,(R Z5390 u90 90),Z1905,Z1905⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6530,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4228,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1183,Z5052,Z1183,Z1183⟩,⟨(R u121 Z2126 121),(R Z5526 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3380,Z6811,Z3380,Z3380⟩⟩,⟨⟨Z635,Z4372,Z635,Z635⟩,⟨Z1481,(R Z5146 u84 84),Z1481,Z1481⟩,⟨(R (R Z2422 u43 43) u63 63),(R Z5681 u114 114),(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3570,Z6976,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,Z7326,(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z4584,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u114 114),(R Z5314 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2757,Z6138,Z2757,Z2757⟩⟩,⟨⟨Z297,Z4114,(R (R Z7588 u28 28) u95 95),Z297⟩,⟨Z1067,(R Z4947 u90 90),Z1067,Z1067⟩,⟨Z1968,Z5421,Z1968,Z1968⟩,⟨(R Z3123 u108 108),Z6650,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4266 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1232 u120 120),(R (R Z5076 u84 84) u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2187,Z5568,Z2187,Z2187⟩,⟨Z3428,Z6856,Z3428,Z3428⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4421,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1558,(R (R Z5181 u84 84) u114 114),Z1558,Z1558⟩,⟨Z2454,Z5728,Z2454,Z2454⟩,⟨Z3615,Z7055,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R (R Z7366 u95 95) u108 108),(R u65 Z71 65)⟩,⟨Z884,Z4655,Z884,Z884⟩,⟨(R u107 Z1808 107),(R Z5335 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2829 56),Z6322,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4150 u84 84),(R Z7665 u52 52),(R u71 Z325 71)⟩,⟨Z1103,(R Z4973 u114 114),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z5458 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z6733,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4295 u90 90),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1282 u90 90),(R (R Z5096 u84 84) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2266 u12 12) u43 43),Z5610,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3475,Z6894,Z3475,Z3475⟩⟩,⟨⟨Z705,Z4451,Z705,Z705⟩,⟨Z1649,Z5211,Z1649,Z1649⟩,⟨(R u57 Z2516 57),(R Z5777 u114 114),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3651,Z7096,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3735,Z7204,(R u1 Z7 1)⟩,⟨Z774,Z4506,Z774,Z774⟩,⟨(R u65 Z1698 65),Z5251,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z5962,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z194,Z3918,Z7494,Z194⟩,⟨Z961,Z4715,Z961,Z961⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5365 u90 90),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u57 Z2947 57),(R Z6434 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4196,(R (R Z7774 u52 52) u95 95),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),Z5014,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2052 40),Z5504,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3341,Z6782,Z3341,Z3341⟩⟩,⟨⟨Z599,Z4344,Z599,Z599⟩,⟨(R u76 Z1426 76),(R Z5130 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2377 126),Z5656,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3530,Z6935,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,Z7300,(R u65 Z27 65)⟩,⟨(R u76 Z802 76),Z4563,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1735,Z5273,Z1735,Z1735⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6042,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z269,Z4083,(R Z7525 u28 28),Z269⟩,⟨Z1032,(R Z4921 u90 90),Z1032,Z1032⟩,⟨Z1921,(R Z5395 u90 90),Z1921,Z1921⟩,⟨(R u57 Z3020 57),(R Z6546 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4239,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1193,(R Z5060 u84 84),Z1193,Z1193⟩,⟨Z2140,(R Z5536 u114 114),Z2140,Z2140⟩,⟨Z3386,(R Z6820 u95 95),Z3386,Z3386⟩⟩,⟨⟨Z649,Z4391,Z649,Z649⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5152 u84 84),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u107 Z2428 107),(R Z5687 u114 114),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3579,(R Z6983 u95 95),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R Z7334 u95 95),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z4628 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R Z5319 u90 90),Z1765,Z1765⟩,⟨(R Z2766 u125 125),Z6190,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4126 u84 84) u90 90),(R (R Z7593 u28 28) u108 108),(R u7 Z304 7)⟩,⟨Z1075,Z4953,Z1075,Z1075⟩,⟨(R Z1973 u104 104),Z5431,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z3202 126),(R (R Z6694 u52 52) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4275 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1239 57),(R (R Z5081 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2230 107),Z5588,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3445,(R Z6867 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z685,Z4430,Z685,Z685⟩,⟨Z1574,(R Z5193 u90 90),Z1574,Z1574⟩,⟨(R u40 Z2472 40),(R Z5739 u114 114),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3619,Z7061,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,Z7400,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4666,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1820,(R Z5342 u90 90),Z1820,Z1820⟩,⟨(R u127 Z2862 127),Z6350,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4160 u84 84),(R (R Z7695 u28 28) u52 52),(R u71 Z330 71)⟩,⟨Z1112,Z4983,Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z5466,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6740,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4307 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5103 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2310,Z5625,Z2310,Z2310⟩,⟨Z3498,(R Z6899 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z714 7),Z4464,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1653 u95 95),Z5217,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u57 Z2524 57),Z5819,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3677,(R Z7114 u108 108),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,Z7240,(R u1 Z14 1)⟩,⟨Z782,Z4524,Z782,Z782⟩,⟨(R u65 Z1704 65),Z5256,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z5978,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4052 u84 84),(R Z7502 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z968 u84 84),(R Z4906 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,(R Z5369 u90 90),Z1879,Z1879⟩,⟨(R u121 Z2953 121),(R Z6486 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4211,(R (R Z7813 u52 52) u108 108),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z5031,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2102 57),Z5514,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3355,Z6795,Z3355,Z3355⟩⟩,⟨⟨Z615,Z4353,Z615,Z615⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5134 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z5661,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3546,(R Z6942 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,Z7308,(R u65 Z31 65)⟩,⟨Z811,(R Z4568 u114 114),Z811,Z811⟩,⟨Z1740,Z5287,Z1740,Z1740⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6062 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z289,Z4093,(R Z7548 u108 108),Z289⟩,⟨Z1046,(R Z4938 u90 90),Z1046,Z1046⟩,⟨(R u40 Z1925 40),(R Z5401 u90 90),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6562 u28 28) u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z446,(R Z4254 u90 90),Z446,Z446⟩,⟨(R u56 Z1201 56),(R Z5065 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2159 u46 46),(R Z5545 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3413,(R Z6837 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z653,(R Z4399 u114 114),Z653,Z653⟩,⟨(R u126 Z1535 126),(R (R Z5166 u84 84) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2435 127),(R Z5693 u114 114),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3595,(R Z6993 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R Z7349 u108 108),(R u65 Z63 65)⟩,⟨Z868,Z4636,Z868,Z868⟩,⟨(R Z1790 u43 43),(R Z5323 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2771 u125 125),Z6238,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4132 u84 84),(R Z7614 u108 108),(R u7 Z315 7)⟩,⟨Z1082,(R Z4960 u114 114),Z1082,Z1082⟩,⟨Z1977,Z5441,Z1977,Z1977⟩,⟨(R u126 Z3206 126),Z6715,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4284 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u57 Z1248 57),(R (R Z5086 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z5593,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3454,Z6886,Z3454,Z3454⟩⟩,⟨⟨Z692,Z4440,Z692,Z692⟩,⟨Z1614,(R Z5198 u90 90),Z1614,Z1614⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5762 u114 114),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3635,Z7070,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R Z7419 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4675 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1827,(R Z5347 u90 90),Z1827,Z1827⟩,⟨(R u127 Z2869 127),Z6370,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z334,(R (R Z4166 u84 84) u114 114),(R Z7716 u52 52),Z334⟩,⟨Z1123,Z4989,Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z5471,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,Z6757,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z577 76),Z4319,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1360,(R Z5108 u84 84),Z1360,Z1360⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5632 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3505,Z6918,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),Z4474,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1657 u95 95),Z5233,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u121 Z2548 121),(R Z5826 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3692,(R (R Z7128 u28 28) u95 95),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R Z7254 u28 28),(R u1 Z18 1)⟩,⟨(R u76 Z790 76),Z4535,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1718,(R Z5262 u114 114),Z1718,Z1718⟩,⟨Z2652,Z6002,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4059 u90 90),(R Z7512 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z976,(R Z4910 u84 84),Z976,Z976⟩,⟨Z1894,(R (R Z5376 u90 90) u114 114),Z1894,Z1894⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6506,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4216,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5042 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z5521,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,(R Z6804 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z628,Z4362,Z628,Z628⟩,⟨Z1464,(R Z5141 u84 84),Z1464,Z1464⟩,⟨(R u126 Z2393 126),Z5667,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,(R Z6955 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3789,Z7314,Z35⟩,⟨(R u65 Z840 65),Z4576,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,Z5294,Z1753,Z1753⟩,⟨(R (R Z2741 u54 54) u61 61),Z6114,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z293,Z4103,(R Z7578 u28 28),Z293⟩,⟨Z1054,(R Z4942 u90 90),Z1054,Z1054⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5408 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3115,(R Z6622 u52 52),Z3115,Z3115⟩⟩,⟨⟨Z458,(R Z4261 u90 90),Z458,Z458⟩,⟨Z1222,(R Z5071 u84 84),Z1222,Z1222⟩,⟨Z2180,(R Z5560 u114 114),Z2180,Z2180⟩,⟨Z3422,(R (R Z6846 u28 28) u52 52),Z3422,Z3422⟩⟩,⟨⟨(R Z673 u30 30),Z4408,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1546 126),(R (R Z5172 u84 84) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2440 107),Z5703,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3610,(R (R Z7005 u95 95) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R (R Z7358 u28 28) u108 108),(R u65 Z67 65)⟩,⟨Z877,(R Z4649 u114 114),Z877,Z877⟩,⟨(R u107 Z1796 107),(R Z5330 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2821 u114 114) u120 120),Z6298,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4142 u84 84),(R Z7641 u52 52),(R u71 Z320 71)⟩,⟨(R Z1099 u54 54),Z4967,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5448 u114 114),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6720,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4288 u90 90),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u121 Z1276 121),(R Z5091 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z5601,Z2254,Z2254⟩,⟨Z3469,Z6890,Z3469,Z3469⟩⟩,⟨⟨Z701,Z4444,Z701,Z701⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5203 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z5769,Z2507,Z2507⟩,⟨Z3644,Z7075,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3876,(R Z7447 u28 28),(R Z162 u12 12)⟩,⟨Z926,(R Z4685 u114 114),Z926,Z926⟩,⟨(R u40 Z1836 40),(R Z5353 u90 90),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u57 Z2935 57),Z6398,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4172 u84 84),(R Z7742 u28 28),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1127,Z4995,Z1127,Z1127⟩,⟨(R u40 Z2041 40),Z5486,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3322,Z6766,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z584 76),Z4328,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1369,(R Z5117 u84 84),Z1369,Z1369⟩,⟨Z2332,(R Z5638 u114 114),Z2332,Z2332⟩,⟨Z3515,(R Z6922 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z736 71),Z4486,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1668 1),Z5239,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z5838 u114 114),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3713,Z7145,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R Z7186 u52 52),(R u1 Z4 1)⟩,⟨Z758,(R Z4492 u114 114),Z758,Z758⟩,⟨(R u65 Z1692 65),Z5247,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2630,(R Z5858 u114 114),Z2630,Z2630⟩⟩,⟨⟨(R u76 Z182 76),(R Z3903 u84 84),Z7489,(R u76 Z182 76)⟩,⟨Z943,Z4696,Z943,Z943⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5359 u90 90),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u57 Z2941 57),Z6418,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4190 u90 90),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1137 7),Z5005,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5494 u114 114),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3333,Z6779,Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4339,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R Z1391 u123 123),(R Z5125 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2345 u125 125),Z5648,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3524,Z6932,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3762,Z7296,(R u65 Z23 65)⟩,⟨Z798,Z4558,Z798,Z798⟩,⟨Z1729,Z5270,Z1729,Z1729⟩,⟨(R Z2665 u123 123),Z6029,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z266,Z4072,(R Z7520 u52 52),Z266⟩,⟨Z1023,(R Z4916 u84 84),Z1023,Z1023⟩,⟨Z1911,(R (R Z5391 u90 90) u114 114),Z1911,Z1911⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6534 u28 28) u95 95),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4230 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1187,(R (R Z5057 u84 84) u90 90),Z1187,Z1187⟩,⟨(R u121 Z2128 121),Z5527,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,(R Z6814 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z644,Z4382,Z644,Z644⟩,⟨Z1490,(R Z5149 u84 84),Z1490,Z1490⟩,⟨(R Z2423 u43 43),Z5682,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3572,(R Z6978 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3808,(R Z7328 u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),Z4623,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u114 114),(R Z5315 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2758,(R Z6154 u108 108),Z2758,Z2758⟩⟩,⟨⟨Z298,Z4115,(R Z7589 u28 28),Z298⟩,⟨Z1070,(R Z4948 u90 90),Z1070,Z1070⟩,⟨Z1969,Z5423,Z1969,Z1969⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6666 u52 52),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4267 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5077 u84 84) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2188 u108 108),Z5570,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3430,(R Z6859 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z679,Z4422,Z679,Z679⟩,⟨Z1559,(R Z5183 u84 84),Z1559,Z1559⟩,⟨(R u40 Z2459 40),(R Z5732 u114 114),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3616,Z7056,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R Z7375 u52 52),Z88⟩,⟨Z885,Z4658,Z885,Z885⟩,⟨Z1814,(R Z5338 u90 90),Z1814,Z1814⟩,⟨(R u56 Z2832 56),(R Z6334 u108 108),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4151 u84 84),(R Z7689 u28 28),(R u71 Z326 71)⟩,⟨Z1105,Z4977,Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z5460,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z6734,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4299 u90 90),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5097 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z5611 u114 114),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3489,Z6895,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z707 7),Z4452,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,Z5212,Z1650,Z1650⟩,⟨(R u57 Z2518 57),Z5784,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,(R Z7097 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,Z7207,(R u1 Z9 1)⟩,⟨Z778,Z4508,Z778,Z778⟩,⟨(R u65 Z1700 65),(R Z5252 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),Z5966,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3934,(R Z7497 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z964 u84 84),Z4716,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,(R Z5366 u90 90),Z1871,Z1871⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6442 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4203,(R Z7799 u108 108),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z5015 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z5509,Z2083,Z2083⟩,⟨Z3351,(R Z6783 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z603,(R Z4346 u114 114),Z603,Z603⟩,⟨Z1427,(R Z5131 u84 84),Z1427,Z1427⟩,⟨(R u126 Z2380 126),(R Z5657 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3531,(R Z6936 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,Z7301,(R u65 Z28 65)⟩,⟨(R u76 Z803 76),Z4564,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1736,Z5275,Z1736,Z1736⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6046,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z270,Z4084,(R (R Z7527 u28 28) u108 108),Z270⟩,⟨Z1038,(R Z4931 u114 114),Z1038,Z1038⟩,⟨Z1922,(R (R Z5397 u90 90) u114 114),Z1922,Z1922⟩,⟨(R u57 Z3022 57),(R (R Z6554 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4240,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u56 Z1195 56),(R Z5061 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2145,Z5540,Z2145,Z2145⟩,⟨Z3388,(R Z6829 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z650,Z4392,Z650,Z650⟩,⟨(R Z1498 u125 125),(R Z5153 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2430 127),Z5688,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3589,(R Z6988 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,Z7337,(R u1 Z44 1)⟩,⟨Z859,Z4631,Z859,Z859⟩,⟨(R Z1787 u43 43),(R Z5320 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2767 u125 125),(R Z6218 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4127 u84 84) u90 90),(R Z7594 u28 28),(R u7 Z306 7)⟩,⟨Z1076,Z4954,Z1076,Z1076⟩,⟨(R Z1974 u104 104),Z5435,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z3203 126),(R Z6698 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4276 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1242 57),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2233 107),Z5590,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3446,(R (R Z6879 u52 52) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z686,Z4431,Z686,Z686⟩,⟨(R Z1578 u63 63),(R Z5195 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5741 u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3620,(R Z7064 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R Z7409 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z913 u84 84) u114 114),Z4667,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1822,(R Z5344 u90 90),Z1822,Z1822⟩,⟨(R u127 Z2865 127),Z6358,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4162 u84 84),(R Z7696 u28 28),(R u71 Z331 71)⟩,⟨Z1114,Z4984,Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z5467 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3302 126),Z6741,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4308 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1341,(R Z5104 u84 84),Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5626 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,Z6900,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),Z4469,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1654 u95 95),Z5220,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u57 Z2525 57),Z5821,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3689,Z7120,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,Z7241,(R u1 Z15 1)⟩,⟨(R Z783 u12 12),Z4526,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1706,Z5258,Z1706,Z1706⟩,⟨Z2645,Z5986,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4055,(R Z7503 u95 95),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,(R Z4907 u84 84),Z969,Z969⟩,⟨Z1885,(R Z5371 u90 90),Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R Z6494 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4212,(R Z7815 u52 52),(R Z386 u104 104)⟩,⟨(R u71 Z1158 71),(R Z5036 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5515 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3357,(R Z6796 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z618,Z4355,Z618,Z618⟩,⟨Z1447,(R Z5136 u84 84),Z1447,Z1447⟩,⟨(R u126 Z2388 126),Z5664,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3548,Z6947,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z7309,(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z4570,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5290,Z1743,Z1743⟩,⟨Z2719,Z6074,Z2719,Z2719⟩⟩,⟨⟨Z290,Z4095,Z7567,Z290⟩,⟨Z1049,(R Z4939 u90 90),Z1049,Z1049⟩,⟨(R u40 Z1928 40),(R (R Z5403 u90 90) u114 114),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6586 u95 95) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z447,(R Z4256 u90 90),Z447,Z447⟩,⟨(R u56 Z1202 56),(R Z5066 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2161 u46 46),Z5546,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3415,(R Z6841 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z654,Z4403,Z654,Z654⟩,⟨(R u126 Z1536 126),(R Z5167 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2437 127),(R Z5694 u114 114),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3596,(R Z6995 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R (R Z7353 u28 28) u95 95),(R u65 Z64 65)⟩,⟨Z869,Z4642,Z869,Z869⟩,⟨(R Z1791 u43 43),(R Z5325 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2806 126),Z6245,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4136 u84 84),(R Z7633 u28 28),(R u7 Z317 7)⟩,⟨Z1088,Z4962,Z1088,Z1088⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5443,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u126 Z3207 126),Z6716,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z493,(R Z4285 u90 90),Z493,Z493⟩,⟨(R u57 Z1253 57),(R Z5088 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z5594,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3455,Z6887,Z3455,Z3455⟩⟩,⟨⟨Z693,Z4441,Z693,Z693⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5200 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u108 108),Z5763,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3637,Z7071,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R Z7442 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R Z4676 u114 114),Z917,Z917⟩,⟨(R u40 Z1829 40),(R Z5348 u90 90),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2874 u120 120),Z6374,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4167 u84 84) u114 114),(R Z7732 u52 52),(R u7 Z335 7)⟩,⟨Z1124,Z4991,Z1124,Z1124⟩,⟨(R Z2024 u104 104),Z5481,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3318,(R Z6760 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z578 76),Z4320,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1363 u28 28),(R Z5113 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2321 u61 61),Z5633,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3506,Z6919,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),Z4482,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5235,Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z5828,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3696,(R (R Z7133 u28 28) u108 108),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R (R Z7255 u28 28) u52 52),(R u65 Z19 65)⟩,⟨Z794,Z4539,Z794,Z794⟩,⟨Z1720,Z5263,Z1720,Z1720⟩,⟨Z2655,Z6006,Z2655,Z2655⟩⟩,⟨⟨Z247,(R Z4060 u90 90),(R Z7513 u95 95),Z247⟩,⟨Z982,(R Z4911 u84 84),Z982,Z982⟩,⟨Z1897,(R Z5377 u90 90),Z1897,Z1897⟩,⟨Z2965,Z6510,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z398 1),Z4223,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R Z5043 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5522,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3375,Z6806,Z3375,Z3375⟩⟩,⟨⟨Z629,Z4363,Z629,Z629⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5142 u84 84) u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z5668,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3566,(R Z6957 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,(R Z7316 u108 108),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z4581,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z5296,Z1756,Z1756⟩,⟨(R (R Z2743 u54 54) u61 61),Z6118,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4104,Z7581,Z294⟩,⟨Z1056,(R Z4944 u90 90),Z1056,Z1056⟩,⟨Z1955,(R Z5410 u90 90),Z1955,Z1955⟩,⟨(R (R Z3118 u108 108) u123 123),Z6626,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨Z459,(R Z4262 u90 90),Z459,Z459⟩,⟨(R Z1229 u84 84),(R (R Z5073 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2183 u108 108),Z5564,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3424,(R Z6847 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4414,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1554,(R Z5173 u84 84),Z1554,Z1554⟩,⟨(R u127 Z2441 127),(R Z5711 u114 114),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3611,Z7042,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R Z7359 u28 28),(R u65 Z68 65)⟩,⟨Z879,(R Z4650 u114 114),Z879,Z879⟩,⟨Z1797,(R Z5332 u90 90),Z1797,Z1797⟩,⟨Z2825,Z6306,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R Z4147 u84 84),(R (R Z7643 u28 28) u95 95),(R u71 Z321 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4969,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5450,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z3245 127),Z6724,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4290 u90 90) u114 114),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u121 Z1277 121),(R Z5092 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z5602 u114 114),Z2256,Z2256⟩,⟨Z3470,(R Z6891 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z702,(R Z4446 u114 114),Z702,Z702⟩,⟨Z1643,(R Z5204 u90 90),Z1643,Z1643⟩,⟨(R u57 Z2509 57),Z5772,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,(R Z7078 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3877,(R (R Z7449 u28 28) u108 108),(R Z163 u12 12)⟩,⟨Z935,(R Z4686 u114 114),Z935,Z935⟩,⟨Z1847,(R Z5355 u90 90),Z1847,Z1847⟩,⟨(R u57 Z2936 57),Z6405,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4176 u84 84),(R (R Z7746 u28 28) u52 52),(R u7 Z339 7)⟩,⟨Z1128,(R Z4996 u114 114),Z1128,Z1128⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5488 u114 114),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3323,Z6767,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z586 76),Z4329,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1375,(R Z5119 u84 84),Z1375,Z1375⟩,⟨Z2334,(R Z5639 u114 114),Z2334,Z2334⟩,⟨Z3517,(R Z6923 u95 95),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z740 71),Z4487,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z5240,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z5839 u114 114),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3715,Z7174,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,Z7191,(R u1 Z5 1)⟩,⟨Z761,Z4495,Z761,Z761⟩,⟨(R u65 Z1694 65),Z5248,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z5954,Z2632,Z2632⟩⟩,⟨⟨(R u76 Z185 76),Z3914,Z7490,(R u76 Z185 76)⟩,⟨Z954,Z4703,Z954,Z954⟩,⟨(R Z1867 u104 104),(R Z5361 u90 90),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2945 57),Z6422,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4191 u90 90),(R (R Z7766 u28 28) u52 52),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1139 7),(R Z5006 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2048 40),(R Z5495 u114 114),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3335,Z6780,Z3335,Z3335⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4340,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5127 u84 84),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R Z2346 u125 125),Z5653,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3527,Z6933,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7297 u28 28),(R u65 Z25 65)⟩,⟨Z800,Z4560,Z800,Z800⟩,⟨Z1732,(R Z5271 u114 114),Z1732,Z1732⟩,⟨Z2700,Z6030,Z2700,Z2700⟩⟩,⟨⟨Z267,Z4074,Z7521,Z267⟩,⟨Z1025,(R Z4917 u84 84),Z1025,Z1025⟩,⟨Z1919,(R Z5392 u90 90),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6538 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4231 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1189 56),(R Z5058 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2136,Z5528,Z2136,Z2136⟩,⟨Z3384,Z6818,Z3384,Z3384⟩⟩,⟨⟨Z646,Z4383,Z646,Z646⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5150 u84 84),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2425 u63 63),Z5683,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3574,(R Z6980 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7332,(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z4624,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1763 u114 114),(R Z5316 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2761,(R Z6162 u52 52),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z302 7),Z4116,(R Z7590 u28 28),(R u7 Z302 7)⟩,⟨Z1072,(R Z4950 u90 90),Z1072,Z1072⟩,⟨(R Z1971 u104 104),(R Z5425 u114 114),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z3200 126),Z6670,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4271 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5078 u84 84) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2226 107),(R Z5575 u114 114),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3441,(R Z6861 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z680,Z4424,Z680,Z680⟩,⟨Z1564,(R Z5185 u84 84),Z1564,Z1564⟩,⟨Z2461,Z5736,Z2461,Z2461⟩,⟨Z3617,(R Z7058 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,Z7398,(R u7 (R u1 Z89 1) 7)⟩,⟨Z887,Z4659,Z887,Z887⟩,⟨Z1818,(R Z5340 u90 90),Z1818,Z1818⟩,⟨Z2838,Z6338,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z327 71),(R Z4152 u84 84),(R Z7690 u28 28),(R u71 Z327 71)⟩,⟨Z1106,Z4979,Z1106,Z1106⟩,⟨(R u7 Z1997 7),Z5462,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6735,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z531,(R Z4305 u90 90),Z531,Z531⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5098 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2268 u12 12),Z5613,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3491,(R Z6897 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z710 7),Z4455,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1651,Z5215,Z1651,Z1651⟩,⟨(R u57 Z2521 57),(R Z5817 u114 114),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3663,(R Z7103 u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R Z7217 u28 28),(R u1 Z12 1)⟩,⟨(R Z779 u12 12),Z4516,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),Z5253,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,Z5970,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3966,(R Z7499 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z966 u84 84),(R Z4904 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1873,(R (R Z5367 u90 90) u114 114),Z1873,Z1873⟩,⟨(R u121 Z2951 121),Z6446,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4204,(R Z7801 u52 52),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z5019,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5511,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z6793,Z3352,Z3352⟩⟩,⟨⟨Z606,(R Z4347 u114 114),Z606,Z606⟩,⟨(R u76 Z1430 76),(R (R Z5132 u84 84) u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2382 126),Z5658,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3533,(R Z6937 u95 95),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R Z7303 u108 108),(R u65 Z29 65)⟩,⟨Z804,(R Z4566 u114 114),Z804,Z804⟩,⟨Z1738,Z5285,Z1738,Z1738⟩,⟨(R (R Z2716 u84 84) u114 114),Z6050,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z287,Z4091,(R (R Z7529 u28 28) u52 52),Z287⟩,⟨Z1041,Z4935,Z1041,Z1041⟩,⟨Z1923,(R Z5398 u90 90),Z1923,Z1923⟩,⟨(R u57 Z3033 57),(R Z6558 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,Z4247,Z436,Z436⟩,⟨(R u56 Z1197 56),(R Z5062 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2151,Z5543,Z2151,Z2151⟩,⟨Z3390,Z6832,Z3390,Z3390⟩⟩,⟨⟨Z651,Z4394,Z651,Z651⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5155 u84 84),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5689,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3591,(R Z6990 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R Z7339 u108 108),(R u1 Z45 1)⟩,⟨Z864,Z4632,Z864,Z864⟩,⟨Z1788,(R (R Z5321 u90 90) u114 114),Z1788,Z1788⟩,⟨(R Z2769 u125 125),(R Z6226 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4130 u84 84),(R (R Z7595 u28 28) u52 52),(R u7 Z309 7)⟩,⟨Z1077,Z4958,Z1077,Z1077⟩,⟨Z1975,(R Z5437 u114 114),Z1975,Z1975⟩,⟨(R u126 Z3204 126),(R Z6710 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4282 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1244 57),(R (R Z5083 u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z5591,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3451,Z6884,Z3451,Z3451⟩⟩,⟨⟨Z687,Z4432,Z687,Z687⟩,⟨(R Z1579 u63 63),(R Z5196 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2490,Z5743,Z2490,Z2490⟩,⟨Z3632,Z7068,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,Z7412,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4668,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u40 Z1823 40),(R Z5345 u90 90),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u127 Z2866 127),(R Z6362 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4163 u84 84),(R (R Z7703 u52 52) u95 95),(R u71 Z332 71)⟩,⟨Z1115,(R Z4985 u114 114),Z1115,Z1115⟩,⟨(R u71 Z2021 71),Z5468,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3303 126),Z6750,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4316,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1353,(R Z5105 u84 84),Z1353,Z1353⟩,⟨(R (R Z2318 u46 46) u61 61),Z5627,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,Z6901,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),Z4470,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1655 u95 95),Z5223,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u121 Z2544 121),(R Z5823 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3690,Z7121,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R Z7244 u108 108),(R u1 Z16 1)⟩,⟨(R Z784 u12 12),(R Z4531 u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1712,Z5260,Z1712,Z1712⟩,⟨Z2646,(R Z5990 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4056,(R Z7508 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z971,(R Z4908 u84 84),Z971,Z971⟩,⟨Z1888,(R Z5374 u90 90),Z1888,Z1888⟩,⟨(R u121 Z2962 121),(R Z6498 u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,Z4214,(R (R Z7828 u52 52) u108 108),Z387⟩,⟨(R u71 Z1161 71),Z5037,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z5516,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,Z6799,Z3359,Z3359⟩⟩,⟨⟨Z620,Z4356,Z620,Z620⟩,⟨Z1459,(R Z5138 u84 84),Z1459,Z1459⟩,⟨(R u126 Z2390 126),Z5665,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,(R Z6949 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R Z7310 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z4571,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,(R Z5292 u114 114),Z1749,Z1749⟩,⟨Z2735,(R Z6094 u52 52),Z2735,Z2735⟩⟩,⟨⟨Z291,Z4096,(R Z7568 u28 28),Z291⟩,⟨Z1051,(R Z4940 u90 90),Z1051,Z1051⟩,⟨Z1931,(R (R Z5404 u90 90) u114 114),Z1931,Z1931⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6594 u52 52) u95 95),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z450,(R Z4258 u90 90),Z450,Z450⟩,⟨Z1203,(R (R Z5067 u84 84) u114 114),Z1203,Z1203⟩,⟨(R Z2162 u46 46),Z5549,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3417,(R Z6842 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z657,Z4404,Z657,Z657⟩,⟨(R u126 Z1541 126),(R Z5168 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2438 107),(R Z5696 u114 114),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3606,(R (R Z6997 u28 28) u108 108),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R Z7355 u28 28),(R u65 Z65 65)⟩,⟨Z873,Z4643,Z873,Z873⟩,⟨(R u107 Z1793 107),(R Z5327 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 Z2807 126),(R Z6286 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4139 u84 84),(R Z7634 u95 95),(R u71 Z318 71)⟩,⟨(R Z1097 u30 30),Z4964,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5444,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 Z3208 126),Z6717,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4286 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1254 57),(R Z5089 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5596,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3456,Z6888,Z3456,Z3456⟩⟩,⟨⟨Z699,Z4442,Z699,Z699⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5201 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2505 u104 104) u108 108),Z5766,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3641,(R Z7072 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R (R Z7444 u28 28) u95 95),Z141⟩,⟨Z922,(R Z4679 u114 114),Z922,Z922⟩,⟨(R u40 Z1831 40),(R Z5350 u90 90),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6386 u108 108),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4170 u84 84),(R (R (R Z7737 u28 28) u95 95) u108 108),(R u7 Z336 7)⟩,⟨Z1125,Z4992,Z1125,Z1125⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z5482 u114 114),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z3319,Z6764,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z580 76),Z4322,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1364 u28 28),(R Z5115 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2323,Z5634,Z2323,Z2323⟩,⟨Z3509,Z6920,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z725 7),Z4483,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5236,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z5830,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3708,(R (R Z7135 u28 28) u52 52),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,Z7293,(R u65 Z20 65)⟩,⟨(R u76 Z795 76),Z4540,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1723,Z5264,Z1723,Z1723⟩,⟨Z2658,(R Z6014 u108 108),Z2658,Z2658⟩⟩,⟨⟨Z261,Z4064,Z7514,Z261⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4913 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1899,(R Z5378 u90 90),Z1899,Z1899⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6518 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4224,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R Z5045 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5524,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3376,Z6807,Z3376,Z3376⟩⟩,⟨⟨Z631,Z4364,Z631,Z631⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5143 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2396,Z5670,Z2396,Z2396⟩,⟨Z3568,(R Z6961 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,Z7320,(R u1 Z37 1)⟩,⟨(R u65 Z845 65),Z4582,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1759 u114 114),(R Z5301 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6126,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z295,Z4107,(R Z7584 u108 108),Z295⟩,⟨Z1058,(R Z4945 u90 90),Z1058,Z1058⟩,⟨Z1957,(R Z5413 u90 90),Z1957,Z1957⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z6638 u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z460,(R Z4263 u90 90),Z460,Z460⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5074 u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2185 u108 108),(R Z5566 u114 114),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3425,(R Z6849 u95 95),Z3425,Z3425⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4415,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1555,(R Z5174 u84 84),Z1555,Z1555⟩,⟨(R u127 (R u107 Z2444 107) 127),Z5715,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3613,Z7053,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,(R (R Z7360 u28 28) u52 52),(R u65 Z69 65)⟩,⟨Z881,(R Z4651 u114 114),Z881,Z881⟩,⟨(R u107 Z1799 107),(R Z5333 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2826 56),(R Z6310 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4148 u84 84),(R (R Z7648 u28 28) u108 108),(R u71 Z322 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4971,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5452,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z6727 u108 108),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4291 u90 90) u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1279 121),(R Z5094 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,Z5606,Z2259,Z2259⟩,⟨Z3471,(R Z6892 u95 95),Z3471,Z3471⟩⟩,⟨⟨Z703,(R Z4447 u114 114),Z703,Z703⟩,⟨Z1644,(R Z5206 u90 90),Z1644,Z1644⟩,⟨(R u57 Z2512 57),(R Z5774 u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,Z7082,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z164,Z3878,(R Z7450 u28 28),Z164⟩,⟨Z938,(R Z4687 u114 114),Z938,Z938⟩,⟨Z1848,(R Z5356 u90 90),Z1848,Z1848⟩,⟨(R u57 Z2937 57),Z6406,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4182 u84 84),(R (R Z7750 u28 28) u108 108),(R u7 Z340 7)⟩,⟨Z1129,Z4997,Z1129,Z1129⟩,⟨(R u40 Z2043 40),Z5489,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3326,(R Z6769 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z589 76),Z4330,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1381,(R Z5120 u84 84),Z1381,Z1381⟩,⟨Z2336,(R Z5641 u114 114),Z2336,Z2336⟩,⟨Z3519,Z6925,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),(R Z4489 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),(R Z5241 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2585 u54 54),(R Z5841 u114 114),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3725,Z7175,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z7203,(R u1 Z6 1)⟩,⟨Z773,Z4500,Z773,Z773⟩,⟨(R u65 Z1695 65),Z5250,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),Z5958,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z190 u84 84),Z3915,(R Z7491 u28 28),(R Z190 u84 84)⟩,⟨Z958,Z4704,Z958,Z958⟩,⟨(R Z1868 u108 108),(R Z5363 u90 90),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2946 57),Z6426,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4192 u90 90),(R (R Z7768 u28 28) u52 52),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z5010,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 (R u40 Z2050 40) 56),(R Z5497 u114 114),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨Z3339,Z6781,Z3339,Z3339⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4342,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5128 u84 84),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R Z2347 u125 125),Z5655,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3528,Z6934,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R Z7298 u95 95),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),Z4562,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1734,Z5272,Z1734,Z1734⟩,⟨(R (R Z2713 u114 114) u120 120),Z6038,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z268,Z4082,(R (R Z7522 u28 28) u95 95),Z268⟩,⟨Z1028,(R Z4919 u84 84),Z1028,Z1028⟩,⟨Z1920,(R Z5393 u90 90),Z1920,Z1920⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6542 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4235,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u56 Z1191 56),(R Z5059 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2138,Z5530,Z2138,Z2138⟩,⟨Z3385,(R Z6819 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z647,Z4384,Z647,Z647⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5151 u84 84) u114 114),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R Z2426 u43 43) u63 63),Z5685,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3575,(R Z6982 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R Z7333 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R Z4627 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1764 u114 114),(R Z5317 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2764,Z6178,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z303 7),(R Z4123 u84 84),(R Z7591 u28 28),(R u7 Z303 7)⟩,⟨Z1073,Z4952,Z1073,Z1073⟩,⟨(R Z1972 u104 104),Z5429,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z3201 126),(R Z6690 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z473,(R Z4274 u90 90),Z473,Z473⟩,⟨Z1235,(R (R Z5080 u84 84) u90 90),Z1235,Z1235⟩,⟨(R u107 Z2228 107),Z5587,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3443,(R Z6865 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z683,Z4428,Z683,Z683⟩,⟨Z1565,(R Z5188 u84 84),Z1565,Z1565⟩,⟨(R u40 Z2463 40),(R Z5738 u114 114),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3618,(R Z7059 u95 95),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,Z7399,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z4660,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 Z1819 40),(R Z5341 u90 90),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2851 u63 63),(R Z6342 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4159 u84 84),(R Z7691 u28 28),(R u71 Z328 71)⟩,⟨Z1108,Z4981,Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z5465,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6737,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4306 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1312 u28 28),(R Z5100 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2295,Z5615,Z2295,Z2295⟩,⟨Z3495,Z6898,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z713 7),Z4463,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1652,(R Z5216 u114 114),Z1652,Z1652⟩,⟨(R u57 Z2522 57),Z5818,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3675,(R Z7109 u95 95),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R Z7223 u108 108),(R u1 Z13 1)⟩,⟨(R Z780 u12 12),Z4523,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),Z5254,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,Z5974,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4050 u84 84),Z7501,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z4905 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1876,(R Z5368 u90 90),Z1876,Z1876⟩,⟨(R u121 Z2952 121),Z6450,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4207,(R Z7806 u52 52),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5029,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),Z5513,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3353,Z6794,Z3353,Z3353⟩⟩,⟨⟨Z609,Z4351,Z609,Z609⟩,⟨(R u76 Z1439 76),(R Z5133 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2384 126),Z5659,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3534,Z6939,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,Z7307,(R u65 Z30 65)⟩,⟨Z808,(R Z4567 u114 114),Z808,Z808⟩,⟨Z1739,(R Z5286 u114 114),Z1739,Z1739⟩,⟨(R (R Z2717 u84 84) u120 120),Z6058,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z288,Z4092,(R (R Z7537 u52 52) u95 95),Z288⟩,⟨Z1044,(R Z4937 u90 90),Z1044,Z1044⟩,⟨Z1924,(R Z5399 u90 90),Z1924,Z1924⟩,⟨Z3071,(R (R Z6561 u28 28) u52 52),Z3071,Z3071⟩⟩,⟨⟨Z440,Z4248,Z440,Z440⟩,⟨(R u56 Z1200 56),(R Z5063 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2157 u46 46),Z5544,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3412,(R Z6835 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z652,Z4396,Z652,Z652⟩,⟨(R u126 Z1530 126),(R Z5165 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2434 107),Z5691,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3593,(R (R Z6992 u28 28) u95 95),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,Z7347,(R u65 Z62 65)⟩,⟨Z866,Z4635,Z866,Z866⟩,⟨(R Z1789 u43 43),(R Z5322 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2770 u125 125),Z6234,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4131 u84 84),(R Z7596 u28 28),(R u7 Z314 7)⟩,⟨Z1079,Z4959,Z1079,Z1079⟩,⟨(R Z1976 u104 104),Z5439,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z3205 126),Z6713,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z484,(R Z4283 u90 90),Z484,Z484⟩,⟨(R u57 Z1245 57),(R (R Z5084 u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z5592 u114 114),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3452,Z6885,Z3452,Z3452⟩⟩,⟨⟨Z689,Z4439,Z689,Z689⟩,⟨Z1606,(R Z5197 u90 90),Z1606,Z1606⟩,⟨(R (R Z2501 u104 104) u108 108),Z5761,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3633,Z7069,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R Z7413 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4674 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u40 Z1825 40),(R (R Z5346 u90 90) u114 114),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z2868 127),(R Z6366 u95 95),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4164 u84 84),(R Z7714 u108 108),(R u71 Z333 71)⟩,⟨Z1121,Z4986,Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z5469,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3306 126),Z6752,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4318,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1358,(R Z5107 u84 84),Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),Z5630,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3503,Z6917,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),Z4471,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1656 u95 95),(R Z5229 u114 114),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u121 Z2547 121),(R Z5824 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,(R Z7126 u52 52),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R Z7246 u52 52),(R u1 Z17 1)⟩,⟨(R u76 Z785 76),(R Z4532 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1715,Z5261,Z1715,Z1715⟩,⟨Z2649,Z5998,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4058 u90 90),(R Z7510 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z973,(R Z4909 u84 84),Z973,Z973⟩,⟨Z1893,(R Z5375 u90 90),Z1893,Z1893⟩,⟨(R u121 Z2963 121),Z6502,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4215,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),Z5040,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z5519,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,(R Z6802 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z621,Z4361,Z621,Z621⟩,⟨Z1461,(R Z5140 u84 84),Z1461,Z1461⟩,⟨(R u126 Z2391 126),(R Z5666 u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3563,(R Z6950 u95 95),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R Z7311 u95 95),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z4575,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1751,Z5293,Z1751,Z1751⟩,⟨(R (R Z2740 u54 54) u61 61),Z6098,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z292,(R Z4098 u114 114),(R Z7569 u95 95),Z292⟩,⟨Z1053,(R Z4941 u90 90),Z1053,Z1053⟩,⟨(R u40 Z1937 40),(R (R Z5406 u90 90) u114 114),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6602,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z457,(R Z4260 u90 90),Z457,Z457⟩,⟨Z1210,(R Z5068 u84 84),Z1210,Z1210⟩,⟨Z2171,Z5559,Z2171,Z2171⟩,⟨Z3420,(R (R Z6844 u28 28) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z663,Z4407,Z663,Z663⟩,⟨(R u126 Z1542 126),(R Z5170 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z5700,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3609,(R (R Z6999 u28 28) u52 52),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R Z7356 u28 28),(R u65 Z66 65)⟩,⟨Z875,Z4644,Z875,Z875⟩,⟨Z1794,(R Z5328 u90 90),Z1794,Z1794⟩,⟨(R u126 Z2818 126),Z6294,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4140 u84 84),(R Z7639 u108 108),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4966,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5447,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 Z3209 126),Z6719,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4287 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u121 Z1274 121),(R Z5090 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2253,Z5598,Z2253,Z2253⟩,⟨Z3458,Z6889,Z3458,Z3458⟩⟩,⟨⟨Z700,Z4443,Z700,Z700⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5202 u90 90) u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z5768 u114 114),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3642,(R Z7073 u95 95),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z160,Z3875,(R Z7446 u28 28),Z160⟩,⟨Z924,(R Z4680 u114 114),Z924,Z924⟩,⟨Z1833,(R Z5352 u90 90),Z1833,Z1833⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6394 u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4171 u84 84),(R (R (R Z7739 u28 28) u52 52) u95 95),(R u7 Z337 7)⟩,⟨Z1126,Z4994,Z1126,Z1126⟩,⟨(R u56 (R u40 Z2038 40) 56),Z5484,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3321,Z6765,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z583 76),Z4324,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1365 u28 28),(R Z5116 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2325,Z5636,Z2325,Z2325⟩,⟨Z3512,Z6921,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z733 71),Z4485,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z5237,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u114 114),Z5833,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3710,(R (R Z7141 u95 95) u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7294,(R u65 Z21 65)⟩,⟨(R u76 Z796 76),Z4547,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1724,Z5266,Z1724,Z1724⟩,⟨(R Z2660 u123 123),(R Z6022 u52 52),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z263,Z4068,Z7515,Z263⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4914 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1903,(R Z5380 u90 90),Z1903,Z1903⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6526 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4227,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z5049,Z1182,Z1182⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5525,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3378,(R Z6808 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z632,Z4371,Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5144 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z5680,Z2401,Z2401⟩,⟨Z3569,(R Z6973 u95 95),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,(R Z7322 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),Z4583,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,(R Z5313 u90 90),Z1760,Z1760⟩,⟨Z2749,(R Z6130 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z296,Z4108,(R Z7586 u52 52),Z296⟩,⟨Z1064,(R (R Z4946 u90 90) u114 114),Z1064,Z1064⟩,⟨Z1959,Z5418,Z1959,Z1959⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z6646 u52 52),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4264 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5075 u84 84) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2186 u108 108),Z5567,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3427,(R (R Z6852 u95 95) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4416,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1556,(R Z5176 u84 84),Z1556,Z1556⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z5726 u114 114),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3614,Z7054,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R Z7364 u95 95),(R u65 Z70 65)⟩,⟨Z882,Z4654,Z882,Z882⟩,⟨(R u107 Z1805 107),(R (R Z5334 u90 90) u114 114),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2828 56),Z6318,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4149 u84 84),(R (R Z7650 u28 28) u52 52),(R u71 Z324 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4972,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5454,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),Z6732,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4294 u90 90),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u121 Z1280 121),(R Z5095 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2264 u12 12) u43 43),Z5609,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3472,Z6893,Z3472,Z3472⟩⟩,⟨⟨Z704,Z4450,Z704,Z704⟩,⟨Z1646,Z5209,Z1646,Z1646⟩,⟨(R u57 Z2515 57),(R Z5775 u114 114),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3649,Z7084,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3879,(R (R Z7451 u28 28) u52 52),(R Z166 u12 12)⟩,⟨Z940,(R Z4688 u114 114),Z940,Z940⟩,⟨Z1854,(R (R Z5357 u90 90) u114 114),Z1854,Z1854⟩,⟨(R u57 Z2939 57),(R Z6409 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4183 u84 84),(R (R Z7752 u28 28) u52 52),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1132 7),Z5000,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5490,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3328,Z6772,Z3328,Z3328⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4331,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z5121 u84 84) u114 114),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z2342 u125 125),Z5643,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3521,Z6926,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),(R Z4490 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1675 1),Z5242,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2586 u52 52) u54 54),Z5848,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3726,Z7176,Z3726,Z3726⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36649 ok36649)
