import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s41493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 1071953475719790624) (lf 57349)) (node (lf 102816082665643) (lf 8486367059599694495788) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472097464516) (lf 15301640282) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194661) (lf 1071957875511640072) (lf 7584194661) (lf 7584194661))) (node (node (lf 42333143965709) (lf 13422878792) (lf 7969849220534656024624) (lf 42333143965709)) (node (lf 132504104607919) (lf 112162668904506) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 1130494775330652172) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 7453232280287582666764) (lf 2056403) (lf 2056403))) (node (node (lf 10537312389) (lf 102265050841116) (lf 118754235842640) (lf 10537312389)) (node (lf 864796144299262110) (lf 131954281152576) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 104576584825608357357895706) (lf 16845176864) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326217) (lf 792714903646765076) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 918839882200645672) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821732469624815622) (lf 1026932872340865100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 138004682096710) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 999900282413105174) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597573) (lf 3539321) (lf 909834881834975264) (lf 1597573)) (node (lf 11068532865973856059404) (lf 8412634126500250615852) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449862223) (lf 8855473108646722584676) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929839) (lf 999873891047030792) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 918828892453707908) (lf 737287) (lf 1071953475720249392) (lf 918828892453707908)) (node (lf 16577405079) (lf 8855473085556978401338) (lf 16577405079) (lf 16577405079)) (node (lf 9076798002144061571222) (lf 792714906532446228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 101164465651724) (lf 2039929) (lf 2039929))) (node (node (lf 5972877321) (lf 9150485866255372320796) (lf 5972877321) (lf 5972877321)) (node (lf 1597507) (lf 963880278534307912) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 138001058709546) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 1071938082557181972) (lf 3293463) (lf 3293463))) (node (node (lf 6509830173) (lf 112156226453544) (lf 6509830173) (lf 6509830173)) (node (lf 48933166948361) (lf 8855401042256591503444) (lf 48933166948361) (lf 48933166948361)) (node (lf 65428391780391) (lf 7231754255613330292744) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457357) (lf 7969903249436533407766) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122437) (lf 1116978478555529244) (lf 1071975465952673824) (lf 1122437)) (node (lf 7449485359) (lf 117659287601196) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 16643981418) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 8781316788803793485836) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 927837191354318982) (lf 16643981319) (lf 1071967774337515594) (lf 927837191354318982)) (node (lf 34638576115755) (lf 918839884214009920) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769429) (lf 137998776188950) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056379) (lf 1071933684510949388) (lf 2056379) (lf 2056379))) (node (node (lf 102815008792731) (lf 8855401011470265925660) (lf 102815008792731) (lf 102815008792731)) (node (lf 42336097181701) (lf 126457259802696) (lf 42336097181701) (lf 42336097181701)) (node (lf 123160269340830) (lf 96764875636784) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162407) (lf 7969687076654419230742) (lf 3162407) (lf 3162407))) (node (node (lf 1417379) (lf 14362001448) (lf 1417379) (lf 1417379)) (node (lf 58829979623499) (lf 9150611997831264501844) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243913) (lf 6493929528659879837704) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440987) (lf 999883785980084250) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2751537157) (lf 11543830572) (lf 882806693443436586) (lf 2751537157)) (node (lf 16040583343) (lf 11543593004) (lf 16040583343) (lf 16040583343)) (node (lf 102762974708232082422267924) (lf 1130494775062216712) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140753663525040) (lf 7010456379322219577356) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1543675923) (lf 7822194192156302082076) (lf 8781650082664010203198) (lf 1543675923)) (node (lf 4362575901) (lf 1116998268757950528) (lf 4362575901) (lf 4362575901)) (node (lf 136904298930389) (lf 1130522264061280282) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249018049) (lf 855765297221861396) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537319477261) (lf 1080949679992946716) (lf 33537319477261) (lf 33537319477261)) (node (lf 117111478853765) (lf 8265105227498765598796) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564942040) (lf 1130514569895690302) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309873) (lf 747680008495218710) (lf 3309873) (lf 3309873))) (node (node (lf 1035923583015338118) (lf 131948912394280) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162635) (lf 123159664394326) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807456308923179341512744) (lf 972852292208558088) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424613) (lf 792724797103849504) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548869) (lf 3482023) (lf 111063023042592) (lf 548869)) (node (lf 102266259734699) (lf 7527172396562072010796) (lf 102266259734699) (lf 102266259734699)) (node (lf 8707854107422429315212) (lf 131948912394330) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693613) (lf 882780298453483528) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 1026937272333533268) (lf 96762392526896) (lf 81000834017446539126980612)) (node (lf 132504104607889) (lf 963872580879171642) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470535) (lf 138001058463756) (lf 52232641470535) (lf 52232641470535)) (node (lf 958565) (lf 7453250294686092181516) (lf 958565) (lf 958565))) (node (node (lf 954848892909928580) (lf 864776896402423836) (lf 1071978764487688286) (lf 954848892909928580)) (node (lf 1441187619047702560) (lf 8412634141893413404744) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510321755) (lf 101166210834470) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 101165002522644) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 1026926274868150312) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 1035940071595622476) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604257418382426180) (lf 1130534361910591562) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227975) (lf 7453340372176197894166) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 3391869) (lf 107759119400992) (lf 1335443)) (node (lf 11611234445) (lf 112161729380396) (lf 11611234445) (lf 11611234445)) (node (lf 130856783569098) (lf 1117018059967381604) (lf 130856783569098) (lf 130856783569098)) (node (lf 13503521126143666798638) (lf 6124985642184786214924) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 647199) (lf 15033171979) (lf 909834889216999492) (lf 647199)) (node (lf 135252682408102) (lf 131953878499386) (lf 135252682408102) (lf 135252682408102)) (node (lf 1777753) (lf 1130514567077117972) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 7231979437793722482700) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5972959241) (lf 8265060165114212745244) (lf 5972959241) (lf 5972959241)) (node (lf 5570617411) (lf 1080973869248626760) (lf 5570617411) (lf 5570617411)) (node (lf 1826911) (lf 1130514568553513002) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 81370840432660) (lf 3522841) (lf 3522841))) (node (node (lf 6510092321) (lf 1117004865827602472) (lf 6510092321) (lf 6510092321)) (node (lf 57729796874249) (lf 1026937269984641108) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941351) (lf 5534689829625983565832) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 8191327228716233981974) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 112155286634503) (lf 828759099599880230) (lf 13221601413)) (node (lf 4228243495) (lf 1008900881645305900) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 137999850315814) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 6493929530858903093260) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 837755296490520604) (lf 130854232637520) (lf 3288473613)) (node (lf 94905178124558541550665754) (lf 7896161332227578953792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 137998776467478) (lf 8120901717) (lf 8120901717)) (node (lf 892989) (lf 828744804740546580) (lf 892989) (lf 892989))) (node (node (lf 86871888846994) (lf 1116978477548650524) (lf 86871888846994) (lf 86871888846994)) (node (lf 97926681079912863791333380) (lf 131954818023496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 138000521297968) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 101165136347158) (lf 3408169) (lf 3408169))) (node (node (lf 1876141) (lf 1026943867054456872) (lf 1876141) (lf 1876141)) (node (lf 99740291179273090748661770) (lf 1117009263874359380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273269289) (lf 7969669054559328321544) (lf 57731273269289) (lf 57731273269289)) (node (lf 3162463) (lf 828755800259641370) (lf 3162463) (lf 3162463)))) (node (node (node (lf 110510650499205) (lf 1080966172666970123) (lf 855777392386883626) (lf 110510650499205)) (node (lf 35737416605737) (lf 7379562422871689527354) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530437) (lf 1130507969201946632) (lf 119311307530437) (lf 119311307530437)) (node (lf 974947) (lf 693631313797922828) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 774704904928591900) (lf 8781560013969997512772) (lf 10134659219)) (node (lf 35738356244527) (lf 1008911876761583680) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008925627905638600) (lf 137999849668640) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1157561459784024256) (lf 972858889278324756) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 86322065875085) (lf 131951865233436) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 117661435084876) (lf 125907840311429) (lf 125907840311429)) (node (lf 140752589652184) (lf 138001460822078) (lf 140752589652184) (lf 140752589652184)) (node (lf 3195197) (lf 792716002487304214) (lf 3195197) (lf 3195197))) (node (node (lf 57727649128457) (lf 16107044904) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 1117010363385987158) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 7969741112153366380552) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359079) (lf 91266444738592) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3473779) (lf 12348882976) (lf 548875)) (node (lf 33538393350187) (lf 8265042159511796252716) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465223) (lf 16643981402) (lf 5436465223) (lf 5436465223)) (node (lf 16175177901) (lf 882780300735184904) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552868493) (lf 117656804606038) (lf 909823888732012592) (lf 112711552868493)) (node (lf 1080969475564880016) (lf 1035930175722438714) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610110882003) (lf 137998105182220) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147479) (lf 765688909446594572) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 864776897476165660) (lf 14429642899) (lf 14429642899)) (node (lf 141300197744825) (lf 112163608428616) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321749) (lf 137999849930790) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 7969849205141493235732) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 918844280247222312) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 13691076684) (lf 48933703852103) (lf 48933703852103)) (node (lf 129757741859012) (lf 138003205652568) (lf 129757741859012) (lf 129757741859012)) (node (lf 3457353) (lf 8781505945485701529622) (lf 3457353) (lf 3457353)))) (node (node (node (lf 872488965) (lf 3506557) (lf 130849266253856) (lf 872488965)) (node (lf 15906250925) (lf 8412670155297269645356) (lf 15906250925) (lf 15906250925)) (node (lf 62127843418129) (lf 136354743648356) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058031) (lf 7010429357724455305228) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433745) (lf 15301640203) (lf 107764488405060) (lf 1433745)) (node (lf 1581241) (lf 8486403099391829803072) (lf 1581241) (lf 1581241)) (node (lf 5973401685) (lf 1130488178931875862) (lf 5973401685) (lf 5973401685)) (node (lf 140754200477880) (lf 909804095509413900) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1269787) (lf 9150503880653881835548) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 123158724870216) (lf 15235326147) (lf 15235326147)) (node (lf 105784551419033653416149022) (lf 1130534359763107882) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326235) (lf 8781623037976501747732) (lf 3326235) (lf 3326235))) (node (node (lf 3422904355) (lf 1026937269984591912) (lf 3422904355) (lf 3422904355)) (node (lf 119310502109321) (lf 14227816532) (lf 119310502109321) (lf 119310502109321)) (node (lf 135255434215590) (lf 6493920521460625080328) (lf 135255434215590) (lf 135255434215590)) (node (lf 3391829) (lf 765696601867157530) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 327691) (lf 101166210400294) (lf 73735)) (node (lf 11879702695) (lf 1026915280154820652) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 16845283398) (lf 14430134467) (lf 14430134467)) (node (lf 13577312604388730732592) (lf 7453160222693544607756) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957257) (lf 1008892084880736284) (lf 1071978769453793374) (lf 5435957257)) (node (lf 137451705688234) (lf 8855392024062220468288) (lf 137451705688234) (lf 137451705688234)) (node (lf 8120901705) (lf 1130496975293464602) (lf 8120901705) (lf 8120901705)) (node (lf 2056429) (lf 8191029990041315360788) (lf 2056429) (lf 2056429))) (node (node (lf 1286173) (lf 1008892085552283676) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 8265096220299510841420) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332689952801) (lf 138002266783818) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 82468741054486) (lf 3195179) (lf 3195179))) (node (node (lf 1368103) (lf 1035953265466703912) (lf 1368103) (lf 1368103)) (node (lf 113263389532354) (lf 136353669906516) (lf 113263389532354) (lf 113263389532354)) (node (lf 66527500738633) (lf 747672307484590088) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408225) (lf 792718201510559770) (lf 3408225) (lf 3408225)))) (node (node (node (lf 109960357789828) (lf 12886007872) (lf 972870984980430890) (lf 109960357789828)) (node (lf 62125695639569) (lf 864793390150582330) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510599237781) (lf 1130522262853320712) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007699) (lf 101164465258508) (lf 1007699) (lf 1007699))) (node (node (lf 14161207443) (lf 7084387479601361141788) (lf 972888576092618822) (lf 14161207443)) (node (lf 1432179870104141854) (lf 8855464081656258527296) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1117015867454554312) (lf 16845832224) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3318163) (lf 828753600833699860) (lf 3318163) (lf 3318163))) (node (node (lf 120956816408724) (lf 954857684640038952) (lf 120956816408724) (lf 120956816408724)) (node (lf 8412634141899923931268) (lf 1080976068271882316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778806307) (lf 1130522266879852612) (lf 6778806307) (lf 6778806307)) (node (lf 3350935) (lf 8191147084731138834454) (lf 3350935) (lf 3350935))) (node (node (lf 1333122667527872520) (lf 8412553061706957799468) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 100344827939109294114947140) (lf 136353804124246) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133265261412394) (lf 792708308187611144) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3441003) (lf 972870983906312224) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 972881979022753824) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 109962706092076) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989323) (lf 15033253984) (lf 6375989323) (lf 6375989323)) (node (lf 1080994217999302828) (lf 909801896888844296) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 774704907479523460) (lf 14362402902) (lf 972874283515314224) (lf 774704907479523460)) (node (lf 12819308711) (lf 123157785346106) (lf 12819308711) (lf 12819308711)) (node (lf 135804250415255) (lf 1130488178797658132) (lf 135804250415255) (lf 135804250415255)) (node (lf 2040055) (lf 7453277316283856453644) (lf 2040055) (lf 2040055))) (node (node (lf 1543675913) (lf 7527172387765978988572) (lf 1543675913) (lf 1543675913)) (node (lf 1153027620231119024) (lf 954873079279550536) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241820701) (lf 1130525563401519142) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 7969876226739257507860) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 1080973869248479272) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 963886874530332756) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273252903) (lf 5460866824533992112136) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 882787997316579350) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 864776894657298439) (lf 118753162035232) (lf 4630618117)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 131956831289446) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1080995317645164718) (lf 666609716033650700) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695879) (lf 1106026) (lf 12348883014) (lf 1695879)) (node (lf 1531963) (lf 7896125303430559924288) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 1130500273559961622) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056315) (lf 8191264172823892541452) (lf 2056315) (lf 2056315))) (node (node (lf 85232590831888008332066826) (lf 954848890023739420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 9150611991234194735176) (lf 1613893) (lf 1613893)) (node (lf 123710025162959) (lf 1130507971886301232) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490077) (lf 6493947550754970746902) (lf 3490077) (lf 3490077))) (node (node (lf 1859747) (lf 14227767336) (lf 1859747) (lf 1859747)) (node (lf 118760746287240) (lf 9150593983432754987092) (lf 118760746287240) (lf 118760746287240)) (node (lf 66527500755045) (lf 7969660047360073564168) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539285) (lf 882790193923620890) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122439) (lf 94565113888775) (lf 999900283486847014) (lf 1122439)) (node (lf 12819226795) (lf 1035922479409578028) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076869) (lf 1130485978969063432) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153054011731837104) (lf 693631310576697356) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 9731940489) (lf 6862963500321660567580) (lf 972881979022901310) (lf 9731940489)) (node (lf 4362575931) (lf 9150548936441364922432) (lf 4362575931) (lf 4362575931)) (node (lf 123709622509769) (lf 1130511268944838682) (lf 123709622509769) (lf 123709622509769)) (node (lf 1941725) (lf 7969687075554907602964) (lf 1941725) (lf 1941725))) (node (node (lf 15944730714125) (lf 9150611967044938924060) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 8855392030659290234956) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738332016672) (lf 16845832296) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440941) (lf 1071939182068498454) (lf 3440941) (lf 3440941))) (node (node (lf 10847144907794660253702) (lf 126450951569448) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13826089154) (lf 1080981565830021206) (lf 13826089154) (lf 13826089154)) (node (lf 66528037642281) (lf 882780298318970888) (lf 66528037642281) (lf 66528037642281)) (node (lf 3514795) (lf 101165405372442) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221195) (lf 954873077803057163) (lf 972878686393663536) (lf 221195)) (node (lf 91882494649641645491191824) (lf 900822186095870010) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 990910679573217428) (lf 1130484879725854732) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056439) (lf 76971182915596) (lf 2056439) (lf 2056439))) (node (node (lf 5704491029) (lf 837755298638151708) (lf 118754235842630) (lf 5704491029)) (node (lf 12953575599) (lf 1080969471202246720) (lf 12953575599) (lf 12953575599)) (node (lf 52232909840411) (lf 7852392480) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 7010555462912068419604) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 11543085096) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 1008918473831350348) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789603) (lf 16844980294) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 101165136658454) (lf 3506497) (lf 3506497))) (node (node (lf 90067113590792198824411146) (lf 7527136367765052981292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 1117015860944044122) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194667) (lf 101164197216264) (lf 7584194667) (lf 7584194667)) (node (lf 3211631) (lf 96762392346656) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 104465953177632) (lf 90117)) (node (lf 102815948431523) (lf 864785693569187884) (lf 102815948431523) (lf 102815948431523)) (node (lf 990904631520952460) (lf 126450951569498) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194637) (lf 855758700689211400) (lf 7584194637) (lf 7584194637))) (node (node (lf 42334217805837) (lf 13422362635) (lf 8191210149419573297200) (lf 42334217805837)) (node (lf 106114751766673) (lf 8265096210403906191418) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 765688910721662988) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 828755799320117260) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670533) (lf 7379562406379015110684) (lf 1071975465952673872) (lf 117108525670533)) (node (lf 1581121) (lf 136352327729216) (lf 1581121) (lf 1581121)) (node (lf 104576584816600607743361050) (lf 138004682096672) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 7969786154746709934100) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 954868679756480552) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 8855464088253328293964) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280644) (lf 138002265931850) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227973) (lf 101165136936982) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 3187075) (lf 107757508788256) (lf 1204359)) (node (lf 11068532865974057410572) (lf 918828889097732140) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14966972619) (lf 9150621013826612281444) (lf 14966972619) (lf 14966972619)) (node (lf 62129856897071) (lf 5534689831825006821388) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 253969) (lf 1106010) (lf 972881985465417790) (lf 253969)) (node (lf 12819161239) (lf 126456320278586) (lf 12819161239) (lf 12819161239)) (node (lf 1108004270019068054) (lf 1130500273425743892) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 66528440295513) (lf 972878683977744396) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214764553) (lf 109961632350236) (lf 2214764553) (lf 2214764553)) (node (lf 4765294659) (lf 9150548940839411433544) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 1130507971483648042) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 909808493958610964) (lf 3326231) (lf 3326231))) (node (node (lf 53328528777233) (lf 1008918473160097832) (lf 53328528777233) (lf 53328528777233)) (node (lf 57729259970569) (lf 9150548947436481200212) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029808136231) (lf 630578719320277000) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 972859988790345750) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 10469212167) (lf 1071978764487606304) (lf 13221568645)) (node (lf 3154468903) (lf 1008900880974168108) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 136355548954736) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 5682272791614206427148) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187857) (lf 16644104312) (lf 118759604551760) (lf 1187857)) (node (lf 34638576115739) (lf 8855355995265201438784) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510288981) (lf 1130514567211335702) (lf 6510288981) (lf 6510288981)) (node (lf 1007725) (lf 675621310113693716) (lf 1007725) (lf 1007725))) (node (node (lf 102814874558611) (lf 117658213859356) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042054213) (lf 1117002666804592712) (lf 55531042054213) (lf 55531042054213)) (node (lf 123160269275294) (lf 138000521101360) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227943) (lf 693636812966674454) (lf 3227943) (lf 3227943))) (node (node (lf 15369347235) (lf 123151745499176) (lf 15369347235) (lf 15369347235)) (node (lf 58829979639883) (lf 125358553464916) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243881) (lf 828744803935240200) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473755) (lf 84669374922778) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2751602697) (lf 11543085067) (lf 972878685991010346) (lf 2751602697)) (node (lf 8781505959783715651750) (lf 9150666019036560490540) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726246480931749908) (lf 1130496974085505032) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958563) (lf 7231817308207136849932) (lf 958563) (lf 958563))) (node (node (lf 1812111379) (lf 774704903854850076) (lf 107757508804676) (lf 1812111379)) (node (lf 4094009373) (lf 12885639232) (lf 4094009373) (lf 4094009373)) (node (lf 136903762026697) (lf 1130525562596212762) (lf 136903762026697) (lf 136903762026697)) (node (lf 17248952545) (lf 81368558338068) (lf 17248952545) (lf 17248952545))) (node (node (lf 51129505521677) (lf 1116978477548781596) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907571875973) (lf 8412679180088710447180) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709958095064) (lf 138001460625470) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326257) (lf 828759098526138390) (lf 3326257) (lf 3326257))) (node (node (lf 26940786663433) (lf 136347495776296) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 125358687682646) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030211084331) (lf 74773770272776) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457381) (lf 101166210138144) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286727) (lf 3539313) (lf 12348686368) (lf 286727)) (node (lf 102266125508770) (lf 7822320301741961707564) (lf 102266125508770) (lf 102266125508770)) (node (lf 1062970472097415308) (lf 136347495776346) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7315497005) (lf 7453367386077380771848) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017453136398098442) (lf 1117009264881107028) (lf 972874282441424944) (lf 81000834017453136398098442)) (node (lf 864788446912544912) (lf 9150548933142830039098) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65427317907527) (lf 1130507969470382092) (lf 65427317907527) (lf 65427317907527)) (node (lf 958549) (lf 765688907835981836) (lf 958549) (lf 958549))) (node (node (lf 1237015) (lf 8265006121918684200988) (lf 1237015) (lf 1237015)) (node (lf 1441187619047604256) (lf 8486421118188385828936) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241869909) (lf 138001058676774) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 972878684514615316) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 1080969471201902632) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 126457528238156) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134604257418583777348) (lf 138003608223824) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3260743) (lf 7969849206241004863510) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 3416479) (lf 111055641034784) (lf 1597587)) (node (lf 15906218155) (lf 7896161321232462676012) (lf 15906218155) (lf 15906218155)) (node (lf 53331750395977) (lf 15301689444) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143398363182) (lf 6272559594774731063308) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 81605370723245044590002182) (lf 1080989263955099748) (lf 107764488208452) (lf 81605370723245044590002182)) (node (lf 135252682408086) (lf 136351925076026) (lf 135252682408086) (lf 135252682408086)) (node (lf 53332287348821) (lf 137998642053140) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988130267224) (lf 855760899712466956) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1261056276323024916) (lf 8412634117704157593628) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 6644359235) (lf 1117002666804461640) (lf 6644359235) (lf 6644359235)) (node (lf 53332690034775) (lf 138000118448170) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 1071938082557263892) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919820304) (lf 13690830888) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57730333745161) (lf 116555346821204) (lf 57730333745161) (lf 57730333745161)) (node (lf 135255904018658) (lf 5682263782215928414216) (lf 135255904018658) (lf 135255904018658)) (node (lf 3293521) (lf 972859989864153110) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1220741) (lf 126450682626059) (lf 8781442903887011250214) (lf 1220741)) (node (lf 7449468967) (lf 8855446056262632734764) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 138000118751274) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510992464) (lf 828744804203675660) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 864776894657396764) (lf 118759604682840) (lf 5435957261)) (node (lf 94905178124558541550600218) (lf 954868680159297600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769417) (lf 1130534358420930582) (lf 66526963769417) (lf 66526963769417)) (node (lf 761917) (lf 7010438369321756573716) (lf 761917) (lf 761917))) (node (node (lf 102265185861787) (lf 10469720092) (lf 102265185861787) (lf 102265185861787)) (node (lf 97926681115941660810297348) (lf 136352864600136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690051153) (lf 1130534360165761072) (lf 53332690051153) (lf 53332690051153)) (node (lf 3457321) (lf 855766396733489174) (lf 3457321) (lf 3457321))) (node (node (lf 15369347205) (lf 1080987063388209192) (lf 15369347205) (lf 15369347205)) (node (lf 99740291233317385855918090) (lf 14227947604) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642341) (lf 675614717875765256) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277151) (lf 765696604417376282) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79174032212100) (lf 12482723851) (lf 909820588183830570) (lf 79174032212100)) (node (lf 62125695672361) (lf 7822284280641524072506) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530389) (lf 137997836664840) (lf 119311307530389) (lf 119311307530389)) (node (lf 974931) (lf 7969687071156861091852) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 8855211860285916020764) (lf 107759119499332) (lf 10403094675)) (node (lf 35738356244511) (lf 8855446067257749012544) (lf 35738356244511) (lf 35738356244511)) (node (lf 1117015867454570708) (lf 138000118136864) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3187075) (lf 81370840039444) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 136349911810076) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377182341) (lf 1008918473160212556) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 1130534361105285182) (lf 1859683) (lf 1859683)) (node (lf 3309885) (lf 7453277321781414592534) (lf 3309885) (lf 3309885))) (node (node (lf 1333122667527872550) (lf 16643981352) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 51132727140365) (lf 14362165334) (lf 51132727140365) (lf 51132727140365)) (node (lf 58830516477995) (lf 6494019600652427411464) (lf 58830516477995) (lf 58830516477995)) (node (lf 3228009) (lf 1071947978161569824) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 130854232637472) (lf 286739)) (node (lf 26941055131661) (lf 8412616112101741101100) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 9150612004428334268512) (lf 6376005711) (lf 6376005711)) (node (lf 15906676941) (lf 74772159971336) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093893) (lf 1008923970718318603) (lf 972874282441506864) (lf 112710479093893)) (node (lf 1080969475564863632) (lf 102261695660090) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311441748119) (lf 1130525561656688652) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 828759097855049740) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429708439) (lf 8855301932278463594524) (lf 14429708439) (lf 14429708439)) (node (lf 141300197744817) (lf 7896161336625625464904) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321741) (lf 1130514568285077542) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 855765300040679444) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 954873077803057192) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 9150666036628746534988) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 138003608305758) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 7453367393773962166294) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 111056043720736) (lf 1409359877)) (node (lf 130304007577741) (lf 954857686116761644) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192777) (lf 1080990361923174502) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957436235982) (lf 7231790286609372577804) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695889) (lf 15436144742) (lf 1071964475802632260) (lf 1695889)) (node (lf 2039993) (lf 9150485886046581620800) (lf 2039993) (lf 2039993)) (node (lf 53332287348809) (lf 137998775877654) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315055288) (lf 76971183226892) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 50031738724379) (lf 112160655638556) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 8486529204579442917448) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393756454942) (lf 101166881873968) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375389) (lf 999880488116797460) (lf 3375389) (lf 3375389))) (node (node (lf 6644129827) (lf 1035944469373550632) (lf 6644129827) (lf 6644129827)) (node (lf 14497161412) (lf 8412724220483030745172) (lf 14497161412) (lf 14497161412)) (node (lf 135255904018598) (lf 828743704423596040) (lf 135255904018598) (lf 135255904018598)) (node (lf 3424597) (lf 792718200034033690) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 900814492534374444) (lf 909828290939273254) (lf 188423)) (node (lf 12819243183) (lf 8855464070661142249516) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 138002266234954) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 675616915288408076) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3288604689) (lf 1080949679992406044) (lf 130854232637544) (lf 3288604689)) (node (lf 137451705688218) (lf 9150539929242110165056) (lf 137451705688218) (lf 137451705688218)) (node (lf 123709622509781) (lf 1130500273828397082) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056413) (lf 675621314945531924) (lf 2056413) (lf 2056413))) (node (node (lf 18143888236565) (lf 8855446047466539712540) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 8412670172889455689804) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 16845832272) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 972859988789952534) (lf 3244331) (lf 3244331))) (node (node (lf 10846892702916925472774) (lf 1080989262411497512) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 113263389532354) (lf 1008923970718351446) (lf 113263389532354) (lf 113263389532354)) (node (lf 66527500738601) (lf 765686706262507528) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440993) (lf 7969786158045244817434) (lf 3440993) (lf 3440993)))) (node (node (node (lf 109960827576454) (lf 12885426187) (lf 855785096081817648) (lf 109960827576454)) (node (lf 62126769446929) (lf 8855301948771138011194) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307415701) (lf 1130525561388253192) (lf 119311307415701) (lf 119311307415701)) (node (lf 811091) (lf 855760899175350284) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 7379535384781250838556) (lf 1071967769371164742) (lf 14161240211)) (node (lf 1432179320012783646) (lf 125357211287616) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 52233044189211) (lf 138001460477984) (lf 52233044189211) (lf 52233044189211)) (node (lf 3350935) (lf 7969741118750436147220) (lf 3350935) (lf 3350935))) (node (node (lf 120956816408716) (lf 963864884028997672) (lf 120956816408716) (lf 120956816408716)) (node (lf 8412670170696942895236) (lf 1117004865827717196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181492323) (lf 1130525565414785092) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 792716004769005590) (lf 3408193) (lf 3408193))) (node (node (lf 1400875) (lf 9150422824656682041388) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 1035951066443415642) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 109412288167125515646877738) (lf 855785093397463048) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457387) (lf 101166881308704) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 999903577189629984) (lf 1106053)) (node (lf 11068532865974057410602) (lf 7822338316140471222316) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7449731147) (lf 9150666047623862812768) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 972852292208951304) (lf 1957999) (lf 1957999))) (node (node (lf 918820095555379332) (lf 14362001419) (lf 8781623053369664536624) (lf 918820095555379332)) (node (lf 12819308695) (lf 9150611983537613340730) (lf 12819308695) (lf 12819308695)) (node (lf 122609976631447) (lf 137998641659924) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781975) (lf 8781442889593360089100) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972877333) (lf 7822320292945868685340) (lf 5972877333) (lf 5972877333)) (node (lf 140750441922744) (lf 9150539933640156676168) (lf 140750441922744) (lf 140750441922744)) (node (lf 6241755165) (lf 137999850209318) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 909808493555925012) (lf 3211543) (lf 3211543))) (node (node (lf 999903581552459926) (lf 1117002666804314152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259986953) (lf 8265105231896812109908) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029808365639) (lf 5682227753418909384712) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375437) (lf 82468741365782) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630683653) (lf 900805696441352220) (lf 6979977248) (lf 4630683653)) (node (lf 3288719403) (lf 8265105209906579554348) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298487312) (lf 136354877866086) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131407076245678) (lf 7969660049559096819724) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 868363) (lf 130854232637510) (lf 1433759)) (node (lf 34638710399019) (lf 918839883140268096) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973401673) (lf 138001058545686) (lf 5973401673) (lf 5973401673)) (node (lf 1007723) (lf 909804097522712588) (lf 1007723) (lf 1007723))) (node (node (lf 85232590957989897477251082) (lf 8855392004271011168284) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 42336097181763) (lf 125357748158536) (lf 42336097181763) (lf 42336097181763)) (node (lf 123710025162911) (lf 1130511270421233712) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522845) (lf 828747003898052630) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 117653784674344) (lf 11476983971) (lf 11476983971)) (node (lf 14497161352) (lf 123159530176596) (lf 14497161352) (lf 14497161352)) (node (lf 57731273498697) (lf 666607518621007880) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424599) (lf 909811792090497050) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 94565113888779) (lf 101166210678822) (lf 1237127)) (node (lf 16040452267) (lf 126455380754476) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 1130488177992351752) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990128) (lf 6272586616372495335436) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879456909) (lf 7084324429206577840156) (lf 999903577189777470) (lf 11879456909)) (node (lf 4094124077) (lf 117660629778496) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930391) (lf 137999044624410) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754267504860) (lf 747678904554356756) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 33537051025421) (lf 125354795368476) (lf 33537051025421) (lf 33537051025421)) (node (lf 125907840344261) (lf 9150539935839179931724) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944727638820388896) (lf 138004682702958) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3457325) (lf 6494001593950499291158) (lf 3457325) (lf 3457325))) (node (node (lf 10847144907794593103878) (lf 1080990361923141672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 14362034262) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 74771488571400) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539297) (lf 909811792090808346) (lf 3539297) (lf 3539297)))) (node (node (node (lf 352267) (lf 1026930675263766600) (lf 101166881767472) (lf 352267)) (node (lf 91882494649641645491159056) (lf 900822187169611834) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 972894631594852500) (lf 1130488178260787212) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023651) (lf 972854491231813644) (lf 2023651) (lf 2023651))) (node (node (lf 10537312403) (lf 837755299711893532) (lf 130849266532422) (lf 10537312403)) (node (lf 12953575583) (lf 1116998268758081600) (lf 12953575583) (lf 12953575583)) (node (lf 50033349713947) (lf 16844980256) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 7231916391796985692180) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 102260621656104) (lf 2214846491) (lf 2214846491)) (node (lf 56630687883331) (lf 8855446073854818779212) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007363) (lf 138003205521478) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 909828289865531414) (lf 3522881) (lf 3522881))) (node (node (lf 90068884478223274941366282) (lf 7822284272944942678060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 15033172058) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742821) (lf 972878683709308936) (lf 7315742821) (lf 7315742821)) (node (lf 3244399) (lf 972874282441244704) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 107764488110112) (lf 155653)) (node (lf 837765199746654370) (lf 9150449846254446313516) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1062962225558880396) (lf 1080990361923141722) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194605) (lf 855758701360300040) (lf 7584194605) (lf 7584194605))) (node (node (lf 80999653353768227677749252) (lf 13691314252) (lf 7969876242132420296752) (lf 80999653353768227677749252)) (node (lf 132504104607917) (lf 954865382698156090) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775720983) (lf 1130496974353940492) (lf 52232775720983) (lf 52232775720983)) (node (lf 137455464104146) (lf 7231889365801174908940) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 14295474325) (lf 7527136358968959959068) (lf 999917871512141912) (lf 14295474325)) (node (lf 35738356162593) (lf 918844281186779208) (lf 35738356162593) (lf 35738356162593)) (node (lf 104576584825607806998102042) (lf 1130496976098770982) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195149) (lf 792714905257377812) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 963875879145439272) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 9150611993433217990732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604257418583777378) (lf 1130525565817438282) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3162439) (lf 1071957876451164182) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 3219847) (lf 972885277557686304) (lf 1335431)) (node (lf 11879686315) (lf 8855355984270085161004) (lf 11879686315) (lf 11879686315)) (node (lf 16040714443) (lf 126459138850916) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833839) (lf 5682263784414951669772) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 253959) (lf 737291) (lf 104465953521726) (lf 253959)) (node (lf 16577257623) (lf 12483117114) (lf 16577257623) (lf 16577257623)) (node (lf 1108007568621101206) (lf 1130507970007253012) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 13872496543863466164312) (lf 101164465848332) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972959253) (lf 7822338307344378200092) (lf 5972959253) (lf 5972959253)) (node (lf 5033730115) (lf 117661166649416) (lf 5033730115) (lf 5033730115)) (node (lf 14832803997) (lf 1130511270018580522) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 7969903248337021779988) (lf 3424537) (lf 3424537))) (node (node (lf 53330676293661) (lf 1026932871938015272) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333810761) (lf 117661971955796) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214782563847118798886) (lf 7453115184498247565320) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 82470352060438) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 10469212171) (lf 130849266532384) (lf 10000375941)) (node (lf 4228243499) (lf 94565114265644) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 137999045009434) (lf 6107603027) (lf 6107603027)) (node (lf 62129856716849) (lf 675616912067182604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140957193) (lf 16643981323) (lf 122058139484240) (lf 1140957193)) (node (lf 34638576050203) (lf 9150503900445091135552) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 137998776270870) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007709) (lf 6124994653782087483412) (lf 1007709) (lf 1007709))) (node (node (lf 102815008776339) (lf 1008892084881145884) (lf 102815008776339) (lf 102815008776339)) (node (lf 55531042086981) (lf 13422641224) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926440472734) (lf 1130525564072607792) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260711) (lf 747680004065984534) (lf 3260711) (lf 3260711))) (node (node (lf 1876131) (lf 7114276904) (lf 1876131) (lf 1876131)) (node (lf 58829979607107) (lf 126458065109076) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500755017) (lf 675614715594063880) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490139) (lf 1071941381091754010) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4899282953) (lf 102263641817146) (lf 101166479114282) (lf 4899282953)) (node (lf 1450033) (lf 131952938975276) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 1130500272620437512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958547) (lf 693631313126834188) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 8264916049926136627228) (lf 972885277557702724) (lf 1812127763)) (node (lf 11658630518499585654812) (lf 8412724209487914467392) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 136904298930377) (lf 137999044902938) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248952513) (lf 909808493555613716) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736280084) (lf 10469851164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377247941) (lf 8855401037858544992332) (lf 125908377247941) (lf 125908377247941)) (node (lf 140752589668572) (lf 1130522266477199422) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359035) (lf 7010555464011580047382) (lf 3359035) (lf 3359035))) (node (node (lf 57727649128487) (lf 868392) (lf 57727649128487) (lf 57727649128487)) (node (lf 42336231399437) (lf 1035945569153761366) (lf 42336231399437) (lf 42336231399437)) (node (lf 59930564976683) (lf 1071931485487104008) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506533) (lf 91264163037216) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 155659) (lf 3359091) (lf 118759604551712) (lf 155659)) (node (lf 102266259726498) (lf 7896107278036934131756) (lf 102266259726498) (lf 102266259726498)) (node (lf 1695823) (lf 868442) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 882780299124572168) (lf 16175177957) (lf 16175177957))) (node (node (lf 95118293082253) (lf 14228185172) (lf 96764003139632) (lf 95118293082253)) (node (lf 1080969475564880044) (lf 117660227125306) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232641372183) (lf 137998105100300) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 7969759128750899150860) (lf 2023543) (lf 2023543))) (node (node (lf 10256777031044682629126) (lf 8412580074508629049372) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1441187618913386528) (lf 918844282260521032) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241869901) (lf 1130507971215212582) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 7231979442191768993812) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 1116998268757737512) (lf 6375858207) (lf 6375858207)) (node (lf 57729259987013) (lf 1080976068272013388) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369789637) (lf 16845176912) (lf 15369789637) (lf 15369789637)) (node (lf 3293511) (lf 8191210135125922136086) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 3441021) (lf 5369282592) (lf 1597603)) (node (lf 130303739125901) (lf 954857685043019820) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 9150666049822886068324) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503516619794991923246) (lf 6493920523659648335884) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 1117018060974129252) (lf 972885284000301124) (lf 1187975)) (node (lf 135252279607446) (lf 7822320312737077985344) (lf 135252279607446) (lf 135252279607446)) (node (lf 48934106603593) (lf 1130525562193559572) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956054201) (lf 7453340366678639755276) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1261056276323024904) (lf 918820093004709916) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 13624713411) (lf 13422510152) (lf 13624713411) (lf 13624713411)) (node (lf 53332690034767) (lf 1130525563669954602) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 8191327227616722354196) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 963886874261880872) (lf 1335331) (lf 1335331)) (node (lf 99135754527527676485877768) (lf 1080980466318393428) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1108016365720846502) (lf 666607513789169672) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 8781623039076013375510) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 327687) (lf 855785095410728998) (lf 13221666949)) (node (lf 7449600047) (lf 9150593961442522431532) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 138000521404464) (lf 14295916739) (lf 14295916739)) (node (lf 13577312605488510992432) (lf 7010438364923710062604) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731785) (lf 918820090991149084) (lf 1071975470918910040) (lf 2214731785)) (node (lf 94905178115550791936065562) (lf 8265096213702441074752) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288969) (lf 137999044313114) (lf 6510288969) (lf 6510288969)) (node (lf 14020074998952721350716) (lf 675621313334919188) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 102265051635858) (lf 8412724189696705167388) (lf 102265051635858) (lf 102265051635858)) (node (lf 112713432342723) (lf 7896161338824648720460) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690018385) (lf 138001461477438) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522857) (lf 82468069965846) (lf 3522857) (lf 3522857))) (node (node (lf 1876101) (lf 1117015860944044072) (lf 1876101) (lf 1876101)) (node (lf 99740291233317385788735498) (lf 9150666041026793046100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454227529) (lf 693629111553441800) (lf 62129454227529) (lf 62129454227529)) (node (lf 3318163) (lf 8191120065332397817882) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900799099506311300) (lf 900825483422728203) (lf 972870983906541610) (lf 900799099506311300)) (node (lf 62126769446957) (lf 864793389076840506) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 1130514566271811592) (lf 117112149942421) (lf 117112149942421)) (node (lf 974899) (lf 765688905285763084) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 9150359765465805717532) (lf 972885278631592004) (lf 14161191059)) (node (lf 11732417495893935505438) (lf 123158187999296) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1117012018962530504) (lf 138000520839200) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195139) (lf 1071938082556870676) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 837764092583575592) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670172896167502018) (lf 1026932871938129996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040483) (lf 138001863196740) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 792716003158392854) (lf 3277119) (lf 3277119))) (node (node (lf 1333122667058085896) (lf 7084387488397454164012) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 59928820162573) (lf 9150666042126304673878) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288176133265261609034) (lf 828759097586614280) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359083) (lf 792726996127137824) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 909831583300042784) (lf 548883)) (node (lf 33538124898317) (lf 900814490588217388) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449747535) (lf 125359358771296) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 972852292208869384) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835717) (lf 1026938371845161046) (lf 96764003221552) (lf 112711552835717)) (node (lf 1515669) (lf 1080966172667232314) (lf 1515669) (lf 1515669)) (node (lf 135804653084887) (lf 1130534357749841932) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130791) (lf 7010555458514021908492) (lf 16712130791) (lf 16712130791))) (node (node (lf 963857191810515078) (lf 9150449837458353291292) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 141300197695665) (lf 8265096218100487585864) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321693) (lf 137999850012710) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 7453367392674450538516) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 1026930672914726952) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 131955086458956) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029942616135) (lf 1130534363252768862) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 882787995705966614) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 972888576092618784) (lf 4630585349)) (node (lf 15906218125) (lf 8855392013067104190508) (lf 15906218125) (lf 15906218125)) (node (lf 101553901350691461298487368) (lf 15435907174) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 131957436235950) (lf 666609715362562060) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302663) (lf 15435874315) (lf 12348686406) (lf 1302663)) (node (lf 16711688377) (lf 109964048269376) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769431) (lf 1130494776001740822) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708208312) (lf 76972793839628) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 50031738740763) (lf 954848888949997596) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 1026930673317609544) (lf 15235375299) (lf 15235375299)) (node (lf 12913153249393488019486) (lf 101166881923120) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3391773) (lf 1071938082557460500) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 116555346772008) (lf 1368227) (lf 1368227)) (node (lf 118760746287240) (lf 8486511196778003169364) (lf 118760746287240) (lf 118760746287240)) (node (lf 1108016365720846502) (lf 666607516339306504) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473749) (lf 101165404782618) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 900814488306286603) (lf 101166210482214) (lf 319495)) (node (lf 16040468655) (lf 9150611975841031946284) (lf 16040468655) (lf 16040468655)) (node (lf 963886882651390098) (lf 1130480481410842632) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 141303419363505) (lf 7969669056758351577100) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5436088337) (lf 1116978477548240924) (lf 104458973921342) (lf 5436088337)) (node (lf 1126004372998013082) (lf 116561118134336) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 119311441764553) (lf 138001058578458) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105581) (lf 7010456383720266088468) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236557) (lf 123155772080156) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 8486457149184428113996) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517712) (lf 138003206307928) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309867) (lf 999881586956828694) (lf 3309867) (lf 3309867))) (node (node (lf 88859811084653856798556166) (lf 1117018059967332392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13826097355) (lf 1026938369496268886) (lf 13826097355) (lf 13826097355)) (node (lf 57731139051561) (lf 792708304429383688) (lf 57731139051561) (lf 57731139051561)) (node (lf 3473761) (lf 8191147086930162090010) (lf 3473761) (lf 3473761)))) (node (node (node (lf 109960827576452) (lf 918844280247222283) (lf 882806693846089776) (lf 109960827576452)) (node (lf 91880723694654925561987088) (lf 9150449853951027707962) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330671253) (lf 137997836943368) (lf 121510330671253) (lf 121510330671253)) (node (lf 679987) (lf 76970511826956) (lf 679987) (lf 679987))) (node (node (lf 945840594210685075) (lf 7527109337371195686940) (lf 118753162035270) (lf 945840594210685075)) (node (lf 12953575611) (lf 1035933474525855808) (lf 12953575611) (lf 12953575611)) (node (lf 51133398212635) (lf 16844898336) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 747678908983590932) (lf 3449251) (lf 3449251))) (node (node (lf 990878240020267148) (lf 1026915279751708712) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 13690945612) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 1130534361507938372) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 8781442895090918227990) (lf 3440961) (lf 3440961))) (node (node (lf 58827831877675) (lf 102266124582956) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114947084) (lf 123152416637018) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176132714901618730) (lf 101164197134344) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3506539) (lf 96761721258016) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 104460584468512) (lf 1204357)) (node (lf 11068532859376786292748) (lf 918828888023990316) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989319) (lf 131956428636256) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 74773770665992) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 918828891648401540) (lf 126452897726554) (lf 999895881279586352) (lf 918828891648401540)) (node (lf 16577454265) (lf 125356808634426) (lf 16577454265) (lf 16577454265)) (node (lf 1108007568621101266) (lf 1130494775867523092) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2023655) (lf 882806691430170636) (lf 2023655) (lf 2023655))) (node (node (lf 2214780937) (lf 900805693421453340) (lf 2214780937) (lf 2214780937)) (node (lf 140750441922736) (lf 116561655005256) (lf 140750441922736) (lf 140750441922736)) (node (lf 15101305045) (lf 1130534359494672422) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 81369229738004) (lf 3227927) (lf 3227927))) (node (node (lf 53328528793629) (lf 13422362664) (lf 53328528793629) (lf 53328528793629)) (node (lf 57729796874309) (lf 8412679184486756958292) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808365607) (lf 630578716770140168) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391821) (lf 82470351978518) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9463472261) (lf 963856091224653852) (lf 130849266335776) (lf 9463472261)) (node (lf 3288719399) (lf 8855401020266358947884) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298454544) (lf 1117024657037197418) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 8191020978444014092300) (lf 1974385) (lf 1974385))) (node (node (lf 1695903) (lf 1117024658043895920) (lf 111063023091786) (lf 1695903)) (node (lf 34638710399003) (lf 8265060184905422045248) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120901719) (lf 1130507970141470742) (lf 8120901719) (lf 8120901719)) (node (lf 1007707) (lf 8781559983183671934988) (lf 1007707) (lf 1007707))) (node (node (lf 85232590957989897410068490) (lf 9150539909450900865052) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 8855473093253559795784) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160269340878) (lf 138000521019440) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178785) (lf 7010456384819777716246) (lf 3178785) (lf 3178785))) (node (node (lf 15235080355) (lf 1080981565829988392) (lf 15235080355) (lf 15235080355)) (node (lf 118760746287240) (lf 1026937270387376212) (lf 118760746287240) (lf 118760746287240)) (node (lf 57731273498665) (lf 675614713043927048) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359067) (lf 84667764310042) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 1080958476085461003) (lf 1071957877524906022) (lf 1368199)) (node (lf 12819226791) (lf 1080958476085968940) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 74774642688008) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837104) (lf 6493947545257412608012) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11879456905) (lf 7379472334386467536924) (lf 104460584615998) (lf 11879456905)) (node (lf 4094124061) (lf 1008911876090445888) (lf 4094124061) (lf 4094124061)) (node (lf 136903762043081) (lf 1130514567479771162) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249018097) (lf 792714901499150356) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129237069837) (lf 1035913683316555804) (lf 51129237069837) (lf 51129237069837)) (node (lf 112713432342661) (lf 116561923440716) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025212121) (lf 1130511271360757822) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522861) (lf 828753600967917590) (lf 3522861) (lf 3522861))) (node (node (lf 15503515811) (lf 1117019159478976552) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 8855446079352376918102) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 909801896485847048) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375461) (lf 84667764621338) (lf 3375461) (lf 3375461)))) (node (node (node (lf 614411) (lf 1026930672914726923) (lf 1071957878195994672) (lf 614411)) (node (lf 106114751783085) (lf 9150485882748046737466) (lf 106114751783085) (lf 106114751783085)) (node (lf 990909030104334484) (lf 76974068596748) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023635) (lf 76972793528332) (lf 2023635) (lf 2023635))) (node (node (lf 117108525670547) (lf 8855274910680699322396) (lf 972888577166475338) (lf 117108525670547)) (node (lf 12819325103) (lf 12885770304) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357961290) (lf 118755108257824) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 792714902975676436) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 1116994970222805032) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 9150593979034708475980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007331) (lf 138003608223814) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 101165136740374) (lf 3547567) (lf 3547567))) (node (node (lf 90068884532267570048622602) (lf 8265006130714777223212) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871693) (lf 1080989262411497562) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742797) (lf 999900281473581064) (lf 7315742797) (lf 7315742797)) (node (lf 3285391) (lf 999895880608120864) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 12348604448) (lf 286725)) (node (lf 95669055742114) (lf 105564659515436) (lf 95669055742114) (lf 95669055742114)) (node (lf 1062970472097464460) (lf 15435874394) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315693645) (lf 855758702970912776) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 13690830859) (lf 909823886718713904) (lf 81000833945388945089052676)) (node (lf 132503030833297) (lf 116560715481146) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 1130500272888872972) (lf 48934106488855) (lf 48934106488855)) (node (lf 991349) (lf 765688907164893196) (lf 991349) (lf 991349))) (node (node (lf 14295408773) (lf 7822284264148849655836) (lf 1071975465952804952) (lf 14295408773)) (node (lf 1441187619047702576) (lf 8265060189303468556360) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810525) (lf 1130500274633703462) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 8781442893991406600212) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 1008911876090232872) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 125358016593996) (lf 1646665) (lf 1646665)) (node (lf 13134604255219359170628) (lf 138002266128458) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3211591) (lf 855766397270605846) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 3375485) (lf 999906875724562464) (lf 1597575)) (node (lf 97318390292621) (lf 9150503889449974857772) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1080989262411546724) (lf 16040845519) (lf 16040845519)) (node (lf 110620845065368920025317422) (lf 666609712812425228) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385055) (lf 15033491552) (lf 107764488126532) (lf 385055)) (node (lf 104465954029718) (lf 9150666026733141884986) (lf 104465954029718) (lf 104465954029718)) (node (lf 1108007568553951382) (lf 137998641971220) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693419988264583272) (lf 1071957875780075532) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5972860937) (lf 918820091930968092) (lf 5972860937) (lf 5972860937)) (node (lf 5033746499) (lf 1008916274136957000) (lf 5033746499) (lf 5033746499)) (node (lf 14832738461) (lf 138000118366250) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 972858889278717972) (lf 3490073) (lf 3490073))) (node (node (lf 4362346513) (lf 1080976068271767592) (lf 4362346513) (lf 4362346513)) (node (lf 48933703852041) (lf 1008922871206723668) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526567) (lf 630578719991365640) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 1071939182068891670) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155205) (lf 102258474024971) (lf 828755801064947750) (lf 1155205)) (node (lf 7449468971) (lf 11543461932) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 16845283360) (lf 5704933443) (lf 5704933443)) (node (lf 62129722695761) (lf 6272568601973985820684) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214731789) (lf 774704900767809564) (lf 12348883024) (lf 2214731789)) (node (lf 32439015923739) (lf 112163071557696) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 1130525562327777302) (lf 5973385289) (lf 5973385289)) (node (lf 893021) (lf 6493929535256949604372) (lf 893021) (lf 893021))) (node (node (lf 837756402579759250) (lf 1080949679992815644) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 97926090784102505085681668) (lf 9150666034429723279432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122609909481630) (lf 96765278486576) (lf 122609909481630) (lf 122609909481630)) (node (lf 3309863) (lf 792716001010778134) (lf 3309863) (lf 3309863))) (node (node (lf 1417349) (lf 737320) (lf 1417349) (lf 1417349)) (node (lf 99739700883462732043010058) (lf 1080980466318524500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500754985) (lf 675614716265152520) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539291) (lf 828753601236353050) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605864921497911300) (lf 1008908577555300359) (lf 1071957877793341482) (lf 79791760605864921497911300)) (node (lf 62125695688745) (lf 136350985551916) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510599237843) (lf 138001058430984) (lf 121510599237843) (lf 121510599237843)) (node (lf 1007735) (lf 7453178237092054122508) (lf 1007735) (lf 1007735))) (node (node (lf 3422740499) (lf 8486276978811053899804) (lf 107759119417412) (lf 3422740499)) (node (lf 1564735) (lf 8486511185782886891584) (lf 1564735) (lf 1564735)) (node (lf 9150593986187843240136) (lf 1130534358689366042) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17248821441) (lf 81369229426708) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736280076) (lf 9150666010240467468316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747289221) (lf 9150548943038434689100) (lf 117111747289221) (lf 117111747289221)) (node (lf 140752589668568) (lf 1130525565012131902) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391803) (lf 7231916392896497319958) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241161) (lf 1117024657037197352) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 126458199326806) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030076801067) (lf 828753600028393480) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539301) (lf 909818389160312864) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 122058139484192) (lf 286731)) (node (lf 1417261) (lf 900814489514475564) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 16107044954) (lf 5436465227) (lf 5436465227)) (node (lf 16175177933) (lf 7969876220142187741192) (lf 16175177933) (lf 16175177933))) (node (node (lf 112710479126669) (lf 14227767307) (lf 7969903263730184568880) (lf 112710479126669)) (node (lf 1080961229026328720) (lf 1008908577555562554) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151174) (lf 1130514566540247052) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 8191120057635816423436) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671546515) (lf 8486367050803601473564) (lf 10671546515) (lf 10671546515)) (node (lf 106115691389105) (lf 9150503904843137646664) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869853) (lf 1130511269750145062) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 855765298430066708) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 12885426216) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 1117004865827848268) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 138004682096720) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 855766399552307222) (lf 3342663) (lf 3342663)))) (node (node (node (lf 873787397950718084) (lf 3473789) (lf 6979895328) (lf 873787397950718084)) (node (lf 11879686285) (lf 8265096202707324796972) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192781) (lf 131956697071716) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 828743704692031500) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302673) (lf 15301640199) (lf 999906881764573252) (lf 1302673)) (node (lf 135252682260630) (lf 8265042170506912530496) (lf 135252682260630) (lf 135252682260630)) (node (lf 66526426882133) (lf 1130534358286712852) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754200477912) (lf 855760901994168332) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1261056276323008520) (lf 8855355975473992138780) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 14161584323) (lf 9150593976835685220424) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034719) (lf 138000118644778) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293467) (lf 972858890352525332) (lf 3293467) (lf 3293467))) (node (node (lf 2886000675) (lf 1008922871206674472) (lf 2886000675) (lf 2886000675)) (node (lf 99135754527527676485861384) (lf 1117009263874228308) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130857387704486) (lf 6124985639985762959368) (lf 130857387704486) (lf 130857387704486)) (node (lf 3375445) (lf 1071939182069088278) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1613957) (lf 1105960) (lf 882806693175001126) (lf 1613957)) (node (lf 11879702699) (lf 123156845821996) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 138001460928574) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510795824) (lf 7231799293808627335180) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473609) (lf 85767947091996) (lf 122058139566174) (lf 3288473609)) (node (lf 105015911211163) (lf 8412670166292385923136) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967257) (lf 1130494776270176282) (lf 8120967257) (lf 8120967257)) (node (lf 2105595) (lf 7969669061156398088212) (lf 2105595) (lf 2105595))) (node (node (lf 102265185853586) (lf 8486511165991677591580) (lf 102265185853586) (lf 102265185853586)) (node (lf 117111478853827) (lf 954875277229064268) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690018337) (lf 16845832262) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 909809593067241494) (lf 3162411) (lf 3162411))) (node (node (lf 125355869618308) (lf 15033172008) (lf 125355869618308) (lf 125355869618308)) (node (lf 113813212455107) (lf 131955623329876) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129454227497) (lf 828747002958528520) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375457) (lf 765696606027989018) (lf 3375457) (lf 3375457)))) (node (node (node (lf 900799099506311300) (lf 12885426183) (lf 909820590197129258) (lf 900799099506311300)) (node (lf 62126769446953) (lf 8412580091001303466042) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510599237829) (lf 137997836746760) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007715) (lf 792710503452639244) (lf 1007715) (lf 1007715))) (node (node (lf 10403111059) (lf 94568469331996) (lf 111056043720774) (lf 10403111059)) (node (lf 11732417495893935505438) (lf 1026926275271098432) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1117015867454570696) (lf 12349038624) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3252619) (lf 6494001592850987663380) (lf 3252619) (lf 3252619))) (node (node (lf 86321998758028) (lf 864785690750451752) (lf 86321998758028) (lf 86321998758028)) (node (lf 7822338331541218279556) (lf 112157300310092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181475939) (lf 138001863278660) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 7969786155846221561878) (lf 3309887) (lf 3309887))) (node (node (lf 10920940892388331929608) (lf 837764094731173932) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 51132458639373) (lf 131955757547606) (lf 51132458639373) (lf 51132458639373)) (node (lf 109412288176133265261609002) (lf 7969786148149640167432) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391851) (lf 93463857414176) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 104458973855776) (lf 548899)) (node (lf 59926403964941) (lf 9150485875051465343020) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302214727) (lf 126458870415456) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 74773770584072) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552966797) (lf 1117010364392734806) (lf 8191327243009885143088) (lf 112711552966797)) (node (lf 1507476) (lf 12482986042) (lf 1507476) (lf 1507476)) (node (lf 122610110881943) (lf 1130485979774369812) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 792710504929165324) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214780949) (lf 105563585773596) (lf 2214780949) (lf 2214780949)) (node (lf 106115624272048) (lf 8486457146985404858440) (lf 106115624272048) (lf 106115624272048)) (node (lf 6241820749) (lf 1130522264866586662) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 882786896194338836) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 1035937872303685672) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745223) (lf 136353133035596) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616103) (lf 138004682096744) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293515) (lf 7969876227838769135638) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 85764591550475) (lf 111057654333472) (lf 1409392645)) (node (lf 1062946280693907596) (lf 9150539918246993887276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553310987325458780586000) (lf 9150666050922397696102) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131957436039342) (lf 7453151215494289850380) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433735) (lf 131948912394251) (lf 118759604551750) (lf 1433735)) (node (lf 16711688377) (lf 7822338327135587500096) (lf 16711688377) (lf 16711688377)) (node (lf 6510288983) (lf 1130496975025029142) (lf 6510288983) (lf 6510288983)) (node (lf 140754200232120) (lf 909804095912099852) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 85231410240267290920763402) (lf 8265096193911231774748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1017928978064244931) (lf 8855464086054305038408) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 12913148743045081579550) (lf 138001058758704) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440925) (lf 693636808134836246) (lf 3440925) (lf 3440925))) (node (node (lf 1400995) (lf 1117009263874179112) (lf 1400995) (lf 1400995)) (node (lf 13490487432) (lf 8855446078252865290324) (lf 13490487432) (lf 13490487432)) (node (lf 62129454243941) (lf 666607517010395144) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490133) (lf 855768595756744730) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 94564040146955) (lf 972878685722574886) (lf 581639)) (node (lf 11745452199) (lf 125355869110316) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 1130484879457419272) (lf 1744981) (lf 1744981)) (node (lf 140753663541484) (lf 675616916899020812) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5436219409) (lf 10469310492) (lf 104460584534078) (lf 5436219409)) (node (lf 137451504222362) (lf 8265105220901695832128) (lf 137451504222362) (lf 137451504222362)) (node (lf 136903762043093) (lf 1130507970409906202) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105565) (lf 693635711844433940) (lf 2105565) (lf 2105565))) (node (node (lf 33537319477275) (lf 8855464061865049227292) (lf 33537319477275) (lf 33537319477275)) (node (lf 125908377182403) (lf 954875278302806092) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738600517664) (lf 138003608961118) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391789) (lf 82470351667222) (lf 3391789) (lf 3391789))) (node (node (lf 10847144904496058220550) (lf 15301640232) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13691871426) (lf 117654858448982) (lf 13691871426) (lf 13691871426)) (node (lf 66528037642313) (lf 101164196823048) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490145) (lf 909828290133966874) (lf 3490145) (lf 3490145)))) (node (node (node (lf 106507) (lf 954873081225707592) (lf 101166881570864) (lf 106507)) (node (lf 91882494582086001678942224) (lf 105565599039546) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 990910679573217476) (lf 1130534357481406472) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 111830139851395718072385586) (lf 909804095509102604) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 7822257242551085383708) (lf 6979977286) (lf 1220629)) (node (lf 106115691405487) (lf 126456722931776) (lf 106115691405487) (lf 106115691405487)) (node (lf 52232909905947) (lf 138002265882656) (lf 52232909905947) (lf 52232909905947)) (node (lf 3482023) (lf 6494019607249497178132) (lf 3482023) (lf 3482023))) (node (node (lf 120956816359564) (lf 1116987273641295912) (lf 120956816359564) (lf 120956816359564)) (node (lf 8412670172896167501956) (lf 8486511192379956658252) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789635) (lf 138002265882694) (lf 15369789635) (lf 15369789635)) (node (lf 3473729) (lf 855785094336987158) (lf 3473729) (lf 3473729))) (node (node (lf 58827831894059) (lf 7379562415175108132908) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939107644646129676) (lf 1080987063388209242) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 909828288926007304) (lf 1941613) (lf 1941613)) (node (lf 3162479) (lf 909823886718533664) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 107756837699616) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 8265060173910305767468) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731143) (lf 136354475212896) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929871) (lf 972852293282758664) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 918828892453732493) (lf 126450683035659) (lf 8781650074967428808752) (lf 918828892453732493)) (node (lf 12416508055) (lf 1035930175990972474) (lf 12416508055) (lf 12416508055)) (node (lf 999917878962176150) (lf 1130496974890811412) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2023639) (lf 909828289194442764) (lf 2023639) (lf 2023639))) (node (node (lf 5972959255) (lf 8265042150715703230492) (lf 5972959255) (lf 5972959255)) (node (lf 140750441873584) (lf 8265105225299742343240) (lf 140750441873584) (lf 140750441873584)) (node (lf 15101305037) (lf 1130500274902138922) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 81370840350740) (lf 3277079) (lf 3277079))) (node (node (lf 4362346525) (lf 954875276826345512) (lf 4362346525) (lf 4362346525)) (node (lf 44535120437257) (lf 963886875604074580) (lf 44535120437257) (lf 44535120437257)) (node (lf 65428391780423) (lf 828739306377019400) (lf 65428391780423) (lf 65428391780423)) (node (lf 3440973) (lf 909809593470238742) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10000343173) (lf 1026906486007955484) (lf 118754235842592) (lf 10000343173)) (node (lf 4228259887) (lf 9150548925446248644652) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461164236816) (lf 16107044970) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856946257) (lf 666609717644263436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1695919) (lf 16107044875) (lf 111063023288394) (lf 1695919)) (node (lf 33539064422427) (lf 8412634137495366893632) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287332425) (lf 1130511268676403222) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007675) (lf 1071933684510752780) (lf 1007675) (lf 1007675))) (node (node (lf 87421711769747) (lf 116558702215196) (lf 87421711769747) (lf 87421711769747)) (node (lf 55530505183301) (lf 9150620998433449492552) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926440472734) (lf 1130514568956166192) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277089) (lf 693636811356061718) (lf 3277089) (lf 3277089))) (node (node (lf 15235113123) (lf 1117010363385823272) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 8855464092651374805076) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 6124994647185017716744) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391835) (lf 972862187813208090) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 11543085063) (lf 972868785957175334) (lf 1122313)) (node (lf 16040452263) (lf 1116987273641803820) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 137997836353544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541424) (lf 828747003226963980) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1204243) (lf 7527046286976412385308) (lf 8191327250706466537534) (lf 1204243)) (node (lf 4362575917) (lf 1080969471202115648) (lf 4362575917) (lf 4362575917)) (node (lf 123709622493385) (lf 137999044706330) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249018081) (lf 101165002129428) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888187405) (lf 126454307012636) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377215173) (lf 963882476483821644) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345490649) (lf 138001460543550) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178801) (lf 7969741119849947774998) (lf 3178801) (lf 3178801))) (node (node (lf 15503581351) (lf 15435874344) (lf 15503581351) (lf 15503581351)) (node (lf 51132727140427) (lf 9150593984532266614870) (lf 51132727140427) (lf 51132727140427)) (node (lf 108807751488355205487820872) (lf 74772159660040) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391845) (lf 765703198936973344) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1155085) (lf 1080973870792310856) (lf 855780690921766960) (lf 1155085)) (node (lf 132503030849709) (lf 918836584605384762) (lf 132503030849709) (lf 132503030849709)) (node (lf 990910679573102740) (lf 137998104789004) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056419) (lf 828753600296828940) (lf 2056419) (lf 2056419))) (node (node (lf 14295408787) (lf 9150422815860589019164) (lf 1071967769371410506) (lf 14295408787)) (node (lf 12819325087) (lf 9150666030031676768320) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961242) (lf 138003608223776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 7453277320681902964756) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 12482723880) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 123158993305676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1035953273856082082) (lf 16845176902) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178821) (lf 972878684648833046) (lf 3178821) (lf 3178821))) (node (node (lf 90068884532267569981440010) (lf 8412580083304722071596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 1117018059967332442) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742765) (lf 101164197412872) (lf 7315742765) (lf 7315742765)) (node (lf 3309935) (lf 96764002959392) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p41493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x494c20a86451866301455081f504ee1d7c375870f0e8202ac9268135199d494e68a8d79249a107c3a386f10f1a0dfc1c183270902360c928c4230a8d493e0d6820ca49b06bc0ea524b9a7a49262d183270709491e193848d070949162d1837ea487472c12c92418052083291fc259041948d620f8d3ca39f473c90b91f3053248d4690523b81be03949008cd0a46b48d48e391cf0532485c91d8c88a453035c20a9228a44f489c055522ba45648f620a8c6ea477084c91b5239891a353a91bc6d10d9e19746a9864514c948d614c8d36a45b00fc03551cf8532097490d91cf032a48b2919c8130e3948b6916804700ba01aa918c71d245f204c389522d9976319c08e8cf0a39f097436786c1239d48ae120921f18de48a60558645244f1c5c13c87618de21d82912c183030e331a911c00906fd488603c807b19a1487e06b80cf18dd4876246810c8e5b1ff4396521b8d9e1b0405791cea3fb0c0c13a51e3893a04528eec23d00aa472605587130dde1d0c0e951c7a3fa478c8ee8229045e011c6988d4b00f608ec8e380b502f206640ca8d951996340c8ef805301a602ac38986ef0e86472468e91eb03c601ac63b520584ba0ab28e3cd03240a02dc8e3921b18ed471e08e91c6a43747f402391e300d509d613a917703a548168fe91dd045e011c8f186cf0d820c0418f920522aa31da8fed1dd242e340c8fe81951996047408b921aa3fb477490b82530d8247f290dccaf18ee012c8be51fda3fa0c0290cc8250e55485e36886c1046e485612c91eca3c7477436886c1015e02c4180828323c608dc8f6c1b70419478e8ee86c1015e02c418082831a960c0c059820f0d9e024406c83d51b1e340c18f8c771b1247b414c805100fa347411e81e323c5484e4118784a423104402b818701561c3c38986eb0dde1e943c484370a560df2907c72b104a1c428eed1dd1ab5474636786c123a14836360814aa41719e4904c05b00ba0ab2903c0af0515481614d9203823a332a900c191239547ee38f87458ffa1d128eed1dd016e47ea8eec2b123ba47cc69886d30d820c0405781910516352c1098c95052a011c0b88098a3f70a6c66591dd23e634c405882531a96084c64a8295008e32bc035811918ed47768ee82b11ab547768fd86c1060225e405880b704ba094c68e91dd1a9547fe41a880ca3f71a0433c8199032a365466591fb1b0147f61878d5aa3f7129c2468a40a3e71b048f951f98de21d1a3f7c82b0fdd47de3a380ab0de21c5a8fac6c123d147ce12c8208a3e3007401481cea3df0ec48ec51ed82f21b040bd817d19ce47a466540a5814e02948f5c1af03a5471e8e38ccaa3d303bc0a751e784ea4796055875f10461c3a8f1c0d704ea1d7c375870f015610446c051e182a2054c0aa8caf192a011404c51df883a36028eec1e318ee476e020806aa3b3016403851d785661ac28eac05d04ba474e0da81e0900f193437bc6f7100d474605880dd239f0c7c18051cd8da61a041af8476a3971b040a751c98532356a8e3c29b1ab5471636082610c76470e05e8300a3830d642918476a37f135c35941bd837a1a12354c45f0f6e1aa437cc6f9103d46f628a81a10aad46ee047840aa3731a3c2e286a4a36f04cc0b246f590321bd43ba830686f31a4c1bc848ea34706648d18300a36b1a6415986b2a3671a6437082b50d6546c636e86aea35f45a401751ad84de294a8d5c1b7008e073a8d4c44b09ae46928d3c44b0a4a46960828478a34702fc2a251a18d0e1aa28cfc7370f67206c3d947bd8f7a20d439947278df21c9a8cec04b039d1ebe3d7919b906a1ef28ccc52102e50b4e36082d2a32f0a2414080c0a32b00a4015857ea32706fc12d8206a3231b3441686f50fc21612139c273034e0c328c7c257040d4636291861306ca10028c5c81910361f4a8c4c5910db211da8c3c01d00560dba8c2c1b705ad460e16982d7230306dc8bfc259040d45f602c80dd00d5000620886490001386e4cf8b5b0ba62d4a1cbc3971c360e4c70a517b8dbe1ada1cbc3a51c3a0e5c709517984ee45de3a088230ebd0b5e36082d6a2eb02bc0598542874b0e941c88e16a2e71e2c8b8c7fd0e3d45be05c802ea2db1a242c5916b8d9a1f8440d882ca2d306e4342516788460f628b2c6970a79458e32b866104aa458621380c0a2bf03b422a515d8a3e101a000c00900020e4c1be91450871456e37086b6a2b31a5435a5157881e10ea8aac05900d5454e1d8806c8f93208c3e4515181d204228a7c51f0815453627286b6a2971b04552514980b203740375147886e45163c2914390461e92252c2550c71127e252867d093d450636786d30ad1150663684f918e514f62a080bd0a7944fe2288453227544f63668307105220ac3b9513b839a071401751398a4e1b6a89bc50d0d7a0f042fe913589fa44ce36687bd226320d4413512f83760812896c6870d4e1614895c8170fbf20ac3ef51298436449e366875b101220ba892c6812247185c890c51f0db5447e33e818f03220aaa88ec6bd0a1a0f04281511b82020a5a88cc50909fd445e3438691097a1aa288ac0f302912f7688a8bb7095e2f7288ac4b509822e82889c6870bba132c35548fda2260b6417088fca227244c16e8a72a2231134227802ea21f18141368650a21b142435e852b089213f2885c26d0c0a086a352c6870d49) (ReplayFast.packedGroup 6 0x1c543fe876d265a32e418282f0a65b47d40c98cc7263a064465e9329196a4b7465b8245196603340bc805100f602ac38b87cd0ffe1c543fe876d0e1e208c3d280bd017602d40da81e10b264cb46658637199218f46608cc507364cbe2a8843ca65b05e405780bb0c564cae178863d06060a42994c19123ea19e40e882aea49f02ec36091eb03a6493c67553278842477a917d22f03b14c963fe876ca6474bfc6755321819a4c7e0688cfaa63b1074660531b883202aa98cc0e9052d1d563e68754a62f1b048f68d1ea62b095431d5311a622339a97fc1b725fd4c4e02d8197092e0452988c2c51a611e0e4098782a61f1dc43c742278d82089c104526ba4d602aa986c7110155483e16280ab241e04da985c0ab087a450c387530984aa195a983cd1f058a34e2982d2d906194c0e06d828aa6030d4489d52ff8d824b8296fc11925bd4bf616281f8a5f71424224852b09fd4be62958c14a5ef1b0497ac19125e7094c18052f180f607e2977d2c901554bb631792eb8d9e1b4432b52e98da61b04128828b015e036c0a592e7a39603ac0bb52e585be09a418652e384d209ac57c52e1849e083296ec6c125a54a9696e82b125491d9e4158766992f472c07591f5192d4a9664c928da3ea19e494682aa992f4a9464b92df824632ca96ecc9923ea19e436092dd05560ab40c8825d06014b7664c91f525ba47d4659811919370a5464d52dd8246047414a8c96a5b70ac415552d78f5a1dc438652d58eaa1c2e3e6870aa58f036c117828a99334b549638c98a4e7036c1179272a5ab03dc96b8c5b00b24b540209285252a259296cc8190ee94b5e0918ccca5ab0164369817524464a12969c1bb04ae0832968c2b1052d4b3e35392cd8d9a205c41588288e9720243a552cb803a00f40bb814ca5931ff438a52c7852a3352962c0af016a48b2354c687088a132428586a88df31be43db46ef8dde341a3dfc82b0f7d4b0e13783069033206c40c52c18e2e02aa95fccd723ea32f295ed1f519a91ec641587b0a5770f646b052b9841a348a95bc30f19a94ad66b0841b1ad54ac636092b0a56706dc10552b18416082401480bb23954abe2dc912ca3eb063c8fa52a5823a046464d528da54e0a5a91cccd10bd2337291bd239238e4a3491b51d1815e474291bc265246d48e6946826504c248e44bc8d0b03c64a9463345418a82316a91cc261251a0a8c13286790d024ab42538cbb1aae48e452052ad8d9e1b442139296a557039491852a9847608f4682523b884e150a90ec0531a5a349c91d818b24394a36946829505360a6465a8ce9022e3272953c0eb24014a5694a92a718f2054c63d52a782be055464c5295993633340ac8c7ea51b4a3494a826104ca4a96020929f80b21b3c368806b01664a5e3308636a51b0a6c8f9928d2402488494a921f252e4a7c8ee81e32547317c62c8117052a315a950c6350c7618f42069226a53f318c94ed28b19d54776130823d00aa06bc8ee840d0c7618dc2c9863d22f24932946c681251a06540c8829501e94a3694a82610d824a3294bd29504c21b040bc928ca52b346c94a929702f2472c075801d0d82052c02c86d3250a05da94dccf702fa330a94bc29b24f94a565308d1b02f2471c8f986c125324a5c94a80bf251949f693e8cb102f632ca94bcd1b02f247d494d817b252e317a94dd29718b54a660bc8ceb02f605f466891f5196d4a562f49295252f078c4bc529582f23164636818307b2316c01591ca9a37099468d80411a360164360806b015e02c4946c2b1060148f602c80b323b5346e68d91c70dde0a6c946923d238e1bbc14d8d1b251a034c94a8c6300f64a240f28c74a52b1b0412c82090452485a946c0d30d82078c9468259041a00a40169201252a4a1c03c811d19614a56206841508364a3e1ec8d82a51b4a3c94684152527107c6bc5291823a330a947c07b25154a360f180d325124a2e08e8cb6a51306bc8ee4d1b8dde471c8e7867f0cf2346c62f81e30b6a33d42d189dea50f0964360820d035a4772940c1af0b46076a921d22f23d548a64098742a26332dc64f811918c5346e02c805504821b04020806b015e02c406c8301242e31fc67d830323e601dc914821319d5345e40986fe8ddf0a6c8e78d17226232d4377817d19d1345e360807900f6333c682819124851bbe8e78cb500a6471c941824101561c4c377878919d2014c941811d022e047c6308c9d1a2e016401f8071076245546888d0f015e02cc68d8323250216541c252158d824852942c0d900d54a0e20a8d14a463014c055923102194a06240848d0a8e346293fc0d701551d9641a8764a4fb05f40c18ccca4f7344c2d18d76a4f3209438251e5a3ca09da93bcccf0b46336a898c0d71a29203633b86cd226220328ffc5850cee47fc3ee52758c3a3032939c047013149c64128750a45f48bc3a1526f80aa4932936c17b02aa02ac043926b8e1e208c381526980920272933c03d013149963608aa2a4c7016c03692238da600f401f81748de7106c20f8d768de31e3c05586f30e311bae3a087470dd61bc437d878d24454986377925f8e2602aa550d21f04821b049108cd11a4e34ac631841f0c8a3014550813524bb02ac38787130dd61bbc37d87892447488c033525b81560dfc389925990261e2292bc2290411495602a80571a21494e03d82410d82)) (q (ReplayFast.packedGroup 6 0x18ec2c9935f07364de431b863d03364df421e8549249e1e2440987130156091469681972515493e028838306fe1204193853d249d4df60cd8d8b032e4dee08e8cc48337014405e81790e3e4b7464d9221017618ec2c9935f07364de417386370c7a14a40cd932f053e354a9bcc7a90f5a204c3b887890e320dfc0558321064e09149bbc3d91a514dd69108cd119be09149b6c55126154d7e9af8d69032a340408e8cc8a6bf4d7c679871f053233c29afd36d0a52066408e935ea6db1c7c9b68d6726df0a646ab536d873602f405d86370c7a18ec2c9805126de065408e936ca6df02f46b18551087a1ea4409878906fe4aee190832725754db638f8c9b03360a6465d4d5b9ab64db469c819526de33b29b6cd5b017a02ec36786d126da48d494b8d4aa6e717a4552537185c620321e2c245058a005400b813d078a07fa9b6cc9b0e3e4b749108d5b1a3e09140bc805101561c543fe876d1936356c669871f02f24db29b7c11d19714db696e8d1f048a32fa6adc0bd01761b3c36892971ab54dae0f4839b24bb014492e5369858a29da6adcd5b1a06326c38f8d5b239e4b749a48cf319d64c7c9b48ccca49f02f40288d8507b235f4190832d249d4da61628c9b0e3e4b74910817926cb014405593638e2a1ff43b682f2a40712349184d5b8e3e02f405d935d0c6e473c9b28d5b060a35ac3218d689ab74d7438f80bd017618dc8e786cf063a4d9496e934926c64da438f8d5b053e480a9b4cc9b0e3e4b74910817900a24da405587150ffa1db417853698c3e2bf29b3c26b04da263a9b2c71f017a02ec9ae8637239e1b3c18e8b01060a4d8e38f934f023a32f29b0c6f31b02105c6c4535f9ace065c65e535d8d9e1b44330535b8e1e02aa9acc305058a27b29a7c29f1a994d2699e823f1a454cc69108cd1035e47da38fd3310e3d4cde1ca843ca66302f405d93238c7619fc33c85b0a3bf0b14547471f8e3e06548ef9245a48a092c1268d0ca48b34741248d6aa3bf4c8438f8195269e02ec36092451a3a340c6b58d9523be4ae68f68d30a3bf326c673807902f201448ef80ab0e2220943a8872b017a02bc16281af03f2083c8f081370276005427c8d8907aa0f646c083db065a35d41c792111b1d4916990871f032a4d3c64d92451a32359c67193491a5a0b1495c841f1af94ae69a48d2d035e326c671807902f202f402880ab0e221c4c41288130ea21e240ff85e91b0a0f646be8321065a168c927d3311ae54916990871f032a05e402886cf08424c8c18e9245249e01e4055871310261e2499b92b919d2343468993591a0d4cfe1828ae2a57302ec95c933f03c64c5a95cc6cf032a0c7405d86c1035a4ae4106931719d634a49acc30509f22b8a99fc42102f2014403c91c8a49f1b3c38f8195063a108464d817901761b046678cd7199a334c66881e3060a083443981ad249d4916367871f032a4c8c18e8421193605e403d9245199e335c6668cd3035e078c182924ea64710849908c9b02f202f40289323254a4bfc910923901560f64389927719b60c84196881319b21e249985323a48a4c8c210932102f2014403c80ab0e26204c3c49245266e1c543fe87cb0e1e208c38180bb0d824d6427c8d290412089c107933f191d4d660bc85330aa24d5e97f8d2aa6ab34a427c8c06a66f02f405d80510d820f640168321065a08346928d05263a349a922d3210cfe19e42da9244a63b168c9985245817a1c7c0ca842102f2014403c80ab0e2a1ff43b6931d07b20c8438988130f124cdc6748cfb19ea0e549225337a69e1c7c36786d30aca02f40ca842102f2014403c80ab0e2a1ff43b6931d07aa0f6c38788230f4a1b0499b82c515462a642a893539af24d462d18d14a66f358c6af8551072a10da98ec179197e4d546b04cbf858a0bca38fc71f01761b0465f91ed196d47de8fb81d4997f1c7c9a78cc7263a32d499b8c9b196201e40bc80bd017601441218cbf199618ec2c9935103aa1d1c3e6871726a532fe38f8cb504864d3c663931d193632c465f8cc326ab13e42f48c0c997f326c658807902f202f402883d919820c8419685a3197e0e3c1bf878910261c4c9a9c0ab019a32ca9a8c1e719914d3e0cb8199269b19e4157533781761b040d681af041a32da98fc41f19e9493e1258051019e02ac38787131046204c3af874304f6075430e8afc8e3f047464d934d249e1c7c666524f833233ca38fd337023a1c7c0f38d008e3f047438f8cfe901f041423e47459056203c33b471f81ca4cdc08e80bb00a21b4c368871f19ee13e43a2823d048633b4675822718fe33ec20383e313411d1602880e50e3e33dc20c807902f2493c3a387cd0e2e4c7c055471f82f202f405d86c107b233d4016848d041a0434675871f04861d148f5534d821619e417382ae8e171c2c3a3534b835e0b1410781f8a69302ec9a3c6c123d94d1616282eca57302ec36081ad035e4ae29a1c4810a9214f299fc031267d4d062c9863aa67f05540425329a5fe34c296fd2c719a5224e36986790d9e1a0403d8ceb1a4e123425385651a5615444494c9ba65247d496f811d193633c299ec245047634e299dc29506354ce608e8cfea66f04746745335849a34c2999c30504f54cc61c7837ea65b164c0f05329a3ea064c663931d032232f49948cb525ba32dc1228cb3019a05e4028807b0156) (q (ReplayFast.packedGroup 6 0x97c130825b1a8a34646b38d2d03c6061492180aaa7b3204c3a191eaa42347246c59211268e34b49ec93e382f633fa9f0c1e304f645dc8f553d98c76164c8e48d8527ba359c9ec93cd1af94f7e0f391f6a79b103c028832727994f7631d8593081e034403c8051048a02ac3888713104a204c39587510f120f146be93d780a24f361ca837ea42347246c28d8b016635f49eb8d67268e34b490893cd24494f268f587410dd64ed641185930ebe4f2431a52118d82066c180839523923614193840f01a2484403c805127b20dfc2c986350c7a4ed411d8d4527b70c3c6ab53b5881e02ac3878711104620943d2875127694f666c2840f01a201e4028878910261c4c05582431a320a8c67f811d1ab54f5e8e48d7d072a0c9c059840f01a2484403c8051030a4d1c696824501561c3c38887131046209440987a50ea21e241bf85930c6a18f49dac43907b60f041ee83e303fa35cc649921b841e49a269dc051083a498402887890e860dfc1c78d0f1a7606bc0f181d4a393486c1308239017e13e48e48d5f1ac2358c99cc3d507b20f6c19093b6a393486c12f8255047202fc27c818700f2014499c91c907aa0f641ed8321065a4ed42c986330c7a4f5c68a8d431af235bc0f180cf083a00d41c78c9b993602aa9ebc18700f201440688413276e02ac6b6870f073e208c9e9c7a508714ed60c38079276a34546a18d791ade078c067841d27970e3c92e53b5830e01e402880d108264edc6888d3d035e4e160f191f6a39301446c18d3f1a26034420981af03c6472299cd21b04b602dc99c521b83361b4c36786d1270a18dc90d83d5276a0f629e2c38f1add486e9c28637243613e40cd86c11ac20c049ae9197061e482a9c2d211243613e42128d77278a4e1290dc19b0da61b3c368921b084a0f541ec8637276b009c19693d90181486e90d824527a613e40c3921100f201446ad8d8301ca034420980ab0e1e1c443898823104a204c3d2872b0ea21e2409b93d71b06104c05c80b31aee0e5499693cb03f1486e27c921b276a109401383d8a6b3084c9ac53d380b648440cd86d30d9e1b449da824527a610941ea83d9018218dc19693d9a78e102a9e9c4f9030e01e40288d8301a2104c055870f0e26208c40987a50f124f4c9ebc6370c7618f42c98d7727ab104c0688051072a10f42958382a7a701e427c8d8301a2061c028841301561c4c40987890e2220943a8872b00b6066c0598d77072a4cb40fc93cb026e037c00a93d186fa4f3e2408114a65b01440d68017035e0dfc9968d12a797054436986d1041e4f2c04c809f009210029e5c6d30da21b042038c8f01062a029dac4f924364f0c99cd3b51a4d486e36091ed1a51484690d921126714f2631e827aa6ef49ac0425211a6ee01e49e5842507aa0f641ed8321279208e41308d632422357a9e4c6d1279610941ea86d307b20cb4205802727914f2e27c921b277b356c08e8cf6a6ef13e436082c5277a009401380b7017208349bb521ba4364f2c6b393cd8536355a9e5c6c1058a4ec4696521b8d82016c9de93cb1abe09840cd8301053613e49e28425018218dc144921aa79713e402d93bd278a10941ea83d907b60c849e5823904c24edc6b153cb8da213e49e2842507aa1b4c1ec832d0816016c9e4c19b0d9e18dc06093c781b619829e2cd61053635429dec6c1058a4ef49d88d26a7871b049e0c25b041a00b49dfc42507b14ef616293b4a777096c69553b589f2066c36986d10d824ecc21283d507b20f6c0168321065a102c9da93b71a564ee612d820ca76f01e4908c0d1072a48429dac6c1047208fc060820d01b6347a9d9c6c11a524ec612d91ec99371c4c68b80668e3f4b74695419ba642326c0cd871f19b54ebe162813ca75b0a646904cbb99e2047465d53ab8d824ea61628a96a74f340c6b591e1058a083c09e801303f14e9638c80aaa7470b149d0c6c126e5356e66384f919851c7e38f81971ab54e7e9cf82451abd4e7e96e8d26a73b360420a8d78a737103c6c75399a66a4e6299cd339198d1c7e38f8d5aa5234a4467b4d5b833633d408e8cc08e3f1c7c0cd939d25ba349c64d922102f201440ca8d5f058a0914055939b0e2220943958751026e004c0fc820f19361c7c96e922102f2014405587150ffa1db46ad80af01764e229cecd7d082635e29cdc71f25ba066c69381951abe091464d922102f2014405587150ffa1db46af8245058a0bbc0cf8cf4a733348c1238d6aa6bf0f649af832d1ab94e5e2468bdaa72b1b0454b82c5196e34b42468536a72711cc278539187b60f529c6cceb02a6327a0cdc19b27194e3e1ed84369533154454c538d8e3e02ec05a867f0cf206d42d581e0a717122c406538985160c0c1765387803e07829c2c6810a5219e425386c1152e2a3427c9383891a330a9c0d2a526ff48e4673537d8bd20f329bdc4f912954cd61229334a6bf1c4c4098789064200b4028838f265a0dfa945c41f0822363a0cdc19b083a10446c5819726f633ea0cdc0bd017618dc31e863b0b261c7c64d92dd244205e4028935f033634bc6c68245072a02ac9bc87130872204c1ed878907aa0dfc1938d8683374d7c05e80bb0c76164c64d871f25ba01441cd819b25160dfc190832707b233da945d22102f21e2440987130156493e1228cea8337014405e81790e3e4b7464d92210176) (ReplayFast.packedGroup 6 0x1b4436086450cba2aa290acd951afa107c12393649a7735cc1958d951afa107c03c8d2d25ba346412585a3245e48546b381851a7548be1958d2d019e48bc1278d449a774b7468c8d3b1afa4bfc92e921183c6351269dcd7d072a362a626c0cd19fd2a662da86778b462a7a113c24f044d16769b78d1889e7066c360825327b60c02195d3210cee35cc2ce832b2422312c1239327030e01e402880ab0e1e1c4c38b882310261f343d287890ffe13cc8e78d391abe358c314c645188e18a2279cd73264e01e40c386770b3a0cac9088c4b048e0144055871310261e2438788230f4a13cc94486d30d9e1b045528a99188f01441ca84f70c3a313227bc39500a234ea279c079030e091c27984f702660b1c15f8c472513358c930c2991aa5311e128805101561c3c411873d0336498402880ab0e1e208c3d2871310261e241288395188e167c2cd863f189b10f421c852b07b60df419083d68c7f19e435c86cf0c3a18fc5a2880d0d0e1a2c6278c4117960a6427186b2988f0e5402880ab0e1e208c39e871310261e2438b87cd0ffe1ae4626938b07060c0c29581ab188d48460c38079058a4844360806312fd34ee9eb8383064214ac9c783d6989b0144055871310261e2438788230f4a4f5c9ea83210c7a0f64408c0b305210cae33b8d730656204462680cf01a2358c1298d42989b35cc2ce86770656204462580bf07b20cb41908239264e061c03c805101561c4c4098789189a094c9448d3b0b461bba626cd73189601446af8d0d263a3572408c2390cf219fc2da9327030e01e402886c1058a204405580d11af2363c9a88aa2902308e40c3936286574c8433b8d731022312c12386790cfe16d4993818700f20144055871310261d0c95c928926a64c9c03c81871896091c02880ab0e2e1f343ff871310261d0c3c4870f10461e9427984f70d721b049de85a3249a4f54551862d03c617e416382bf189a0caa9decd0d0ddf1bbc68552899a224a2469e52b99ae64c9c03c81870cee2044625824700a202ac38988130e861c3c41187a50cf219fc2da86d30d9e1b049f393bd15462a9430e92b9153333d42b28a98a77b01e40c3824700a202ac09993bd27954fb66af93eb86024fa61878d4ea7cf4d4c6bc53bd8e1e208c39e819b277a4986930855119e94f2e0cd86c11ad734346b58300a77b1c4c4098743048e01449405353848e01449408d14a4c31b046af8301060606ac67a48119ae619e433f85b50cee061c03c86c1058a09149308aa3102203449a953b7865a036c20552b98b460e549978ce8a4c348440688d8ea4230914408d32726c919de33b881125ba348c151929c902335cc33b8c4b0b3a4c9c0c380791022484405f823904b2093c1ec8d5f1a1a34e419685a3019e078c9e58d5ca4234d1c4084d6b861e342a625d1c71ad5204633b8d73264e061c03c80511a623414691824b102248bc9308c4a902335cc6988d050496349c2ce80bf07aa0f641ed83211021312e38e921d196e0a6c69046778b3a19dc05f823907aa0f641ed832124224b7462552118b3a19dc05f83d9005a08e43609211049e082c95c9339819e03446a152b99ae619e42ce867f0b6a0f6419683d5264e061c03c805101561c3c41186fb1aea1b4c36786d10d82102c32e8097257204cc5528aa30c3a2aa26bac0511a3a36046a58d7503c600d41c78066a423167433b80bf07b20c841ea83db0472312e6938811a76e34aa33bc59d1ae648bc90892dd1a4e4b7499a84f309ee13e469582bd01664ce215ed2dd1a564c9c03c818700a24cd405587150ffa1db469886cf0da21b0415e82ef0cba4f9c68f42efa5ba4cd417783030d9e1b4432b8290857b4b746958395264e01e40c38051266a02ac38b87cd0ffe1c543fe876d0e26204c3c4870f10461e946988c4b0d721b3c36882c3057a4e2c2c9859b0b3e19dc40888090fe64ef432e8d1f0c8a30fc21c85fd0be54ef602e81e1005a0bc41eb830307b60a4431e8438a71718b431585f9065548be06780c501a234ac6a18227192148466b986c1242247b491752b992d2259430e895ea45f35cc9938079030e0b9c922805101561c5c3e687ff0e26204c3c486790cfe16d427984f70d721b046938c4b1a0a168c61a8aa30c560b0c15e85f91a560cae028839527ae0e0c195938aa4231b0495c4cbfa45e02aa2d0cd890cfe19e436085a08b3b35cc27c84f309ee4c9c0c3807900a2360c0689211047202ac38a87fd0eda16746948cbf1ac209741298d131a7e4a260f19288997f13e465f8d888b4316d493d8aa28b3b4c9c03c81871b060344028823901561c5c3e687ff1b12314c35c86cf0da21b0412c92dd049e3584689865d1a7e19140f18629155218ac8f282c3057a16842ce85ff1019484627c8d8301a235cc6c49327030e01e402893471a52091c05587130e2a204c3fe87430eda48449f28d6105464ef29f2c2c527c94f9e3228aa8a7cb360c36986cf0d82159454c8cf6a423091c0cd86c11a2632fc6b08301239301448f581e31aa20c3c69f4cbf830e091c65f4d73a392484421283d507b235f41ed8321065a35cc01a838f1b1601e402880d108224f9411c825504be09846a28d191ace078c0c28c9aa7cb104406886370c7618f42c98439228a4f5a9b5c0cf082e4daa908d1c91b0a01e40288d8b01a2103c908823904aa)))) (q (q (ReplayFast.packedGroup 6 0x1e243d386f283634c840d8474f80ba094406041d99b06363c2f481d88dfb32441138d2a83b319fc33c86c1153234520d8c32b0336076412282c50362108c2a19135263a1bf48ab8d790dff1b3c36884152516360237ec32b08460f641968d6d18a2066c2a1854906420f541ed80790d7234449ce8c4d1a7a35e40f181af006a01441cf80670df61bf437f8823104a204c3a0874f0f021ea40ea81ff03f20d1c1a4843f0ae617fc108850b0b6e464298ed1350656066c0d884230a86076436786d1083e10446c7931d04be455c94b531d88460f641968c4d263935c61cc838f1ae14c7612280511a2a350c6b781e3006a0e3c03386fb10461d048f551358656066c0d884230a8615242a3848107b20cb419083d507b60764122818500f20144055870f0e26208c40987a50f1244d46b68d79255b0e7c21b515787b20cb401383d50da2094406080db229d44d602886f3278a0df20d8c1b1263a35dc0d8931d26a516761828a70836307640d8859d274635da2cec1b103b2091403c818500a202ac38788230f4a0cac1318d811afe16746bb4d7f8336150c2a4825f255a09446bc86370c7a10f41d48d7e8b3b0cac0cd82630a8615240ec824500f2061402880ab0e2220943a8870f10461e941628d11035e07fc1e08d810b3a35d4319863d22ae35e26bac0510b2647dc0f181e71a91167612a859c9893061403c92aa8b3b098c02880ab0e1e208c3d2859d1b02014431d859327be36322cec19b04c6150c2a491570c7a18dc6c04263884e36020d8c1d9048a01e40c2805101561c4c40987890e222094162832b0a52066c35c82632746314c0d8854709020ca40fe837c86530e546c141fd8ea21cac03c8015002e0ca409b81ff03f2143c17185e3226906c60ec824500f2061402880ab0e2220943a88263274606c402e861b0e26204c3c482c5017e360c1ca932d03f2083c0fe922f1a7d07f605980bf00f2061402880ab0e2a1ff43b693888367152421e41b184c6186c0ec824500f2061402880ab0e2220943ca87510e560b142d0861b0cf219fc2da82c5048a061403c86b90d8213ec27a83c50bd20f240ff8a9f03fa182c00981af036606c42cf813718924dc2131c32b0d9e1b442ce82631aea3624213928b84be4a5a6bac1d9048a01e40c2805101561c4c40987890e2220943a8872b0656066c1e29385017e097c2a3848126c60df2131c59d03b20b1436082631a2634fc0f1897e84c707641228079030a0144055871310261e2438888250ea21cac38788230f4a1d7c16281f305ce0cac0cd83c5251635cc6ba854704c612041c285930c6618f468a8d4303c64ccc67d459d83b2091403c818500a202ac38788230f4a0cac0cd859d04a24e146c484270c6e150c31e8d830a924cda9c2c05d03b2091403c818500a202ac38988130f121c4441287510e561c3c41187a5058a0cac0cd83c51aea0e549e686f306fa164c1ed83c107c612049c381fd0a8e083c0598427013a32522cec32b0cfe19e49c28d89084e16729c2c1d9048a01e40c2805101561c4c40987890e2220943a8872b0e1e208c3d282c506560f149458d7504aa363a945c19b00a20e54379837d078212040ff8547035e109c68e4d75833601446b9854709020e142c9863b1b1d35ce2138d8e8de701441ca837d268610da0ecc185065601e40ec86f31a1e4f0c945939c9a1f349c2088d2a8de7066c211854709020f641968321005a0b9c02886c10de64b749e1820d248a093c055870f0e26208c40986fb0f1235d468793851a21343e028837d070a0e3c2d18d0e8de7066c21185430a920f64196832107aa0f6c6938d2527160e3c3c288230f4a10dc69541d99ae61bcc6b9824d030a0cac03c805101561c3c38987151046204c3fe87a50f121db40ec92dd1a52349c995d2dd00a20c9c9c5932b1a56347c3228395087a4d0c1be538b833601442a3848106fa0e54695532b84a20c9c96e824d00a202cc695839506fa120429e8549265610f20eccd7306564d9497f81d9030a01e4688824d00a202ac9c2c71310261d0c38788230ebe093402886c11a7a078c9c2820f041606b40e95385849a09dc3228d7883b3093403c818500a202ac38988130e864dbc689927b1a7e078c0ec536f80f20144055871310261e240cd832726de4d1c05f854709020df41ca8d14a6df0c9c02880ab0e26204c3c4819b0d82168c9e683850902151c05f820d1a8606b49c25365849a01e40c2805101561c4c40987891a523414693925d8b464f346954d73865635cc6c4939b1a624b7468e82e7248a061403c805101561c3c389882310261bec3c493291a96078c6c0832724ba4d8e1ca8d8ea4bb066c02886c106fa019c24080310a8e325492bc0bf24ad35ce0cd84270a86152492e92dd04be18dc69393630c7a35cc69787850736208c3d2843d1a55497669d92b924ba4d8e98e8d7726a7103c6bc531d882e10446c152b9847e0924683525d9a76109c0c2807900a202ac38988130f121d0c6b98d272422096c9a0521180a21b046888d271a7a096c10681e3035a07526b9c19b084e151c240805127660c9c1c2837d0b260e549dd863a9a77109c626c67f0cf2167612a85b10c750cae6b9832b1afa34ec62692151ace4f8c6ca859d048e107c03c8051035e13cc2d1921123ed48566268079030a0b1490a522f8d9e) (q (ReplayFast.packedGroup 6 0x2e40d8819b0651332603c818500a202ac38a87fd0f9602fc0d8934727292a8638988130f121c44412872b0e1e208c3d28185072a10440d8807900a20df41c18321002a0f5c09e813907b60b1421b93290342168c6744a9980a21c44389882510261cac3c481b306f91d8e2128185082206c403c80510da61b3c36885650ec602ac1228249276634646828ce9044e15442038c8107c62daa3b1c42501720e5420881b1033601443888713104a204c395878903660df49eb8481065213d627a85991a32123465a44f59b261234664432b81720ca608a8185017e01e4360802901be03a4106813d02720b149c641b3830a06c403c8015064e04f416293b283634c840d881b31af106c60d884f50656066c2a381b30ec62a64625841525ba120403c8329054631446938cc1048e4aaa54cc19b0d9e1b44360825f0c6e357c18093e90cc11d8e0d9832b033613d40d8876318960ca43c786cf0da219746888d3d03c619144f4478f8a86151c36986790d9e1b0412983010ad20c3c24b82ac8ec713d462683290e331b3c368859f84c24a5a194c1b30362357a0d9c4f50362167c0d983290e0a473c6b147058d9e1b4494543298366167c27a81b1065601e402883291896107c38287810f12204c38980ab026a19e433f85b51a2a168c93243298366167c27a8aa10f1e105c38c838f06520f641968d6e8e3313d42cf81b30656066c2a3848103621c64550819b00a21b0431b863b0c7a164c6b18d151a862a6418081e307020c0c3b14aa19a2a08f46a1478f8366167c195819b09ea151c24081b100a21b046b18261060218dc31d83030c7a164c54c8d151a860e140f187638f1e09ec3b8876295330c84193928e8e3309846b141b38b3e0cac0cd84f50a8615242a38481036201e40288411072a06cc96e83d11896473c6918d39048e191421e87ad0ee21c640558135245d0f4612f8a9883670e54208859f0656066c27a85430a92151c24081b100f201446b58c4b0f022a8409a80ab03660f42550c6790cfe16d45504d6b872a10440288a990472098412d8d231a1a34e40d781e314f64aec1be4a7b8f0a1e3441187cd0f4a1d1c21e81d50c7a164c319459f8362167c53d928898a304c40bd927d054633ca53dc59f04a2066c19584f50a86455c96e85490a8e12040d8807900a210441ca8a99189629ec6b08d29048e33dc151817b2556330a53dc1b100a213d4195819b0a8e12042a185490b3e09441ca8a991896104403c86d30d9e1b04193837d0f0a1e2441188130f4a1c4c21b83e307823144055813514f6324626c856898a34b741238c8501b61d3a54cc4110c6e18ec31e85931531167e27a81b1065601e40288c4d1896107c2cf8c510e0a1e244098713015605ec67d4705883e066c2a3848100a21c14190832707b249ec194838298a3092c68a4705883e066c2a3848100a24d441c2459f836213d46268c4b083e0cac0cd85430a92151c240807900a20e5438283d10b3e168c6288247015605ec674459f80a213d4195819b0a8e12042a185490362313462583950e0a0f4420f86790cfe16d403c859f24c93146360927b0b460f64682802d25c12a661c1914508790f4620f870f0e26208c40987a50f1210dc1be838307b60c841e8927a8e0b0e540d884f5189a312c20f832b0336150c2a48547090201e4028832706fa1e143c4882310261e9438984370782452c2cfc135015608e412593ca89eb06c419586cf0da2109c62584f51abe35e42cf8d3d0cba473c3228d1103c627a22cfc19b017e1b040d893ed09eb06c41958427189619fc33c84f51ac6167c6a191cf1a2a16d42d1863f83c6277a2cfc19b017e1b040d884f51ac6166e180830f1aa513d60d8832b084e312c21186cf0da21c1427a865d0b36473c6b08d390bd2191461f459b8656109c36786d109ea19740d88c4b0e0a091c1ca8423081a01e409880510cfe19e436085b509f617a40d980ab026a2a9227dc19b00a234fc689927b03c6494a0d9c71310261e2438788230f4a0e540288327279a0df42d184811a0e14f432281b289eb06c41958423153213d46b082991aa113d627a81b10656109c62593a10e0913d654c832b084606c427a8d6105464a4227ac40d00f206c4195842718961c141238051026a02ac38988130f121c3c41187a5057e0b1c54c839509f613d419393cd06fa166c2cf84810a7a152431f843c953306c41958705084602fc0cd86c1153231446b08301061e3542628c32b084e19e433f85b50362312c05f819b0d8217a454f85a31ad52a660d8832b084e312c3828247081a02fc03c8051026a02ac38988130e864a049e547058656109c0d8870515324b748e78d2295330cac21386cf0da21c1432e83950362312c211840d017e04c433f86790d8216d43838209041e2a6409a8aa1a4ca168c9178d0695331e0403c805126de34fc68981e30c8a47923c0c2410496341a383c05100be347c68281e30b462a82382c1b10e0a4b749d68d228e0b06c419584271896108c206807900a219fc33c85b50e0a2a643838781044e3414125925d25321bc2383c6d30da201fc1f184070e0d2a6693d92648e0f1b04540470583620cac20680bf00f2066c36081330e0e1c143c082271a460c041878d208f034bfc64247078656108c97f8d288e0b00c419383e3010e1c1c3828813104a) (ReplayFast.packedGroup 6 0x98c2cd939f01560f2c6af459b857a098c96e81b100f2066c02883950b3629e49cc80ab0e2220943ca8d511a46312c6b38d6f0a86455c6b04d518e26204c3c48711104a1cac13192dd036201e40cd80511af6151c2a1848122ae0df46a88015275d35ee90a8d2c94f30e54131825125ba0f4453c8d6687a30e540cd80510a8e150c240854907a129e60d8805f0d8234b49ee82c514f236122cdc2bd04c6094496e805d036201e4028859b273202ac38888250f2a0f2c6918c4b1ade4d7c6b043cb8e2a1ff43e5826325ba06c41e5459b8362166c6798cc98a5233222cdc26304a20af431d85930c6e18f496e8395036201e4028805f0d8235ec2cd8ceb01560b140d98a7994f20f541ec834d076d35ee9bc932e857b098c15e8cbb85320a8c65d4d6f864e4df26b6c37d002a0c9c6a9c10d198534863608a96997b06146af42bd857a357c13192dd057a06c43608d2087971b0454b8533058a154467542bd84c60af40c28183269e32f215ec26325ba0f2c9cc81b100f2014405582bd0e2220943ca8d531ace312c2118d61064e452a6a9c26325ba0f2c9cc807900a202ac38a87fd0eda1c4441287510e560af405982510362354c162813d002607e410793889aa74b7469684231aa31c543fe876d0e26204c3c4870f10461e9496e9329265634a215ec3cb04c606c415e934f0a5219e434084a7272e32f215ec07900a202ac2948429016606c436093a90e2a1ff43e583bf04c609440d885370a6612242a582bc8797098c96e81b10d82109c67883cb1a9b357c690d3a91a4d33c60c281871acd332636986cf0f1f154489a43cb8796098c96e8d211a9a13ce0d893aa87971094213826325ba01e402883cb09e602ac2cdd24f19e513ce1e58263072a0a7c6798cff1966123454c43cb84c64b740d8807900a21b4c3678565079602ac5fd85511ace091469643cb84c60e54128870f10461e940d985930c6a18f414f932f023a331a0d9c71310261e2438888250e564f349eb81b31ac1098e0cd8263079610342798c4d2526471a279c40d08221e3c91743cb8b360f2c131819b0f1e13ca2cdc2630d82094c0cd859a87970f2c13186c104a6066c9f544f399e21b4c3678565199213ca678c19b04a61b04180830f19e133260d88d508797098c0cd82530d820c0418783cb02f633c21e5c3cb04c6471c360825303360c041878cc91a1535462a88bfa9993066c13182530d820c04187807900a2092c2d18cbf03ce35621e5c19b04c6094c3608301061e354c131842719921b04129819b06020c3c1e58d4e9993061c9f143cb84c61b04129819b06020c3c685842704c61b04129819b06020c3c1e58d569913090c8f543cb84c61094360825303360c0418780790796090c6648d51064e32249e64cc98d82164c2cc8635050a08246974c898d82094c0cd8301061e06c403c8787104a1e541e383e31a42089c64443cb872a0144055870f0e26208c40987a50f121d0c1e593d7002e076a1e5c2530b26166431a8d010c7a4cba131c2630796358a624cc4b189234325f9c15526f50f2e13181b10d822a5c1629356865316646c642638796098c686832903622fcc6268c4b1abe312633f867919912fce0d88079084e108c6af8c4b1ac2168c19393cd22961e1c3b1c8250f29098e13183cb881a104420a8c4d1b01098e1948263189a49141e546f3849e03021e5c19b0a8e12046268079030a0144055871310261e241e58711104a1e543a8872b0e1e208c3d285430a9236046248cc1092e35ec1d3843707b61bcc1ea8d768de706c403c8d6f07c64df464682271a4d0f2e02883950ec5098e0c28329036201e4028842708464914055870f0e221c4c411882510261e943ca878904c634446898d1d064e2fcc379426380f2061402880ab0e2220943ca87510e1e208c3818423017e06c43609253072a098c6bb8d6d07960f1c2f480091b25494e03c818500a202ac38888250f2a1d443958679084e19fc2da8423017206c49298d771ada35bc1e3525380f2061402880ab0e26204c3c48711104a1cac0d8819b0d82494c162813d1522037c00a80e50b460df49e78ccaa4a74ca497f9364a45f104c6be51df80a202ac38788230df6019c00391f686f70a1c060432986520dec6af514ba6fa0f1c69183e3044e322a1bdc32906f544d62b28bfa86f706c43608a97058a0dea6c9cd27044e0824646820f011135b612480b300f20f6c1ee83e31ada323411380491a4e4d2c04e4d6f830a01e41e2837ba5fe349a194c1b10cfe19e41948c4d0b6a0dec6868aa118950dee1948c4d248a104403c8051030a0dec0554bf3a6fa0f8c682822719010dee0288411072a313438988130f121d8c38888250f2a1cac38788230f4a061433c867f0b6a06c45f9837b07aa0f641ed8321087249d49eb437b8d9e1b4c2b28395082206c403c837b27ae49ec2d183cd1a3233a430e932e97e71b3c369856503621b046ca8d03265215448ef437b836201e400a832706f604e467b81a117e51d8e1be838306420c9c1ec927b1b110ca60d8867f0cf20ca46b38d0d030e1d8c6258cc98b6a2a862d18c068ec710440d8807900a210946b083270ec64f342cc8d688ec71e1c3c4882510261e5438983c701560f8c1218c8b044e348a194c41100f201440c28763248a10a40558711104a1cac55084811992))) (q (ReplayFast.packedGroup 6 0x13cc360826106020c0c0d9807900a2078c8f587470e821f3441187170ebe02ac13d81870c7a314431b44fb89e609840fb81b304eb066c36083010606014469592dd23e6083468a820f035a078c11e827489e706cc6b184f309f5167e240854689f706cc38f81b31a2a07dc0d882bd83c6271a0fbc1b304c6350a0d9c2630366103420884151b021bfc38c8d3d082a10442078d8103621b046888d5f1aee078c9e18a791a1d074e0f186ee836707dc13186cf0da2074c32e81b303620f346c041f784c606cc69e41d38366074c0fb82991a9d07de1318d3d0e3201e402884271a2235f40f1823d030e4a1c05592431a4d074e0d981b10d82074c96e8d4c83a706cc65e81b31abe098c36786d10cc201e402881b303a608fc0558711104a1cac0fb8263036218cc15e82c5027a004c6ba8d10857b06cc0e981f70c6e096c38383a91a5d07de131807900a21b0405f842719e234446af824903c602ac38988130e8607dc2c986350c7a4794107820923d6349a0fbcd1100a2493490841d384c634f20d9c263036219fc33c86cf0da206cc32e81d3239e471c2da83cd1542341a0e9c2630d9e1b440d9865d0362074c96e871d03ee061454441f78366074c96e93990362098c38e81f7072a01e402880ab0e1e1c4441188250f4a1e5415e8c4b1a4619146b784392722358215ec1b303a64b749cc807900a202ac38888250ea21cac38788230df606c413186cf0da2197438e839509f60b143c041d384c61b3c36881b30cba06c403c8051248a074c055818518960f3469c41d3a48a1b3c368865d072a1c3c389882310261bec3a182bd079a01440e98d1c857b19e433f85b51a0e2a846a541b383ee098c36786d10b3e098c0fb8705033606cc0c28cf10a8e150c24085491ad506ce1ca826300f201440d9933d01561c3c38887131046209440986fb0e561d443a182bd10ca0b146868a9583c647aa432c2630d9e1b443308780857b01e40288263267a02ac38988130f121c44412872b03e606c40cd86c1260e219409e80df002a03941be93cf197106ce13182bd03664ae411e8d0c83670af40fb839500f2014405587072786096c9a081b28e0f01e402880ab0e26204c3a1870f10461bec68281d383c6019c00381d2857b098c69c8d1f2786096c6a841f784c606c436786d1057a4b740fb91cf0cba1c74383818519e2312c69184230c8a35842f48c088e0f06c413182bd25ba07dc8e786cf0da2197438e9399072a01e402880ab0e1e1c4441188250df61cac3a887070f020b14544c3cd18951e060d8807900a21b0409e8a95000a004c033826b03f11c763609307152d1c1e36786d10cba347c27dcd31079b191460741f7857a109c0fb8cf1054648920fbc425084e0af496e80bf072a098c0d8819b00a219e4360868109f60c0418182990546129c38383cd04761e045eb81f715110f361ca826300f20144055871310261e2438e8d6d0f02355c1e693828f0335142468cb88e0f34b46948cb7064e48742468723261e0df227dc425017e098c03c80510d9e1b4427d933d153113ee21282bd25ba02fc131807900a21b3c3688d231a3e08fc54c42bd872a098c0d881310cfe19e436786d1057a19742da8707030a061c6258c0f0c8a341c6a28d7f0b46108c60185e909f51c1e13182bd0f0201e402880ab0e0e1c4c40987431af6471c94086ee9af70af4383839503e6098c3c081b11af6364c9d58d0c9b2701e402880ab0e222094395870f10461bec0d8813103c6477c03385a3000a312c988813c9af74eac69c4781a48a1e048e3470784c602fc3608131072a0af48f686790cfe16d436786d10cba1c1c69842bd817e0e54131819b00a21b0421382bd014e061c6788d191a8a0c040f183031a424f246964d21817e1b041068209035a083c13a42bd884e098c03c8051057a348468c8d4503c608f405592431b2534861318d7b03e6348489ad2a90486341a690cd7b033602fc36082bd06020c0c212839504c601e402880ab0e26204c3c48743226a0f348e48d12879b01e402880ab0e26204c3c48711104a1e540d88327279a0f342c992a103ea348289ac0511a7e0c9c1be8d37091a0a6c65c4d7b8d8202fc0cd82bd06020c0c1ca826300f247b46bd4d93817e1b041ca819b06020c0c6bd8209041e109402880ab0e26204c3c48d7f2542479c2c981e3279a344a6bfc0bf262d35ee0288d1f1a0a08f40f180ab23be4ed438742bd884e02fc13181b10d820af468c8d451ace078c9a38d2d14f30b144bd42bd817e0e543608a7923da0af26a8c26300f2014436786d125722a6605581b30b26198431a4a79884a02cc05f839504c601e4028933d01561c3c0d988230b261e9431a863d087213cc1ed8d0d1ac234e41f183dd03c64794645921b1ab90af62128263036201e40cd80511a3e348c11f80ab0e222a644128481091a1cac1958cb684c7066c13182bd14f235e453c840d082e10746c58d8322ae150a53cc40d0822103c917854322ae35da15ec2bd04c6498453c4c51884e362a53cc2bd1ac606c436093a9057a1c7c131459b8d82358c9d48d2a857b098c15e818518a10f2e26c8b2c857b0af465d8262857b0af4131807900a2166c9cf80ab0e1e208c3d283cb14f2357c96e81b103361b046be85431b02455c69382c5152617a46bb4a799afe35f21e5c07900a2) (q (ReplayFast.packedGroup 6 0x33743828327082e0aec0d88cd3047e033c0cd8679199e078c991825b19a206bc3a08547101a33844e2c497055d20360cd85430a92151c24081b100a20e641be8a7b19bd1d060d88ccf03c64c8c12d8cd1035e105c03e823f019e4a9402886c10dfe02ac8fb870f0b26208c319875f0f4a18f413b8cdf03ea0e5421c83c1152d0ca615d819b0d820ca48fa814f01d6203415d86c1017e066c194814f0052083454c80eb23ea06c421386ff017227140f085930e812a6699e93491a3d1d063a08d8d1a56360c6a1807b26d529e664f8cc4938b0aec1948707a3ea4d32194c1b1084e1bfc990840d017e01446698cdd19be338c66d823f00fa0af41ca80ab0b261c3c31a88230c7a1e949978ccc857706c40cd86c10576335c4e292be85770ca40cd86d30da20aec53c92dd04a21c1c43283d507b24edc3a74a79857606c40cd86c114f22a641ec8cdb18f700ac0a74a9986520aec0cd8a990e0e093c623c6c10336053c07591f5188e179c360819b029e03ac8fa81b1254a17a438f4c478d82066c0a780eb23ea13ca53cc329248a0aec0d8819b00a21b0453c85470902311c1ec802d00560c848e58ce7199e49dc20f83850f1a1f343a392e1036201449408cd0988f066c1948c9715334bfc4324a798cf20ca433f85b5248a0aec0d8819b00a21bfc53c83d900560c8419691cb19b2339c93b838f083e0dfc45a878910261c4c99080aa94f319e454c8c4514f12a6619481b10dfe491433c8a99188b47d41574a9981a24d840d88ce7199e33742d182bc8e0f1b4c360870690cb06c49c042bb865206c415d897b0dfe219496e93351af24b7453c91f50d82066c0a780df12f610349908d8b198a34ac246807b246129e60d88cde90cb0aec4bd88651af125ee05f81b1254a066c3608d730846337c6c1814f0bd200a41068d2a90cb19e4194867f0b6a0aec0d886811b1e337c68a8d8b0b4647d466284a7091a2f9a15dc2bb1531203653c8cc0901706c466d474181a2103415e85e792f6330a15dc3290576178e0cd8c968a97331c08c8cac89ef17a465b44f399960bbe08c8cae858334c42d18d048577034420680b3017e06c495280510d723114673824d09e64b749108cd12472179c2f184230dfe338c055870f0e261c5441188130ffa1e943c4876d0f96311c17785330a6e0aec160854b09eb122c244880c89e706c467392a50cfe19e42da8ccf0b464bfc91c8423180e0f460d88ce7199e168c33c867f0b6a0934068840d00a21bfc2148ce3116a02ac38787131046204c3d2878909ed0ca665382550362066c36986c10652219419483d1189a095431b81b1033601743a7919719b60a1c97443d184aa18dc9908411072a31341e881b10dfe4b7402e863d2642066c028874f232e0a1c9748ce326ea3332194c329036219e43408427153213cc66f8c5123ea13d466244f38362109c21283290cf21a042798cdd1b0a47d466184f5894e4e5a279c4f525ba06c421386ff081a02e4990825503361b0427991f5029e00a407581e10b260af4122871f8e8232da279c4f525ba06c421386ff081a02cc990825504ca334412284f3057a0f6c1ee83e30b26336463d86350092027414292de89eb06c421386ff084a1034990825503361b0427a8d130e3e33746c2824900f6202a27ac1b1084e1bfc206825503361b0465591f5029e00a410684f5048a32f61248d0489eb0c9c03e83952642014415e80ab0e26204c3c484f506f932ae0d884270dfe10349908ccf04920af4654c59919c90ca61948ca78362329695f8cd70d82066c4e2c14f01d604646524329a64209540d8819b0da61b044e2832910cb337c383d20d029e008c075886501810ca699089c50362066c36986c106521c1c66d920d029e1d3c07588648e0f4c844e28c4c8653095499089c50c6e18f431d85930652091403d81b100a210441ca8c4d07a21bfc05587070e1e1c4c41188130f4a1e249ea8439272236124e2c1b1084e1bfc212840d0652091412a819b0d822a644e28cdf23ea053c66280eb193f04646554a998362066c3608a8999b647d40a78cc101d629e608c8ca6938b06c40cd86c10e0e33748fa814f198603ac4bdc1191951202e8fa814f1986037c901432986524b74405486581b605da405c1b119a21e068fa8cb70d82066c0a780eb0e83046464f471d86fa1bf690986fa8653313437e82550362109421387410e3a1c7c37f824906511bf606280d10df90ca603e840d04aa06c402880ab0e26204c3c4870719be314419491f5248e331238ec1b103361b0466d871d1a4d1d060d8819b0d82333c38e8d048e3f06c40cd86c119ba34a438ed241029d1c1e0d892a5078213ca37fc189031a331c8fa8ce289e701f41ca8051057a02ac2c9870f0c6a208c31e93d2857b014403e86f12799098e6868c4b0cfe19e42da8d5f0b46300a0d9c80b0efa1dec18641b1836206cc03189c683a748643c341b38362098c0e984f30366471c8e781f7057a4a0a13ac05127c106ce13181b303a613cc13a840d015206c403c86c11a861c1468a81e323ba25ec0fa89c484eb09d46a144fb860a29b20fbd2351a95074e13181b103ee13cc27d91cf03a6271a377c05103c6348213acd2b04b209d227dc4f303ee06cc13184fb04761bbc03c8d1505461c146628d7918a203940c192028ddf07dc27d823b0336) (ReplayFast.packedGroup 6 0xbbe6268075014a109c0518275058206c467f80d518a10b066c180d519ed09d66b180d519e506c627c93aa8337006462f80d518dd029e33f86791a4e16d4160935480eb029c9108ceb1a5234c420d8d0500aa029403a80ab01aa34aa03acd310836341402a801918c6037438988130f12349c19382c11a560dfc1c383891a4a010c03a40a780b631346948d2b081e341402a801918c602949108427014e02ac0658c85015300f494240a79a52349c1938cd11a5a13e4207801918c6488438888250f2a0f1c1ee83e31a4a32140219284814b029412282431a19029665e8d2281474954213840d244202ac38787130e2a208c40987fd0f4a1d0c3b680a3014a103492a80ab0e26204c3a180a7199e336c0d78ca903b5029e206925501561c4c40987430e2220943a8872b24aa109c05982550516083c05382c51a1a357c6b481af0b32076a053c1f9002606bc09e8d1309f23462052c30324aa109c20680b300b6029c9a28ccf19be338c0528cda814f4954213840d0166016c6868d631ace357c052c255003206bc0ed85930b3218d431e8d01265e31d4039c38700e5028e38a87fd0f961c44412872b081a348c6948cd11a5634b467584f90aa214c4240832a8033006465d819b0d820294051814f00560f6421183cc8147029419482ef0146029c00c81b103361b046678cd30152334412c8301041a0c0c01686ef07b102a619481b119a6333c0f180a519b60bbc05480a3014e00640288275238e49dc92686eb072a337a13ac2ef0146029c00c819b0d82098421283010c6e0c0c31e8274814b00640cd86c1014a053c014923f014a47d400c83d1238e0bbc0d892a5253217a494d43d180320ca41e684270e310f368fa82ef079a04740c58cfe879b32cc0c08cc6814b0ca417780a3014e00640d8819b00a21b046678cd303c602948f98259041a083c18081ad23f902960f181b119ba0bbc05180a70032066c360886519a20984180830304ea029431e87470c6a1f342c9878d19be4f3466d42ef8bc6006499083d10bc60f3419480190362014433f8679199e336c66981e3047a0bbc8e385b5083e168c998884b250d0f362f18019079a0f4614c81b119a90f3600c8679079a0f448fa933908774bdc18782ac87a303340d88ccc879b00640cd86790d820f3411c830107a247d40a782ad00520c3c106913525390f463608019033608e418081b1199e08f495b8cd2879b178c19481b119a6337466783cd081e337a1e6c1e30362337403e801900a202ac943871327b23342194c0190362066c33c86c104a60c0418792bd055900660d8801919490aee21387048067105c6af4019857606c40cd8051003200cc02e92dd15320ca41e680a301521bfc211854707b20f54376848106420cb41ed91f5092e334c66d8ce71ae20df466f87852286179a1e6c1b10336014433c86cf0da21b0434083d11b0234f466d8d27019e47d40a7807b00560f641eb840d08460f6c0558d790cba35f4253870f0c8a0f344118bef0f4a14ac21d43d18336014436084f707a2053c99c802b01d60f641eb840d08460f6c3c084f30c5202ac03d8cb7112634b2314c70f10461e9453c85e7872a191421c43d18362066c0288cd31962488467380cf083e02ac38787130e2e208c40987cd0f4a1e243ff83d107b20c841968cd9071e0df4240848d0a8e338a27bc1b1033601448fa8cd32442339c067841f01561c3c38987171046204c3e687a50f121ffc1e883d900560c841968cd9071e4f421e8c1b119ce107c66980cf0d9e1b442118cdf0cba338c31483cc86531094382403380320aec0d8819b00a200cc05180a90dfe108c2a383d90dda1204190832d23ea125c66c8cd319b6333c6b8803503c61c7403340338362066c3608a890576006433c8c4525720bbc0d8805119ce334c6679277083e033c0f1933100660f641968cd9071e477c375800f03a900ce0d88ce7083e49dc66786790cfe16d4211803319be0f4444f42ef8362066c028842527860f64015832d239633646698cdb199e488401a838f019e078c03386fb10461c3c055841119bd006600c832925ba2194360819b029e03ac8fa85e700320ca496e88650d82066c0a780eb23ea06c495292dd09ee017c17785e922610ca6194870710150ca600c832925ba311c43244f789ee332a2a5cd3f1a3e17a46a54329857600642f186790cfe16d40d88ce7199e168c0d8863f19a500ce0d880510d8202fc10681ad23ee075437f86eb072a25ea00cc2bb06521c1400c880b23ea1bb400c880b23ea066c360814f01d600cc19482bb0d9e1b442a586610c65152e194819b0a96151c24082bb0032202c8fa93390d82053c075874104b6037c95c80510b2620340f1871f249a01ec0d787471aea1f343908d53081e29e2406c2bb0f0332e408c8ca28a97006440591f503361b040a780eb00660aec1948019101647d40cd93390d82053c075874104b64ae438f87810a96179a3c0d35d0c65152e0d7807b1aea10642a547418d9e1b4494b401986520aec38283290e8247d437682bb26721b040cd814f01d64c8c12d80190bcd1bb60c4817f19650066193841700fa4ae4360819b029e03ac8fa805101561c44389882510261bb43a18781003200ce65a811919390066360819b029e03ac06f8051035e00640198a9519451d0619482bb0362))))) (q (q (q (ReplayFast.packedGroup 6 0xf4209accf31ace13e436786d30f1e358a053cc0d0c3a301a03ac0a700e64ae433c86cf063a01d409a8d131a7e33dc02a830501a607646c28197055d04d603a8135032e4d3209ac6cf00e60c7405384f7026a341c67681f71a8a01540d341f98d8229b453884f90bd2365203ac6cf00e60c7405392b900321b4c03a8c6d1a2634fc67b8055060a034c31f81d91b0a07e467b86d3191e05cc33b41d999ee061403c86c1264e02ac5718a770e1e04cc411873d035615446c140758d9e01cc18e80a700ea076409a85330a9600642d08c5e8a974ae4182854b1a3a1b3c368865d0dda34522a5c6d30d9e152c0fc818500f2034c02a841b01561c4c4098789060a00642f185470902492463545e380321b0405f8209041e48aa2a5c0190da61b3c63b81f9807a03642a585430a8e07e42b4454b8d82495a299d2b9030a01e43698173268e02fc2a185470a9212042998ce91a064c7c63f8055019202ac38988130f12492467a4533830a01e418280d30a6632040aa88390bcd14ce0c2807900aa179c0aa8c95083602ac3898c8d10260c9c2d18789070904d63678073063a029c09a85a10032317c2a0933e826b1b3c18e86d302e64d1c05b80b1026a0c144378532826b1b4c0b9813519fe4dec91692948a670c14299841b034e19dc64945339b2a325427c8155121104d600c8c5f026a31ca0ecc6cf063a4ae46838ced03ee352c02a81a71a8a18a402a818500f2321c06380ab0e26204c3c49347017e151c240924a834f4ae40c2807909f22b8c0d481a70a6602ac96487ca80eb1b3c039831d014e4ae40c280790da2152c32e92550dde0b140ec85e30e2220943a88707035e01d2383c6c103fe17a4681830514e619246cb46ef9a6233ac69583050ddb1914580467782aa245a2cec0190d8231dc6318c5f0bd20b142ce454b8d82152c9838aa4814f029c12d9346814f029c05e80bb0c6e01cc9ae40a780e6029c31fcd29058a34fc367831d19ee0c1431f41f980b207e231fc6c114ed18a600c85a118c9179e0d5891112121cfc1e192ee89f71c5405544f78d9e01cc18e813b0b420f3636986d10d8208dc0b983cd058a13dc27d84f919fe4d6464944fb8d8229b44f78305042631fa27bc6c119da321c6a2815509f223e21e6cd1f190a33ac6968155060a13e4484413b80321b046318c6518be150416284fa814f04ec68282c500e6341c1e680590da61b3c360831d014e33a406c803d060a29b427c84f71a31178e207927e80db0e1c03645a1807a0164942413b80e60f3402c92b90da61b3c18e80a701b200f409d84f7884e150c2a3856903f31364036413b81b201540c2807909e60b140d7859b0e222094395875103f2083c93384f702a204ec09b80e51ab5166e2cd8d4319f6362c069931a8b37103c05580d701aa33b227bc03d01b2016436986790da21a04933809d02e2498c20080e90762478a279c6cf0da6159468f8ceb1a5a34ac18284f90aa22b72053c6cf00e60c7436986790da2101c0b980a7084e0f462a18547138a15a2053c6d1046e1b4c36786c10aca0f4416280a709f223e453f8a8f14da27bc04181a518fd0f4636786d30aca347c6428ceb1a5a34ac1f183050aa22af21e6d2b9030a01e400c8c6118de318c632805501ae103c05587150ffa1db40c2801918be0c149a2407380e600641138c5a8657358c6b086d30da2322c203817307c605544964263815e02d48ed4227808245f20fec0190da615046398c5f2756318c1138173026b2fcc62a40a78d82324c67f8d8b02aa0f8c47a407380e602f462680a71ac2312c09a85e925fe348a09ac6791a1a02f46268c4b1abe168c00c8c690cfe16d436986c104c62a7c099895d258a05c2053c67900e602f4626867f0b6a029c6c4927b055e360c36986cf032e33dc2b28d850aa2305a053c679055e01cc05e8c4d01761b040cb832b03fa04d40538d2c826b083406e8134865719e433f85b50032318463b8c6b0a822a82177c48d16bd01ce97f8072826b009400f806a814749ac04440738cfe19e43608073014602940c28d611a1a348c62585e90b6a357c13185a3026a2a7a051c0a319ae34ec37f40a39a7633c203ad3a31a3901ce33c82af00ea028c052807305dd0ca66b38cf30da61b3c2b28d630aa22fd2177c6790cfe16d417780dd00b61b041948d611a1a357c6258c490b4617a454f813312ba488c0354329858a168436986cf03fa150c2a384970ad107f616286c126e606c46ca40a5a6fe3262039c07501460bbc20680b300b60294910867f0cf21ae436083290a5249542da832b1ac2314c6898d770582362416285a301562a443888713104a204c0fe878900e60dfa195c679014619fc910807505de16d492a840d01660294360832b1a1a357c13a8c4b064e168c05585e90e26098c54f881302661e244ae837f070e498a195d255081a02cc36082c503b20cac54985e91a0603540558711104a1cac3a893a7027507660ec8d7886570b1492a93a3081a02cc02d8d1d1a0606bc06a80ab0e222094395875103f207fc10783c123c204dc00280e324da32bc64a804525090ca61948d6127ca3612194c6cf0da615941948d6727463652194c4f90b364eac6798c4b0aa217a45fa42ef803219fc33c86c118c231a46368c77058a17a42da867718d5028e05282ef19be333406a80a31899) (q (ReplayFast.packedGroup 6 0xfc8aa47a18f4204522f3d2290bcd1e8634f82a8814701dc051479d80aa47da3ccc055197d0af620b82bc8dd7015c375479580f64bf23c9c0d125591e46209932e8f1f14a44494789847e4cca3c2c419248d000606b80008f031b048c1477d88224f5a2a0c0190a810e961d383a480cf014403345f58d7617d22f8c6bb0be117ce35d85f28bdf1aec2f745ed8d7617b2282c6bd0a09140635e850089fb1af427e45878d12161a2c4c6890b1104de03c8136811301dc044413980f204e209ec07902790e0602b838086ff015c1bf408580ee02121e4c07d07910df602b837c870b015c1c2438380ae0e0a0ebc05503ad076e02a81da83ab01540ea410d80a604321e3c07d078d021e03b8086811701dc04544618d161182232c68b08c9118e345846288bf1a2c22f41ff80f607fa353c6870d4d140e35e850289ff1af427f477b8d7a4462166c6bf05990b2e35f82ca85931afc16446ab8d0e1aaa22ec68b08b91dc616f910a8b171a242c545838d12160a2c2c6890b091dbe02d922c8edb206c3dd472590361c923b5c81b0fc11ae641586b88ed320ac3ce475790561d5a39ac82b0e691d7640987ea8eb7208c9ad475190461fda3a6c8230f251d1e3be877a8e871df43ae47418efa1d3239dc77d0e751ca63be87288e7f1f643eb47398fb21f12395c7d90f6d1c863ec87a28e3f1f6439c471d90121fca38cc8090f411c5e40487908e2b20243f14713906a1fb2388c8350fd11c3e3b888008e0f1dc43d642e58f9a0b9237fc7cd0ffd1bbe3fe87ca8bd720942f546cd90661b32376c8310d991ae641486cc8cef209c366463f905e1b32314c82d0d990b963b582e48bd71da417245e780aa32222f2c6bd25f5178e29291a88b3b1a5c8df41e180ba078208ac05b022901be02c806e85ab1b0416a42d18d820b42035c3bf00d5166e0c286fe8a971a548d845338082452227bc01918ed13d600c8c7289e70064638443b803231ba1efc01918d90f3600c8c6a878b0064632432b8032318a194c01918c10b1e00c8c5e8583006462c42bf8032315a15dc01918a909d600c8c5a83fb006463441fb803231d20fcc8090eb50766371866083631b9c890419b89ba04ee34b86ae81571b9c89140a58c2e100203ac2f300db1f343b7406b806619e403591f5087501ae036806b24160374916829680e71dc43cc406d815201ae97f822700d600cc3608253061e0c040cc80af053649f4039807d003231846398c630832090c0d7828b041e07ec3a888250e22066c055406ba5fe00cc14d927d044e00646308c63048617a40368c76806700cc9468033027606c405280590da601ac94280af00e906c607592c5239504ee8fa8019254504d601583748153006463340a5807e1b4c36092ca80eb05dc906407380a6015465a406d80fa015400c86c104aa31bc0cd840f01561c4c409874300da076c0d681af041a318a036c01918ea166463540338066337403992dd014a336c193841704be335c66882452442337c6728393199a015c0bf80d501561c3c389882310261e943c4837f0b2618d431d863d084e4cbc671403380da358403992dd1a46488409a8033189617a4679801918d20174054832a806700cc679817b1a72034c96e8a991abe015c05587150ffa1f2c38888250f2a0c9c6918c4f0d9e1b4c35c86c11ac61c1421385651ace13e42a88329078e2a3c29885e50bd60f7c15f82c709e901b63678135063a01cc96e86c100da34fc67b8d29060a4da2038c1b5039d01b603981350d9e0c7409d92dd00da076416280750362017403586d30d9e02bc05985470a8615a426c807083b31b3c368865d0dde347a0d8c4f303620b146a28cff060a07e203ac6d30da21b0401f803d2446010c94a840911f223ec1e088f480db01cc12f81350d9e0c7409d818525ba2a64910805d0e0a02cc21383cd09e601d401e859b0e221c4c41288130e561d443c483c523a64b7403a805d0b2601b427b837f1afa35e467a84f9199104ee96e801918ca04ec15d859c826b04d400c822718d104d60ec8073026a089c96e801918ee4e8c6314135826a01cc128805d0032109c31b863b0c7a164c0fe8c691ac233cc0198d6304ea357c6b480dd00ae0c9c1c9837f0f0a208c3d2843d0872154c1ee8d650a6635720fec07304a204d4213863b0b2618dc31e92dd244206140fe8d291b060b046bb8d87048a015c208839301561c3c389882310261e943c4843d26860e0a299c04322a507f603992dd2442094409a84270c76164c0c2822703f913de20b935283fb0064631819b18de31ac63a8245081e015c19381a78726496a09ac1a7026a35820d3c1a703b300641138c6c834f089c0fe40758d9e1b4c2b286c100ae349c6be8d7919ea0b142a8886680e701d466e807319ae4ae466986cf063a333466b8ccf1932069c1e1933e834f01f40ec81a719bd0766069817f00aa02ac38788230ebe4ccc0f28ce4834f1924672407580ea01cc6b0807919e605ec0ec92b509ee34e46798d0d18961b3c18e86d10d8219746b186450a6647b405d80bf034d14ce0698055047a02ac38888250ea2348c0d785e903f64b8c4f044f79ac2359c27c8d67189633cc69c86d30d9e1b4432e8d630aca15443228bf683b3076409a43d184b618ea0fbc059008201ba0ecc4270d9e1b440d380bb252d069e36986790d9e) (ReplayFast.packedGroup 6 0x43290dc11d201d4856159805d00b61a64156521187363e926e8cdd103ca37527f0c1e703d23f82907c05d00b23bac76d81e71b5948367828db103ce3bba7bcc05b00b23de46fa811d200d482e02e92038aea16c2375c6eb03a947fe169820ca3df0c8c1c5837c8fd710dc3f587a8a3c300f48f04ce9808647ba3cbcfff03c63fa23cac0b3016218ea3aac3fb0e5f0cb41e946278792189c37f8796800b0b14109872f026e00140098ce88e5f1cbc39687550e121e540038084a3fb026489c809c827b13e409e4ce9847633a28fbc18301ca04328f5c45123cf0cd434251e38486076a32fc04d06e20dd423983ba8cb7196c36a865ea3c3036403751df82e62a44075814ea3bb1c743e151db822a0aba444c88901f220fa8e9c8170fbe160a3dec7bd02cd473e36086daa3931a3c35251c7889646fe34f8684a2d7181c8b551a9807e47628d2c343230715bc2c151798a4215928b5c33f0ba2160a8b0c3431939455e36c817302e2011404e51538aea16428a5c3f122931c843f251438d3e127289ac61d0ae617b2898c617012e08da88cc35106c600ba09ac01d0269442e30482df204309a41114ed58092028275ec6971b193ab66f3904f071e4142739c76b100939a634a8d8c9cc31464727c0f91ab9365e07b845e9b2b365472983dd1c9d36561f183e51f29364e121875a9b1f1a543584d8d8dc21ac26c5cce30aad362626d8d509b0f1cac22e4d858c1a1b6a6c1c3c12219360629384069aff174c8964d7d89be11da6bdc5e90c9935e636c82369aef1a6c2514d758a3a134c6434d738c561bfc9604d71989618a26b7c6db0c1a073a6b5c6871ad535b62b785849ad74b346b3c5d90d4d35962b785cf0b09358e1e084fc9ac3130c6afc44508bd357622184b108bd356e1e085f2900f201c31f4d578c7e1c542c14d3f8e3a17ba69ecd3f1a7a3b840ac8e729a7f34fc7db4d538df2117a6a8c6970d65353e0af81531cd1353637b863e98db31b43144d45994a11726a1c7df0d7219bc2c24d3f9daa057c7304d3d82a605547184d3b82b239ea69cc25703760782698c2511a4534be4d8899f067e264a0dfc1bf0d0934ae34281bf05ad349e88684b50a5634963df87d10aad348e0da81e09a43168c1c14d1f80fa10643ad4d1d87ba0fa47564d19849e081a68ac24f044a0822689c02b19b244440844d118ba2172c59e4d0f8c023322686c5bf0b8a16e459b4d078d3615ec2d64d058b96162c681d12b0d4d33fe29084d30896469267dc56f0b1133de027882499eb0f8c1ee8e3299e70b7c136913c99e31934676c6f7103933ae27c83c699d3084c04292d525e13396129828a99c71cfc3764ce1842606bc9784cdf809e00ba66cc57b19af1a743424cd5883e16541bf427b8c8a09ea669c2e7199b07cc168423384660a4e06d809c851b0a4c058828c99970bd41684a6b8a4e025c0bb48f791ee0b845354cc98ada1612663c4430956117a662c56d23fd330e37086da9983147436d4cbf8a3a311a65ec51d08ed32ee36e86b0997303ac0a34cb586b211fa659c6790db532c623b8caf8d061642656c76b0fe132ae36e86da86ef1834330436d86da00841bb4ca98c7e1bdc3284ca780920fec196836e994b1cac3764ca38dbe1b6a64fc5090aad315e2fd8c56993b1ec43ef85830ce6117264cc69f094d325e34f82aa992b0d7c649c44b08f532363718568991718fc38e85f299131a0c2c8804f065e0dba643c44b08f1320637186da98ff1b9c18d4c778e3e1bb263ac7d10aa931ce1af918898e31cac40f91a098df1f04636c7b308bd31ae0d4855a98d310bc30183f498cf0ce42c14c65820611f2631c5790aee00ba1bdc27f06f531162858c4498c309b410f4c5fa59a1a9262dc7190f8531660db820698a701f403b8c5298af01f403d8c4898ab20643f84c53885e0fd2628c2e1034a059a627c5e50f82312e40c91a0989315bc2f94c478dce1b6a622c4450a052fde02a878d24b247e492f800f03a92fd603e841b0eb52fce1ea83d9065a453a5afd2790f0d2a860f4832707361bf61bf86fd00cd2a7e029848d0f0a45cc08642ed847e0c14960806d05d92a6606483e50072022254ac0c915270f9401c80a2952314840bb4a8f9cee0fa48104a899d7a168c7584a7f8c2e102253dc04f039e00b408283748acf02cc05886368ac7159c36b856294f3032c01c83e9011129ce0cc854494db15fc34249ef8a4a1b6a4f0c5a102dd2716293809c92f701ec122920e92bb1edc1b748f58a4a05ca18ac3150db5227e22284fc91270a3c372831a90df104c3ad486780b606540604865803a4552425c5090c5120e612a828a906b183c36d48338a461b6a418c2c5030a04da417c60f2271204e0cc8812905b135422591c09057154c21b482986460df2413c04f06dd20963db83729047145c366481b83aa005c1bf481384c24582406c3e9010d202e2918478901302c40578300846b08d436d4801805a0dc23fec75b274a1bec98787fc8fff45a40e747fd80ce00241be47f7847a165c321917903a91fce246810c8fdb1d6c9e9473d84c218e20d5c73d03551fae68b80668ea701048aa45e78bce1d4a3f4c5990fc70c8c1bf47e18e8e1b323ecc6010d711f5e13083008f9b1e9421b47cba2d616223e2c41101451eee366874706111ede198832f0d091eb60c3875a8f47))) (q (ReplayFast.packedGroup 6 0x19329a7c4250c6d4d362e5934b8d724d2640b86aaa3d747ac1ec53478fde200c325534580ae028a9a1c69709ba12729a0d15507694cfe25a84cb16254cf601783a588a61a121cbc39707494ce62228c45266f1ebc22e533388a6044464c5331993a205a997c6d70cc14cb606b87ec8f9f466c3e7532b8dc61592994d19b18894c9e8c586aaa64718745e25321903e444a98fc04f08154c761ae840aa6370d6c1db518f850a463a1b4c3690815322e35d8c8aa62f06946715311995a1612985c5f918594c1e25f84c116854bfe40b86a4a5fb096c32d52e38b6620ea0b2d19f02c921de2d98876a4eb17348d2526b834a059292bc1a515fd491625f84c109562c8a796cee91e4e1544796522b987a1804614522184b618da8fec4b51ae11fae06887ea8c4f106c31351df8a42477a002c23f00093f8636091fc9543105c550497b830a25ea6e3c5b91b8d1e5e7f0879684f7035c13d4a9f83162a7a3fbc1e50fed0af606882bc9f7f17ec7df51b785ba46da448c39b11210e8693583a09ac3142c6b0413d830e04f28d2c5fb2349348620f8d209a2316e4688480d81962032629c60318a5487e30786608f2303543c8478f82161e3a3c4c0d30f111e1602b87849afb14746be514d83264a2289ac1930291343e01b927499f7149c9224ce78dca48aa66ec5fb19f5336e2fc913499a316dc6874cc78a22331a667c6df2299150603c807d19ba336c03d8cd125ba333c9e18ce70cfe19e497143298d820534015814b017a0f640c8803281cb1b0401280b7041a008c05a91cb2442016c02c82c104ea03941e6802701720f641ef841724ae0174194823d0a8213d42a384810306487c91852fb83264a2a6c4c6df1b114ba60c99114a25f095c897422d87fa08b4974809d003e008410380bf07a54bbe3398502a5d302c40598207005a0f4a971c5a30b6a22d2970c2cf06394b7e37c9116a5ab137c2b052cd90321a9a43ec4e509c221f41a28878a597135423b52c9a26a1fbc401864ca57f16f43048cc88e931f7c3a452bd8eb600441be4c558c02160a0ebcc552341001e00381d6a577194467686aaa573033c375438186460e02375c0070dd54ade21391e38332150a483c1af23c523de47b82d905ba241a546c94305ba2a32493c50b124d42fe85f90d30bd241927dfc34519f539ae7358fbf0c0618045c04fbf9cd6309c3038b8c9cd717e42fe85fb1705249e28c8517124d34ee7358d3b1f7d4ad628e84788d271a4c3488c3aa537173494d52ad8b9a17042eb8c22a5570e5487152a9968218745a252a58d3a4a8e2ba85aa874f0e9c2df85d9132d0e9e4cd85c3167d0e5e1d38396a4cf0b5c1128780874b0e9c70e83a51c3d0e9e93383a6a543378c6e581171b754a7694d8b390bb2265294dc5db0bae275294cc3450686264294bc5b70b9a172c59f4d0d9672343459952958c02162c739864ca52700fc8a85291836e073a8dbc50f236d4a3e34287b7251b15f4017518f8dca19720ddc1bb231d4a2e079814ea513108c2a152878516184414846358a421b8c93046338c6602fc31a528584a20782941c23f24db035c324930aa473012404c5211896212dc25e8bb8a3a7181c2c14dc78d1e15b48e986a687e7144c1f949c5815a006c4e280988b67016c02c85b3242248e46e35211a4da16cc02d839524214a06291847ca46b142c222845c8b6748d42d99281023201646ef5281822e16ca91ac5b3022e49b41ca92348deb1bd43554ce399c6156a93fc4550d0939ae0af81531cd51d463a8862aa4fb184c89c527b8cfa0aba873c26d05be0c32871d0e3073e0e8c87b50e3a1c60ea4873526da4da49ec81783a9205949ee93681230b6549de93c8084a4eb057c0638086a4df1a7c157526d80b216cc02d8dc5022e376a927c5910d0611f2709c39d1c25439602e869b0b6136de11e8db691230e4c92745418a5202e405a805b00b2009c01186810cf20b041ec91cb094e12342a088909b6f090c6f54db5903a1aaa2d9d0e5052a36d493685b300b236da936cdb500b20e541c98dba9b6b01649368f1d1b6a0ea478f526d852a4392920c05b21f31a0c33d84a6a1eb14ac44c50e580b243d487c90e51bf143e687a8395248143d685a805921ea37d2872c39b218d0eae34891a087430e8487283ab21cd0e861d083a321f149ae1c7839b073243b2933c399072a0e6c8805265835e1e72931c24324dd498630886daa4af016492b83c4a4bb07ec36d52578172017402c802707b201ae03583de9c3338641f28da6a4ab142c6af50f5872a0ea485c43a7a1ea0e9c1d490f8a1eb43d41d590f6a4a7205c3d88464a49f0e34706524d8ade17ec2c2524b8d0619ec25152498ada160a875c38f21d516ce1cd8f288b5f16cc33d85aea48f05f471152458c2e025c205480f8a4a203a921c327078d36ae6e68dad1b3205546d54dcda48636740ac8dcca487057c0a98d9aa48301646fa83931bfd1bf62888556800f005c00386fca473016c02c8dcb0726371291ac0591bc60e4c6ed522f8c1a1642916c6090b1548ae142831e9b67016c02c8db2a44b2d7c0434d8d8d323632911c6971b1b0adc6c6521d8886117276fc26f06193b2608e900c9b8737ec08f8dc29b673b2476f8db300b6016408b8dc29dbf016c76480591bad3b2676f811d02463b2276fcedf02323d228fdc1db23f6) (q (ReplayFast.packedGroup 6 0x6dc68c546f8d3a16c25b5c1a906192d3e5b58b4ea8db11141e084bf067a10ac22e83f10e321ed2a35c26d061951a625f833d2851519ea33860b0bfa28caa33cb570bfe286a3bdc4450ef52e9e6228b97078231025a8c44522392d3e5a885130a122d3a5a8cb510a1a2e9aa32c57519ad50b635d942ca8c72dac5988bfb28c61314a144a45939e17745984a1d948a17f42ff8a1c936726cc2fe85ff143d26ce5bc860b1491264e4d985c50b8e264aa31cb7f067a2cc2a30c5790aee513258bc2df0c5126ce58b85dd13650da6293861301260da2a2fcbbb09962c72a2dc4cf177549060a181410af215dc8b79241289951662bc940a97f314442858bf8a67f09a4183524585325042259cc410bfe299a256c4ad248a4cfc25953398a164ce2a28c1b728a112b6a2d9459095951762848baea8a35144a26545b97362ee425c8b14a8b312bc2628b1e895b2cbc2568bde9d933dfc7648dfa89672e8c2598b1aa8af4e9c17a8141022a0a9a86dd36508013196632836b06ae0d942928105038a436aa2ac42b1449514e2f2852b18e9513e2b9861d0bdd46363438d708a0314242aa87cf0a0131962928c65020a11f4226844f039a44ec056944e98cb31948c652418a864902a28c0b7040d513e04e8176a89b00bca25c1432815437e25e84d1163d436e0bb817124d2050c056802ea037437c86d85532035437e2a7854d202d436680c90d90aa2437aa24c0bf01660a3aa23cc3d04da297aa22c6bd0d76302a8c9c2d123261a12a21c67723364472a20d4410bfa17fc514544194c2182c5c85423a84617fc2fc8a64944b14ac63a910c9447288c2fe85ff0bf228929e1c4cd27855096a1285ff0bf2298a5b7cb6f0bfa17fc5134b6f94be182c5c74a45948a182c5b7543f8c1a32aaa1ec44b09ae11daa1dc19905a550e6309935aa86f184c9ee4c658c260d942c8868318c950d60988502a86719a42f654318d32476e16882d3037605040a191da8eb31d643ba830705ce0b440bb81f300fe087aa17c26d0eb2088c03f8176a85b1af4606542b98560d145c854298d7a4f5aa13c6b90ee60c32a12cc3d0c0a297aa11cc3f0c0a2982a10c5110a122eaa52ec6c1251d1ee666582f50f71288e5118b8d0c162972a0fc5150a2624b2a0ec32d07ad288e301860514452946a0e86050c022942a0ecc270c122972632c52306ca11f430993650af20cd4a0583d901d602f46328148a83729843048c2aa83318448e7526b8a2a49aaa0bc6c1238d5056128865896fb5054286850916f950565fc851316e5504e34e857d0d0950460dd82d0a80f1a0c33e9406a81b148ca06540f85be4f0aa06c09306ce102a632c52318ca00bc196840b02d211f2a05c2d722fe0b4aa04d4090a12144c5ba540996fe14345fd490b8ba2132c8958584919f1424467490992121424485540783ba16d262fc68718bd501619c847ca25744ac35254038c1a454aa00c68f182d4ffe3478b8aa7fb1a6c34253cf8bf64f3a9fdc4250cb54fe62e9898ea7ef146c46853f58d3a4a3a9f9d3f316fe146c4aa53f38a26145449953f1982a144c5c353ef809e012c23e53ed976214345ae49258a1a24928c7c611231d4fae9f585090a1e24da9f5cba70a2a24d2681c5fb1a06460a5f2c68f0d222f929f4c6090d714f9628593e4a7cf460c6c3cd870fc9251628c8944a377149c8dd53e5868a4ce29bfd37f0d492db6285851716d94f8e9d183d4a7c3181c9efc3451a892516285851112894f763609138a7b7142c28b8b74a7b3013c1b953d7888a35129eac34519394f4e16f86eca7a335fc4e14b6b8a16145c2888b6aa79f17fc4ff53cb884a195a9e4c51f0ac131260f98c48a7334e643f242b599960bd434c82b50f714f1628b863e902b0a2c32d47118e222052957c56d0d1e4aba984d3090cc14c5698a8660a78706a467153bd8d3a0ab29ddc74725c935163458d448f7306ec15447298f721ca409753b785ce0b429dac69b09394ece0cf92e4a2930fdc8a48588a75f186c32b53ad808e02829d5c5fd0d164ea69d48628a3cf0ccc8f34a218bf628829d1c0bf01664e8a9d4c76b1f7d4e9e17a82d297032e04304860714452e06528860b170128862ff85fd14414e8e1459390a74310942da492992524e844928513126d4e8628a851b16a124a628b85110a3224a29cfc04701354e760d287baa73717f42fd8b84a7331cac23253978d222b6a2bfc3350afd4e561738306a723109432e4ca5994a11929c7c69b0b554e363608cd8a7170ecc02183baa713052416b53878bf61ae29c2c2ff05a14e0e168819102913b0635d856f0bf6464275fc2610cb93a6e75f8e9b0c923b029c0c4bb16854dfe40b87bf22194df605983d8a6f717742e289d0a6f30684486518ba3161a929bac5cb0b9a2d0a632c52306ce3192440c5b3110147f634891fca6e700a4015820d017e0f629aec0bb017a4d729b8c191060131d63df8c74a69b18049a6536f826205ca325c4330bb6192a9b2c02726c94dae228802ea60b4c148d04c498bf631229b4c13118894d9605c83d8a5df0cd41ec46658e561f92331d2ef0cc619942f991dd0a054bbe33b8c8b23364bba9b1d13318894d8601b80a2a6bf0cd41968590a6bb083401683d883af1a3c0eb8cdaa6b70d6c8a95359867216429abc2ab26ab063c0778148a6a71cfc2ad53518b96) (ReplayFast.packedGroup 6 0x130ca0782b515c5193e172864f1366307c309835b260126ce3278c1f18ca2eec17289b318ca2d3ca1689cf114e293c5bf8369183a09ac5d382b515d92e9e34582df174d292e3458b7b15d6272c52582df04d22e9e33b913d23360b9c8108b508c9f0b946328d410c9e50dc3708bd1286e1b8437294250c264d6c53389eb1876310c13585730b86187432688030f621fbc6b085ef01ee07cc14b831105a1193e632936517a24d940e68b6f05ca2e5c4618a6713d651842618ba70c9e0da4621464f87821424217826b144a193c5f84ba78f862e9a327c71d0dee336c3279475187531d62848c7509f94d966a082e518ca1b840cd86e10a121b0415b86b1052e456c34a878101ee12a4098816b287e520c3e087c30f661c746af94809a830b946a0852706b650dc30993010dd24c1e200936506d14c063c08591028615dca4d4d418a1250b463294411a822c0c5338bd105be1a2c33b919b174f32a45d34d41a8821424172942d18ca4c045ae8ad51472223416f8369179e0a344dc81a9085e09b497287731a821ae2980c2e5260248541b45301a85a1424a20868b26420b94360828d10c24c04983852b24814c8656389ab0c9628a2983d42d28824c04295868b0a120f0421784c3260d49060e6945924822264a305307a64225e44c789c104da4c1a990d4412642281c520826f260d4c86a16826b260e503c56d53078d2e1374342908f08a20f5a980c68b0a124c045638a2905be130ca445301888a14241e0842f09fa1efc3e884c30aa9218658089e914ca192e16f81a927761b32259c2b30d690da60e694610f020da491743af88460f521b4c14326010b961d78c0d09660ebc1b48861285a319460c8bcb168a2794172930717220cf491a872b264112ce1d7836918810ebe4308c650966192c5968a4717f6271c26585ff0bba0ebca1b86e52786303a1d7c9c7165a444c40f873f103a1c5c40b87b10bba2ec428884cb16ea0cf42158465075e048c2ad4a4584d61932325c4b306d23042259c36910c250b463284b3291e50dc372942305ca29144e78a4f16622eec60e826b098a1aac95d8817103a1ec43a59235073e07c2172d4370dca508c309830318ca054415c94670c9626e41728bce8c97192c4279450a93b1144342464b888a319430994370dca519c284949c85cb10cc2ee84cb0a121a1c35592bb102e207440f826704d609c435c86f70e7e218c42f82e50c961554210852f258152762ee84cb29331aac40b87b1292f117ca49c0f725a1519e2938b1d133a2d2426085d90d56205c3d887bf28cd523e1b4886109663194a478b7f16622eec1e0833d098a4ce409893a6a91f51046328b4f06d2218425986c12926523c265949728da26e451c9469179d525e26589ab14522e542ee93c388664f0aa49d4410d822c7450c8b11133a1304a348b49291f1b9430686db0f0205ac9685469885e518e2ec93c384d64aea259cc65183e2d2c4618bd109661424a369451172d2c9e1df840090c321845939463166121864308b2718ca518c58e4861964e2184a318b44a04304c4169486186d22c9ca1b86e9285a2184a318b2c90c340842ff886128a1408628890210982518c9e15467a46a0ce42008781077e4da2a31c5b328a3184c3c08143039a51842c8835522754f0e34594950c5250a462583390d1e500c5a050218a221a2c309852716062d2c53384bf05be50a436683390e86102c03f902113d54d6619c8400964f31945938bbb164e26cc1b48c1f149e2bb416f9462995304c43c04b2798ca2d3c1b4942d164e519c5ae8bd114722c7456a842b0d0e32a2593c68b18ca2d3ca168b27143a2dd45718b2d148e10ac654c2df27852c9e6328369039a1e04654860d02622d3ca169441164e12fca498ac71452221416f946126b250a2654ca230d161e040988b4f285a51445ba8c1115c62cb45238c0f0856175c654545194461a2c5939493158e2e5c5ca8a290bae10cc654c26d05be32a2593c68b292a51a458846b785660a5a1b4c6b706d2436c1aa945105ae050ca4d46b7964e1adc5bf548da33613fa35bcc65164e2d745938b75285a1adc5938c65169e2c4425f868b291e51045148ac716d20b7c29594898352362a593c6b718ca1e04098948d17760f6c4d98c65169e50b4a4b8b2714862b7419e84c705be5222a4bc3db13661114598833d098e4ce46a283c115d20b7c524548d87b63194a47878102622d3ca469497163a10aca4c548f839a1e040a1948f2937485489d5499899a514c5d25497a91a31941ed86b70f0204c45a7942d2926525c2fe860b1429525ea1686b718ca0f6c5a7878102625234a49868b28d2525655a82df1431523e228948ea8d351a433b919b16a1524e222868b07b60cf425f845d26721caca2083c10dda524657e82df14c152366328bb1291a2cb2a47c6c10d2e4904342548d87b6287463286b7169e0cf425f948929172b8c16f8a46a91350b43608d450882110c0e685b328c21a1434b8bda8d6f319437082b70d621adc34b84e8a90f1f043d99234a8d351a45a2548588564f0a86dc3690a4e184c86d94610b21520e2f28b6916a22e929ebc33d27ad52065ae8bb1178a2f3c1e08cdaa8ff09b4326547d96fe2d445fd547b8c6641f2a3cc42307a551de35d86b8a8eb186c9c754738aea4e3aa38c13102e135c63358d709a33)))) (q (q (ReplayFast.packedGroup 6 0x293c5fd940905be17ec35d8689149618fc39c871519ba0ce423e8441223a2dfa517c267281d287e5218a1f147628ba566d47d17752af655e8acc95af35840d98ad7149d503e34c943105660bfc68382970286012ca074ad78366149c3608cab15da2b5c16881f328420b7c2fd86bb0d1218fc0fc877118392b5e3608cab05ce2b5ca10cbfb0a162eea56bc5fb0d761a249e94a3b947612c46244abd95ae12c455e535ba6b61d629e9c2df227a33cc13489ca957b2b746248abca3af14940828170970317dc9ee8b809b0714442848bb08867135c64342b58a4e32aa0d9c2b504ce06cc2198d83144250fa6c1c267036610cc5798c01170e30ac5f183c10a5606a469244338866099c0d98a21285a4f4ca268d830a121a2499085e32842178c284868905be50cc8d89485168a4eac58e50db8dba362e34c91d69a4b142425b8d252219360e34490db0a121a240d494530a5612dc6c5855705be1f4453087bf1b05514e28486891482192c4e05451820a0a5a86dc50916d228a429590daa89b4f4c344826703662884a2650db835212dc86d544da85a5024523864b138d46c634b84dd23614f4e0d993d2a81f045403882aca7a751446b0c1050d6d10ce34482670366288421993d30bc62d3c2f18689285a3584a078a2928432984a268a38a7a7099c0d98a21285a5024a2993d314522984520842f078212dc51253d38c7a50b416f93d302625084169545397b6291c5ba82df035212dc2178ce2886710cc2f19451958e2b8c57e8ad5289b130c6244433958e2b6c5718afd085e11241e0852b096e31d20d9c43304ce1b042938cab0f8e06cca1fd42d0bc62f0c34593068867149c3608cab04ce1f1c2198689285a303ca19c50910c150861738cf2a623137435a42118ade193410893110bdd4f0e1df826d05be1a243668743044601fc31f871519ba0ce42014a5185be2daa219c52704ce1b0465587c7036629449e18509285a5084530856f08661f7c2c285cf12f110ce2f18a39098606a43e8855b0866286426e82b3201950862848689281f0b7c35c8773281d4f0e344942d1ac3291c0d482df0bc62ec428886b90ee651aa528cae315fa099c360852719561f1c0d985e315aa294428486891d82173c4c74a5185662942529c1191edd294614b80f71ac21ed438a927519a2525457b84dd22b11f1e52885f90bfe17ec52941b38f0204c436085271956099c0d98af3185e295c5f18c0105be17943e38747281d44ce19c858883671e04098942d036632d65208a47140e12dc28485e50a5606a469241b38d121b042938cab278644cc9e985110a122ec46078cb5035209b459685cd03654f4e35c86770ee6466c9e9940f835251aa9e9cc0f0bca2fba899cae315b6142489985e4a7871b2c16f8ae315b62c042f284b70f82514c3d98433292a32d41598ad5052e03dc6ae41b3886606ca655c60f195517be2b785eea60f2bcc52b8c01260e275a9ddd3651ad934ae3608d2b28154d963a187e6836706cc32847498e9207c29adc76b1ad939ce7398650a6730d0ca144c098d7a1aec60453078a12192a69fc63f0ade34fa980c76b285d32d629384e3020a32d2920c42523ce0f628c9d1dd0bd91deea43877aa27f0f041f850db85be362a624c3c1068a48d499c87b502621c7462482d6a0431edc1b84a2194422e02683c6c128160b5c0148d069e4b466c3ee4d418cc2089c1db4d07805a11540df4ccd8d123b02627cc4f1e493196332858a989f3e8408b9034974f1b048c94b13899a12dc5894b1f898e12c458f4a4b8d7617fc9e94a1d8d1614449a549b38d22313a45cc2690d9a44f43a1888585ce333410d480588a244ea327c5d904de4aea2f5ca4b176d0da6345864a85cb09bc4fb42718ee64b92133c2e506d2149c1ad8613260e0da430982e526b6099c3278c651832508c5278bbb183a305c4e785bf0d1e187413584c904e10da613382e50bd6229c1b445eb98ca099c3278c19177630744e785d909921aac40b87bf195251f2133c26705ca0d6c86d42719896201432642678c9e0b9413388b9144629845c88c3f04e22792133cc650c9e0b9413383690f0204c44518885111a0f042608b5126721f0419c8c4b28061a3c45942678c9e288c1338c0f148e2dd413889c684cf288c6328b4f0c9e50b41338b5d14722f3c4dc8271899e51a2133ca23039a31942608a1d060626cc1338885145226ac13585d90d56205c40e87bf0e961bdc326861b0c3a1e045c581c5026207aca26948303a2341a133c4c1088a0f0421781d718ea2894296852f248210bc260868702a20ae45d385d928d24aec355886310be099c1388817261a17ac35c4ba78d82213c4e08ba713bd26ce2228b951a821f044d94d4189821ecca4b4a1d94461a1c50e932109820f042178a25248213040eb86871a82503c5208a5b0352156c9c787d10fa6186c3f7943318953506360887115ee2b6c5d3c69b227e1a1250eca23172a299458082df0cee466c4d9cca916a1193e3278c190c9e0b944d9835b0c264c0462049b38c9e310460682e5136622e645c83689367288c1728c65284250b45e58a61172230fc345842f0986503c57e86e103362fac3c0813128a5193e3278bfb0c9e0b944d9835b0c264c0460849b38c9e30441728c65169e26cc451836893672874a168bb1148e2dd4607868b085e) (q (ReplayFast.packedGroup 6 0x4cde5e89301836620be36f8d8a8423084451d882e9af7523433b482f905e3102683c1b316531b8c594482f83661b045f88bd108861184371882e965314848e7446194ce2c0ca22915b0d1206cc2908c431822142c525872b0e72117c07b817102622ca2108c1b304221e040a0846099570adc18d4505981a142c5e544618a421b04655940e8423084436081b30a4232ac3e384610a162f2c2858504980b49e404545058366148436086df19562b5451c8ba5179e09b4224944d163a173434c8d07026245e42948d6d0fba1f9c3ef919b0e86200c2828d7b0ee11d669808d6c88c306cc29086c104221b2c65587c7036614843608cab17b630345238bb115c6303c221826d289a2cb41a192750fca1dac395846101ee1d62517c695287d084636081b30a4232ac51782110a4250cc5e58a61187e2d1422283430b9a11743da8715245908460d98a2f180a1484a1986c119561f1c99c844528621a5499b93e7143208445a0533983662f3c9e186952835301651786c10366148465587c7180a06cc5e5944d15fa298499c8b448f5f1ebc27f533796924f4461c4d9786864cdc27f4c058d8206cc2908cab0f8e28bc6cb8c05289551362909432a8971484a199443960229945a4933985be4ce2602cd97088a06cc9f38c050d2a1484a2194331431510e1089433168130166cb81b30a42341c098943f088a4f9c50c844527ce50fc60253e7868617349f34c05888a1af43448ab5180a292aa1fc6df09ca1aba6cbc6c1036614846558bcf1b2e1a549e1ca3904222f126cbc1b30a42341c09886bd0d1228e456a8ba514961124602c73916534f0c2814a2f8d8206cc2908cab0f8e28bca188695286630345d88d9717b23014594844327a150ce36f84e50ad150c60d9941b9a0e0504a07c6df056e0c6c18f82f7051e45e49fcc0b30a8d365e5ed8443138e173c6b687e5056e0a5c3958d96945f1b040d9852119561f1ca1882e7285a2b8c5238a2f181d4f7e9ef850b0a1a2d6a9efcbaf0a2e2dca9e9c343161d4f461a185bb27cd2f265e48afb171e0b7c9ef5307888a11245d142118b6e187410844b98a4a11e2133d1dd223906ce13384b9182a099c25c8c2b147606cc25c82670d76295c2ff8687260d47f634391fc836712e40d9826718614eee6698306a6d31b948cb831ea6431aec2869442a51b1a6c3428c878af64a32575c60f06b21002430d413005d12e64308c1915d64c849b485250ade17ec2548861020a321c23c847f0f02110419c81310b121f748cd93bb223a2dfc5f0835909722cc29ddc56f0bf62f4c34893d0a6d32bac990886109922eea575c86118322bac9b4856f0bf64c842928861020a321c26a8a1d0ba22cc29b4d3690d7a4c844309421149e4eec51d8aeca77717ec34482df0d72205c35593ab8ba6273a9d4c35308f94e662e58a1ca6d321845fd4aeba64221845f0869115d6273a9adc04f06e24d6601681cea64321840d98c1e9aff1a6c9474cb58ba62872575c5fb19512b5e2b785fb1afd287656b858490c32184082829705622872519c5d3138128760828781026228cc99089b30a121af4292868904ce1b0450e8cb508962baa65ad359196926ce25a89b2a6b327043258adaa64328cc082852504ce271c50e8a4715c6522c60682690ba64d6a593c4d5190d28ce0828297056206cc519850918212bae23e869f157b013c3ff4a33836651148ad8689160627ac3258a66943b17eca0d486194762af41338a331b0650b43438aeb10c2298457e941b0c962792430c4c1285a1a1c2fd8677143a466c2e585d3176e271ca1483390f024c8443081310a4e183c5938c4495d7524451986c909824d6416f8aeb0ba625e29acc6c909824fe45754a3395aa1a1c519942d1b0628e432589b8957b099c0d98c3103662af460f51b18c1e102a760c7570ee52af67608a3b94762af27dfc34527323efa760cec10366299c0d9915b0d1246c28ebc45119b146c628894451606192c4f5515b8c1217ec52f4abd99960bd415881bb157a1a7ca2b4ec183662f426dac6090e99359696b84369abb1a2489e474d8b964eec3b847038e9a1c0a56bc7151b69084630486891d82084456b880295d72bac3554ca98ba62d3a3bdc52b26b21dea5dbc6890d764ea2519c6090bf628ca5a7c6a515d7205c56bc7df1ad92b3630793dc94871a243e087390ed61bb416f8a5f14c635944bb4a1f8352378408c8f52910b138c59646658cca3efa2f5c2b7052d06ce0d982670bd63052377c06503e117ae2f581b3183117ae4428a1f0366178c9118a43169e17ec5fd8bbb0dde17ac5668b070686131ca144acd8d764eaa2f5c6bb236217aa377c6890d7617ec31f87151f7e3b042e789a28a6313ec3778530957b50441544885943e06cc9118a43110a293a4e5c2b322b122162f186c10a4e32ac2fd86bb0d122fec55e8aeb176e142c31f81f9139609a444293d2957b2fec2f1852728421a2435d85fb0c7e07e433b919b1d82173c4c393c30ee207cc16b93691775290e52782df15d9287e5218a1f03660adc14b810522b612a45fd8b7f18922eea521c6c10a4e32ac50f81b3056e0a5c07b810528422f8460e8bbb1aba1ed438a8cd11cd2305a51dc029289528be3448cf2943f1a240d98ad7145e141c2928abd143e292c39c8ca9159928be56b81b3145e475c082813115da) (ReplayFast.packedGroup 6 0xfce289926f07e54d36215855aa67300cc97b8170a66f2dfc1e08bfaa4df0fdc21585fd168943d62fe946c95b3229c87a88a295932b2456c52539bfe41ec0f1905aa48b1a7c1d251eba02237fc08e8f82a3bf1494888802f01fa11e2640c5211901264e8d092531325476e25f84c928bd428e95b85430a7a065c93744bf96962f4425f8c1e9e5b428c83c83052019287e5898a1f1e592c4e2618b1292bb01344ae4d81812e360282fc113193137b616c82cc994714846514db581da1a126cbcc032092079c6f64a7f8a4e29fa6b8c3a713322cf42e38b469adb230c42785c7116535ae3478af699ff030404691de98971a443478be6980707940f48de697d3148462344c7898e2cb25dbd3db27d92b6656c8ad2959313245644b9989922e62525c04701391d36108874d0366148425487598dce15a23a6c1b32786084425481b30e9a26f43ac8a4b18960842525c21109521d643a68a4b036626f46b0938117d11d663a68bb70eb1292e0d985210d8235d4225869f149634aa5dbc1b3042212a44de87c70a4233fc0828297256a11fc33e86830672290c9228dc71a0616c43488be68eb306cc10884a90e9a26f43e38521020a358414b92b50cfa1a0c92285b10eb11d36108874d18062eda3a6c7c704222edc61984c9179e2b5413682df0b9635b43a687e703e61d1c9ca82d0976f1f1c5db8210973f13245cf4ac9897a2b225ccc4bd17312ede25481b31ad62edc53343cf879e457256cc4b115b12ede25481b31ad6511434485210d822c0c6218bd105be2edc2588bf118221a7c222850b0dda1b34395874728d60494648856308c61b5429c833923d610026b5c6df2369357620383cf97e60f3c8b34c4b89a22d12624c4c909a2282a619c4c914712c6626484d11631300e2648bca97cb13442648b1c9457132425e8a2a973f12f45cf4bd9888a142c6bd4bb7898e2d2a5c0c69b0b592bd65c08af496432edc26384b116412ede5cf84bb16312bee57d8b81898e12c45924afb963a12ec5d24af5974612ec58d4ad7946e12c451f4a5f87764e2c8aa4a4b82d24f424ecc69117dd26f629083592382113498086d50802459c2b148538b66214a108ca3b0421157e2dd8c36842308440828781028206cc67f855f0dc62b342908177008e14840bb809d27f24caa2afc211020a06cc67f85210f8e157ca16828d14964ad423f867d0d060ce40278dc700e226f452f835913b22966341867d0b6127665c48c0314b2276457a8c3317ca143416f8d6a94bf290c8ec85b120be426470f81e313b126f62b78cdd143a1c542e985cb103a445c4de4a4b8422041414b855f0f8e06cc67f852109be290c3558a1d102e20642b5856f0ada1f7c2c5833908fa19f48ed82990b622bd46198a5905be50ba521c5d10ba6172c4cc455f8f8e08440828781028204c414b81b319fe14846b08a5f148614a42a3855f0166109c95a847f02ee19f4341804f0b42027492283590b6a2b5c1cb8b42948706cc1088d611882290c2b181051ac206cc3e3852109be05dc023809d00e202c405986370b5e1d665338b0305be1d62521c1b30ac606cc1088d61020a1e046088a5f0daa511414b87c70262148436084df281a01c40e781b703720b4414e86850b6211042348401077e292c521850294bf06cc290856914be08440828781036633fc0a08547084e02cc29486c10a421b6c30c828d1ac21f1c09884df03ee05dc04983ff00e211f42d78ad7187a2bec4f18b4326ea511c0328df095af51140d985211822292c22084ff1487290c5814a5fa2f206ca525c6cb0eb3299c6218b03252e1d62282c44508862f62108ca3b0a0a08445e581b30dc62b345c08a6115fa0b7c9ed8c0d285650a2108c5050422292c0d986e3159a297c56b85fb0d761a2416f8bb71892142ca14862906720d0c62586911622302c5b44c4985be2dd45dbc5fb0a2e2eda52fc1b30dc62b3452f8ae29497141410881b315aa2ec451c86e3159a4fb416f86e3159a15bc2fd86bb0d12292c39c8b5d0782322c0f982d7026235c42814c0b89b20eca5e4c69d0b592d3e35d8bca8a0b1f1c282821095af291c6248a2894bf312456345059792297c2858c0f15ae141252fcd5d14be30fc6ae8a5f14ca357452f942d0d1206cc52582df0e7218a46078c4b0d221e04a218bef09b2503a52fcb4f14c250b452f4b4f8b9650b40d98c0b148e11149f38b4f0d22286452084d90d56205c3df941a9abb2c0456b8afc9317174c4c54c0b85be36d413681f3276e35725a7c5cb169d2f265e58bcf15af15bc9cc4a5f85be1a249a644db974a26e43488ad688c30d149e9421184221184510933709b64ce452f8c0b088a365c5e453df89b232325e4d44527be2f2299cc21108c24cdc99c84db84224cdc5e8413b8dbe136c09d446184224cdc2304d979816111428581b30dce14848bc85690a52124424a84d91a562d0c0988d9688c311845e88c11088a142c0d986e70a4245e42b485290922125426c8d2b026213fc3e087b3246a0d0c5a54461a88a456c34481b317a2118452f8afb18160b7c28586772852466c1a18b4309b2506e3c0940f888a142c09884ff0a52158a230c1b3278611845e853d18ac615a429c86d523d64572230cc11088a11829e1c6e315994cde0d986df09b64c06290856884230844980933718824ce66088c49172d))) (q (ReplayFast.packedGroup 6 0x25c53f45ef8bf617ba575c52315d54f9e3739178928b25149f551838bf6460a629c51318a5344e36093e6880b00b468942ed82fe0bb2201c4050db2100a9f4c68927d1350e3448d4285070a0c13e80c0a8fb14343145475809a461c084546d807e01baa35c7df0b1551a6137913ca8cf0f7481c519f8a1e111407c845f233e46daa30c1a50a2a155a98ad3150cad517ea2f8c3d0c062e3aa2fc5f90bfa2e4aa2ccccb05ea089418e4755816618da1d0c3a11c1e1d5470f54578222492aa29c1110945512e08882aca487106427c9242a88f0a74342542b8c5e4e3a313c3270c4d4f8e33e80f49597036404e4abb8aee0d5c2c84ab7956e2aec28b8acaa6eb0324002520b8246045c6e051fd8b521a128a0c44508c537ae0cc8300850307241404d5d8a2647f263dc63104192c661ea803292bb00bc0a182d287e71a7ca4e428192ba31ec25482812806013c1f981c5020a11e433e920b22210fce140895d07e6511ca01860d16523b3c64044bfa7a205da140d42b18f612a44ae83f30c1a0a04a2386e31aba1582140cc7b05020fcc3068b19097e1b8c5948c81039a4f8c8ec8033057633948a083c4963331ec14083f30c1a511c3718b29190200640e693e3163247649ba803307be0aec95984f719ca17a48a08deaa88f476c63d544385421a129d1c1f504352ade285850d156d31ee3068c7b0dc60a041f99443229e45741aa93a307b1510e3068c7b16521b8c14083f319024f8c019880919ca07dca19c3c522820aeaa18c365081550be35e86bf152d31ee63d942b92ba04141f98176a853113c89d541b86ae113423e4c7b850231ec5818bd1183e27ac345851114ce307ca228c410bfe192a1d2c69b074931ee1f98c7b03664acca14829509e2432c83190791d46084ca0d542987e625740bb5421828603ec0ba541b92f2177450c4c7b92ba0a041f9920702e606cc63d941b227603ec0bb541b815a02dc145540f8bba17144ef52e78db64b9c0b94993817e264a102c24f0409503602191d8a7f30a54865495d92ba1b5c1bb53c7831e04528f9c26903e1257629385250da60a048f98ce5240e4f1c14b80fb0f4234c4a01869d12b94f1e14092070a4a149c8f986d707e6183414a816f029e461ca01933ba46e195a903c0bb240d4a9e16c89f499cb202467252378f2a20e28f9c5210365264e059828a85030fcc30686e5050214844c9428187e60a04372860d0a4a264a8a0d1f3246e084c195480d807220324c9c9930db50a0637283f30c1a0a0436d86e5132705cc0bb92a726750a068ed85270a0e1b4c37282b106360c7c140829701ee03ec17d8db9038a13c40e6860d191251940f089930b2219ec2bb82ad22de04542a19142932718346449465039a13c419c836f0f6e1a344c990caa1eb06440a74ecf81ca05cc0bb93e701d64a9c02680331b930cb40174db997a243d460f49c59b923ba46dc811d1d9d0fce30683f30dca4f1c4e28c8101ca45e48a084ed0a7614e49fc53c78c1a149408286db0d0211f40e6836503924f1c04e49c587e647840e480470dca18344e286db058e13c427980a90dca183436d8295024a0afa4e2c527138a027405780b327f30ac49b44dc99bc237240918f529bc3045c08c8de0a1eb31045a58b9721ea30429f3c02d0052053c90080bd267f0f64019533986660f4a981c2ad0552065408a526fa37e20169228804a4d30b7c99f50e5852a02a2796c0af27f13856404809c9aff09740f0481584c218ea1f9c1c91afe023c29383f30c1a164433d867f08024bbc92080bf1029214e4298a669aff011c0e483f3280649bc04e4ca7829e05c2534c68726951e863d082a6941717fc4f24755871a38521f9c3f30d82183464081c903650fce30683f30dc6072498143f380920fcc107940d27ce50348f080490eaa0fcc6538d7f06de149c79684ad09e60ce4a328441072e29a4a168a11163a282c5a24f2d8aea1834872869b227603ec22986850d9e4ce43304d7f994e50341f9820f0eaa183402491e1004e00ac1aa832f072e49a405780db1012198401986d71afe12b40a78171052a3cb455a540d87e6083c3aa860d09e20d94234926901b619843679464a7db0b6c16f8a76a7cf0d941ab9269015a07148ef53d3a7ce44ea1f9c3f3039247841cb8a1887e71d542ba860d067201fc25484f106ca11a40e4926901b6198436786850d1a299c8d088170ed2293c5308a29148e0f041f947558c1a1d5410793d30dc64c0e330930926054f9e07d8296a7a71d5410793d309e247841cb91db27cd29a616d82df14d14f9e1078b1d292a2d145a0899d16622d2c28886bb0bfe1a3c2e38c5ea7a70d94934926f81b6437e3ca865a9beb182c11146278bd2189a624cb410b8e267250fc4cf21bd28466c19420941f0ab4506c0f10d09282e2ff8d4490a731040fa8aaa8eab01248f0860d03921d5406d809d0516149c1fd836506aa02dc05d80bf04a201ac640858d227603ec92284f102e215141cb80ef1422287c4fb477b87260ea46fa47558cb61dec21287548ef718340e486610dc61b5c32d804923c2214c3ca809d06ca0d5489d926f01f64ccc2778c4902e20e5c0988a11141a282c3bd8a0ea7a303ec01753c38932124c3424c49989212fa9dbca4f148e14ac52053958c76196a9c0c25f03c14dd68e28032a4df109c2a180bb0c75) (q (ReplayFast.packedGroup 6 0x54d66cc811d1c4d54ce2468382aa63191471c552f802238ac1c285931a7154b68aa8d98800f0e6c0f38599000d54ae2118e3caa53017434287b701e2444422a51fb881e0c941e440138c923bba007c18900a6003492f92312452004c0ed400d801a003c8fd532d8c8a4cb2a93c6491c714db6209936caa4b105471c55238a6638b2a90c5991c7d547e02c80dd01811fce54887f2aa3b05fc11f875aaa3701ec122925eaa3338bc14f8e2899bf1edc66f547981ae0e243d48eef0c9238fa9d1d3131c7549962138636a2ff065c08a4d178c72390266ac0b1016618e23fdc3891c66010c1c391d880cf034403347f781ae192421e479d853e38ba3afc42327451d4614c8e2e8dff01ec93245e184f238e212cc4111c71082606b8e38835b190c2cb81e5035a01ec03c800f1c5638943fb82cf04b2083c10441ad847a01543ce91e5035a06bc107917f1c5509ee14d8e2e84f338fc13bc2410c8a035c208805707261d4413b827b03ca38bc71482991c4e38c40bf827919aa0c84008832725061fb471b855107b651e471e42798ea209dc13d8e2f1c4e079471482991c6205fc32280d7048209e4107841100ae496492f807b037638aa13bc27703ca38bc71482991c4e0c1471842778b2a0e4c1208645082209dc1bf878d0dfe18aa13bc6450482165420882770ff618aa13bc3231c66005c00486450482035c3a88277041e16541c98d1724521d7403381d50bc236647148581008601c23a8c5950482191420887510ebd545e0468176a2af183c8ab5515852e544e0258108a95f1824a57551192b62f0c54e919f180152be3038a28976713242678bb2a62f3d442a68f54a4a740346eb81211e914836090812702523b0a7b0ccf51e2d3c8e7b08f2307ca38e27b0c3e907ba38da7adc32319a90e462088553072210f277ac04f06e93bbe1ee94ae9ba309143f64cf985c233e498b4dbb9b2e494a637cdaf0f2e31bc9508eef03c63d82637cc6f03ce07a408b8f5a98df36c40f281171b7d1e5e3cb8dd11bc513f62228c6f09f9261e4c381a90342232a4c3c987033e23426d7d20d1b5e36ec0f18ef49ec3045c7b94eef822e3d826d7ceef03ca36baa87cab505c20b64479416382c6442aa86c6071411237616f82e111b938461ca83891c21542e2998660aa1317f4990550788964ff2a82c1f9043d540e217855aaa03110c257845ea9ff111407c845e9db31834660c6e3198134ee69d8ed8a9fb137c6464caf86be32bc6be54fb86be4b2aa7cc4df2569464e1e085fd232613f2a7bc60f0cad53d615993109ddf079c0f48eeea007185c89c4cf38c0a33ca7bbd003023a3dda871c39b21c553ce0cf8edd1cde05647d954f1882e0c9c0d353178a2a4c5aa77c47306e5069e02b80cb034d1e1692c837e800b055400241d38f0a074c09e5133888219cc89994caa9db184c2c854eb8d7617f428d86b895bb252c28a8bfa9213242428a850f15b953a610182d0a5c34b8411b54e785c6145435c54e58db2195aa71c34523054d463009350a6cb182411193650b115386113831e9a0b1804682522581963f541f19224a9bf18c432c438b80760e2a974c69d055d2e9e9748ba6a7470ccc1ec52ff85b64e8a64ecc9d25fd200600f8800a9bb011405054db85be0c1aa6cc42d0ca1535e291836508ed5356922802e9ce739cc2c5543b832650ea825c18302f6061c7aa4acb80a22b2a6e2c247048608ec8254acb80a6015c6e2403d807a2b2aa69d33f065a00caa68cd750a3a134ca67c04d08ed53362248d62a997149423e52cb88964b2a7e7c07b00f23f3aa64c17f01aa4e92a63c52308fd531619f91d29dd31a2c28c86b89db338ec76c81551dd130dea628c3713aa279c2db89dc99db33b432854c5a98a531c4e985bf13a1531e2dc85cb13b553162e385d30bb2308261bcc37185a170c6114c378b7a173c61b54c38baa30b2a60c295063d52fe13086369b87370c094811d1efd52f628e856891a7174c4694f3383220b3c0a54f1f9e66123478f4f3d82fe3cf2a48c32904e9482e193841706fd436600e90d89b6352449058db09cb701ec03c8e5aa1b300ac1b8494f929e06a4487501ba0364362a5dc0b122a94f1e07793c6a97301c4a5bc2b100960a5a5fbcbf706fe004400b879ca96b52d457681a1122d52d60d4819f12a920ae1c8882aa9670cb4a3c4421884210542aa54b1899214648c64c9f8a56327aa57c40f08714c4634b9310a95b147437192d495af146407c84648e531ca42324a2b94562b5aa55c2fb062d463e30d918ea953114c25154a78a1e529616e86b8a9470a14372831ca9431a1c28d82e126954d1e9a385eca93f459c24e549d809e372269fc6891a7d526e02d82d301de00baa4bc5a30b2e42e295cc23d25712e3e6148607171d52563078617051947be0b481489937014464d51358822121c8f74fd5882e0c9c1be47f381de44d222dc18b0fe50e2e191838b08b60d1a7e8cfd11e7212347ea5491824604747634ffd9ffa3fd42468f46a91f144c35c521b9f02486c6fe48998d3e2262a46c1330bc9522e1af922e99db33b435354898232045c6f14f458cf60ab2762c05d00b601646df8f4502460a547624d539aa61a92a43c69d2411520e306948186be454a5f9c3d50c1e2fca9f5c25b037f06fc8ff526b85c249aa693c5091a4d09ee120827a94ff) (ReplayFast.packedGroup 6 0x109412a951e84b30034a0942579c4e003c0c0817b1c7a389421187f30a7d090e713800d0aa2154c9d18e3c847310441c487e283ab389c20884271c7a1fec2a8953883a738d4714823d02f2103413c8e41084e38f411c95412a422fda0d6ce27027b38bc14f9536802f060468f400d9c6a096471380171c8217849f5800d1c5238d409e8e2300a6074c00e817d023a497c6cc811f24b2075200bc13d1c4600740d68e2d1c4e04748be8d98801b003471e801704ae38ac03d81d304a238b4104813d1c4609747188189017e037c007859f2461005e71c813d1c46005c72082432a69005e00b8e2501e600a463c9542848738d471f822704ee38b2006c00d1c52090c09e8e23031638d424680171c4a074c06f93eb246201ec71582cf25a5090e7188e3501be04f4711845b0e464c3c919800d1c52062c246805303a64fac918951b2a5d003671a82431c82168c09e8e23031612340e980df27d60034918424384861786015807d277e38da121d3eb027a388c0c58e35091a074c06f923083ab38ec3f491d8835b178471a40179c6a096403c81d51c5204f47118183002e38b410482430b26074c37f8798802f005c720813d1c46003c12a93eb035a005c720813d1c46060c03c8e3500a6074c2068425084e4e9471b8e3d1c724c3c31d4243802e390409e8e23030601e471a805303a638b41048751274a4c3c1218425084e38dc71e8e390c770c9c246823906f9090e00780171c8238b412180230c751d467168243002e3904011800f081a18ee3ca80c08487082400b8e411c6a098412d8e311c56096431d4017a7d638d420f813d1c46060c0e9807900a64e9498792c123f2075471485a30f32076c2f080171c5a0dfc1c380652a7d075601481d5048608249428e2c848704c43a8824304ae09741288e2b1c6218ec716424383aa090a3a8ce35027a008c007840d083e10747208e3d04be030407a84531e5918ee09e8e2300f2014c16282ed1c4d075671a8259027a04c40ea93eb1c46060c03c8e3500a6074c06f800f09f645c422d91f71c7a12040ffc4270a8d07569f185ab035f1a0c07a41adaa3e54d209ece35027a06b4720825f1c5207fc12d8e2b035e074c00e80b104aa38b431d952103a918ee0f1952c83ff04f40d68e4104be38a402a80ef1c4a095471682090c7602fc03c81d3005648a4aa5925e835b04f40d68e2d04a238a402a863b01de389403c81d303fe54949f5930c83ff03bc712813d035a38b41298e31049e38ac16282511c5206bc05f81d3005649c40ff85e92a9106b6a8c81ad0dff079471f41adaa4a0154104863b01de389403c81d325821d840d68e311c4e54c43c441ad841206b471f463b81de38940bd8e26827b09ec0778e2501be00a417387512a8a1cb431d8427084a04f471e463ba7d603bc71282e70f3a38a4014863b0b2638d471f9547120e06140e9802b0dfe552e20b954987b238daaa3c00f03ca079c716951f1b3118ee31d8750827b38dc09e82c5120d55169f580ef1c4a06143ce8e2900aa01e40e984fb2a7b38e42088e348ea31d449f5c1791c71241e8ff8e2a8ea339040778e2500f2074c0c2879d1c520154a9292c123f21d442cb8e3e8ea30b9c3ce8e2901de00a48ff89071c55090e01481e083a7090c0e98e41049a1d428b9d1730219074e06f81d3084e109471c8e351c7a38dc11c93eb1c46123422d9173a2e63f529f5c24318f203bc07882a5054638c49f5953c84730e543fd8d9883a7090c11c802903a6083471582450ea1074e11c8243005231e40e9954383c247f62d391fc83a700ac15c823901be003c07880f308a6388c1ec8e251c6e18ec2c98e3503a6151c71e42439c52090c7158239005208341218e2b047a38b41248e31059e499aaa0c18b031a388c13dc27b1c61504e0078114a6db06049b65407a80e504aa9ec2451c5554ee71a953b0b2a38faa9dce35064610441c3837f24b21ea43c886411c7d1bce7198e350646104402b838702f2003c211953b1c82389c1db805901ba547c3a786f304a638a47158e310b4605fc3c2951aaa77108c00782552a3e0edaa21c0f1288554e63fb8e3ea44334c47144d17801e08e4120951f1c59003e0078e3484c71c1c21b417981aa389a007c2631c52003c71181951c62092471c8e2701aa345c6cc8395082248842d181791c814886375863983ce38fa0bcce39001e388c71380d5031e389403c817904c638a402a81951c6209240cb8e3d1a2e36641ca936d0c7a02f405d85930c71345e68b95389a430e244144d179c7210440078e23031e389403c817904c638a402a8e2701aa0654718824924be49640cb8e3d017a02ec1c3936d0c7a1fa471d8483070634842c98d16801f38e420882631c5201540bc953b1c76389c06a800f091a38f40cc81931c623894124807924be496408e8d992a721fa61c383b11c7e1fa4719400f9c72389c06a841104c638a402a8179015e04746cc800f1c62064471280792a7a488492f925907060e1c0fb5221aa7a38e4713800f1c62066471e8551082203541318e29017a092c121823d1c8238ac7169541070e0e0c92c87a9087a18f491055419c4e0474a9fc5331b3154f613195211c51003e71c8e27082203541318e2904925484007553b823e389aa9cc0af03ed54de08e8e228ea31d44718426384c61e74711426384c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9b413489e898eb4cfc34249d1885e1e345b445b793a216dc2e0899493a3265c2e689d08abf16ec2e489d280cf019c956855f0ba21714610455fa55a30b42c092ad0abd14d629a85d122552fe6016820a891f12d43488449221a14ac3e088190eda1a942ca848e97ef130462f46f19eb6107c3784bd98c22455a5dcc04123b12e8e19a83d6920f183c371912091f317ec69f48a38dca18441428660894317642508d6686cf0d9c940486f8cde44b240dc6d708151a8e64b81c7022200ba1e5c3cb0d462fea095c6ab02561c9c40f47418ba618241348585143a1f9c3a3874125ca04a40f846a38d1e301c35185af0d222f6c4e38c010ba60744606924d0fce1d040f6805f00ca2cb43fec4d907751fee2bd85aa8d471a3c603868d2545128640e874b03d90f2e1e58bfa893f077414c94d3248a337a162d0a520ca0b147ec43cb8796127c60785d9138d127e1e586a30d1e301c3488bdb11461a3431789c70ba617746008b2d0aea500c37c84d929a6355414c85b087971a3c603869117b6228c34687fd181e18bc60683cb0562127c5d884c90d56205c3ef84a10df230048c191a50672302c59646f98aea49ba250c6e30da20f1c0fd449f89a6112c6ba94d1197a03fc94786c129a60a6c404881309410f2e3478c070d222f6c451868d07962ec4269844b1aea534465e80ff1ab24a3a1e5c68d11461a445ed868f180e1ff460786310c5e132447c83cb10361be4404845302221b048fe82ac8797228c40988670ff60f2c24f46f989921b8c451866b1036202435586f910dd23e664b82a90b4e432c6ac93c290df115c14b951501ee2b345db845e903702bc9b447fd8c7a159c60687fd165a1a445ed84d914bd1ff626885f90c361aac40e86f70c9a1fec1588ae304de271a3fdc387138e07dc0328dfe8fe70ac418d47e9865a0f623f1c2e105b223e23ccc5190f311e7613694da8f3303e463645558a1231d42aa866b23151e1690887850992133c5cd478d8a5634923c4c6d506311e169088bdf2422130c5d147618c82191484e47518a562fba3a7c193029d1cc633e82aa8e1302ec0f0421380ee08ec10991e48e03017400346ff9b86494a37dc44b29ad1bce2fc944e8dd70d64a6345e1895e178231dc105299618e619c858a8bc3110c1a2851708b914d62e8858a88b70b7c9f443c7844e19821c8d3ab18290d4e07d817085df00bc8888353299509ee30b81b284ef2fe4a2e8bb884b31b5420042578d7a1a2c5ec42438c2e3602104c67b0551075602c83b123bd074e07591ee82733cec0aa8e4a80e7104c06583e309f204e4398872d00e61c241e38009010d06f627c82ee835b1b5c0bb413d81aa21ba033cd0d1a224a5c5a3400d844a0a32001c0030019001e0da8cde8007001c06181d31b32014412c84811c72389c00192132a7a04f47178e29053638c471a817f04920e5495e400f8aa214d2001d5190df6074c6cc86391c4e38e412c848103a636640948e3b092e38d471e84110302000c124827a8007001c06181d31b32014471c83950ffa000c00740079c6a38e400380671c5208f40e98d9903c608241ca84112a421baa033c1d3035a3662003ce2d000e38fa007c39500cd001e00385932442001c2cc8e34800f001c02d800d9c46074ca9a400783a6366400381e703a9001e003800f0b5e003c71a8e3903a636641cd800d18f206d434e8cdf1c6608e401a930f0e02019a007c00f244105e60de81e0801f001c72081d31b32092c9f58e35083e0e6c3754007801e09540608e3903a636642128e371c6a4f343c691f9081a05e400381d5835a38a2003c1d3000e36620e9c2770b26090c0e983911c59074e71c824304ee164c71a82571c8238fc02c800f08220e4c32481d304be030421281d51c6e1ea41938784848709dc2c98e3504ae390471f8059001a31e406e8e2d1c7210441c982431c5216a402081b5005e47f466f8321066638cc1bf8e3724b251e2121ce351c7e38e41c9841101ba38b406180b3016209dc2c98e272a8e08f4121845a84ef38d471f8e2704ee38a42cc85e1016202cc06180dd2a8e38b471c845b047a10441c982438486491c5fb45e19c6a38fc13b8e290b32095c7208e2700b2003c2f081d31c5a095413c8e39018238dc2088393084e0c9c71e837f228a1e420e9ce291c7e016400781e50c7603040e98e388c7738fc0f28e350b32095c7208e2704b609847158e3124c645dc3c445e19c6a38fc13b8e290b320e44a938e2c872338d412b8e411c7e389c02c800f04aa09e471c80c11c6e05e42088393084e0c9c71e837f0aa249643d4843719ea010c8aa427784ae390412f8d2284af38fc12b85951c69095e71c8e351c7e09dc716853304ae38ec71a8e3f04ee38b41c9864102f2389c1d88e33047254ec92c8e3d0f521bcc31d42578bc222d471a8e3f072619040bc841f00ae389c1c887a90e0e49641bf8383064e120424184871c6e38f471182570846345c9d245e19c6a38fc13b8e2d01ba0e4c3208179083e186c713800f0b5e1d3c2f086ff1c660ec471d83910f5249641bf8383064e120ca958e368dff38d430d85af0bc238fc00782771c5a03743a783930c8205e471382392a76496471e87a9084618ee7778e368bc338fc13b95228b3f1b8ca724553a61e0e0222dc23d08220e4c2cc87f70f524964914881a84f3) (q (ReplayFast.packedGroup 6 0x38023eac5fb0c12280a3e9c2e30106146c89382228f9f15f4106479f86b648ba3c6c4c917491db65898b1f162a12ec5cd425d809a53ba0bcc2ab055a09740bc47699fc63d7408e8de68e6b13848bd471d84de41ea38bc44d2851099e1e082670bd91bce2088438825b014c028812c8ddf12d41d546a596962cc425a8b248cab125c9e3462b892215a22f5c4430d22354a2acc4271029155614a82ac891f195432986da88cf1b84655442d885a236c16c88d8885b0b7c16d88f088570b8c16e89f28843108c3f443f58d1632921f8ce0d07c6382a1d6cd951f250de61bc83ad13490f9e00f802902110eb66978379067a26521c2c10101f6321a1bcd2991a5d0d0635f94a486770f6420142478dce473a10cc41919d5068e0fa86f2833b03b49b5416187a22054168415b99b221820abc6070bfa30aa063c2dd18ee46da04dc0eb0291021673e83e52051020681983e51cf1002e291800b0102031c0ab80850782304426b8bda810b148c00580c702ae021423784710a3a056c5f88c1f09aa2d2c2158c1f03422d2c0b0809b07a9058660f81a12065026e05e80b307ae00ac0108ee7204640b40a4809b00de0e3c6e6415b8102148c00580c702ae17f404284710a3a138c26b8be1164a10ac25485eb17c20684a168cf915b5055e5cb84d716d1031e00584710a46031c35b8b96818f1474040800b010a031c0ab83c102c2056c60f416189c62cc40adc52b034234920abc8851821031e24084710a3a0e1c35b84ee8103002c042846f0a46147436c84a918322e446068c4109c6135c5a2853d17d610ac0d0852b089215643e9876d06f230d48a98c2b067e409a005c085285a119c291851d0a0e1b4c2548687001630645c88c0d0342055c3c6808117d61f443e984d50fbe20645a291b9186a031c55294a70c0e51040e48c2a82af1a1c25481a101021f443e987df0e6a206488b8beb09aa2d148dc8c35018e2a94a53813305ba0f9c0b340c7a82e51942b5916b18550206254934d193e2d1426a8bea80171a1c042942d08de11c429185070db212a400580c702b61a445b484d516220204355881902ae2e1c2fd816082b712a48d0851d0a464cdca1680c703422dd434384a9103e206439f8c9f16d213545888157170e15bc2fd890a82af148ca16850702ae18a40e49440810317440408b86818f0f042fe851d0a464cdc34384710a0e4b4457182e1290a35740ce400b8a3a148c042800b02b617f4a1685070952031c59884d517c21a448c6851d05c6293c0e48c151952273a063c085001650b428e852302b617f423885070dae1b6425481a1018e06740d184d504320b849688ada84331a1c31f8ce3231a1c744e886690bda4ebc5f741a389521a8423384710a3a13bc2fe86d303461a3c5a092d1237e2ad42ba94a103af26742e98b3a8347141c8c682e31432072459d8ca91339067659684d517b5031e0d085fd0d22349c0638c011952271a063c0c71ab9056e5ba8b7f162213545b481a11a4d002ea1685230016056c2fd944103922e1a0adc52308de11c428384a902b62e1c2e88161895229a417092d1158d056e2918b750d0e141c36c808102ae1bb462f87390cd61a449ff850316d215d409994171501055e29182e3039228a2040c5c50b2215d45c5400b8d0e50b423784710a0e12a42fe80810856002c0ab8c01018e068467140c785c6072452340818bfa147428386d70db202042168c1d018e30542b785d1067e53143ee87e50e261c842f683f70c36020c32e8a4f050a528457640c78a3a02042168c1d0bfa500c60b85c5018e1a3c28382e318bd02062fe808082af17f467a40818a3a141c04083f107ea0cfc0418c15018f072452740818d0e1c6431f82e125a22bb2005d42d08de141c36c84a90856031c2ee800b0ba215ac2c889d6801710ac06385dd0b8a175c2fe868701020fd43cd87190e261f5431f85ed0be6156c17182dd0842091c03d819d0346002a040c5fd00ee020c040815719c618fc645819d02aa1c7428085ed0a5a091c315870f109a4e920abc07702c20b740ad855b0a021f44297852d0fde17b42f98247001718ac3fc870f24e24e9400592f0818f17f434380c707ea055c33586a518be207c0b0935282af17f40ab8ce302aa4c820abc16102b6156c3e7911c818f17f4343879f0f361c6440c919b0faa18fc352855b02ae19ac88e4085a85a148c28e850712aa24cc4b2894b0bfa0f04686896b010a256c2b780c7124610ac2e8833f0ddd031e28e85231266252c1e089550a0e1b5c36c84a909aa250c224852b144a464c217861b0cae25a2042c51d1a1a25ac291893312960f044aa85070db2021449184d52902250c4af84490a5615cc2479192810b34344b586870a3a148c499894b078217f4421884512aa141c254842b144a235c2ee85550a5e14b403286ab2696205c40e881f0ed21fbc3a587170e7e0fc41fa83ad0ab60cec1a080c70352075c1c2878724f2086404241d783ae15cc2f685f30c4a168c10a922703dd3436291893312960f0428e89550a0e12a427184d7124651544a14cf58ba20cfc2b786efa296531210cc523126614744a583c108de141c36c88d7070e252c4aa821912d6454c26b895f177214f44a185c900ca14ac710421992aa10ac2548687222617749a58817103a1da43a583f504321bba63cc2df0446) (ReplayFast.packedGroup 6 0x1bbe02986ef1cea3a5c758807d05d91bbe0c480530bbe3fd4771902b047e00dc88945df80ee014c17681171df90f8676682270762105420882d50b5240c408b8f2085ab103c2088f1b21e204948154005808245540588d230d3a016405982e729a6001c0c4810b0186168411383b121e6169c8fe8db501e63b342d482d50822103c7ed8eb1210e41ac002902a85ab01048aa80b305ce534c0588d230d3a340402c80070762089c2d0810b21e6169c6da82ab22f6072496882b323fa03cc16a85a9285e16047068ecd089e037c398818900a6164c061838707c23bdc941823f0a92497c3c29259189e482c83643e182de0624085805301860914a8d923109f61d7439688310c924a0c3f685df096a1bbc2898687189e34ec40b83e11fa310b435c48319e5a158c7e887851a7620c277bcfed022e3bda8bdc04122f543ce34e92a50b560aac00380710d060a546bc8479046e185c09a41a780ae01f4936832700fa3dd47248595034d40e63248f390c923dc47638f471c923dac7d1c15300e53c9e2088415081e43ca766c3b11d9a3c24793811720711cc634e8d772496127c3984f279f4604947a84f09853e0a5a766cee71e4e3b3414f8f089e4f047c793516b808245aa81cc11b20713e3e4f3897704da26324c5caf113162bfa680cf8f1a020ec414b829f1da63eac0928f56a31749dc3c345a9836a4e042d484250e0a49028bdcd6900e145de20a8645087945aea5d81e09f1f3e3c68083b11dd6046c81f4f8f876234048b54f1f82fa045c78f810c9ad3348c34e8041036a01642d0929f046e1edc8fe861722220dd2680c3b11a0235a408f93f89ad345dc6b48f8f05323e0a6b4c059054603a41528d69000d45de02c82e722ee1dbc07482a50166534c0035177852a3e0a8b6c0e9258a0452680d02f207610441d8903f1a0201040da8059044e45542d08fff0162030c73e8d2300ee1a7466f80df01d203ac0768f571f8647f42438183208a0904918516b822e047c797515b863e1b54841d2d3046d3fa6822902f0b463fa27dbc46d22bd306e28993f697db181c8b64bdd8d7e2aaa255cbdd18362fb42558bcc9e7b05f47de4185830a060c0be81891f6d061679e817b030a3d2a79ecf3d1e6d3f160c1817d1f8941fe83f8e392105409e813892f0a2a2dea5afc687259d0e7621283d28027035c1ce80128f9b34845af8a788f5b01e43d64017881e035400b87cca2af0e5495c514b8a562c92881c04306e93c9603390ca9d0f434ca4b905a9ba310549964643a206190c8494c7797a2130c60f4893817602bc0ca8893240d31b603d823b24bd30a603d80771d0d289e371851f0cc2101c06d873291e349ac28a8c76890b120c2428f868fb73c9488e47378326108c8e5802b07b11cce203923908011c9630b840a8cdb19b45c2860b14a919b63048607144d19468ad8a550bfe30a2323c4490266099a2a7c4250e5d14b60d084c3233d0d0634486010681095e0c9814a818f111409986bf04ae31b42a780c6859b180447842c9885e1942096c1a1099e1afc3438133236e031c39b87330e762064392919b0eca1f6c8d086ab025a04bc8de855b0cd619b432383a901a214bc296850305920b3403e83e11ba11fa621287e89b53047c6d44ebf8602094c75f5149822203d28a2c9150a1e2b82895c8cb0bb2244a298d3390945106603c84f9083214c2893c69f240a325a889c3e3222544862258cbca227103c05150a38a2a4e7284ec0f5190d409e289851b12a5404e62189eb04de2c0a800ceeb1f7f52247ab4f859f0a3fe4321903c9f0b192432090009eef269430089a6819300dc06480a29eb717ec5c84f1995e617ec57e4ecf987e17ec6174cf9a1b211f2124c249048a411a574ccf915d2067c4a84e5b9836495c4b34e41920606a448f4e3f8a4620d271ec69117b538ee302947e9627181c5894ce18a1653fa2afc5c10abd002e292800a847b08f46704e39883a54ca27ec50b09f938461c98e109c6f17fc97f4e358a1a5332719c6c11d9d1d362c0874c8423160410849bd89be26f2628c51518a138c60c293749c5f0f748fd4d2188223482716c549079538ae34d87fa9c5308a48d54e27808201c2712c5232751388e90b9432992b135464a4e0d80ee396a705c44b29a138060c791e89bc319e433f85b10c65198e35e86629b9b109c8514dc38c0e4522176c0d305d9366628b8fbe9b031814a314aa1819e2a826b9c11b1bc12bd65f28af49abf147c6484c698a2631a26aec5d126f5355602591ae84b3147c12c856887f7012419683fb06e10c4e18986da84b7096c62c4d3f871a3d6a697c67d0559349e0c68d729a4b18bc9524d1f820603f46434d178a3e3446309835b0801343637193c899f306840d48910993b144c1a284c119392ef62679327237926d64da85d3177933d699886aa99e3144ca814ceb8c2227ba655c1b30c2e4f72654c6e505120dda12fc5752406097c2d546fd8352130c37e425f84be4992652c07f26dd317e3458c6c974b1b9c9804b9b8a1e04cc6bd4b1f99e21a9a58ac4451abe13fc07b94709627145c9ea47998d161e62576c69b08961272512c0f91aa5274630b91ce92170b84a3448f185c218a246cc36d1e31221628c80f925be5402430c6e30a3e1592421c3652805205661d8c430c3a31023fccf771be51f968098f85023a))) (q (ReplayFast.packedGroup 6 0x1cc0364139827201048aa80b11a461a7405985a1044e00140da8059056212ac09883b30e5a12a429f840305e2051c26f84d522221a148fe94650ad6196c735873109422dec5c98b6513662dc2398c5a91351051e00285a10082455402c8227016202cc691813909561a740da872d0a7e0bc420183b309520a540578147135216a4079802f23ae13ac54881488b531a7434291fd28ca15ac32d89a51eee4e644d3453f87b20cce1998cd8828f12ac09c82b1052a0a6402091550162348c05785a1044e00140da805f00b2100c01982f1076612a40a391d7005e03cc92291fd28ca15ac32d8e6b09422e4c65a8b82894312845628b8504de173c7b944a18a7e176450e8abe828f0ecc178803308061a740e884eb1522051c39885a909422b14498826f033e3d1a398c65b03b2152c3088ba68b532d64561892f01f2067c7614147876613ac54882f1080607440a3865b254a50bc7358b97094223f45ac892f13b252c2250c53f0941051e8fe83b301e613ac5488146895701048aa80b11a46089c00281b500b212ac94f91fd07664444398802f23ae16a2398c005008245540588d2309560ecc0da8059044e4a7c09c91fd22220a5424192450b5313ac79685670a97076436c932a89432ae434884a08a7f09bc2ec8f728957016402091550162348c09c82950906121634e85aa89071a0c84e443f8da24b7411b43ad805603cc63a42f19b2a0eb41788e50827304e41f0c04122aa02c4691869d00b20aac1f08419990e03ac14b43e1808245548e880b11a461a740598005036a0164342829701e644440ce810902d60ecc2d58f2d09d64cac31b4139808245540588d230d3a16841138005036a016409c929f0b4e0ecc8fe9111052e36d40ce8109233213aa09cc139008245540588d230d3a00149528071041e1fec0d342f187d23e7a0d3c04122aa030c05985a1044e3e647d28f731cae3d5c7a18faf1f3a069c01c817b082a09049a24139808245540588d230d3a030c05985a1044e00141c380590b5601b414b857b190e069c07d8138834f0f6c6ca83d31f260fa47284139808245540588d230d3a030c05985a1044e00141c392a50b5601c4155857b00da057c19d8f490cb60f4c09c8549130e069c495819f157d069e2e785d31cb5057e2d0822705ea456a036ce5300ee01b209cc65b1e923c9c21b87a924b204e4324898b033e24ba09ccf751ed234fc7b3406d9ea23e9c7b68f9b1e7e3e54120805702f61bc2003c617229d00161c3804100b20ec4680822722aa168405880c31a461a743968007000a01b40748db501d615d42d3924b00e20a5432d820f01fe456409a83db1efa057c2a48f491ec6192421f8e4b027230143d3415f82be3dd47b78641095501b6036829680e73d2479d8f7b1c963e0409c817b00e5057e32484ab1efd01b6680804122aa02c46918f091d9a001434e8059044e1cb400380c3016602bc2d083b1070e0a6439881a702be151c036415f808245540588d230d3a089c39687b726f901b614c806d1f1a3b2c7a58f871f163e247268485006e057c912406d8532037c1f091fd01e6061481c841905e201b469d8f411caa3e840398fa885e339247b88f6b1e723e8c763406d80da0494768406d860a08fc3c887ab00da0bc220ccf471e9a3d4c7a78f551e6e08fc02b9317090610621f0c563254a196c038813505664b4412194b51f0a12ac7a941a780b201041d88d0122aa02c46918f0901660a643988ecd000a1a740da82270e5a1edc2c980c3015e16841c386eb2222075495a91fd0e5e14fc9688f27034e52d47c28e451e8e3d347ac8f5500ee08fc02b8d2684271924182898a834f3c9c7c68f911e963d947c38f892036060412081a6800b01048aa80b11a461a746808059036a089c39680070f6e164c06180b3015e16841d88387021600141f08ecd04261a0c2ba85a7249601c414b865b05664b4414c90f307b21f3c1158f2712ba152c95a853f203616a480c811b1dc116a662786491316067c4a9454b826a0f6c8ae853f203610dc3d4925920fe1924255898b12a6067c80c4213808245540588d23070e0ec4113869d0e5a0f84109829685ab042c0be904b03163f02109c3870762340411385a10082455405880af01660164691869d0e5a001c00283e10b5649142d48685089e03cc418816f1d9a037c14c8d3d05aa313c3248213145e152c29f901b12a5084e113804122aa02c414c810b030a313c2d08053018606d48ff81c925a235a45648a2b0eba09a4755821320d135a680c81171e211d7608d875c989f420408d8ef8906306d402080711ad20a5c14c91fe8e5b4554058867f253e16aa1f0c04122aa02c4691869d0b2616841138059000e36d407585750b4e0a5407f813507c21cb485a841521751cb6208841f21910f861ed83e10e5a121c1c1878b22e2047c8fb8fb48e5b4034029817d219a41e475190c3048201dc6e843e1a16e047c8034005821601048aa80b11a461a7417382ab052a016402081b522aa02c40598d230d3a0b9ca6987b7000a0f6400380df0762030c2d08227070e3b341f0872d01e647fa3aec487023e20c2396c05319ae47f4a3287cf00e20ae410786ef0e5a01dc3ae811705da047c781475d8312014c3ae8487023620c68b98ee48ebb01dc8208ffb206a09341f18dd08e5b000c08b811b1cf5) (q (ReplayFast.packedGroup 6 0xb5404290a703da1054a5a8ff5205639d41208a94810b12348628761215e08e43c3925924f21ea453c8eef1d71004e0c480a30f1649648b887a923ee0434042817d1f863ecc7dc80131f75062685381ed03121c343918a7923ee39920f6c05321123acc877902d0482106c0be8a9483131c1c2a182d5021a1c6c93c8a791d6a3a5c0098eb0830b0104002803722aa02c46918295044e1a74036810b055601cc03886d504561ac418f83e105ae2022051c41f070502168fb8f3d021901ce95294030acd00ee34f84a324961a041f94037836a45ac9688297036a0014113803b0532164c036810b070e01040e8805f00b200dc15c86c105a604c434e82b3076645542d084a9015e02cc061853f0806084c32d92a50b563c9c03886830ad615ec643820f12ba037c0518e6b03da3264a16807313b2468440b87df0f7e021426f9027231a30bc398912d05c2234a042ce6b09d6152421e87a90f4e496493c80850b1229e411c86ef1d5502166138bfd177e2d445c140738d3a16ac341810b193215ac79392a50806164c0398185010a28740c48abf0b522d8c1378ffc83db196c73584a90a52151c26a84d912520eb40c286ab143a207440f874b0e7e07b44c3855713910eb67358c0909fa0eb449d894712ae2584497854b87824f921d6c68705c2463433b86ed0cd6466c39f84ff28c20f2a051c3b30146151c26c85428427169c8fe83f32222445454884ea8147100c1d984a90d3a0ae42c9810b070e06d495285ab0d0615ec6438c9912ba037c05184ab172e196c0428bcd185a30f43fd8966810b3c9c03981850312021481b41899e3e1c8c9878e391d6a177c86b41858c923e1432081171e0d01ce32d8761213e410c884821321c100de0da822700da042c02080590d3a077c8aa85a1015e1cb401b83f30aea120c3e7883100e100de34e81df052e00142d0804122aa089c3968189076602cc15984eb0eaa16ac01b85290a9618da01bc0410d3a0a5c00282270e5a1d5434284410b420acc1d981df031213ac54884a900e600dc5698a7515c224548a28ce102661eba01bc0410d3a0a5c14c8005044e1cb43aa86850882455405780b3075a168415983b303be06242758a91018601cc01b8e272872500c0c28f8f082f09a41378a62830b061416f94f3129224f44b189310d1644da0c2d4f311d900de14b829900da042c0c28549000a089c01d8593070e083c20b87ab267200da3aac297000a01b408585a105660ecc34e81df00824554113872d031213ac54880af00b2052c241443f8d121a2c5e04189836a0014113804100b244441c086850f9e0622039c07300821d5403884178c2e089c2d0908280e701043aa8071041e105c350803b052e06d400282990b2601b4085838700b21bc411391550b421a7405980c3087e232c241818507e61a1499c911109d615243d58037806e000c03987c51df63bfc044c03901111f1603b8305047e3b8c77594f11dc901ce0b78d3d1e2601cc77c8649125d00de0b7810b030a00dc3e28d3d1d5e3a5475486491a3a24ba3e2c0530f8a01f420781171cde4a0c73e47c59cee0c1474c403780a600dc08b80890f8a4052044c40f07c610dc96b80888f8b3fdc8158a8f047e1f12465c041052e0a6411385a122aa02bc03880b303be1a741d687cf10630624a8b814a8ebb01ec03b807d1d111d560029403008245540ef87552549105e343803b000a074402f841709561bc425484d9044e168454888311c4e44bc8a99439280606242fb86d5285e2adc2b2852909fa1d7489586490bb226043e9896e89fb2b4457c8adf1586244c07c83c109f920c620b86f1000a168454884a90956072400388308e631cc450e483195aa2b1c5798afd122e1fee07c8d988f5718440ec475d8d56205c40e87b10e9607b44c289831c9e232a398c6a10b96262a378c005076512ae26f84a18a3a11fa20bc03b036a0014020805925a61a7411385a1031205dc1c084170e5a06d425091fd0cb652d45808eeb0c823bb2250c6a10d021a0c1f984eb0765105e02c8041036a001496982270b4206241c0817715aa03e448b4381a22211f20c4c0050db235e48a98e2680770a5c0da80050082016411381df0566062401d94030cb601c494f91fd0c220ecc88881d909d50626020915501861a742d08227052e06d400282990b2601b41c3805909021cb41f985a7190e062406f817d021a1c8c98781171e2e0e0478e403b8082455406180af052e06d400282b30d3a1684113829900da01641d9872d0076028e27591110103002c23e403ba5a2042c0298a91094247f488a82d3030a12ac8118ee71cf2405c8168ff91f7a00ec0ac8e31047e3fbc9e0912f010240cc1078417014512ae08b8f011e523c3c76b8003060a055489589148943014c1c3818902fa045c7808f291e2e3c3c78e8f2b000608fc03b86f08313014c81d90231cf240f480b902d1ff201dc12081890de10fce1f994d4875b0eb40a741a780ae107c92d414797d6306462089b31819031e16e80c682731b542b4407380063c3c1f48f0c80db01b414f804122aa02c4691869d044e06d402c829701d245b4017872d23ad01b602091550162348c34e80c3016616841138005070e016409c8a2f1b1a0acc86d82ab26221ac44048a730daa454c038820f046e159c16785ab0af6321c97781a701be) (ReplayFast.packedGroup 6 0x27da3c3c9d10e991d86304950c8eab181c2fd8b0c8aa7145c1a285530cd219ac6c391d28e5b0ce467d465f8992197a391c09714fe05d41df9434821b493408687e68de3174c2dc89968cbf2c4c9a445e78d1e2d7a2a2c6bb1689118658d8461167110f6309914e87e3183c8a7423d8bce08f21a3c48d0f990c5600d810127a103963718656817307745e440b781d2045205aca0d022902b61f88da08037485400d405d86460d1a02dc6670ce2354a02cc6130361006e00d884e804f181c2d440258dae0c7a011c6e7063d006e440843d0562482444c88c3087a0ac4a4392d100361d5445384b501ee22cc6b691c9102e1ec4663888d08e211d4012401b8046006c02e8059004e016c1ac865f1b65016e02d801b00b2008c3aa80b9016a4b2c2a28ad92435017621e80e5016e006c0e480ac804b01641da401b804a008c02e805900360a543918dae816f1b946c2402580b2008c02e83b706be1cb461b85af017202dc31b401b887a039402c801b004a0c5437883b68e5b10f437280e50036009493081ce8d53375c6fe85511bf1008e354843d0046006c396412d85ba04b2188c3110db51aa63aa843d00b6016496882b124121a7c35486fe8eab1d843aa88a308791d5621e802300361d543b0843d0dce039400d80251add1d8621e82b1087a1b9c072805d00b202b43b086db046236ea3b0c43d0046006c3aac51d0a421cb608492d0815b02dc056828f0e591cf614a823515211cc622287988e5b017402c8dba8e3b146c5af471b852a2712378c35f0462073a377c5bd249112c6258921c8d2b09bc9a845b394a63c0a21ec059015a02dc42785b30516017421e82951b5e016c3cb8db1022e1c740f28ec48b67213c396871b241e1cc437781c9242a16cc44485d3108203e444545b3a42a1bc439681c90dde016c02c871b0d2a271413285b310e21cf443d883f115a135417093050d22225239ec84f0e5a1c6c90787310ba6230a398c05b00b23efa377c71b087a0acc377471b852a10f2377c71b0e5a02dc37880e50dde184402d8059004e006c34a8a6b0392271496381ad13de0dd41db84f08e371bbc30880e519021bbc07289070c223304396884f00b2009c011801b0212483c38d85b3107603e443b472d90e206a4453819f0dde18440728059004e006c6608c81120e4b8c38dc3b703920dd2378c6ef0c22076437846ef909e10f405b80ad00ba016414886ef03920a544558daf0e3622f42e987238f2e1c7602d8059022e048c6e5471b816e02b414886f10b6621fc02c84e507751bc6427887100ba016445381a90f2d1bbe438884f04de017402c80b7015a0a4421e805b052a36c43cb46b38c3a38ea357c41106f91aa608284ea8b7716fc2dd469580b601649068dbd023636b22efc105037916ee34785f90c3a2c7a2d4c6bd28f9168e30a8ca28aa7181c64e453f8a162c5227ec4eb076910f621e888d00b2016c27e921b1ef201743b4853f0ff2521c45985a30ab21f9229fc05d00b60b9c15344fd804610f400d8db30212016c02c86ff242a14a429f84eb0a424cac27e8db301ee3de402d805d00b21da405c82a72412521c346873d0d521f942d1889c8a7f14a402e805b1a5e326227ed215118510f6440921510e202e405a805b00b21bfc6d98f7909aa137c08288a703523d2421e8897091a151490d443d80b6229c0d48f4900b21bfc2548f7900ba02e4153920905ce1a348d08a731042486c3a3848d06120b8441e441f8d2a1aca20dc6e30cb9106628e92d487c31474a7e43ad85b60b74476438387060eb461185d5167d0eb62e485bd16710e0e4cd89d50b76277216ac2d51c3a43ac87b42d5a556384470b42138c260d94291924e83db0d7c27186af0daa1b5c65841bd8a4a11fa0c4c67b0cfa138c63941859b6a11b46aa4159830a05640aa8ee6830b000c0a98e7882bf1904324909a821b1d0c71b410b8216290c94e8b370bba274a085c10b168e530c4f3410ba5364a742e7899a811300145dc401380263dba042c07700fa399a039c2d1029d01b688f809a802f154400b40538bb21c7201bca6504d22c02009d08b210a425c84790931fa60f740de40058de200dc0028041036a016411391550162348c34e872d00e601c4009865b21b618440ec85a723fa0fcc23584ea80270104002803722aa02c46918295044e1a74036810b00e601c41078593018602cc2d0838700261524a1f800707c2021430d85ab0af60f4c086805301121c3483a8a791d25022620a930f0e0e10f4320908d24164242029c415048245dc3d2805302be05f4044900882bf2fd43ad80791fad043602990770482402c85e90ab1d4205f420d8a9281134014738808920150216036810b006e001402091550162348c14a869d0026089c155807300e21684003820f01660e1ca5f85930b5615ec1e990c12176482c3c39279216641f454c8ea680270104002803722aa02c46918295044e1a74036810b055601cc038859301664b142d0838700b2061411b801325a6021416794bf0b5615ec64380df021a0cec1e9410d9f8a057c240810d22e61c8c2a990e882bf15148608a9f21a10216a5f90ba802700dc1138041000a45540588d23052a1a74036810b055601cc03885a1041e164c06180b3258a014c1c380590c3616ac0af857b190e10641c2833b07a6037c00984810a8a)))) (q (q (ReplayFast.packedGroup 6 0x501c2d592870af6195c36b80bf01664a1c4c981c722de45541db89b5026904b62f0812d0a7a0e12096c1d7159e07741c285e10d3a04b42d592b70a8602bc3829207038e0fcc8aa94d3076d1c1634e85ab03ba1c145ac83f309224e2a096cacf070a1a744fb86830cfe15ec2d3865b025a0a640cc829706f647c444e412d93ee075c5678af90952169c32d838511ee19fc0ee81df0bc22c145c08193240e071c24180f713ba2514a5a95110ba6271c46b897f025a273a5c0c5a70cb6547c1bd83b7009e073a582d43b05a20dec0dd4acf870a17846e685ae91ef044424b849fa716225a1c2c5e103ae1a744fb86a1093e13ac1c2862f15722be42d543858bc21a8424f84eb03ae23dc1c249b5a58e101a47bc08907750e164fb85e10d42127c1c281d709d651bc34e867f0af60eec1d9938b0b42440c8aa860f01ba198436b9241080d0e164fb869d093e2cdc2f086a109d61e140eb85ad0cb60994582942f160e4ba4173880904a64dc467281c722aa120c1de80f7070a0ce44a286872342205c41087b10e8e11944da88f7060e1ae42fd8ace960f2c1c903810f038e225a583c11506f647c2582c69d0b5a1a0c32d8a5305fe2c1c1bd88a71a552be62d383bb15874e2c8be865a924f457c4e246a385fa0bfc060449f93ee075c34e8927093e02fc05e942b0c5e2ae4180865b0afa15ec57c86a31325127e4fb81d7124e4ccc34e8ac303be07745c085a717061a041f98b0503ae2b0c4fb8b810b4e1a74002849f076d2e0e999905f094e46fc18080c1053e1b44a6980332a2a46ec1ea4b818d3a07740ef933325d638ac9c7802f0d06417c060806916c71c041db4b598e0a47f2561c9f7112a075a493c69d124e50ac3178ab90cb615f42bd8af913260a8c351c29f0d45249e360933323ae22540ee802f160a0a6416881c70375225699985af28de18c4341889720be03040348ac28bc327dc0eb889516b217845d3862f0c622d8c2ae86e3170637ac5c091fd25f62efc93084a90a8e481c90f892711092efe6408f2d17b12e0e3178b82974f17844fb8b590c6218bc0eb88950d3a2e9c6f582af032e151a5d3c5e113ee2d6431781d7112a2e0ea1d85468bc327dc0eb88950dc645e42b184a90bc12e06a698033076e16845f94b158b4e077437191790d3a1b048fe8b150db207645c08299052e36d4a8a4b8185a208940dd44058042101258acb1528320a64a0580f32a29178643085e096f70a5c5b2ca0f2a292d8e44a83bb27163cb48aa4927a85e249c1d58a3296b3075c4fb80e50db2225432d8611240e264c2a3932a967f0a6c59cd319022917862f08a32910b263c2e98af28bc322141d585d3102e26e44d587b10bc12cde3488a3394662f8a59ac993240e151a44ac4d907760ecc9c589a5220604d48aa84511c5602c406e929f11292cce341857b14ba11e258ad41928212c4e0198adf853202a252ec10714b91d5656f875516691e663cc82d28ba30b8421641d783ae17742e84b0785fe0dec0d945d18ba2275a582d11b2a29249e5108926926b0c540bb49278d421a1c40b8819124e386c4da88f729d616a449a4927924e27bc7e84af98d06129a570c6e329ed0596170819f02c92b7e3aa85fd16112b666bb811324752b26a678478958b227423e4ac3809e0eda55fc4d116491e3625e878c910b2f0c442895a957318bc2d74ab7897a133c5f04a2b855228ac1564a99869e00ba0a6c0eb02992a5617a9357274d2a4e158945093ef27dc547c5cb0ba627a24c5c6bf131529e6a8a83e70077044401d4a738c161f4a52ec0ff005d294e16993c7055d2776080838513ba290e0ee946e94570bec08a4a258d7630aa507c0e905592836507930293ef30bc2ec89d693df0b8477449dd833a4ff2494c451112924760758108922724a4489891c93ab132451249c9868a162a4d3c4d322412696371899b8a3e15a24c5c2db27d1261604b852702e5260e374913893031b9c18e496f8c362e02391c5270e4511c6238829692bb477471a49578d12355a3eec04f0fc91ef62e38b328e271ef428145ef8fba1c4c2f7495388962252497c7e508f124a6287851b1609247e0cf90e69227143448c436781ea0d9c01748fd91fa146c28a8b0691fb247c289891891bb11f4469c44f089a071c465c1c1005d230e2928176917b4094a339034916722cc45e83e307ba3a7245ed0a907d23a7a056c0ad1c320f741f48da491673a8485e83e521550bbe23e88b3037905d6292809702ea050c0e381c105dd22ce22584ee915b042c86548aba78e05c2453d1f1029106163488b5e813f036c04f401b803606121c0c01b070100ee00d803a8907006c24143f380360fca44ec01b1aa91c5e00d87169133006c68f46f980361be224fc01b093d1a8e00d86a2833b006c0ce48978036321a44ac01b25190e1600d838482b7006c0ad488d8036337a445c01b29390bbe00d82ee9113006c631488180364cf2141c01b050521fe00d895c90f7006c6e448058036201225fc01b097d21de00d93d290e3006c937484f803633fa420c01b26d120fe00d8a5c907b006c9fa483b80364462202c01b08090dee00d837a9027006c40948318036465a3fdc01b22c51fe600d913a8183006c060402f803600ba3f2c01b22211f3631a82108f8b09bc3d7c2e1033e0c323ccd3c705551e2e46e890305c6) (q (ReplayFast.packedGroup 6 0x1a8409680df166626bc09f84eb0c1a07340e2899f005607245ce899303ae028410b86c10f02051488a80eb07ae50b414b824f05a20b9ca23858d296a51047f88e7b117a2ddc10a8a28849f081c12792fc842f04b40e681c90d42037c4c980a1166626bc09f84eb18962e740eb942f085a4acca5a918d16b23fc473d821707d904fe096860d01be07340e2899f03921a8459989af0d3e114c088849d052a03d459b81b3027e1f5a59bc12d0c1a037c0e681c5133e0444599869f03921a844d78b9d1326075c3438b37170250b417394b528822ddc5c185c715ee296c3258c169707235c170898e96ef1a1c8c687bb1ad52cde096860d16661a7c06f81cd038a267c08881c90d4226bc3eb80bd166d0fb61f68a28935f32a44a284eb14bd267e41d88890b2125160e294b719521a7c576915510760eda0ebc1d7128a144428985c7133d075e4d781d70a2e171c5bb4b598d0e51046718b828faf1f5c05f81e106020aba3ebc7d70cb60dec5ac47d7a7021f5c1574ba383c24e04a0a4b9d8992133c4d74b83a80246325c0c2af1a720b425accce5250a0aba104c57903c208224d7cbb50b8e26ba5aac6bf150d2cde05d920727292cce34e86a1025a037c306915306a21fe45828d2529062ccc27587850aea1a7427994651b6a03c44e24b338df24a9499992b729a52c1e34e863103be16b2582c0892405264e3cf85770cf60d6ca1c87f903922bb44c985a12635264e201833b13264fea57cc09924e6437a576c2b125a203a424e4aeb8d3e514a56cc19f129d209e413922e959f11a43424a6f83221f5a529d39f046d28ce96880ff0ff12216103824f0cc1037e06f836e8e031fe42bb887089cf13cc43844ad86764f2c201449d855a4754155436fa81e312206fc6a1025a1a74a018575009e037c2778a1f06de16c40ee808909e623da1b7c0df0d4204b4306940306de287c277804f19124764279946486df037c350812d2806013c2ba869d06ca0d5427384ad0b62077404484f328ca54a449340df8d4204b406f9403009e15d434e860d110a1c041b7844b282e335c36794d30cc24bcc0cc905e81bf500c02785750d3a164c306849d1466294c55d85b103ba022447b802f0a7a507497694d307be037c27a82a3079a2a7c1604a539466500c027869d0c1a32248c384e7095a480c04484f302b528cea01804f0aea1a741b2835509ce12b42d881dd011200bc2798db525a112763729403009e15d434e860d110a1c041b7844b19ae534c17d88310cc10dbe34e836f191213c47158ad909391c06a01836509e2476c3808bb909e51c06a0185750d3a5194922870114b11f3636087cc93db12f42648b9c93671b0448343b981120ee24cac9ff05b629ba4a2c5110a262d5244cd19524891746303948e87d70fac10f442d885a174416e82e313d91bc60168021039d16e652d82db154504b609685b90de11ef622584a68de3275c2e38c248b7316e42e989de8dd735743788d5d0f7a2652096c12d13ee228c3754895856252e415448858c5e16aa41ed4b90fc72cfc15646eba96e47c4a5c889728dd0e46372883129be03020ebc5110a2e268a0a3c1dd11ed04b609681d713ee051c375810701fe225c41e87e30722219e26a83b2907b1f8c26a95072856534c1d946eb828e04b40eb869d13ee1bac3f1844b09aa10a23f1c3e10a791bae0a3812d03ae1a0c37594f908f6135429e46eb825a075c34194f90cfe051c1b0883d0a7a1354a2b414793ee075c09686eb028e0e4408387e322aa0eda3f1c9f70d3a04b40a3810701fe225c0eb86eb0722041407b94ad10121b04a0b868508d60ef402f8ab7166e468440f94b50e4e04ba1c8c69d020e03fc44b834f06b211b452e941d0d0a20fc0ee86d10d9e2024330915500d5051e0a383910dd51e5e0d9938888531a143698478872351bc14c8296828f075c09689f70d3a1a0c04083590852051a040c08108f5051e37589f703ae0a5c14c889513ee1bac0eb812d06c21e5c35182ff0d0652b459f84830262251459b83390d4212a48d088170fbe28cc1c8814713663374600479790121e5c32d863110ce4dc42414797a5e64bd40ca84828dd704b40eb89f70dd6183c205c52306b2102a375c69d025a1e5c0eb86eb13ee10a41ea80330d0a11a4002946e8f2f04b42be857b14ba19fc4fb81d70dd6135459b84a9295a1e5c0ef85a70cb60a5c132829f044e4b1c56791a109060edc0e78821026211bc30882250e8e1b6c16881ad146622141c894b513661f8c18647978d3a27dc55c8a53055e2c1c59b91a1103e1cfc4fb812d03ae15ec55c83d915d64f1c2be865b18f622645198acf039e184411b85a1072252d4a0485570a561e5c4e34acf86c201041db46eb83ae04b45768af90d3a27dc3758107159e11b43f283bd03ba45b41574acfa3821a142148b188dd71a7409681d715da2be44fb86eb08520f540198685160a2b3c3f24b0586c201041de4af9825a075c34e89f70afa2be45998ab9055e1b6436b8b070cc12b3e0ee8a5893bb01ac71149b5826654224a2c3bb08f2037436c932e88170edc2d0840a8bc30d842f083bc9133149444c817091ef1f9466b470586c20ef401f847e8bc300fc23d4005800a0eda214c62f08522e8c2d544298c5e10a21c2c157170d04b60eb869d13ee0e1409680bf016618bc97684230cb6) (ReplayFast.packedGroup 6 0x67c9bc8ae48f0f1a044024175820a05d22a9c4c10aa51bae293878687071bac1c146c38cce1b0a007c413001d20ae06a882a817315f405c4ae1865e3eda56ec6d31c650c4e2bb8312810b01e4042443f8d0e10fa4a6c44d1c4909de13b8db891031afc5cd45118d8222020eac51117ed010e02181d491f317e49a348058d062012133c5fd04cd21be35d88f88d871b0c43740d381a6547209ec1810279003e0c0800e90571044415490d921a06a44a64a718dc650624fcd0b121720e24863490594e2241417189f894e30b7c17088de8f3f1e7c48b82e3140d23ee47d8a7105ba2442567caf305b22a7247dc2e105b223ea562c611198128ce4ad82e115e5289e1a6914e942b1e148654a09a77216ba500c1c7204127c64648d7c93c304647d549c1852a50142c549bb95ba14242878954935f00cc210c421094d25b6797903f0246387a2e3d41f0b8e146c5bc48c986c20d3c52e87e529f111fe23b847f089a2972321c2db12f10f1e1e388c905c625b20afc15f0c8526b62908a9101d605ca391c3390e45268e1ea8005084a16ba49bc525126d268625e8b4c932b11343fc4717820a1c5ca654293845e0a4a4c9c4a9260124b64c989390a2e24b24c9c5190a362d5a4c8c4d519250d1e807900b1ce2401480383471e9108060a1802e828b0b441698201028a03024a8cb6d16a614345d443ab875626524a2c83b245d24de0828b26924f156432d490f888a358a47bc4c91785239e2648bc4917b257c7748bc49123224447382df121d224617082e3140121060238af890670b8c4fa4827862a0a5a3ebd3ed254e281a3eac7d5127e145c49947d58a32146c5ae47d39836268c28a88cc8f3f0b8416f88ee8f2f17ec530477b8faa4f3c57746478bfe30aa2ebc5d7052d18c631885ae8c6f132449b45d7a3e2544a2e3d41f12a1171635d89648b7f1a6c9014579977202a212fc525020a506c12f84788acf159c50485fd1429159e2ff860b1619141630b883281e315d407844e7845e196a258d0e31122384c704449d8ef637e41cd90b487db13b41cb43c785ba0b6c46343bb8dc6487a1d5c2d905be27c21d3c0e922fd0e462c68ace86270d54a76428b8772480a09fcdb5021104e6023804b02ed04b62298aea81e30d94a7640df8fca11da040c6bb1869004e040812d002603c428e80df027e32bc26f813881bf04b407880df0da21c5ca32425f889e1fe206fc12d0aea1a74a408abb0b222ee42d8836503ba037c10a40f1810203c4189828b01e3004c040812d0d4203c436886d50db2097c1bb858f0009097e2ba869d10e213b412f856081e30e9c2ec89b9010204b41c880f1074e17641b794390aea164419c83bb0e56207c1d589c0877748d44dd89a10a2e12c21d3c12d01020e4407885750b2250e419c8bcf0102276428284c918e248d422e851716e10e4604083910bae17644ce439193d217745a443778d3a480a1b7c4c9097a26b21b5c4d5192a473407f8700841302ec057828e821f19ec33f868302f203a408a80bb032a082205ac2a1021e02d2145c0810515004e009808105160c4e2ec85c718710a2e4ef85bf13d104fe09f86a1074e26642e38b3c827f17742eb85c513b5004e040812d0d3a15d409f812d00260a2c1af83b685171a740968b050d4204b4040801301e213ac1dd413f8082455404485670b5903c634e920303ba001441d825f2665037e1eb8b12802704b40e4812d0d4204fc2778a1f00262ee40e281cd09e61f94a324013827e287c35084ef025a1a745dc81c509e6519400987b7111a03c44934013827e1a7409685750d42073450f84ef177213cca32808129da037c05f80b3017a3164147809d016a1c6c279869d017a02d429e82971b6a457c3cb8333029e0e5c009821703d237ea10bc8b3132104fe096857501021a8410b94172a0e1b443698591177204fc55d836514660f5c14680331c2a388a10bc57509e2476c5dc84e681bf1a7406f42158aea0dac47b40dfa54a480c050c1df0c6d020609681c9025a183404086e3261203940ec80df05161e54096860d010202840ec86e32612037c14580dd04ca0394657943922a61a7419c942d0ffa3cb42b1856509521b4c283920328ca2c5422091790d0e10b4a208d4514722d743e9893e81bf04b430680810142039430d81d904ca32bc65494b725a20ac407b81c5133e03a407d80eb274e0854698894515da037c52f82a70cf248bc3cf84a906260ce42839441042e171c5e28aa3186a296c2328e3703f21ed210bc9c713ca26ac4ef89c111ae25fc2b98646842b4b4430694b7038a267c0748ca90d3a34941c882fb25b5028609681c901021b8c096860d261219840508abb0a3a28cc14585650ad2134c796413f803a0dac09f41d794ba11f209fcabb0b221a0c33f867b1589028605081c902590286350812d05020204050836e81bf18343718579174619ec24e82af06ee1b8c187933a81431a74a01804f014200ac1aa832f065a3b549c69203254a056c044862f0066388c14c8ce505f62102050c5750dc618344138ae1243e289c317927317e50206096860d01be0284a45857906be1a0c55d8a5d01010286599812d01be1a845ce860d039a07144cf802b027e13ac050831510ee075c9e382a102e2043c36980b50b1a27841de41d78c1a075c2d083ba83af06b41e389c48143))) (q (ReplayFast.packedGroup 6 0x10261d080250812097c8c381c905621bfc08a889329551026238836d100204143ee8478821f15d408743a1804a177c57a82b107422ed45a542b7856252e43f142338466009420482b7004a13b4277810515220a040248477020a14940b886e51c7e29ac68981ce88ef04142928171050243649ad86352402528a204d1b3081111c6292852706d9102611986e5004a10241408477020a11c423c4477804a0a0411986e515ea0db42798834881308cc01285250a4e0a041b6423388ee10240128233056f0adc734945109d229f463f42338dca009427684ef05020414a658a9111ba19f43408683027238fc36d8071265608cc2d88927063911de01282b123665144451828123662bd4a5c87e3042d102601285250a4213a4012840923660a02204c8a32366009429285210eda1b4c20491f10de21154a5b815a88130e0c20444718d021134027846b9c7e0dc2012c2b1004910265ec8408804b2ee40124467a78e0a9a13ec9bf1e49085e1c190ca841730246f3402588ce082c13e86e7004a4b4407f841f042e11cc235847726b511ae30789c2842f082c96880ff08ce09f428e86e7042e3614a018679090a28aa10bc27d004a1b9c1058217197a19f441e87f2842f082c13e84e108ce0094373841f07e252dc28e94b90de24a443f1838307ae0b542358dbb042d11ae0fd848f08e1119e235820b25a203fc233847786ae1fe2233c20b004a09f423585990dce46d4a5c87e30c660e5c233446b841609f423586e7197a19f422686830d02147414b80ff020e28343f981b505f645bc2a3856088e342fc586446b841609f414b846b09c2009423884770c660b5457d8d7121a512168ea8d31063111de2ba94650da21642238c4e129721f8c31982d508cf2bec5e4441fa4e60c7a13ec27d04161b9423384ef0b2e13cc71f8025083e4d6c6c2847525a1107e13e820b08ce13bc0128297083e041ca0180710fc5119e86d827d890a082c233827d083e1b842cb8f24883f0a5c23b8107038a043c238427d8416121420f859704fa1b8420f88ac8b2f165c35246e1838a0d5c48e427d8416279c242841f052e041c13e81c508e31f948c4427d821611c2012c8a3041609f401281c90e6a0e0c0fd8cbf04621e248ea8dbb133a26fc792820b0b321b824dfc4d1137d166623992d084fb00940e081c90416339c13e891d065a11dc242cd8d09dd09f601281c904fa28048d98383072e1a943198afb220d11de8d9838308e109f610581c9004a08c4698806b04fa46cc1cb86a51e4911c62cc84098d4a2c8c29e910484fb13bc2388cc2804b082c204802519ce071c0e0891d00560cb43f28cbd09c2072408581fb02b50096204820b004a0a1413e4025841607040e3891d065a1f94500802484fb09f44f3934f090910264518409004610241058a011625009601284769627072420f810b03f60a5c07f81c703821f940ad46e19b762ea44ce441f8dc2107a500cc0509dd10260e4820b050a08c49398e69021607ec65f840925a208c40e48475080e1a745004409841639a4277810b24e610244598b110b332f642cbca1f1625102629184088243415c0908f5c8b2b16542cb859921751656828859520b93026828839520a9301615b86e1063d2ff6026813e97ef01341b9420b9772082a127c1b7049d16ce5fb81e30b652fde77981191ebd082e10592d0964308a416b420b84161b9414a94c119ce0a242eb860d16421b9418d90db05f613b43fd856296430a545df84e90dfd278e02591690d0a22742bb81ce8417082c5908bf72366278c15890ca93c7004c4f14bf79b1a13b25fad35906e517a62f4910697e700ac010810884170ac41054bd99c3e43b41cf910084172f641054be1a20e0e8457d4bd98d422bd42768bb58026432a5a3c2251a311f8e34e82a905f61a743f14b3191160cb40e28372818f1a2c0634b23965a452c59844b19b42369c1c48da285ab12c416a49bf897626fa589c4cd09762f7a0afc15f220e4264322910095f74aa45a4449d893a37fc86383952171119e23382b71cd229f23a8c751183920f617d883c94fb0adc34c82f905f6348c3f149e78af615f448eca5d052d082e57d8d8d04162d1c2fc82b11636248407c8b23088613b4785951501d62ed49d38a7c84170ac44f38d8d09da2c4c0e281c9123a082c429906296274a6c86549e79b1a13b41588bcd12ce03e478589e723522c4a5e4c06721a51d463a88c0e977f0a5c025915096f30d7c0e694810db20a545bc4bb58a321afc16e8c5e975b0e3c7ee4b0d91662c324f1cb43187a176c4f14ba9893a27e249dcbad0a1e24ea388c7110d4d2e9e49f850f17612e7628e8c8c973712f45204b81897a2f8a48bc9170a322b524e1c3cf1a192346468850f138521fe8988cfb048606dc027832d111621fc9b94b79838a0e025bbca2113661f1a391d255246a03dc391490d8d7624325b8c20316db0b5c9c2809a895712ac0e088c896b31474a7d4b4d8952097a59ec4c928b52cde2648ad496672ba480849fd834227f258ac26b20f5075616d81d4962701946fd41ab81a606aa43dc527012e071ca108cfb0486070443d4af9a3c246a40bb491d838a0a5ca0581cd1239040e08180fd11112bbe67d887b04852bb607c896080b703e428c805b1dd12bae287850d12652b96091903e921b17fca734805921a) (q (ReplayFast.packedGroup 6 0x1f7c9268bca97ef4d3c1214a83899e13245414bf58c1210aa5f7c609163915a628f856891a317ec89648cf91a214544674be195ee0b844af4b5b868a51aa4f1c9a713c6471a231c34508c51dd634387730eea2d6c35c4bd98106442a5e0c51b16392cfe0ca8b3e83c7078c5e041ed884a4bba0c4c18903d90d9e4a6836691e30b8447849d58a322752389c50f0e25220616e8880979303549b64ad986062b625e0c41122ad010e1a78042964705cc0bb80eb21e92c763618b22867f0d1419f8b1c976b13244004179822205e25d6c1191e992afe25e8abe974f02fc8e1456989be15a2081c6830206532a153cccb274e34e4153430f80660c3c0544b8f85ea332c0dd8466854f4d54153462b8c5615925c2c4d114312d8635f897e96b7199c96644a38d3e1a142518b13853600ca1f5c1f507d5240626c8ba490672c4c4198900964724ec5af4b1385b60b744774b0d88be2a1a584c4bd17dd0c5607d81c1062a22341998a7e882f105c7c744c3939a130c4db4ae58f6e292a553c5cf24992a6e28d842a92cf173c4b341d98c1a076253ec5a1044e08da53cc7b71de926a68fe938092ef23544d4808312ed29d623090ac940b0b848514417882e2bfc20b8a0494db09ac10e45ef8bde493252cd40b040e445252ac2d7270a229a525d16914d90d8608288dd06c20d3c4654a31936e2f042e78bcc852705dc52580af194d011e02382928723097c1c88716945b4e6c5c749598782370a296c95918262ffc2968bc08c6f133c31b4a0584d6281213fc61104fe19724bec97d154e173c54d4a2b9456252428689309457146c2878b72900f1a1c4034a1b870e009250ac1c11239284e0e289459112251248ac10712a5238e0bb88e302e123fe47f891505ba29d23b6d22b0bf64c2a230c76d08c11f2e34487ca8cc70f043314a0d88962c9c67c4a09946e2d6c041893c9403045c81f40038006367408c8e4491ff0b8416c88fe93e736c476e8dd502323d1a4f8c7b724fd278e2b58c6693c3241c4e1446788ce0b4a4e1c4eb1429251e0cc8ebe91bf182446f40df81fe041c01787b701bd20c60d48830927719a421542f1974e146417848ed92761464285894691c32384472c5190a1e28b2471c04911d92386470850b11c520c60cf88e489e713cc4188a04937f502c103809a906313cc41842078176081c9c249ad96862c3c1e08b2a9343145c9f0496da5a628221cfc097069a001a178c50b129502b61cf80ad02320bc24b1c34f14b924a6239892884a7094c531860114a920f6703901d02463c4a3f1c83d0fc524a65f98bf6924f041c24840df820e037a475c6010c1223aa476c177013a02bc0a748ad9822142c5e8483d85b60b7c53a47e393e60b645024495892a1f8c6164835979e4c8c5e5427584ea305a418c2e111d9200640086070c12286a3b0c7611612182c509480f9c0e43741ca90d68fc718043038b928edb1db43f18bc0900328c43058b528fc70cf41a18b848edb0cfc1a18b5a89e70b8c16f8914892b180c3008b8489231f944f8442b8d12464220fc81521a10ee697c8c00865713244d042f98f6e0ee42d84275980e14ac5f342538c0a18246164217983e30442958bf080cf12f42678b60804b2ee401282b104ea019c29086e7004631fc17d82f904a61b4497380db018214e49f34067804a09d4158945100ce3634195406784ea019c10b90db0501085e158806719ce019c372827525a203ec012869f296e0ac410b8d5100e2278c147c4930559085e012869f296e09d4158945125a203ec8ed84f100e2278c52c821680cf52dc012869f04ea0ac4a28828f0392209414191d71b1a019a147c27525a203ec0128701296e009434f82750562514496880fb13c601c434182ad278646cc8ed88ac80cf18cc8ed84f100ce2f82129c02317d208c401187e318fe094c5d2828f01b64f9c54889ad092212544f1432b89e213ca141c1c1104d09d6158802504ea3624141841f05620a0c13a80251b120caa20fc1c911461fca141c2750dce0ac418f82750dce0ac4012831b05f6107c34f94b725a204fc5df82ad1a6215d487c85d70a720a0a20fc4d3297909d615880a904e90cae36092b306561b3c20f82bb29220b1c0aa81fb0026258c47681f511fd09d615880251d7a0094a5b92d10562203c13a80250d3e4b44225852301fe1db21d6c3ad085623fa3b6d16913c62234342889d0c2e0cd420042759b1a09d441892d10eda0ac46b88633100120c601294b725a20ac440789e7238d1db616a876d072d200657d90d2850b1fe455d86d9283509d613a82b11d7a009213ac2b1004a09d414292d1296e1a7c40084f1177e492c09f480f89e229e2400c69f089603fc4f142758dca0ac418f417b82f605f413a91f505811fce08581fa89e7469c8ed84f288f3387c14a84788fc71b849f347dd9e5e278470f47898896203a2f4d0fd0bd241c23b6c47328e91cd617180831be91b8629d853910611a960278bf48cfb40ec1ca902e8b33042c2a3d2a108ee4002242d1db12d911e65728f2e88ef048c08e8ed288e30bc408d839e8813002c64943a1874a24a4017439f9e463d8478a4355873e2eb2119c02b06e500965dc8d8d04660094158945109d908ce8d9802507421024158823306aa21da119c02507420ac4a288ba50b2e13cc027823306e600ac197815b1e49) (ReplayFast.packedGroup 6 0x4ee410782cf19f2022a047c3db07d20e74196904e809341542098cd3018602cc00b87a9086e0f6c1f183e920a61cbc827401780be334c82a80af1a16496409487690246415c77880e9016e120434f84930d5e0c8444e400f80ae41542098cd301864174024904901ba3f8c6f3800f20a60c9c1f18437002e1ea43d380a30ec60f22007d05d0092412406e8de71fc6015c6699055015e023c09e87910f4a1f24007876902461204609413d809241247f180dd1bce41542098cd3018602cc3118239209e028c3d4843707b61cba051ccd3015e49640518e3909023d740918c12811f3f8c82e807720aa334c5e4864120b5012603b805720aa334c120864517923f8a008d05100ae4164669905501b641247f1801120a601f4024905d048219145e44049a0a60c9c7f180db209203646f3805720aa41642098cd30186186c09e904f00920f6c0478437002e1e9c11f823b0ec64134823924319c504f62098035081e0f743f587a90f4e005c60187830ec608ec2f74049a0a601f47f1818101b6412406c8de700ae41546698049208e08ec15e813d1791012602480db209203646699055045206dc76a9291049e416c6dd864913320d44413413d8b2618f466a401181b6412482a841319a633747f180d900ae41542098cd301861ea43d2925902c204f43d680110ed23f1c1be8481278d058606d904901b2379c82a80b3048208ec82e904704b60f4c016832127721df42c9816084b7036c824823b208e090482e809104b533e60aa8fc699c73ccc7e345ef9c5e17bc1a44cdf99a6415466ec7f720b533466688ef099a70e1c82a820b20a20e24a06904e99a305440aa809b1f8d31ce05b8f5c892f1da40918497074e3bc2609c0b71de12fde34486010ced2dce36e8d8e965709ac2e7810c964b18cc86945838e5a160a12acb2504aa2fda592d3b122612b7e33c82b3194e02a24eec03315be277258cc6c126ba472a578c60519e6334c89448dd8a4a041446e4ae182862c84a104a4596321b6a381c61718262bba33ec10305010c5e15881b7168e48fc18b462585ea332c1588b47062d0f961598699244639a4639433d975e2dcc19e8b2a864b0c941f282190e06021a2adc46906e50ea60d085150ab50e4e33e83a907360e4c6ef43a9a05a0ea46ed43c98c4a0f223a8ccd10ea1191e3238a5693ff45748ba4989977207ea468c60514891a4e592869307062d0459d8b45169615b446843e787ce0a5a358c69d0aea436c159828d1a6e1ac4a3286d50b222b8435b497592ea26223b5c50d0ed52626578898904d627fa63bc60d26be0f5a573c013169519f633e8de295b32cf463b481b8daa206a4a7c2950359238e4a78ad903422b9a0dec525097206f422788e2998b1b040ad44f99bee37f427c8dce8fbb004c58e43b987722f8a1d1c7dd071a0e8c6ed4cc383664aca25ac4b526fd1f061ad82808ed715bc2fc911d04ce1f043e1876b0e323154320913e997f176ca6c47178d164f121f7c35f0e2d088e344860b0fbe1d5c35c922d07de088a11cc3e9228e08e23c9c6970d69103e20783dd0f251bce1c486f2984301ec6c94ad1817630824e2c9c5241a2b446b981251b792b469068da91b5927ee568826f04d627ea568ca3504d22b42610c0af05212046118828c85ab2ee416a47dda03e0e6c6ec45b3817e204219fc3a90726380a0f2cb3b067e2c4208dcdaf0fba16cc08d81271b8207946df45b38b6637a40f28dee8fbb1f7408d81271b95276e36f91228467007411945d592520e5a2dbd1e707a5157e2db85db0abe175461049b18d121a2c4d845b78abe16dc4ed4cb58fca11ea658cee71bbe04647a84aaf9c8206840cf8aae995f0074412441fa4ce4bca10bc6330a7a085c20f441da0a2107482c4ca7a2aa02248e882a882f30a5c02581c502f221c24e9c013082d25d64ba8269235925d64ba826d13a532767c2903b208a19147ff47098d320a5c0e2870899331a646394c958c6613da081c35f020616420acc1591f7a05646a78ed68aef34e46bf82d0839700bc1f9832906b905e6341867f0aee05e20e1c1c3039600ba0bcc69f02f200ba646c69f28951cce7968732990f1a6436f86b0987b20543198f30984f18146a68a4492c730dc20b828d12c5245607f891492c718cc4b14a7b8d3a309a4b1c81521410c7e45194b880d7258c67380250d3e0ab437294e125a252dc0e786f1037230f453d83d7190e01ac18f4c87a7860ed261ec6e50a4e183c92e49638d3e0ab415486e529c24b4401294b7177e1354225882d12c6228c3ff94dd005a30f24b3c96711a92a564f585bd1875174634485d0854f0bd4153869d152931ee35f89f498e731cc14b81c10e1131ce8f88c71a606475469182ab017604525c7c297020203ec038930287cf0f9c384c7091afe283e50793028e130aac1548709016d1ee63dc869f171d23668ed84f108c22362633d1e707ad0bee17d831a98c711144d046658cca118a627c80b06e211ea624cb97068a2f4261ed49f13b930b63448cc4984f4ef407493028e67494439943bb920e0eec29981fa984702240fd435d88a64522003c09506ba001a4b1c4d50896012c4b1914322ea4d0260ec1dd2605306e17a82a89833149c049931e9827149c049931c9813050c16b471b8e361bfa56ec0970c2e1b9c8918add229d30161ac85de97ff))))) (q (q (q (ReplayFast.packedGroup 6 0xde40698dba801b0094299828d15a2003414b822503920b5c08581ab013651441b690b1175207920d5c29705ae03ac0e0804b15de2db2006c025051a00340e4810b05a20a6c14a85330a8d063e36090d911190036012800c83030acc34c940d015233da00bc0cb002d05861ad843c822f40bc814838f1bc5040e07f8107142503962b787ca81bb183408140b586b2148c26a810500e247c494088ab24f643d40b8409f8a3e274201cd14f0b420ed200dc1231759002686d81170036183401c801303f6002401281c9016a3224a32860d0dc61b6c04f8660816b07ec76c401b80120a0401c801b022e02d428e932a816b28aca168025039213cc5b78563095202d406e8baf067a03e41fa40dd96de13cc06e8ad3163628dc4db8269033e01943d78c5d0fc103765b784f30e6102d65158921129224c49eb893c813f48dc2cf403980121834371950a80130764113811700361b8c8bc856309ca02d40ec81c9013e18f41c3800901ba00e46cf40dd822e006c0ec80b50dc645e41f081c9013e03747388bbf023a392a06ec63d022e006c1c381d9016a1b8c8bc856309ca072401c800980262d1c11390c71bfe419480890cf01aa1e44028807b082606043d2875b1842091400490a501a70a8c8f540b58392006c37185650a0e1b4c306856309b21394254917903b20f840728117056220e491b80dd0aea500c0e69465038a0a5450980b50672110452c80d301b7004c2a340d3885a50b45b78d4517a100e64b58a6701062e5a00dc1c9003600e459a81d88073058430686e30cc2089c00d81ff022e0ebc796881300661b8c0cb80d30aba00e418d40d38c1a311a00dc1170c1a1b8c1d7801b0a724c5200dc69b280615d429d81170c1a1b8c3fd866101b6037406987fd031e35d455d801a831f15d464491be830b00ec3fe41618c1a039208bd0db0dc6058414087c1022d0586430860d0dc60f3c939866082bf165474341559606307c0d2896a82a7135c3c9413d802607ea094c4ab0382249a092c80f067e43541cd8e048243132467041178c1a3502069c679160a2772061c699096502ee2228722814727dc355408f8d1e1c442d2405d88d64f6202bc2b1008a270a024c013030901160228575007602a44384045807602a40bc403b8076010444480450b221b44380404580760d443fc403b808201141d88029007501160448c8d008a1364020915522ea4cca022c453011216fca7a869f0222450c157855900560ac414a847b039203d48b382270cb616842018a2323020a5402091551012050ca16804900261f5402288e70f3e179a024c815187618cc2d08227009230f482081171f590126201804900ae11c45c940578b863a6c2618a9112ed012679a8125208901160af85e9187d00e614a89c48063064c0d7802e802b0b3c91f40118216416a004cfe3001200446f380151eba045c3d18ef0802b416c00a80111bce00e40189054807300446f3800920ae04943b78ef0806303549e38481031e33a432a9051209e416420e838d1a42154492c87a90fee1e4421b90490c820f7482e827920a500560088de700120054778812520ae2194674904f1f8e3bc40a9931320b200c41c39055083a03542a880170b4239fa018c00903ed00560088de700121dba008c05f0252415c008905902463bc43b49051083a01240188015177e115c239904f1d5a00d40ca904d1f8e01e40c080cd00a20b4c01c92731126345473f820f049205549bb4039864600d403c8181019a014402f8d09209208fc069925f19361dfc92c8d9700ba0d2c1be837f0c0e12242458c2d05860bb200ac1950176107482c8181019a01440a88105007200542758699055100e60a8904d1f8e01e42a4852118fe05cc9639049060a06aa00ac05f209a3f1c20e80511a1612042498499037e0052018c04900be04a482b8011083a41640c081231de21da407480cd00a2342c08a869f0902124c9e180311cfe011444490511a1645a471487ff045e22348239049209e3ab401c8c6c8063342c07481152786124c34f8fc720b2033401881551f8e342c8b4889d111a0cd4827832520a5012602f812920ae004420e81231de21da4066818f03a639fc024815126a901269e3849301d2017c01884810d3e4144685916900961c0444687ff209e3ab4107918b105100e692c8828802b4144823897b2a36005492c820b06f9005e1f48d651019003e0908de680133f8c0048de7002e04a482b4009a0a2036473f801720ae003c82a8039209e00241ed83e32966414a004d05508223f8c06c8e7f002e415c66980af10561ea43d3925924f2343c778804900120df4240848718e5012606c8e7f00923f8a01ccfe301b239fc669905501860fa401c882b0f521e9c92c878324f244d402e838b010e3d7422b8ef102a24a4a00bd0550186414400b8e7f00ae03748248fe3011e413c1f4803920b6192437987a724f20122047cce900af00440074049818602bc6878cd1010d005e00780d900233f8c24b8de6801f415482c800f0aa23f8a007d05920a2004473f8fe300ee015c82a841319a6030c0c0800f1792497c00b8de701ba4124324905a801f003c82a841319a601246f380dd209208fc11d904d208e337c3d487a724b21d8c93c808f20a60c9c1f18fd5043212347e38f5d059e3802047d055018602c404781b718b2) (q (ReplayFast.packedGroup 6 0x1b648fe808b01120a5c14f86570b3100c68b48a5c803b01bc34f844b22d200748e38cd9122a112c9f78d75052e0a7c87c80310a85007634f844b22d207249f78cd922de2454999847d141a29ac00e406f88961b4c5dc80a900de066c14a847c80df112c3698bb9015201bc14a829929a611f2037c44b0da607240378bb9015200b433f86d10d821a7c2da8c4d27720a5411b8d7508fa0fec6e680db0f7901be22586d327de19fc0cc819b267e0f640a384d3094601ba0cdc67f0d3e02cc0fb80a90b620a6414f89ae83331b4c22589a708fa051c059946d21c9051e34f933f07b2478c3de8bb901b5051634f811106ba005415740df81b60cb4a4f40db962602a2037c0a923a201ba045c44b09ae022c06d836501be1b3c33f859d283a128a06fc0db011616348e340db81b610cc26b844b15921a7c56f80de81b7022c26b869f08961b5c36984750f6e066c0278c4e8117135ca1e86d7236900760cc92d103320d740c98539084e108c096819906ba0004194801d00521a7c04584d7067e32ba045c001025a06641ae814b09e211bc04581cb114d022e00e80010056022c0e483708117274430b86e909ce101a000c19906ba114c088802b06721a7c24084a703260d840e5837906fa12a426a84d909ba04d41ed8145017e1034211842702960bf414b8001053216bc0a34001841e0e1c15782d11a46089411485930cb6000406d8155193a022c07c8bcc800328442a38013146205544f987291dce3b8c77280011541051600e8145039606641ae869f08a60ca43ff4145822206641ae869f08a6129c0c9838b0182051412b438b86fa13640e584d5026a1a7c088819906ba114c25382fd0c2e02448a689fe85fb072c0cc835d0652114c34f801d0ffd051617e814486fb04442298d7703320d7419481cb11310de61d894a883970664015801d0052072a1b0c19925a1072e2c681ca8333044434f94a906c2135426c8a1109ba0ec4254869f08a6044425380eb01ee007419c8295224e323464b80a9008a348c8fe8cd703321ffc2b583790cb647ac009876d146211943da87150b1230c21bcca11083e499c673942f23d6004c3b6897d146214b41fa82dd12cd0d8600e8029025a24a419f82950af10d4604480a8867f16341f9432ba9d206ca145c69f051604b411d883a851315b42de8bf484bf1db40e4942484931f9425c4247836e4e0c8c240b1816202cc1449394828f00a400e91950a21019e1a28c65049100e655b803909521e3419f851d04be07240e281cd125e26fc419403989521e3419f80090a3a0cac35d82470072004c0338abf161232f425091cd0e0a17e43418b5f18962de40a38a7a867f2e04123c32b048e1e3455b8039067e2afc25484bd09560bb40828b7115190cfe2fd87dc848f15bc35d803900262e6c5fa835117362afc3c68ab70a3a18f42c082df067e1b9c2b48619048e2a4c4194351956e15bc2fd801306a2276489643518f1a0f8455f433f897a2b6a195c4bd17d5019e5c0835f157d00e601c832b0a1a12f45b4403980ce0cfc01c89bd157d0cae1958067002638b435388170fbe493425e8bd6865700e419f8b4d097a2f5201ccb990a1a0cac1a8806709521a844f68af50c260d6c01c4351973e019c00984db08b2142c7168d0286972eac2878938867f12f44a1850f17b50cf64a085191741019e4dd8a1f1422133c25484bd17a614346028066864f34cc89e42e5933a2d2413582e4864b0a5c2028a1486431c24147431b85c21f843d740d185b23b7a062c83113fa236a045c0c50006022c3868707087232c2062c0c501a2032c6ce40c59bbe031473c416385be18243ab81631a850be634487d885db1474464847e8593181c5ad42c380261a9a0ffc26f03fd0af631c85de85470ac43dc428f8566326208bc3a3022d05e637c817881bf112c8b480de84ff50e44d1427d8a1a243a13cc32f0ab5098634884b484b70e1c2af42498a2e118a120c52506c1079628681e483b30b7c0ec423d8a16227a11dc57d148508e62859140843315ec17c405b8992016a105c26104fd080625785ea818f142c06341ff8c060b220f2c5fd227d07663028c6083af073450941d3809e2cc20d5c2a9055606d40d5949a837f0804a0541af851e1ffa0d3c7b10f7e02ea0c1c5fd1ab504fe35d938681a70d448a940cf86ca148c3f281d6806f00dc4f440118a8e0a6c41e400d852a034c00881b7001a2efc07481af1239003600881b7009646a400686c1019e3d149de81bf07e624746dd813f06ae11cc13e8692827f033c9de804b002206dc3608f4507e6034c8d489bf03922ea434940cf81a600440db804b2352003436085770b261a7420282ab14ba3ccc09f85750b4e042c714882521a641ec6ff8ea51f0642c485c89f91fb2090406780770646060c0d340d3802206dc08280fb104e06bc06941bf801a1b040128f45277a0fcc57a84ed20f23c9486581c913a506be0db91a9001a1b040d581af23ae1c0434f810b111a36ec4fc863302be265a0d7cb3f08cd06ae360857705460a948eb879881a706dc02591a90d8206ac2bb91d701a506ae7a283f301a72bd42768ec88023012c8d4938505ae2db40e980eb020a034c0d5800d0d820ae43808010835713b405b86fe8023042c038906520f63a940088dbb0479034e168800d039244c4085836d2162) (ReplayFast.packedGroup 6 0x72415a88b117ee22fa0a7c11f033205b403c80770566397a08ec89b115214ac452408582da01e403b9165029e02bc05e8193032e02144c2816f1cb2390c29e853109ba51b408e8d9a829f047c0b6928922ca01f403b8c8f010a053c97d80290d0a150c03b807d00f63a2405f84270f9e078445a411f834a26140d28cab02da01dc03d81f7059e3a0c14d86ad1cda391c08f8e8c83ef53a40a181a504f6306457741a58d8207dc0d241e19512078474041cb852a0a0a0b6c16d0a82025c0e581f78dba33ac508807900fa01dc4528887111e31143e18719041a0fdc1a281f6841b181c0fbc1c91161069645f807900fa22a44528887034a314c2f1879b2652223a0f1c765233601e403e807b0a0621ac43986751bd905b60b686dd039722a404b807900fa01dc44381a50bc622fc452888f18d2316c62241a580f201f403b88bf114a226c6348c5b0bc9066e7008697094e16dc05e928a82db05b40b1823483231b7c290819102c608d436f8163200614842d1819b0eba30a436f807700f60ebca0e8e851d1615841c484e510fa21d20cdc1630456328a0ccd35d26e6053a0b1c07d00ee01ec3608541033232140b18c8e8333150468986c1012e066400a820d006602fc1ea41998a8247d403e807b196e34a43c787371a59064636f807d00f606442a092b11a521cdc8bc419182221adca268191020a040465186df00fa01dc03d858f06da0dcc1fc83ff11623a243758bf88323041465185f70a42513457c8191033205a40cd885100ca01dc258419b80ee01ec2a2886d10aa267443c887505be09a4a828716833314840b98ca3056601e403d8199045a3f220ccc07900fa3f5a0c8c521289a2be407d8ca30dbe01e403e927d292a183c45886eb056606440cc83fd1fad066603c80771cc6366c72e835505c906463a7917882c74dcc58c414586521502088cd8d118902d629e8275219d026e0158a1523e102060408c3b21b6020461d86b700961a6415986250d8202d404d81c10aee0ab4154819501d200bc44691e71b161b5436b81110dbe29fc147845102c60b5c53e8169046e16cc0a2416384520b3c0b94145975222cc2a19343161504460408c3b016a026c07e869903821adc159857716c903f600d828e813702d40408c3b0d6e012c0e79291230a4e1404d869905662e3c6c481b2816b020461d86b70d320acc36081c502f215dc5074081816a03f408888210e8e205c3ab808113be296c93482e705a207cc52d824f0ee230e2088c0130d4e1aac62584a9234e239a07ec0130d8203f408886a70d56309462584a9025a1c02088c8210e8e020405a89df12be4ecc52d40fd8c4a0204448801312be296c3048b1d0a1e301a040c0811716004c07e80810222189436181450c0e2f8438e895e828b19a49ff8be112be181c54d411183923092040c0fd12be18945f089df0392309405a86870d82067c088881710421d1c76f8081186a30e42fd890713761ae2088c013222e1aac5f3801b11cd03f643d8013039230945c586070cbe2f1400d88dd0a4a2f9c625833915c212f429a8241168102d63128af681271a8407e80b500260444304820f028a205c3ef81b3012503f605a811101fa18241078581255e257c34e81630f3e26ec3ee4163804a47c415894b9105a4c0a05ac609041e02d49f98013163a051e3cf82a31065051635584a9234e2ada05ac58102220414292820f23e206cc14940938a4a160408281770b16024c19c85df016a0bba088c145041e160496882b1296e52e49488ccb028e18241078111255e29ec2dc414794221824107858100261a7c0a292d1056252e407b8c1b02220b6c54186ab143a205c33987b116190516088820f022f1f5c0d9879e8223004c5088bee81fb054400982e30c12083c2c08b1d0a1e145407e802525a20ac4a5c8111079644b2088ca110a0e4abc00986690d4e205c3ef858b06724b2c53d8c1681fb0b8c3048013163a145428780fd07961a9a07ec81710421d1c467890901bf058c97240db81b6181c00980fd01be0b8c5e040df81b62554303851301bd03f606d88ef0c0e146c06fc79f0fb9036e52b89d7182a2bcc4ad81a504d24b94760873480df0bdc18e4031848e00ba00dc44b0d3e006c41684d510ce0d3c018867f08520f5c019808b0d3e47542aa804f0d3e01ba045c04f0d3e35dc037c0df0536329a018c1c90036219c34f844b22d213545728d770222223200dc01b0392022c34f844b00620074572403191ba006c0e4808b0d3e112c012801d15ca269c0188383296a4042018c02508961a7c0e4801b0116007457289a7238e292c8b4857f0ad62ee414a894d192612a41c194b5022e40dc59d8755143a26b200ec3831311006e0e3801d01b6006c14a8c8c803701bc8e3869f089645a4018850501b6007408882af0c2e148c646831101fa2ee40458d7508fa120c0a281910222185c1ed85930d3e10840a586e9296a18f4203927301221a8c31781470332066c00d903d1fde40cc816824b0c4d066e6f28ddd1bb6374c6db86268037006c4f941999fbe3f9c7f28feb1b8a189a00dc1e30035051e76d8ee31dba36b40f18ee681fb03f453540db80de254a018c44b00de336434f81c906e2036c018847c81b7112c0378cd90d3e00c4037844b19b207241b88408803b112c34f81c900de336400e80310dae))) (q (ReplayFast.packedGroup 6 0x1e1c61191fc832703740098e3d0cd6017c5fd81c9003630045d88a11014e1304a4c8ae281bb271c06e8c010ba6066209dc1c70fc9037602f8bfb0d0e019459681c9039a0714523813b181e075c015942d181a004c2ff86a7102e539c4a580dd037e2ec40ea8a9682770724523805f17f6271c0328b2d0bb218141358ced085e2dd4a1c8c070b76303202fc9c71c5a04ec607819315c609bc6b3881710421d5c3a3805f0392291c60694db0ee238dc17381f305a22a5a02fc193138e04ec60785d915c609bc7168d67103a1d2c0f8805f0d4201945968c01035634145d8833909be0ef20c9c1a5180207340328b2d038a12445d889c70276303c0e48a4704d6176471692d105860ac407b881d0e9607c400c805902f22edc1008bda8277271c0048c010ba6066a032c0651802064c4e38c110bba04ec0cb4065938e064c60885dd02761aac40e874b070e019401281c915c647cc5234193870e00940c981d9023f0724523811f02d9076615989c700ca300450d8ae3014e2ec409d8387177237ec27084d717f614f4354419383b2436c6008d8d15c6029c5d880fd032507661c3802521b607240c9413b89a2133425d8c1117f604ec5ed40a7814e06ae0d58c10814f436c05341ab834a2fec00984c1032f065c35541a58026066e71681998d4e065e40b87df249a3032053c06d08ae22846078601014e30442e589c704de065c3658a111b06145c7168d6719da2c7c40b8821082a1f7c3a382731dbe4b0c12694c90e0e1c3c21b834324ea371c3164197981e271c13780a71822172c300819916ea065c4a582e10eea1eba0cccc0f014e30442e58553068a0f2c6818c0c832f054460789c704de029c60885cb0c0213243558cf50c9e205c40e882106720d0c3ab86f70e8e33ec34a8a47082a294400b910a814f50b460789c704de180405381971295029e60789c70b9e30342b7826f014e180422b819914221b7c3758a97021a291c891858300321d220cccc0f138e173c6068ccd014e149c606856f181e271c2e7826f0c020b6416f8a97148e1b040e38ae113b6160c5fd87e703521d1c18582e706562bba0cbc2e11dd21dcc3d740a796ea4f6c6078601014e2cb42e689c704de32fc40184c722c1064e0b68a46814f303c4e385cf04de2dd41a28601252a39cc2178bfb145e029a0b6cae3041e0a34607816d17f6271c13481a903230acc7f9416fa85a1ae20b6c9c704d20acc667907b0bb62cb20b4cd35064d059e23484ec82c728b4004945e82970b440a5400b801603fc4ca816280170d7c0e681c50702002c65a416381fe041c444816309aa47348e341638206041c44487f902c60d7c13f833682c70d7c6be8295042d053e3088cfb04861fa432b41458d16208a088c2db184d0216158869f063e2dea03ec2e3051101ee17a889480f3142c57840558cf219fc0fd8de1002616b440a84f680a3015402881ee80db01b445d407786722372036c06d010a004c088406d91760214009807900da1fc43fa88190e720b0c35588b10cd61a3c01c88b500ee221c88e88a480ef12a404294390df6220c262888e80db0214036807d00ee01ec0a785f9116217cc33482c3102e1d5c0ec8144829f053c45a8163117e22c4042869d002601f403b807b0aea2c1c0b386c118ce41bc75d822918b1059e042801300fa01ec8f68c7720dd058e45f8085029e22d403c807d00f6058c33486730586205c3df88b1108600249528a110c36140c2f885ff0392215a0b1c14f116a01f403d85f50c364a94458414f80fa01ec2b985f3116217fc0a2c1c910c504762fc947680db0214036811d0d4e004c042411d823a0ae40a28872823b1a34439886b05ea52dc15881aa80db21cc036811d117e1b940a2814d99964e9ca5b9291168e38a411592e0828b01e403b807b05624b4418b8e831f9205a40a6411d823a22fc04281cd038a072403b807b0dca18346548fe100262214748406f99962d1c0378c58823b0514434808500260094a5b81c925a2071408e4145810a205c009875700ee01ec01294b703924b440e2811d10ba0b6c11085ff116d04764a280eb25663f3a036c8170eae21cc036820f05620472036c873102e1f7c0a786010fde315c42d8145010a004c03c807d00ee52dc15892d1038233242c288b50ad61a7434281671fae3a7c0b4806c828b058c0a241678d3a36d4199802e829f205c3ab88b105620724431811d80ee01ec302811d043a088413282e305b620dc42380230365047603b807b14d904469268cad18ad02160888873010a0474431408590a20214170807900ee01ec134816d029e087c36381670e3e1de4972416d833e02120a7c1f90eee4b92042c08510890476042811100f201f403b88a5108a21cc170811d111e11140cf8712823f0acc5b9411d918a02140a281c905660c9407e4085918a04440c8808503660acc08e807900fa01dc74f816d1fad0476042811d00ee01ec3eb887310c6047c3b9875703b2093c45f411f915221441348b6a823b04748a6807900f60acc7e4411d823e04740a7816d82d21ada0a7c07700f60acc741411f810a4aca08ec085198601e403d8fcd115201e403d8fcb0aa23ec2042c16d023a021403e80771d7239dc75b8551115104760a7807702da01ec0428e8f1c1a320c642811f023a22a4439886b114a066c16c850903c6) (q (ReplayFast.packedGroup 6 0x3ffa039c073014200445a540a1977207ec00e8011004a1a6415986b5190e358435b80dd09d2012c07d81c1033a056c0518b2480e702840088073124102860088151169601ce1598c8701950176300868904de0c6a00ecbb90022151401290db003a01740e48b3b00e602840fd83bb158a244c05c8ab312422c3c23082e117d902e603980a1077600445888011003a01740e48b3b014201cc1dd8bb903f62b1401280b91226197c3038aad05c21f7205cc91b0cbe2462039c01100ba007486d8bb9004a2abc0398ae72022378c81f8295024e3baa039c4ef003613c2038c0e1167501760088025003a1e2c86d899d0a8a01740048aaf00e2159c47e8b4b002629a43ba8b8525ca2ad2038c0250022007402e8009155e07140e690db133a151418980710026033c5598a1716862cbc27891db142217fc67e864a80e300945dc80c7052a084c278848480bb436c008899d004a2cec5a58a19168a15bc3a08ab4803b00444ce90db050201c400e8bb90142026c64086350de247c41dd87610a422cec5a592af00e6011c329805d017224d2039c24f0a4236ec14a81710526050403987cd053612a408d40a18022436c573401d8cf219fc2d8801c80e3436c5dc801101ea436c14080a10c6a148409c80708143004486d8281167603c405081b5038e042c082824882172ee404d83830d3a004c0508cf723b6042c14b8cfb11b20a7c2308e0f02323e5a085c69d19ee0a5418a8a7481eb2b9c0fd40f180222d2c070c0931431037614682e520f5032e00880250566031e55790108147004404d90db15f5026e0fd80a10136165c8d391da814313bc278869f0896006c3c483911579026e23c90ca80bb00445a040558d3a51bc05085aa809b3c140918df08023004416a40158d3e01c40d7401180225034026869d002a015414f920280ab15d434e80a928ca0a5c3db846d10ee2ff2027c67f29a64e840194015809a1a74a06823b002a02a4446809b19ed0056027804d00aa1a74008829f28de19fc19880150146017467b86e3003613ba051c04d00220a7ca37867f0d061a7455e404fa81a0e5c0268011281a08ec02a810b0d3a1fcc3db80c7053e16bca37856b0536009419c84a901ba013c67b8371293611bc12a861703da04941c980f1080e028c11788170fbe161c5798305211a032c6f840dd8d062af2063d0b91bfe0e64865825d052d015634e940d056606048ac80a908d2279c342404d80aa0134159818102a63262026c04d00aa503412d81fb0022038415087b701ba009419c804f19ee0dc429180c70382006c09d892f278e1a14254856b02e20e4c07880a3102e1f7c2c38af3033e256a078cb03033e25aa063c04f281a096c0fd80c681c30a5c06ec04d00aa503412d81fb00220374152829f0f6e42e46ff825d02d90376a06801101ba0a6c24e40dd802203a4026805504b6503407090b91bfe1e841cc811301ba3c92070c011009a0154a06825b03f60a843db825d072d0156026940d0022038408f829f00aa0a842c68685072e4f0c0b340e185661272026c0e1009a503400890db01e20e0c0fd80f5020a20941b6869f0542278207ad40d21b61754078c00927260e5a070c01101c20a5c0e2858d004a436c1408009281a0a8407a8155002607ec07840f5854207142c6940d058e03c6a21888c81c3436ca068011070607ec14b82a10f6e4f6400882970542503486d838303f6038400d844b15790386a068397281a0e0c0fd87b709de1b8c02ec04f00b9031606280931009032e1ca90948187077c3184015a81a0e5a008c11f0566004434e869f052a50341cb84ef0186151a008c11f056650340128011002a16342c781c901c20a6406586850d821b3c8e2805519ca1962065c015281a047c00882b301961e1c1f640e1a81a047c00882b3002a032c2c682af1a4602fca6981928197163c0e2858d009e0d5c06582af1a4602fc3f28c748197071414a82b305320a143f280f50d0a0ca433e8054802b004408f82b3003a013ca068015018f1ffc13c8396802b007467b81c102762b92008c04f023e0a54159940d004a164c078801104660dcc1b686a5104a074c197938d0c2e1b3c1e682c1057e00cc4ee87f307be2024070822f0cba204c54f84f4802303c408f804f052a0acca068acb032e083c00d81c10276063c44583fb065a436407a8c4f07b6459c277801125d2031c15f933f03fa0aec21d92dd081a10942cd933501964d82008c6170276009400a801125ee08da0cbc04f0476073a0c7c11f01e20a54a0680250382065c0c790d9111a1b4c01989dd240220240b8939e832f04ec0128367032e0a6400886c10cfe29bc2da401185ce0acc00d880b09de241c0858010832f0acc00d880b09de00cc06340f1823e16340e2946f0b560a640cb80f10a9e00cc10a4197823e1634a3782990b5607140cb888d03a600ca0cbc11f0b1a51bc14c802b032e00cc212933e832f163408f82b3281a064e43883ec82db0e64865411fa81a127206ec47309d9030e00980c31875031e4838598818717042e48383001227a2053c3a10aea073a032cbd1183e25ac0638aaa80bf017c6088065165a363457180dd023e030c60084e3014d037602f8c110d320acc65d830302da291c0e48c0101fa029e0538bb080bf017c06e868f1c7a301c0098193148e024c60094730b7e) (ReplayFast.packedGroup 6 0xb441018aee81a3072461889eb027604f462185cf0c022c0c068877318821f7c2b78582827b035c483413b80be04f4581813b05b221ec555413d812e0414461413b983e14245818bd115b2069c3b9830d06120994173887e8273017c4b58025018e2f444f581c918622b6467087b50e2a228c08f412d8a1e142c4924127876a0042092c0c71421048e1f78010823f310c5538c4081fb0b8c52b40f58392138c4e580fc818f031c30b840a818f031c1ac83b6818f0d6429185a1018e100c91e86f107b1039e1588a7a811f1a0c1f940698072047c225806909521a842b18ad880d300e408f844b285a1a0c22080f50952126c3af808f0476297c03483f2811f12a4047879514bd023e473868f000e205c3438039007623dc2b68745090212a400983871586048c7d790fb21fe023c07381d122e605f47f44123899220d208fc03900761a7c07a84a9025a46fc24f8ae5076503d601c84a90d0219fc36784a301ea266c8a191750ea5046e52b926913ad0466570824082170ac401141098e5a162a07fc2b31396138c2eb40f5a83a0eca06ec60d28720d6c1898841103612b205cc13d1b09018e13280b500c63c644b28c41000e4b643d740638bf62a742fc85fd0bf602d4008838715e6256c76788af13ae34f46d5815906f6018c17482eb081a02e205ac1c105624b44a5b80ff005e02d433d889706620044084886718e102d60e094b701fe00bc15885f7016a0a9c18b82b125a2101453e80a8816b07040e482b101ea339c1f282b1296e17dc3b68633186e001c8698d59102e06c41f987df0a7a02d4867875101b903fe0e483e505624b442fb80eb01d24e9c18b8a7d11461db400991ea81eb0ac46738e6a81e7237c49540db81b62412078c157170e49345c840e18016004206ecc2b0c3a30ba06bc6cf029d034e01c821081971af46bd40c38d7a143c35c408ba64e155a042c6bd1095014e06b841300a501c62b98266800b00140088b790099001600285750d3a004c3508011038a0734026829509d61e147978d91043200bca218a011f550016002869d0022013414c9202800b00240e48011009a0ac41469439000e205c0098687006e351c6a48bb7000a1e7c51186b8800b5194008804d052a15d434e852102e203cc9e389f1000a49ea027c007102e1a1c0b7400780261aac01c82c30d1e001c038804f1aea006c335868700220414040882d12be2a8c2dc805f27fe26d461a404f800e01c44d38d751c16112c00986ab09520b0c346801101fe12440ad81dd0116013a003c0f50022004c35584c901c2004c35584a9000e185409680d30385001e0098085179e037407082c30cd22f0c0658bb705e2185c0038097073e453c19c8c550fbe200c0098bc301862b540428bcf0d5612a409689b9112e00bc34a81dd12dd032e00980c3010a2f3c5e18ad501c21aac254812d01e20b6406586c1038e225c0e083a081e3180400982c30cce24ea070c0c3058619a400986ab01c203d402f8bb70a162b5451c8be5287223dc3a089b881c3004c35584c901ea03840858085179e1814078410b8186004c35580e105be2cda07ac2c30d1e004c47386aa81e3030c04282c30cce19a400986ab006e201c30d92a517ea23da070c01318661aaa061c0dd0562004c161868f0d56239c5f280c309522e9402685d68187004c35586e70186516406540c380260b0c34786ab11ce1b9c04284a90cd62e9402f84a90d0e13245e78bcb127e17e444082dd136a14a45ae91252769021607880c301c21b8c00980850d5503c600980390d55030e00986ab0072004406180e100261aac25482c30d1e1a3404086c10012302c4d2938b0f6e0dd4225812d107d030e00880f101c2004c35584a9173a158c29c8c0b0a76030c18094d30ffa269400491d7220503c607080090dc60b0c34786670cd2004c3558af7184a30d455185fb05b2004402f88e7134e15a419c93ff0a1a255a070c0130d562adc038c2c30d1e004c3558071099e305a038c0130d5612a4038828b002101c606e801b00261aac25482c30d1e03c4265807101c2296c0498c2481e330540498a4e81c308ec096844b0bc22a641d940dd80262cf4355408589522e9400880850cc21b643ac408580121b8420c8084819f26cc53c8c0a8197132454340c78c2650c2036c06d299102e603687ec814301b427d409b80da4c32039c06d0eb5014e03692c0809b01340028376809b0d8c34e857504762c14054858f133e36d414b4037806e4d9c503826f12f1005e20a8016803b03ec638401180220acc00e401180222b9c026401d9772009400e8011133a2d2402685cf1676072414682e5078a05e43588708809b004400e8b491772267401281fb00e61a8404d804d01ba072414b8b3b001a1804957950f0fba02840298903156214641928aac814303749398ad1044a3a9465c92f31fb20b140ae88f2809b026c00e8011169226742a2804d03922cec050892300ba028e287805e814300440128ab4809b0a5404d80731772004400e8b49133a00943c5828d05ca37c4782804d024e1aac41087471dbe2ad204dc011004a2ad403986a11772026c008801d16922674012826f01420a5c83d80dd01f600342d98ad125e61e84128884e814301cc3508bb901360074012829501420a341178a9081430a54008899d003a2d241378bb9009a)))) (q (q (ReplayFast.packedGroup 6 0x3340e086170b02071c01780d5229e284439286d7012623ec02782f9016a0a5461f861708060cec9b980bd27222e9c53e814b00c502d600880c7002e185c06680d5229e024c574820f177e100c8b383468127017c5088017000e205c9688317114602d4049804f0c6e0b7454140d5802e071c0088007102e1ec43ef8013067200042c3858b007219cc363845d179503360e380970a4e070425f40c38072205c3d8805f24aa2f2a049c0f70f6249545b68087950a24e41a08bc680e7185c5a382292362206c20186d30cba4e4419983d080d310042018053a4e61b5c90f40018002232a01ac5090982069a00bc03514c200d400b8007102e1f7c00985810c12024c00892d1297233242c58339186a302c0734035800e205c3ef80132499007e37382b1063252e48f882090f41005e01a801700a62a3c003881d0dee007c71d8068803f001c4108747103a1bdc3a580170126152401a808707b600441c38a8f00a6007c01b94db061a09340bf8069221e105406a84370f4a01cc028884c80d3001c40b87df006a2a3c9268c3e80a7001c40b87df006a2a3c0294017806a005c00f85810d0e004463d80690a92001c40b85d11452031c50887c70d7101a6503806900220e1c01a8a8f003e299401b8a4f10be25e4300808707b6031c003881d104230cc37b874704e61bd495d86951dbe0ba420a826300d901a600b89f4806b00d406180cd003e01a402f80811471030e0668017285e001c4108747103a1d2c00980c50eae1f7c00f80930a4200441c380db0186037c9269269257e09a488581eb05ce088c03f81d126564f7c5c48a91074e4ba206fc01313560b244dc40db8126004c483922d07b6024c2a48609002618f419c83f10b4210ec1e68411064610d43d4925919920dfa066c13b01b6033402f40db802e01d404940cd800e206400f8687004e28a2062c817000d030e00b80110026001c40b87df01362b54164924d1581021e01a8087000e20843a3881d0dee1d2c40b8a8f01862b541648ac681872a3c0618b9505922f3a061c011070e030c514826d1c76443c3ce90e7082a035421b824d02fe1e9403980511091030e00b801f05922d5451c80370445021e00b807581360042034c5fb0c12298201ac01f002200d40638069295e001c40b86870186017a034c011006a031c2c080690c0e03ca034c687003e001c40c80350022031c0348932806b001c40b87df002601d401a924d122100d603a801f11de001c4108747103a1d2c40b87570fbe004c30488d7245a49a495f92e504d247cc88586c30b0a088c10d81eb006a03340438571048a1c2c0ed4075800e20843a388170026005c03a80c501be036c5b0845a81b714644dc40c591ca005c63d8007102e007c34387970d7101d656a8519140e001c40b8017131629da029d24d15f9005e00b800710421d1c40f873f102e004c2c08093003e1a1c06d813f0366031415c88e9140621645248309061a133c5de8c6b047e063403a805281b7005c0d98a110276034e00388170fbe004c92685c6802f1b0400f85810d0e005c069805f00261d340038a21102e20643ef89e3010216a49268b5681a7034c00bc007102e1f7c00986c10b02005c06d8b7713c5036e02f86bd000e205c3d8801f0b021a1c06d812d0d72181c0798801176a338206dc05f0d7a001c40b87b1003e036c28789b305f24fa40908a3481b726cc02f801f11d6013c04088e101b623b2080c6870d72199c33885c513aa2d3a00bc0170b0205040db8a5480d316a402f4017800e205c009801f00d226cc00b8007102e1ec4080800710421d1c00f88ef029e2b544fd87ae829f001c40b87b10026016c73086011479040646389711cc225ca00bc9b30a92007c30487dd000e205c3d887df0026005c19e924d12c239845e3401781b6132400b40db800e20843a388170eae2b543ce82e705a207cc3b840178d8a007c00883870c12001c40e86f7102e1d5c3ef80131dd200dc48b88d71b024d44916801722150206285804e80d31f7c9268581144224b46a1401f8fae1e7c3608007102e1f7c009801f0d92160406d829723e21bc49578585010215ac34e868508aa1b2400388170fbe004c2c58339002208440d9806909b20ed206dc1010d9216040e781b9036a4abca378080803f1b2c36485810022031c00f8093000e205c3ef87bf01b624dc08285252266017c0b88131276e13fa00fc14f0022137c0a08013003d053e00886910f3e24dc9cb82df1481050600884df05d9007e3648581003e1a9c40b87df057a4a4452a842c8273181c4e4409b89be04e2046d219013500fe01f82270da61b3c360831d0b422c8a01fc2b10151008e01185a1152200fc8be810a8047050404680230dce148439e408d80462604163817b1c460f140468d1b10264f9a0a0cadd02824f9c1d7830e828314841188c468277031c0084139820a12e446981bc81eb03d400841098d120b32068c1c90c2e08dc13282d105ce02ac6188b03001a1a244b5801105c2031c1838bd10ee61464a229387188102ae01280ab0a4e2b840e0870281571b040558138801b2c0c4f581c9186203440d48a6b183e041409e8c430b9e003455582d9188222b4666400d801a0e7c0e540d1839230c404b8527160627ac09d813d1886404c30085cf01a22aac0e3942102121f9c3a3830b05ce) (q (ReplayFast.packedGroup 6 0x53ac51981a101f22b5c1d48cf108be0f746178673231e17b2011c013000230545e18011070e256c1ed84c10d56207c39f8727102e1ec428a8001177a068467080f915ae39841d4812f0256117c20980610316111c1a485370f921dfa00fc027000200d400b801f0046001c9688a93102e00c407b8bc30f62495402f401f8002295c617826b003e189454e401f800230ac52b81f505b61f1c00980390a422a4c00f88f705ce1aac40b87570ece087c65282ca807300440008a25002600c4534812527e100d600080270026005c3438007102e207441087570e961bdc3a380350f8e25d40288011070e30ac52b8af3023630bc468910f05be4b94528824d0c3e0474139817f00da02843839325086e0fac1794035806a00440638007102e1ec400088f7178633ec19c923500bd00d60138017000e207437b8001002600d460a8b8715e607fc617403580be00440a88521006a0ae457082411cd6001c40e86f7102e1efc3d88001002622bc6158b8715e62f0c47b8c2f078209bc3278b5124aa08f432684130862061c07181370c42023201ac0111cd6001c40c8001144a1a1c04d8951159e18a2013c001006a2a7401380010072008c02186f105622a4c08583d71dea2e1c02388b2808700e4013805f000e205c3df87b10a42269443084a90a5214fc0008a93178500e601a8027007218d40008007102e289434380d700ea254402186b905b22bca021c001070900e6000805f075600e43238011018e00040408bc28073001c40c80010d0e288403a85a901022d4a01ac05f004e1b8c5668001170e14845388a571a0e17dc51286870a1a001c40c814d162e2bca013c0270072010c01a806b00a6017a035c6e528b1014e003881f0e7e205c3df87b10d8200040098c2b15e62e1c1e0826117c6071c00d869f00622f0c92a86fd16a203dc2948131052e4614169808f0536129a01ac00100be001c40b803502ea2f0a01cc0390021010e0008c148073000460a80271146017c00388170f7e1ec43ef8001144a004c3438509038200c401c8043153a2f0c16c80bb01e21ae2021c00115e500e6000801b11ba149408283b90a7a010c455808b08ee3882018c001095200e48d38bb2804f00440d98001000e205c0188a93018e0eac01340318062001c40b81b30d42000451280130d0e28445d986b907564b4437282b101f652e417d94e100d613ac08a871a8063001c41087470026005c2fb8a210a4e00c43bd86e5056232cca5c806b171d00c60008c15000206a49728a56804f0004512868714424fc435c40178062005c2a4802703661a1c4f2897911ae24340624027804e014c00b8549002207240918b61018e004c1e387d312f226ac30584cf14d1014e00089d712fe072432181c916c2005c2a48a11137225e42608a0b00a501cea1c801080a7004c5344017802e014c4e7405b9422040c1af838080a7009c4c78011001227a40e4805313be06140024053800e207437b801312f21acc4f24049814e001200bc001002e273c00489d6802f273c00b8031800207244eb4017802e004c00089d7002227a45ac89791372181426486ab102e240446b82e300b5005e008801709be009c0e282ec802f0dbc0098016804f00044eb401793d21aac40b87ef0002275c4bc89e5000a18944ef81a312fd00060428013000e205c3ef8073249a2064029804900be113c2268001002e1a1c0e3803111f6009a042c0530092113400b807785622852039c001000e014c00b88170fbe004c30380770b150126000860700a6005c00980070036205c3ef8073002218ec2c28cc90b1615ac19c8d7d010a0a5c043869d009229ea043c8e32021021602980010c0e004c00388170fbe18ec03985850ad633244e086d30a0e1a1458e869d17c101ce00086070026001c40b87df00a6493400b801b0b0a15ac6648c3500c70ac4968869d01ce01261a88684800300045c88007102e1f7c02485cb249901260008013000e205c3ef924d171a000400b804911462b1a024c0490026014c0008017172a2a0430886c11982018c170893300d30044292811880c70004029801700362da45bf86910d4e206402f80010d0e3d6c042404985b21afc009800100a6005c00d8007102e1f7c0318b9116d217ec8c180490672237406940638002014c28e801129fa2e52029c013000e205c3ef924d0002014c09c8b9080a7004c0038bff102d000600388170fbe004c00b86170d4200440638001069a49340318bf325a2014c0398a7d010e2ba41638069004200b419a812707e613aa043c1fb120d014e0008011018e005c009806317e64b443618007102e1f7c926881900a6017a031c34d19f5000600388170fbe004c9268017000e206406680010c4a018c4d9805f285a014e4b2850f00a5018e00880c7000e205c3d8805f12ca2cf46708bca80a730fc0848afc80030044029851f002e031c0038817019a07040318095005e50bc30b805f000210048b383d926661094939841b018603dc96888fb010e142c17c8aec810f0d2c043400180be004400388170f62005c19c8001007248d45e54053802e004406380cd01aa1a8400b8011019a07040318095005e168404980b500a6029205ac0c722ce0ed499984ea812700440638a11285e001c40b8581012623ec02782f91d9d018ea1780170022031c3508007102e) (ReplayFast.packedGroup 6 0x11c034810a821f0904008410b81be00d422283db01ae17ec169805702621f6c37741058002037c2b6804901fe026461b88f881ff0124217803681e317dc07881c91a0d00be04b85270c2e2b840e381c1005e289c008407180e2010a073c0170c0a012206cc0df000216f401188a3186d034e01b852b00710346222876a808319e4020408f811e450a056c0e725a1027e07f801080cf181c033408f8d02023a005c189001501060208ca68127145c33240918a1a198a042c09102760212048c0310a36010a042c0310a3200d203fc02501c5011e023813b008e07240008085013e0b9c45180d3002201fc604824080ff1a240494047810a07040e382d701a2050c017805f0392000404f8091142218440088a7d015a331402380df046e15b403f801f0086035c4ac40ad88a20cbc27e40478122021402381c1038e0b5c06881430d82331406f8d7f015a05ac14a848f02bd02b604281c9038e0b5c06881430c2229f40e0802f01221b0414b829b053a29e48f380ad0085034604281c703920b5c9c28057012218440088b6d02924d5414b8135053203448be83b681a3294c11b80d918dd024e04580c0812302143608611270a0b5c0e4887b16da052488a82970532024c11b80910d46511c55c9194812708bc0684085810a007c35d82cf013e0b9c45181c900021a242fd80c1130a024c11488f4810b007c16781f3013e04140e489850002017c042856f006e010c1e081830fe21fd43d987210e72443401c801b006a035c222827d08ba15340f24105813e228c00f86bb05ce04140e4800101a61a2406041058392031c451801f0d76000421f85fb018300dc0278a050061027e3d582ff0c221b8c10582870182099400f81050dc6002400086c1158a027c06b86111652002400088a323061f9c3a38109809e1ebc01841058012000437186570c5e036a081c09928f500060008c3081a3000406840ab800202aa006c00100190406000811e81c3000407040fd8002058a032c00100c9002e000800a81e7000450440f18002097a071c00102a9037e0008c3a81b7000454a40d78002312206ac00112c5034e0008a2c819b000447f40c5800213ca061c00108c102ee00084948173000412940b580021942057c0010fc5029e00083ac814b00045ee40a38002105a050c00120250276000866c8133000440a40958002214a049c00104ed0236000930681170004a22408780022dba042c00116f9020600088c080eb0004545407380022f7a036c00115fd01ae0008b6680c3000446a405b8002273202bc00113d5014e0008a6280a30004526404f80022c0a024c0011885010e0008b96807b0004555403980022fc201bc001183d00d60008bd0806300044b54027800228fa011c0011319007e0008c40803300043a694371861005e0008a66800f1b04342400583ce37ea000c001000e0014009c01105620132002c0170002048c00b8005000226ec00c801f0022004c1b58c4a8027005c003800100220ac496880c70026522c022810e803318940034013a85e004c511883316bd005e00380050002004c35080570021001e0038817000a00040098687039207340e280170bee1b64306858f1022008c01b907b1a8e0a5435c83811421005e00081c9000a005c28380192882045c02740238002072400281168033141c0e48011000e205c343852701ba50b4a11879f0d71005e00081c90022001c40b86a1000a1a1c00b8019018e037450886e9239e50bc21694230d71006600b8001038a07340e48011000a006402d879f0392510402740198d421ba451191cf085a4fcc0274017800207140e681c9000a06cc00b8019007a02243a984bf02ee02bc404802b052a1e8200cc005002e00040e481b30d420064059880900461ba452240238032005c00081c5039a0724008801303ae07ec07d80490f2a196c02381768033005c000812303920734008809d0032075c05c80fb035900660028a11036650bc00388170d0e288c3eb86b8802f0004008835b23761d4c98d8010800b000400480050c26147c00f9423002e0044a1c835b229e34448dd807f004600dc0038027102e1d5c63c80191601008e28f8be927ce1cdc3a990e502e1005e00f80050002008c09d801680471e7c00881cd0045005e0008009003e508c0028013002e00c40038101102d00c606286c5284600d47748a39179600c45e740358d8a508c477896512d200c613585bb00e622f2013ca6114ca16ec52d40058002072402f80010012004c01380070062205c5308a2914ca1fbc1e08cdb14b615d40028011024621c426c8c331b2100c60138001001200c416d82df006a2c0451d8aa8806b00c416f82db002e009c003881d0dee004c13588d10c36006451d93e725662a941d782b1217d006600b8007103a1d2c00981f10032000457e81cd038a16ec0248af6806300040139441009e048c5db4027a882017c0a38aeb009d008e37386130a3e0d6c8a780990aca02bc6af8732803f0724000c001003e256c05180270046001c40c8001144a1a1c3238628804f008c00f800101fa256a011c01f0046001c40b87b100022f0c4ad88f719c2017a011c01f002e008c09480108047004c0118001182a256c5de800100360ee2011c00112b6305428a8c2b00261a1c5e184c10d56205c40f87b10fde1cfc0118b87070a))) (q (ReplayFast.packedGroup 6 0xc96880f71422228c0118bbb00a2016c039800508860004a5c800f08bd008e01a801500064b4407b88a3002e015c01c8005198e0004a5c800f8f6a1c5495f80ad01bd00160018025002a4b44372860d038a075c02680e9174613aca7089c3000a003a00ac0230006009437288a325a252dca5c94e1233a02a40dc801528de02c452f40238006011401240098032000c02488a30046009448080090bad008e02480190046006402480270082241a013c0030092228c00486f1296e4a4400f8019006a00041ba8029004e01d403581f5068a4182014c01f0092002400080032926110c04980428047002400180251146001c2eb40198562000a006c02500b20584a1c85a101323252001c033009200d40068031009e1a2c0068085006600ec17080f9003200a4001828d0146008c02b890b02d20a54650402385ce0b4c098800d010a008c01c4019807602944f787730f8a015a006c03b00c20034027803500861a2c28b8019002e01e400f808b19e60b9c02380d30079011e0278019002e01e400f808b028a1d0c1368e368033013c017803d014a0b6438b871500ae017400f94e3008d003600c803300c200ec008801f00da037c04c8633001a028c14680d500ae352c03285c3077e4b22036c01128720004006801f00ae2cac00b4019803200f2032c6131a2e260a030c0330091006600c80b480bb173c023403380ba00bc01e805d0c2200bc03080650dc618d409e9179075e251c019406580c2017c02e81c9000200bc052804f006a003456c804305b2318a030c05f00ba072421f8001005e0334052803b010a1bb439580350062111409980f9011a019411c8c5f077e0ce406b84a904b10176027806d00ba01c400489b3087e005c02b8269006a029401d806f00c101c600b808b009e284401d803500ae0da401b406f8a16017a02ec0c5015e149c02e406d80da031402b803b0086013c00b80350062020c9d6806f0012038c972877318fa3ba2037c0430106013c13480350076000406b8bd926ca1d0c337814480db015c01d8043009e005c01a851704d21a2c00b807100ba02940578061812a44a202ec6c1021e01a436a8d84808f0724000403b807600042fd801e800700a4001403b803e17fc059402f80be0174098801f0052011c0e4800105a207cc01d802f008617ec048402f805e014a01dc02f00a600a4360890703920004344805d026200bc042801f0bf6011c16881f30ade322c01d83c3011621bc1ed820f006e021406586cd0e7614bc018804f0102038c0608c5111e2509c12680c880771124222803b007101760828029839200bc0428001009e00c4014804880a700c4170804e8053022c02e805680470594730400380060124001802301460a3401d868b00a6039c014405381be015c2e18d468077006c01a40298146021406286b90ee60422011c6c1004615d41d280d1037616fa011c003010a006c000843f0172007c045803b018a18fc35c80290e2a1dcc00b8aa700c2247c011403b8d3601ea014c9e900a622e403640038036000c00489b301fa00a4067807d01bd00a60008085004a030c06280e080071b0400186f923e21e0401482070291000e037808b0036037c03e807f0076037404393ad0f02075c0e280ef01d615dc34f82af01c60b9c00180f30d16030203fc01f00ae01fc2ff801680ff0314045807f006a00c400b804f1dd209c203ec08b00fa0002037c6e500dd033e34d86c10036033a070c01f01160392014c029048d01f60428057002e01f401840d1a70a4e2200dc01b01a2062400840d181c2006e34f801b0896034408387ff052a010602080a881a31a7c00d844b00222c9c4c886d31579023634580f080e3017c2928035088a1a2c0278521006e149c02180710d7a141c02b808d000203440e4864b002d034630580b38392005a046c03515b22682038c6d9016a00f416c804e800f017c03480b50c1a00bc51d80a3051a034400581cd03661b6436a807105a60d4ca05829d111200b4003862b08a901c601780b503661b6436a8c91016601a4005808d039a050c4448131016a183400c8055003e037c04c8070816701a405a81cd016645542c783b681a3013408140b5821e0124360802f03662fa4027805f021600d4285868b0d7a02d408a86cd01fe034208ac6c1005e06cc5f4807901a1043e0178d068217038403440ff84da1d1c3a180fe80f30b7c027406980d201e436a8001005e264c10840798216010c594804901a21b045f4804f04da0b7c02f86bd00021a2409d80790069042e02f850d1652012406886c117d2013c13682df0d7a00043448af081ff4eec3b840f18a164d8a05ac02f01e202d200cc6d5005e0062069c2d305a204c402f81f301210346017801680d306cc017c01f03920004069814300be04c436080690c6a00bc08780d10091034e0348521164205ca034c1c900021b04034887b008603fc023832b003e15bc02f82d30286071c168889703e60e840c180d312ba00e207fc05f01fe21ec0248037003e042c9d3804e8217010c0e480010ade015c16b85cf03fe07cc40187ef030503fe02f813110f6010c0e4800101fe007a068c043006a035c06840ff878203fc085801b006a2b642a5410b806e034c01c84b70a0101a6034805e820b011c1694069803e01a443d804280d3072400083c1020a) (q (ReplayFast.packedGroup 5 0x40078089001a002c00490db0d32001c35b8003055642946f980b703d22b44839400380020044007808901521a645b1800121b6002400781b50d6e077c04480a9001a002c002802b01d603ec07689a90006468c4b68ba71012017c1ec829109f2004c0f494b51fe5004e0048005217e2cca001c009000a002c93394b52022000c0f48dd6801f00040068699055a0aa40ca8b38801b000498880108017000400893110002002c14b804b15be03ec008869918e230749818089111a0eda005c0010016436c4f4800d0012001c002800f039226c44c389d719de18044c78b830f75003e000800d00221a64007931107cd003e0008011009a027a006c0010022006ca2880f503120032005c00b0022001450885150a26514406388cc801b027c147400b800a273a004cd8d0001001e00082e70d32436c00882ab000e272c27184dd0d6e2efc02580b701f6225c05e8054800f0004173869905560aa400080070022001414784dd022606d469186b7017e012c2a1808e800f00040088699009a4c440c486b7003a2efa002c82f0001000e0c880018006000400580108003000c0028009002e00bc01e800d0062003c01b801b00720214000868900a6001c0218607014a19dc8cd948d00bd0026107800d0011003e008800307c2003c006c06900060044003800d013600da006c00d00d200f416c80a5000600040038043003600e42e887d1002612dc64f805e802706a4006400f8012001c0068005005e00c400280cd017600043448085014a1b343a38005033e0284186400d800a013a004c0070062005c0218005009e0004344942d14e609a402b40078276000a002c00300360094063800b00020ac43129451014a001415b809d01be15b406d80a7010a10aa002c8a30562000c012800b0606006c002844d000e0364319809921a5001e2bd8062800b01dc001c003000a015c00385c30b9e037c0098000800f015c0028009002e09ac00194b7000e00340009291199600f4086801e801b000c1588025000a18f40268098800f000c15880250012001431e800f2892001c02681c50c4a1294102809520cd001e0048005000652dc01a868b00ae005c003929119960294006400f80060ac402b800500122c5400b400d822200f2003c003000a18f4508800f001a000400f8025010a001c004801700ae2cac01e400f806a145c021400980ae00d40048043000a072400085cf0006524c033844500bd0026004868b0069002600480570062021400180ab007a0b7405280050c7a00ec31f8715039204040004009800600fc8018097129e0a0c016802b00422bba002c0490032002400a8785002a) (ReplayFast.packedGroup 0 0x20acc000800d0642)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41493 : (runProg 6 (evenMask 217) (s41493,get4 s41493 0) p41493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h69 h76 h80 h82 h84 h90 h91 h94 h99 h104 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s41493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R Z7443 u80 80),(R u1 Z3 1)⟩,⟨Z1051,Z5242,Z1051,Z1051⟩,⟨(R Z1971 u104 104),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2783 62),(R Z6847 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z262,(R (R Z4510 u63 63) u127 127),Z7701,Z262⟩,⟨Z1217,(R (R Z5541 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨(R u121 Z2959 121),Z6965,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4978 u63 63) u127 127),(R (R Z7844 u104 104) u116 116),(R u90 Z483 90)⟩,⟨(R Z1603 u127 127),(R (R Z5651 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2319,(R (R Z6344 u80 80) u116 116),Z2319,Z2319⟩,⟨Z3359,(R Z7123 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),(R Z5116 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1789,(R Z5739 u117 117),Z1789,Z1789⟩,⟨Z2560,(R Z6652 u99 99),Z2560,Z2560⟩,⟨Z3633,(R Z7254 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3864,(R Z7462 u80 80),(R u65 Z23 65)⟩,⟨(R Z1101 u18 18),Z5262,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u7 Z1997 7),Z5854,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2829,(R Z6881 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4645 u63 63) u109 109) u127 127),(R Z7732 u116 116),(R Z298 u69 69)⟩,⟨(R u91 Z1377 91),Z5578,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2238,Z6127,Z2238,Z2238⟩,⟨Z3071,(R (R Z6996 u28 28) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z555 12),Z5000,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1659,(R Z5676 u117 117),Z1659,Z1659⟩,⟨(R u126 Z2390 126),(R Z6456 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3428,(R Z7157 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5140 u84 84) u109 109),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1833,Z5758,Z1833,Z1833⟩,⟨Z2631,Z6723,Z2631,Z2631⟩,⟨Z3675,Z7279,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4114,(R Z7485 u80 80),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1139 7),(R (R Z5284 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2083,Z2083⟩,⟨Z2884,Z6900,Z2884,Z2884⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4729 u63 63) u127 127),(R Z7758 u28 28),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1458,(R Z5604 u117 117),Z1458,Z1458⟩,⟨Z2254,(R Z6208 u99 99),Z2254,Z2254⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7036 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z628,Z5026,Z628,Z628⟩,⟨Z1725,(R (R Z5701 u63 63) u127 127),Z1725,Z1725⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6513 u104 104),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3498,Z7184,Z3498,Z3498⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1879,Z5777,Z1879,Z1879⟩,⟨Z2672,Z6753,Z2672,Z2672⟩,⟨Z3737,(R Z7304 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4250 u63 63) u127 127),(R Z7644 u28 28),(R u12 Z155 12)⟩,⟨(R u71 Z1175 71),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2160,Z5980,Z2160,Z2160⟩,⟨(R (R Z2930 u104 104) u116 116),Z6923,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4927,Z7795,(R u1 Z389 1)⟩,⟨(R u62 Z1516 62),(R Z5630 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2280,Z6280,Z2280,Z2280⟩,⟨(R u126 Z3303 126),(R Z7073 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z666,(R Z5051 u117 117),Z666,Z666⟩,⟨Z1753,Z5718,Z1753,Z1753⟩,⟨(R Z2501 u104 104),Z6580,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3550,(R Z7225 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5187 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1927,(R (R Z5801 u63 63) u127 127),Z1927,Z1927⟩,⟨Z2689,(R Z6789 u80 80),Z2689,Z2689⟩,⟨Z3778,(R Z7412 u80 80),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R (R Z7447 u28 28) u80 80),(R u1 Z7 1)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5247,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1975,(R (R Z5832 u109 109) u117 117),Z1975,Z1975⟩,⟨(R u62 Z2790 62),(R Z6856 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z270,Z4566,(R (R Z7713 u99 99) u104 104),Z270⟩,⟨Z1228,(R Z5551 u109 109),Z1228,Z1228⟩,⟨Z2200,(R Z6064 u28 28),Z2200,Z2200⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6976,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4983 u109 109),(R Z7852 u116 116),(R Z488 u76 76)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5657,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2351 62),(R Z6411 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,(R (R Z7132 u28 28) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),(R Z5121 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R Z5743 u117 117),Z1819,Z1819⟩,⟨(R Z2585 u18 18),Z6672,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3645,Z7259,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R (R Z7466 u80 80) u116 116),(R u65 Z31 65)⟩,⟨(R u82 Z1108 82),(R (R Z5267 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5858 u117 117),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R Z2849 u63 63),Z6888,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4671 u63 63) u127 127),(R Z7742 u28 28),(R u7 Z315 7)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5585 u63 63) u127 127),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2242,Z6148,Z2242,Z2242⟩,⟨(R (R Z3094 u28 28) u64 64),Z7001,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z564 12),Z5005,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u1 Z1674 1),(R Z5684 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2401,Z6472,Z2401,Z2401⟩,⟨Z3439,(R (R Z7165 u104 104) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u12 Z777 12),(R Z5146 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1837,(R Z5762 u109 109),Z1837,Z1837⟩,⟨Z2657,Z6731,Z2657,Z2657⟩,⟨Z3691,Z7287,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4145 u84 84),(R Z7578 u28 28),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5294 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z5902,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2897,Z6906,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z337 7),(R Z4907 u84 84),(R (R Z7762 u28 28) u104 104),(R u7 Z337 7)⟩,⟨Z1470,Z5608,Z1470,Z1470⟩,⟨(R u12 Z2258 12),(R Z6228 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u62 Z3192 62),(R Z7043 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5034 u109 109),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1735,(R (R Z5706 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2454,(R Z6528 u116 116),Z2454,Z2454⟩,⟨Z3509,(R (R Z7192 u28 28) u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5172 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1894,(R Z5784 u117 117),Z1894,Z1894⟩,⟨Z2676,Z6760,Z2676,Z2676⟩,⟨Z3750,(R Z7333 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z180,Z4411,(R Z7653 u99 99),Z180⟩,⟨Z1193,Z5509,Z1193,Z1193⟩,⟨Z2164,Z5996,Z2164,Z2164⟩,⟨(R u57 Z2939 57),(R Z6927 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4933 u117 117),Z7807,(R u65 Z415 65)⟩,⟨Z1555,(R Z5634 u117 117),Z1555,Z1555⟩,⟨(R Z2290 u76 76),(R Z6300 u80 80),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3315 u127 127),(R Z7078 u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z683,(R (R Z5055 u63 63) u127 127),Z683,Z683⟩,⟨Z1757,(R (R Z5724 u63 63) u127 127),Z1757,Z1757⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6596 u116 116),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3599,(R Z7241 u99 99),Z3599,Z3599⟩⟩,⟨⟨Z989,(R (R (R Z5191 u63 63) u84 84) u127 127),Z989,Z989⟩,⟨Z1937,(R Z5812 u117 117),Z1937,Z1937⟩,⟨Z2735,Z6814,Z2735,Z2735⟩,⟨Z3784,(R (R Z7421 u80 80) u116 116),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R (R (R Z7451 u28 28) u80 80) u116 116),(R u1 Z14 1)⟩,⟨Z1078,Z5251,Z1078,Z1078⟩,⟨(R u7 Z1984 7),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2813 126),(R Z6861 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z289,(R Z4590 u109 109),(R Z7721 u116 116),Z289⟩,⟨(R Z1233 u84 84),(R Z5561 u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2216,(R Z6084 u104 104),Z2216,Z2216⟩,⟨(R u57 Z3021 57),(R Z6980 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4987 u117 117),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1639,(R (R Z5662 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u62 Z2360 62),(R Z6424 u99 99),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,Z7141,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),(R Z5127 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1823,Z1823⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6696 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3656,Z7264,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R (R Z7473 u80 80) u99 99),(R u1 Z36 1)⟩,⟨(R u82 Z1115 82),Z5271,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2046,(R (R Z5862 u63 63) u127 127),Z2046,Z2046⟩,⟨Z2858,Z6892,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4691 u63 63) u127 127),(R (R Z7746 u28 28) u116 116),(R u71 Z321 71)⟩,⟨(R u91 (R u90 Z1421 90) 91),Z5593,(R u91 (R u90 Z1421 90) 91),(R u91 (R u90 Z1421 90) 91)⟩,⟨(R u12 Z2246 12),Z6172,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7016 u99 99),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z599,Z5010,Z599,Z599⟩,⟨(R u65 Z1695 65),(R (R Z5692 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2423,Z6492,Z2423,Z2423⟩,⟨Z3449,Z7169,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z828 1),(R Z5151 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1859,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1859,Z1859⟩,⟨(R (R Z2663 u99 99) u116 116),Z6737,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3708,(R Z7295 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7590 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5299 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),(R Z5926 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2904 u64 64),Z6911,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4914 u84 84),(R Z7767 u28 28),(R u7 Z341 7)⟩,⟨(R (R Z1495 u89 89) u94 94),Z5614,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R u12 Z2262 12),Z6248,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3197 126),Z7050,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z652,(R Z5038 u117 117),Z652,Z652⟩,⟨Z1741,Z5710,Z1741,Z1741⟩,⟨Z2463,(R Z6548 u28 28),Z2463,Z2463⟩,⟨Z3519,(R (R Z7197 u80 80) u104 104),Z3519,Z3519⟩⟩,⟨⟨Z917,(R Z5178 u84 84),Z917,Z917⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5788 u63 63) u127 127),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2680,(R Z6780 u80 80),Z2680,Z2680⟩,⟨Z3759,(R Z7346 u99 99),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4466 u63 63) u127 127),(R Z7683 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1201,(R Z5517 u117 117),Z1201,Z1201⟩,⟨Z2175,Z6016,Z2175,Z2175⟩,⟨(R u57 Z2943 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4966,(R Z7819 u99 99),(R u65 Z428 65)⟩,⟨(R (R Z1578 u27 27) u63 63),Z5640,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R Z2294 u76 76),(R (R Z6312 u28 28) u80 80),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3326,(R Z7097 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5063 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1761,(R Z5729 u109 109),Z1761,Z1761⟩,⟨(R u57 Z2516 57),Z6616,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3613,Z7245,Z3613,Z3613⟩⟩,⟨⟨(R (R Z996 u18 18) u28 28),Z5229,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1945,(R (R Z5816 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2743,(R Z6837 u116 116),Z2743,Z2743⟩,⟨Z3805,(R Z7430 u80 80),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7457 u80 80),(R u1 Z18 1)⟩,⟨Z1090,(R (R Z5257 u63 63) u127 127),Z1090,Z1090⟩,⟨(R u7 Z1992 7),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2821 u117 117),(R Z6869 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4618 u63 63) u127 127),(R Z7728 u116 116),(R Z294 u69 69)⟩,⟨(R u91 Z1372 91),(R (R Z5571 u63 63) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2225,Z6108,Z2225,Z2225⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6986,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4991,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1654 u94 94),(R Z5668 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2367 62),Z6440,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,Z7148,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),(R Z5135 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,(R Z5753 u109 109),Z1827,Z1827⟩,⟨Z2623,Z6713,Z2623,Z2623⟩,⟨Z3670,(R Z7270 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4069,(R (R Z7479 u80 80) u104 104),(R u1 Z42 1)⟩,⟨Z1129,(R (R Z5276 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2053,(R (R Z5867 u63 63) u127 127),Z2053,Z2053⟩,⟨(R Z2876 u127 127),(R Z6896 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4718 u63 63) u117 117) u127 127),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u71 Z329 71)⟩,⟨Z1447,Z5599,Z1447,Z1447⟩,⟨Z2250,Z6192,Z2250,Z2250⟩,⟨Z3124,Z7024,Z3124,Z3124⟩⟩,⟨⟨Z621,(R Z5017 u117 117),Z621,Z621⟩,⟨Z1712,Z5696,Z1712,Z1712⟩,⟨Z2432,Z6500,Z2432,Z2432⟩,⟨Z3456,Z7177,Z3456,Z3456⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5772,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2668,Z6744,Z2668,Z2668⟩,⟨Z3715,(R Z7299 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4237 u117 117),(R Z7594 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5303 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2147,Z5964,Z2147,Z2147⟩,⟨(R Z2926 u116 116),(R Z6917 u80 80),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4923,(R Z7787 u104 104),(R u71 Z361 71)⟩,⟨(R u62 Z1504 62),Z5623,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2273,Z6264,Z2273,Z2273⟩,⟨(R u126 Z3207 126),Z7064,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z657,Z5045,Z657,Z657⟩,⟨Z1749,Z5714,Z1749,Z1749⟩,⟨(R Z2479 u64 64),(R (R Z6564 u28 28) u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3530,(R Z7201 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z5183 u84 84) u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z5793 u109 109),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨Z2684,(R Z6785 u80 80),Z2684,Z2684⟩,⟨Z3763,(R (R Z7360 u28 28) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4475,(R Z7693 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1206,(R Z5524 u109 109),Z1206,Z1206⟩,⟨(R Z2185 u122 122),Z6032,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2954 121),(R (R Z6941 u80 80) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4971 u109 109),(R (R Z7828 u99 99) u116 116),(R u12 Z453 12)⟩,⟨(R u91 Z1584 91),(R Z5647 u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2310,(R (R Z6329 u80 80) u104 104),Z2310,Z2310⟩,⟨Z3337,Z7119,Z3337,Z3337⟩⟩,⟨⟨Z705,(R (R (R Z5072 u63 63) u84 84) u127 127),Z705,Z705⟩,⟨Z1773,(R Z5734 u117 117),Z1773,Z1773⟩,⟨(R u121 Z2542 121),(R (R Z6636 u99 99) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,(R (R Z7250 u28 28) u99 99),Z3618,Z3618⟩⟩,⟨⟨Z1044,Z5236,Z1044,Z1044⟩,⟨Z1956,(R Z5821 u109 109),Z1956,Z1956⟩,⟨(R u62 Z2774 62),(R (R Z6843 u28 28) u104 104),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3820,(R (R Z7439 u80 80) u104 104),Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R (R Z7444 u28 28) u80 80),(R u1 Z4 1)⟩,⟨Z1054,(R Z5243 u117 117),Z1054,Z1054⟩,⟨(R Z1972 u104 104),(R (R Z5828 u109 109) u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2786 62),(R Z6849 u99 99),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z267,(R (R Z4511 u63 63) u127 127),Z7702,Z267⟩,⟨Z1222,Z5544,Z1222,Z1222⟩,⟨Z2194,Z6055,Z2194,Z2194⟩,⟨(R u121 Z2961 121),(R Z6972 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z484,Z4979,(R Z7845 u104 104),Z484⟩,⟨Z1606,(R (R Z5652 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2320,(R Z6348 u80 80),Z2320,Z2320⟩,⟨Z3372,Z7124,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),(R Z5117 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,Z5740,Z1790,Z1790⟩,⟨Z2581,(R Z6656 u104 104),Z2581,Z2581⟩,⟨Z3635,(R (R Z7255 u28 28) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R (R Z7463 u80 80) u104 104),(R u65 Z25 65)⟩,⟨(R Z1102 u18 18),(R Z5264 u117 117),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u71 Z2018 71),Z5855,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2832,Z6884,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7737 u28 28),(R u7 Z304 7)⟩,⟨(R u91 Z1384 91),(R (R Z5580 u63 63) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2239 u99 99),Z6128,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3079,(R Z6997 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5001 u63 63) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1663 1),Z5678,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),Z6460,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,(R Z7158 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z773,(R Z5141 u84 84),Z773,Z773⟩,⟨Z1834,Z5759,Z1834,Z1834⟩,⟨Z2632,(R Z6724 u99 99),Z2632,Z2632⟩,⟨Z3677,(R Z7283 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4117 u63 63) u127 127),(R Z7487 u80 80),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R Z5285 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R (R Z5872 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2885,Z6901,Z2885,Z2885⟩⟩,⟨⟨Z334,(R (R Z4730 u63 63) u127 127),(R (R Z7759 u28 28) u104 104),Z334⟩,⟨Z1459,Z5605,Z1459,Z1459⟩,⟨(R u12 Z2255 12),Z6212,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u62 Z3181 62),(R Z7038 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z631,(R (R Z5028 u63 63) u127 127),Z631,Z631⟩,⟨Z1726,(R Z5703 u117 117),Z1726,Z1726⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6516 u104 104),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3501,(R Z7186 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u82 Z897 82),(R (R Z5165 u84 84) u109 109),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1885,(R (R Z5778 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2673,(R Z6754 u28 28),Z2673,Z2673⟩,⟨Z3738,(R (R Z7305 u80 80) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4251 u63 63) u127 127),(R Z7648 u28 28),(R u12 Z158 12)⟩,⟨Z1177,Z5310,Z1177,Z1177⟩,⟨Z2161,Z5984,Z2161,Z2161⟩,⟨(R u57 Z2935 57),Z6924,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4929 u109 109),(R (R Z7798 u99 99) u104 104),(R u1 Z392 1)⟩,⟨(R u62 Z1520 62),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2282,Z6284,Z2282,Z2282⟩,⟨(R u126 Z3304 126),(R (R Z7075 u80 80) u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z667,(R Z5052 u117 117),Z667,Z667⟩,⟨Z1754,Z5719,Z1754,Z1754⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6584 u104 104),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3551,(R Z7238 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z976,(R (R Z5188 u84 84) u117 117),Z976,Z976⟩,⟨Z1928,(R (R Z5806 u63 63) u127 127),Z1928,Z1928⟩,⟨Z2723,(R (R Z6791 u80 80) u116 116),Z2723,Z2723⟩,⟨Z3780,(R (R Z7413 u28 28) u80 80),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3832,(R (R (R Z7448 u28 28) u80 80) u104 104),(R u1 Z10 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5248,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z1976 u104 104),(R (R Z5833 u109 109) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 Z2792 62),Z6857,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z271,Z4582,(R Z7714 u99 99),Z271⟩,⟨(R Z1229 u84 84),Z5557,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2206,Z6068,Z2206,Z2206⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6977 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z493,Z4984,Z493,Z493⟩,⟨(R (R Z1631 u28 28) u64 64),Z5658,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2354 62),(R Z6412 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,(R Z7133 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),(R Z5124 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R (R Z5746 u63 63) u127 127),Z1820,Z1820⟩,⟨(R Z2586 u18 18),(R Z6680 u104 104),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3647,Z7261,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R (R Z7468 u80 80) u99 99),(R u65 Z32 65)⟩,⟨(R u82 Z1109 82),Z5268,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2041,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2041,Z2041⟩,⟨(R Z2850 u63 63),Z6889,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4682,(R (R Z7743 u28 28) u104 104),(R u7 Z317 7)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5586 u63 63) u127 127),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2243,(R Z6152 u104 104),Z2243,Z2243⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7002 u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5006,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u1 Z1675 1),(R Z5685 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2402,(R Z6476 u104 104),Z2402,Z2402⟩,⟨Z3443,(R Z7166 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z782,(R (R (R Z5147 u63 63) u84 84) u127 127),Z782,Z782⟩,⟨Z1838,(R (R Z5764 u109 109) u117 117),Z1838,Z1838⟩,⟨(R (R Z2660 u99 99) u116 116),Z6732,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3694,(R Z7288 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4171 u84 84),Z7587,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1148 7),Z5295,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z5906,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2899 u64 64),(R Z6907 u28 28),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4908 u84 84),(R (R Z7764 u28 28) u116 116),(R u7 Z338 7)⟩,⟨Z1471,(R Z5609 u109 109),Z1471,Z1471⟩,⟨Z2259,Z6232,Z2259,Z2259⟩,⟨(R u62 Z3193 62),Z7044,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R (R Z5035 u63 63) u109 109) u127 127),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1736,(R (R Z5707 u63 63) u127 127),Z1736,Z1736⟩,⟨Z2456,Z6532,Z2456,Z2456⟩,⟨Z3512,(R Z7193 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u82 Z909 82),(R Z5175 u84 84),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1895,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1895,Z1895⟩,⟨Z2677,(R Z6762 u116 116),Z2677,Z2677⟩,⟨Z3754,(R Z7338 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4419 u63 63) u127 127),(R Z7667 u99 99),(R (R Z188 u76 76) u84 84)⟩,⟨Z1195,Z5511,Z1195,Z1195⟩,⟨Z2166,(R Z6004 u99 99),Z2166,Z2166⟩,⟨(R u57 Z2940 57),Z6928,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4934,(R (R Z7810 u104 104) u116 116),(R u65 Z418 65)⟩,⟨Z1556,Z5635,Z1556,Z1556⟩,⟨(R Z2291 u76 76),(R Z6304 u80 80),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3318,(R (R Z7080 u80 80) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z685,(R (R Z5056 u63 63) u127 127),Z685,Z685⟩,⟨Z1758,(R Z5725 u109 109),Z1758,Z1758⟩,⟨Z2507,Z6600,Z2507,Z2507⟩,⟨Z3603,Z7242,Z3603,Z3603⟩⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1939,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1939,Z1939⟩,⟨Z2738,Z6818,Z2738,Z2738⟩,⟨Z3795,(R Z7422 u80 80),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R (R Z7452 u28 28) u80 80),(R u1 Z15 1)⟩,⟨Z1079,Z5252,Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z5841,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2815 126),(R (R Z6864 u99 99) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z291,Z4595,(R Z7723 u104 104),Z291⟩,⟨(R Z1234 u84 84),(R (R Z5562 u109 109) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2219,Z6092,Z2219,Z2219⟩,⟨(R u57 Z3032 57),(R Z6982 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u91 Z538 91),Z4988,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1641,Z5663,Z1641,Z1641⟩,⟨(R u62 Z2362 62),Z6428,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R Z7143 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),(R Z5128 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,Z5750,Z1824,Z1824⟩,⟨Z2613,(R Z6704 u116 116),Z2613,Z2613⟩,⟨Z3661,Z7266,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R (R Z7474 u80 80) u104 104),(R u1 Z37 1)⟩,⟨Z1118,(R Z5273 u117 117),Z1118,Z1118⟩,⟨Z2047,(R Z5863 u117 117),Z2047,Z2047⟩,⟨(R (R Z2872 u117 117) u127 127),Z6893,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4706 u63 63) u127 127),(R Z7747 u28 28),(R u71 Z322 71)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5596,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2247,(R Z6176 u80 80),Z2247,Z2247⟩,⟨(R Z3120 u122 122),(R (R Z7017 u99 99) u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z609,(R (R Z5011 u63 63) u127 127),Z609,Z609⟩,⟨(R u65 Z1703 65),Z5693,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2425 u63 63),(R Z6493 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3451,(R Z7170 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z830 1),(R Z5152 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5768,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6738 u28 28),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3710,(R Z7296 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4206,(R Z7591 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),Z5300,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),Z5930,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,(R Z6912 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z342 7),(R Z4918 u84 84),(R (R Z7768 u28 28) u116 116),(R u7 Z342 7)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5615,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2269,Z6252,Z2269,Z2269⟩,⟨(R u126 Z3198 126),(R Z7051 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z653,Z5039,Z653,Z653⟩,⟨Z1743,Z5711,Z1743,Z1743⟩,⟨Z2472,(R (R Z6552 u28 28) u104 104),Z2472,Z2472⟩,⟨Z3521,(R Z7198 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R Z938 u27 27),(R Z5180 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5789 u109 109),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2681,(R Z6781 u80 80),Z2681,Z2681⟩,⟨Z3760,Z7349,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4467 u63 63) u127 127),(R Z7688 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1202,Z5518,Z1202,Z1202⟩,⟨Z2177,Z6020,Z2177,Z2177⟩,⟨(R u57 Z2945 57),(R Z6937 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4967,(R Z7822 u99 99),(R u65 Z431 65)⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R Z5642 u63 63) u127 127),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2299,(R Z6316 u80 80),Z2299,Z2299⟩,⟨Z3328,Z7103,Z3328,Z3328⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5064 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1762,(R Z5730 u109 109),Z1762,Z1762⟩,⟨(R u57 Z2518 57),Z6620,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,(R Z7246 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z1023,Z5233,Z1023,Z1023⟩,⟨Z1946,(R Z5818 u109 109),Z1946,Z1946⟩,⟨Z2744,(R Z6839 u28 28),Z2744,Z2744⟩,⟨Z3806,(R (R Z7434 u28 28) u80 80),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R Z7458 u80 80),(R u65 Z19 65)⟩,⟨(R Z1098 u18 18),Z5258,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1993 7),Z5850,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,(R Z6874 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4619 u63 63) u127 127),Z7729,(R Z295 u69 69)⟩,⟨(R u91 Z1373 91),Z5575,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2228,(R Z6112 u80 80),Z2228,Z2228⟩,⟨(R u121 Z3058 121),Z6991,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z550 12),Z4992,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5670,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u62 Z2368 62),(R Z6444 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3424,(R Z7152 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R Z754 u80 80),(R Z5136 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1828,Z5754,Z1828,Z1828⟩,⟨Z2625,Z6715,Z2625,Z2625⟩,⟨Z3671,(R (R Z7273 u99 99) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R (R (R Z7481 u80 80) u104 104) u116 116),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),Z5278,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2054,(R (R Z5868 u63 63) u127 127),Z2054,Z2054⟩,⟨(R (R Z2877 u117 117) u127 127),Z6897,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z7753 u28 28) u99 99),(R u71 Z330 71)⟩,⟨Z1449,(R Z5600 u109 109),Z1449,Z1449⟩,⟨(R u12 Z2251 12),(R Z6196 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7025 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z623,Z5018,Z623,Z623⟩,⟨Z1713,(R (R Z5697 u63 63) u127 127),Z1713,Z1713⟩,⟨Z2434,Z6504,Z2434,Z2434⟩,⟨Z3458,(R Z7178 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5157 u84 84) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R Z5773 u63 63) u127 127),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2669,(R Z6746 u116 116),Z2669,Z2669⟩,⟨Z3719,(R Z7301 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4239 u117 117),(R (R Z7595 u28 28) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5306 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z5968,Z2151,Z2151⟩,⟨(R (R Z2927 u104 104) u116 116),Z6920,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4924,(R Z7788 u104 104),(R u71 Z363 71)⟩,⟨(R u62 Z1509 62),(R (R Z5624 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2274,(R Z6268 u99 99),Z2274,Z2274⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7069 u80 80),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z660,(R (R Z5046 u63 63) u127 127),Z660,Z660⟩,⟨Z1750,Z5715,Z1750,Z1750⟩,⟨(R Z2480 u64 64),(R Z6568 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3531,Z7216,Z3531,Z3531⟩⟩,⟨⟨(R Z943 u27 27),(R Z5184 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1924,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1924,Z1924⟩,⟨Z2685,(R (R Z6786 u80 80) u99 99),Z2685,Z2685⟩,⟨Z3764,(R Z7377 u99 99),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4490,(R (R Z7695 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1207,(R Z5528 u117 117),Z1207,Z1207⟩,⟨(R Z2186 u122 122),Z6040,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2955 121),(R Z6942 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4975 u117 117),(R (R Z7832 u99 99) u116 116),(R u90 Z472 90)⟩,⟨(R u91 Z1585 91),(R Z5648 u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2313,(R (R Z6332 u80 80) u104 104),Z2313,Z2313⟩,⟨Z3351,Z7120,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5107 u84 84) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1779,Z5735,Z1779,Z1779⟩,⟨(R u121 Z2547 121),(R Z6640 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z7251 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z1046,Z5237,Z1046,Z1046⟩,⟨Z1957,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1957,Z1957⟩,⟨(R u62 Z2777 62),(R Z6844 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3821,(R Z7440 u80 80),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R (R Z7445 u28 28) u80 80),(R u1 Z5 1)⟩,⟨(R Z1070 u69 69),Z5245,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1973 u104 104),(R Z5829 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 Z2787 62),(R Z6851 u104 104),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z268,(R (R Z4550 u63 63) u127 127),Z7708,Z268⟩,⟨Z1223,(R Z5547 u117 117),Z1223,Z1223⟩,⟨Z2196,Z6056,Z2196,Z2196⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),Z6974,(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩⟩,⟨⟨(R u90 Z485 90),Z4980,(R Z7849 u116 116),(R u90 Z485 90)⟩,⟨Z1614,(R Z5655 u109 109),Z1614,Z1614⟩,⟨Z2321,Z6404,Z2321,Z2321⟩,⟨Z3373,(R Z7126 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),(R Z5118 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,Z5741,Z1791,Z1791⟩,⟨(R Z2582 u18 18),Z6664,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3642,(R Z7256 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7464 u80 80),(R u65 Z26 65)⟩,⟨(R u82 Z1103 82),Z5265,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2019 71),(R (R Z5856 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2838,Z6885,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R Z7739 u28 28) u116 116),(R u7 Z311 7)⟩,⟨(R u91 Z1387 91),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2240 u99 99),Z6136,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3092 u64 64),(R (R Z6999 u28 28) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u12 Z559 12),Z5002,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u1 Z1666 1),(R (R Z5679 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2393 126),Z6464,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3434,Z7159,Z3434,Z3434⟩⟩,⟨⟨Z774,(R Z5142 u84 84),Z774,Z774⟩,⟨Z1835,(R (R Z5760 u63 63) u127 127),Z1835,Z1835⟩,⟨Z2635,Z6725,Z2635,Z2635⟩,⟨Z3689,(R (R Z7285 u104 104) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4119 u63 63) u127 127),(R (R Z7488 u80 80) u116 116),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z5890,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,(R Z6902 u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4731 u63 63) u127 127),(R (R Z7760 u28 28) u104 104),(R u7 Z335 7)⟩,⟨Z1461,Z5606,Z1461,Z1461⟩,⟨Z2256,(R Z6216 u104 104),Z2256,Z2256⟩,⟨(R u62 Z3182 62),Z7040,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z637,(R Z5029 u109 109),Z637,Z637⟩,⟨Z1729,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1729,Z1729⟩,⟨(R Z2452 u127 127),Z6524,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3503,(R Z7189 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1888,(R (R Z5782 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2674,(R Z6757 u99 99),Z2674,Z2674⟩,⟨Z3739,(R Z7306 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4390 u109 109),(R (R Z7650 u28 28) u116 116),(R u12 Z161 12)⟩,⟨Z1182,(R (R Z5311 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2162,Z5988,Z2162,Z2162⟩,⟨(R u57 Z2936 57),(R Z6925 u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4930,(R Z7799 u99 99),(R u1 Z398 1)⟩,⟨(R Z1521 u26 26),Z5632,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2285,(R Z6288 u116 116),Z2285,Z2285⟩,⟨(R u126 Z3305 126),(R Z7076 u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z675,(R (R (R Z5053 u63 63) u117 117) u127 127),Z675,Z675⟩,⟨Z1755,Z5722,Z1755,Z1755⟩,⟨(R (R Z2504 u80 80) u104 104),Z6588,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3589,Z7239,Z3589,Z3589⟩⟩,⟨⟨Z977,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z977,Z977⟩,⟨Z1931,(R Z5807 u117 117),Z1931,Z1931⟩,⟨Z2729,(R Z6792 u80 80),Z2729,Z2729⟩,⟨Z3782,(R (R Z7416 u80 80) u99 99),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R (R Z7449 u28 28) u80 80),(R u1 Z12 1)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5249,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1977,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1977,Z1977⟩,⟨(R u126 Z2809 126),(R Z6858 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z287,(R (R Z4586 u63 63) u127 127),(R (R Z7716 u99 99) u116 116),Z287⟩,⟨(R Z1230 u84 84),(R (R Z5558 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2207,(R Z6076 u99 99),Z2207,Z2207⟩,⟨Z3018,Z6978,Z3018,Z3018⟩⟩,⟨⟨(R Z519 u27 27),Z4985,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5659 u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2356 62),Z6416,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3380,Z7137,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),(R Z5125 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1821,(R Z5747 u117 117),Z1821,Z1821⟩,⟨(R u82 Z2596 82),(R (R Z6684 u104 104) u116 116),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3649,Z7262,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R (R (R Z7469 u80 80) u99 99) u104 104),(R u65 Z33 65)⟩,⟨Z1112,(R Z5269 u109 109),Z1112,Z1112⟩,⟨Z2042,Z5860,Z2042,Z2042⟩,⟨(R Z2851 u63 63),Z6890,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4686,(R Z7744 u28 28),(R u71 Z319 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5588,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2244,Z6160,Z2244,Z2244⟩,⟨Z3116,Z7003,Z3116,Z3116⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5008 u117 117),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u65 Z1692 65),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2403,Z6484,Z2403,Z2403⟩,⟨Z3446,Z7167,Z3446,Z3446⟩⟩,⟨⟨Z811,(R Z5148 u84 84),Z811,Z811⟩,⟨Z1843,(R Z5765 u109 109),Z1843,Z1843⟩,⟨(R Z2661 u116 116),(R Z6733 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3696,Z7289,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4185 u63 63) u84 84) u127 127),(R Z7588 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),Z5296,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z5910,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2900 u64 64),Z6908,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4910 u84 84),(R Z7765 u28 28),(R u7 Z339 7)⟩,⟨Z1472,Z5610,Z1472,Z1472⟩,⟨(R u12 Z2260 12),(R Z6236 u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7048 u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5036,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1739,Z5708,Z1739,Z1739⟩,⟨Z2459,(R Z6536 u28 28),Z2459,Z2459⟩,⟨Z3515,(R (R Z7195 u80 80) u99 99),Z3515,Z3515⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5176 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1897,Z5786,Z1897,Z1897⟩,⟨Z2678,(R Z6764 u80 80),Z2678,Z2678⟩,⟨Z3756,Z7340,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4423,(R Z7669 u99 99),(R Z189 u76 76)⟩,⟨Z1197,(R Z5513 u109 109),Z1197,Z1197⟩,⟨Z2171,Z6008,Z2171,Z2171⟩,⟨(R u57 Z2941 57),(R Z6934 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4935,(R Z7813 u116 116),(R u65 Z422 65)⟩,⟨(R Z1574 u27 27),(R (R Z5637 u63 63) u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2292 u76 76),(R Z6308 u80 80),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3319,(R Z7081 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z687,(R Z5059 u84 84),Z687,Z687⟩,⟨Z1759,(R Z5726 u109 109),Z1759,Z1759⟩,⟨(R u57 Z2509 57),(R Z6604 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z7243 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R (R Z994 u18 18) u28 28),Z5222,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1940,Z5814,Z1940,Z1940⟩,⟨Z2740,(R Z6829 u28 28),Z2740,Z2740⟩,⟨Z3801,(R Z7423 u80 80),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R Z7455 u80 80),(R u1 Z16 1)⟩,⟨Z1084,(R Z5254 u117 117),Z1084,Z1084⟩,⟨(R u7 Z1987 7),(R (R Z5842 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),(R Z6865 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z292,Z4598,(R (R Z7725 u104 104) u116 116),Z292⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5563 u109 109),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2221,Z6100,Z2221,Z2221⟩,⟨(R u121 Z3046 121),Z6983,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4989,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1650,Z5665,Z1650,Z1650⟩,⟨(R u62 Z2364 62),(R Z6432 u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3386,Z7146,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),(R Z5132 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R (R Z5751 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2619,Z6708,Z2619,Z2619⟩,⟨Z3663,(R Z7267 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R Z7475 u80 80),(R u1 Z39 1)⟩,⟨(R u82 Z1121 82),Z5274,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2051,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2051,Z2051⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6894 u99 99),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4707 u63 63) u127 127),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u71 Z327 71)⟩,⟨(R u91 Z1427 91),(R (R Z5597 u63 63) u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2248,Z6184,Z2248,Z2248⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7020 u99 99) u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z615,(R Z5013 u109 109),Z615,Z615⟩,⟨(R u65 Z1704 65),(R Z5694 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2426 u63 63),(R Z6495 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3452,(R Z7172 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5153 u84 84) u117 117),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5769,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2665 u99 99),(R Z6741 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3712,(R (R Z7297 u28 28) u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4207,(R (R Z7592 u28 28) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),Z5301,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2131 u109 109),Z5956,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2913,Z6913,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z343 7),(R Z4919 u84 84),(R (R Z7777 u99 99) u104 104),(R u7 Z343 7)⟩,⟨(R Z1497 u94 94),(R (R Z5616 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2270,(R Z6256 u28 28),Z2270,Z2270⟩,⟨(R u126 Z3201 126),Z7059,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z654,(R (R Z5041 u63 63) u127 127),Z654,Z654⟩,⟨Z1744,Z5712,Z1744,Z1744⟩,⟨(R Z2475 u64 64),(R Z6556 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3524,(R Z7199 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z940,(R Z5181 u84 84),Z940,Z940⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z5790 u109 109),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨Z2682,(R Z6782 u80 80),Z2682,Z2682⟩,⟨Z3761,Z7350,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4471,(R Z7689 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1203,Z5519,Z1203,Z1203⟩,⟨Z2180,(R Z6024 u116 116),Z2180,Z2180⟩,⟨(R u57 Z2947 57),(R (R Z6939 u80 80) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z436 u89 89),Z4968,(R (R Z7823 u99 99) u104 104),(R Z436 u89 89)⟩,⟨(R u91 Z1580 91),(R Z5643 u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2304,(R (R Z6324 u80 80) u99 99),Z2304,Z2304⟩,⟨Z3333,(R Z7105 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z703 u94 94),(R Z5067 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1763,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1763,Z1763⟩,⟨(R u121 Z2535 121),Z6628,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,Z7247,Z3616,Z3616⟩⟩,⟨⟨Z1032,(R (R Z5234 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1948,(R (R Z5819 u109 109) u117 117),Z1948,Z1948⟩,⟨Z2745,(R (R Z6841 u28 28) u99 99),Z2745,Z2745⟩,⟨Z3808,(R (R Z7437 u80 80) u99 99),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R (R Z7459 u80 80) u116 116),(R u65 Z21 65)⟩,⟨(R Z1099 u18 18),(R Z5260 u109 109),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u7 Z1995 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,(R (R Z6876 u104 104) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R Z296 u69 69),(R Z4630 u109 109),(R Z7730 u116 116),(R Z296 u69 69)⟩,⟨(R u91 Z1374 91),(R (R Z5576 u63 63) u127 127),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2236 u99 99),Z6120,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6993 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4994 u109 109),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5671 u63 63) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u126 Z2386 126),Z6448,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,(R (R Z7153 u99 99) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z762,(R (R (R Z5137 u63 63) u84 84) u127 127),Z762,Z762⟩,⟨Z1830,Z5755,Z1830,Z1830⟩,⟨Z2626,(R Z6716 u80 80),Z2626,Z2626⟩,⟨Z3672,(R (R Z7276 u99 99) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4086,(R (R Z7482 u80 80) u104 104),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),Z5282,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2055,(R Z5869 u117 117),Z2055,Z2055⟩,⟨Z2878,Z6898,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z331 71),Z4722,(R (R Z7754 u28 28) u104 104),(R u71 Z331 71)⟩,⟨Z1450,Z5601,Z1450,Z1450⟩,⟨(R u12 Z2252 12),Z6200,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7026,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z625,Z5019,Z625,Z625⟩,⟨Z1723,Z5699,Z1723,Z1723⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6508 u99 99),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3469,Z7179,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z853 65),(R Z5162 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5775 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2670,(R Z6749 u80 80),Z2670,Z2670⟩,⟨Z3733,(R (R Z7302 u80 80) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4243,(R Z7596 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5307 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,(R Z5969 u80 80),Z2157,Z2157⟩,⟨(R Z2928 u104 104),Z6921,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z366 71),Z4925,(R (R Z7789 u104 104) u116 116),(R u71 Z366 71)⟩,⟨(R u62 Z1510 62),(R Z5625 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2276,Z6272,Z2276,Z2276⟩,⟨(R u126 Z3301 126),(R Z7071 u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z661,(R Z5047 u117 117),Z661,Z661⟩,⟨Z1751,(R (R Z5716 u63 63) u127 127),Z1751,Z1751⟩,⟨Z2481,Z6572,Z2481,Z2481⟩,⟨Z3534,(R Z7217 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u91 Z958 91),(R Z5185 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1925,Z5799,Z1925,Z1925⟩,⟨Z2686,(R Z6787 u80 80),Z2686,Z2686⟩,⟨Z3775,(R (R Z7378 u99 99) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4491,(R Z7696 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1210,Z5530,Z1210,Z1210⟩,⟨(R Z2187 u122 122),(R Z6043 u80 80),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2956 121),(R (R Z6944 u80 80) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z473,Z4976,(R Z7838 u116 116),Z473⟩,⟨(R u91 Z1590 91),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2316,(R Z6333 u80 80),Z2316,Z2316⟩,⟨Z3352,(R Z7121 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R Z5113 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,Z5736,Z1787,Z1787⟩,⟨(R u121 Z2548 121),(R Z6644 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R (R Z7252 u28 28) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z1047,Z5240,Z1047,Z1047⟩,⟨Z1960,(R Z5825 u109 109),Z1960,Z1960⟩,⟨(R u62 Z2780 62),(R Z6845 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3823,(R Z7441 u80 80),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R (R (R Z7446 u28 28) u80 80) u99 99),(R u1 Z6 1)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5246 u63 63) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z1974 u104 104),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 Z2789 62),(R Z6854 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z269,(R (R Z4551 u63 63) u127 127),(R Z7712 u99 99),Z269⟩,⟨Z1224,(R (R Z5550 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2198,Z6060,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6975 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4981,(R Z7851 u116 116),(R u90 Z486 90)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5656,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2348,Z6408,Z2348,Z2348⟩,⟨Z3375,Z7127,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),(R Z5120 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,(R (R Z5742 u63 63) u127 127),Z1818,Z1818⟩,⟨(R Z2584 u18 18),(R Z6668 u116 116),(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3644,(R Z7258 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R Z7465 u80 80),(R u65 Z27 65)⟩,⟨Z1105,Z5266,Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z5857 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2848,(R Z6886 u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4670 u63 63) u127 127),(R (R Z7741 u28 28) u99 99),(R u7 Z314 7)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5584,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R Z2241 u99 99),(R Z6144 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7000 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),(R Z5004 u109 109),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1672 1),(R Z5680 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2394 126),(R Z6468 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3437,(R Z7163 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z775 12),(R Z5145 u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1836,(R Z5761 u109 109),Z1836,Z1836⟩,⟨Z2652,(R Z6726 u104 104),Z2652,Z2652⟩,⟨Z3690,(R Z7286 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4135 u84 84),(R Z7568 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1145 7),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),(R Z5894 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2890,Z6905,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z336 7),(R Z4904 u84 84),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 Z336 7)⟩,⟨Z1464,(R (R Z5607 u63 63) u127 127),Z1464,Z1464⟩,⟨(R u12 Z2257 12),Z6224,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u62 Z3191 62),Z7042,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z646 u69 69),(R Z5033 u109 109),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1734,Z5705,Z1734,Z1734⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6527 u116 116),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3505,(R Z7191 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1893,(R Z5783 u117 117),Z1893,Z1893⟩,⟨Z2675,(R Z6759 u104 104),Z2675,Z2675⟩,⟨Z3741,(R Z7322 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z164,Z4393,(R Z7651 u28 28),Z164⟩,⟨Z1189,(R (R Z5312 u63 63) u127 127),Z1189,Z1189⟩,⟨Z2163,(R Z5992 u28 28),Z2163,Z2163⟩,⟨(R u57 Z2938 57),Z6926,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4932,(R (R Z7801 u99 99) u116 116),(R u1 Z401 1)⟩,⟨Z1553,Z5633,Z1553,Z1553⟩,⟨Z2289,Z6292,Z2289,Z2289⟩,⟨(R u126 Z3306 126),(R (R Z7077 u80 80) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z676,Z5054,Z676,Z676⟩,⟨Z1756,Z5723,Z1756,Z1756⟩,⟨(R (R Z2505 u80 80) u104 104),Z6592,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3591,Z7240,Z3591,Z3591⟩⟩,⟨⟨Z980,(R Z5190 u84 84),Z980,Z980⟩,⟨Z1934,(R (R Z5810 u63 63) u127 127),Z1934,Z1934⟩,⟨Z2732,(R Z6808 u28 28),Z2732,Z2732⟩,⟨Z3783,(R Z7417 u80 80),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R (R Z7450 u28 28) u80 80),(R u1 Z13 1)⟩,⟨Z1076,(R Z5250 u109 109),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2812 126),Z6859,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z288,(R (R Z4587 u63 63) u127 127),Z7719,Z288⟩,⟨(R Z1231 u84 84),(R Z5559 u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2210,Z6080,Z2210,Z2210⟩,⟨(R u57 Z3020 57),Z6979,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4986,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1637,Z5661,Z1637,Z1637⟩,⟨(R u62 Z2358 62),Z6420,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3382,(R Z7140 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R Z5748 u117 117),Z1822,Z1822⟩,⟨(R u82 Z2605 82),(R Z6688 u104 104),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3651,(R Z7263 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3877,(R (R (R Z7472 u80 80) u99 99) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u82 Z1114 82),Z5270,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2044,(R (R Z5861 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2857,(R Z6891 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4689 u63 63) u127 127),(R Z7745 u28 28),(R u71 Z320 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5591,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2245,Z6168,Z2245,Z2245⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7007 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5009,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z1694 65),Z5691,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2405,(R Z6488 u116 116),Z2405,Z2405⟩,⟨Z3447,(R Z7168 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z823 1),(R Z5150 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1844,(R Z5766 u109 109),Z1844,Z1844⟩,⟨(R (R Z2662 u99 99) u116 116),Z6735,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3707,(R Z7292 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7589 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1158 71),(R (R Z5297 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z5918,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2902 u64 64),Z6909,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4913 u84 84) u109 109),(R (R Z7766 u28 28) u116 116),(R u7 Z340 7)⟩,⟨Z1487,Z5611,Z1487,Z1487⟩,⟨(R u12 Z2261 12),Z6244,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3195 126),Z7049,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5037,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1740,(R Z5709 u109 109),Z1740,Z1740⟩,⟨Z2461,(R (R Z6544 u28 28) u99 99),Z2461,Z2461⟩,⟨Z3517,(R Z7196 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1898,(R (R Z5787 u63 63) u127 127),Z1898,Z1898⟩,⟨Z2679,(R Z6769 u28 28),Z2679,Z2679⟩,⟨Z3758,(R Z7341 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4465 u63 63) u127 127),(R Z7676 u116 116),(R Z190 u84 84)⟩,⟨Z1200,Z5515,Z1200,Z1200⟩,⟨Z2173,(R Z6012 u104 104),Z2173,Z2173⟩,⟨(R u57 Z2942 57),(R Z6935 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4936 u63 63) u127 127),(R (R Z7818 u99 99) u104 104),(R u65 Z424 65)⟩,⟨(R Z1577 u63 63),(R Z5639 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2293 u76 76),(R (R Z6311 u28 28) u80 80),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3322,Z7096,Z3322,Z3322⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5060 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1760,(R (R Z5728 u109 109) u117 117),Z1760,Z1760⟩,⟨(R u57 Z2512 57),(R Z6612 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,Z7244,Z3611,Z3611⟩⟩,⟨⟨(R Z995 u28 28),(R Z5227 u109 109),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1942,(R (R Z5815 u63 63) u127 127),Z1942,Z1942⟩,⟨Z2741,Z6835,Z2741,Z2741⟩,⟨Z3803,(R (R Z7429 u80 80) u104 104),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R (R Z7456 u80 80) u104 104),(R u1 Z17 1)⟩,⟨Z1086,Z5256,Z1086,Z1086⟩,⟨(R u7 Z1990 7),(R (R Z5846 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),(R (R Z6867 u99 99) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z293,Z4614,Z7727,Z293⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R Z5565 u63 63) u109 109) u127 127),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2222,Z6104,Z2222,Z2222⟩,⟨(R u121 Z3047 121),(R Z6985 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4990 u63 63) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5667,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u62 Z2365 62),Z6436,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,(R Z7147 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),(R Z5133 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1826,(R (R Z5752 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2620,(R Z6712 u116 116),Z2620,Z2620⟩,⟨Z3668,Z7268,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4051 u84 84),(R (R Z7477 u80 80) u116 116),(R u1 Z40 1)⟩,⟨(R Z1126 u94 94),Z5275,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2052,Z5866,Z2052,Z2052⟩,⟨(R (R Z2875 u117 117) u127 127),Z6895,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4711 u117 117),(R (R Z7750 u28 28) u99 99),(R u71 Z328 71)⟩,⟨(R u90 Z1433 90),Z5598,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u12 Z2249 12),Z6188,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7022 u104 104),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z620,Z5014,Z620,Z620⟩,⟨(R Z1706 u99 99),Z5695,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2427 u63 63),(R Z6496 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3454,(R Z7173 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5155 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5771,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2667,(R Z6743 u104 104),Z2667,Z2667⟩,⟨Z3713,(R Z7298 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4223 u109 109),(R Z7593 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5302 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z5960,Z2136,Z2136⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6915 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z7780 u99 99) u116 116),(R u7 Z344 7)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5618,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2271,Z6260,Z2271,Z2271⟩,⟨(R u126 Z3202 126),(R Z7063 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z655,Z5044,Z655,Z655⟩,⟨Z1746,(R Z5713 u117 117),Z1746,Z1746⟩,⟨(R Z2477 u64 64),(R Z6560 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3528,(R (R Z7200 u80 80) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R Z5792 u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨Z2683,(R (R Z6783 u28 28) u80 80),Z2683,Z2683⟩,⟨Z3762,(R Z7356 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4474,(R (R Z7692 u28 28) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1205,(R (R Z5520 u63 63) u127 127),Z1205,Z1205⟩,⟨(R Z2183 u122 122),Z6028,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2948 57),(R Z6940 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z440,Z4969,(R (R (R Z7825 u99 99) u104 104) u116 116),Z440⟩,⟨Z1581,(R (R Z5646 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2308,(R Z6328 u80 80),Z2308,Z2308⟩,⟨Z3335,Z7107,Z3335,Z3335⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5071 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1764,Z5733,Z1764,Z1764⟩,⟨(R u121 Z2541 121),(R Z6632 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3617,(R Z7248 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z1038,Z5235,Z1038,Z1038⟩,⟨Z1949,(R Z5820 u109 109),Z1949,Z1949⟩,⟨Z2772,(R Z6842 u28 28),Z2772,Z2772⟩,⟨Z3818,(R Z7438 u80 80),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R (R Z7461 u80 80) u99 99),(R u65 Z22 65)⟩,⟨Z1100,Z5261,Z1100,Z1100⟩,⟨(R u7 Z1996 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2828,(R Z6879 u116 116),Z2828,Z2828⟩⟩,⟨⟨(R Z297 u69 69),(R Z4631 u109 109),Z7731,(R Z297 u69 69)⟩,⟨(R u91 Z1375 91),(R Z5577 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2237 u99 99),Z6124,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 (R u91 Z3060 91) 121),(R Z6995 u28 28),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u12 Z553 12),Z4995,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5673,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u126 Z2388 126),Z6452,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,(R (R Z7156 u99 99) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z770 12),(R Z5138 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1831,(R Z5757 u117 117),Z1831,Z1831⟩,⟨Z2630,(R Z6721 u28 28),Z2630,Z2630⟩,⟨Z3674,(R Z7278 u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4098,(R (R Z7484 u80 80) u116 116),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),Z5283,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2056,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2056,Z2056⟩,⟨Z2881,(R Z6899 u116 116),Z2881,Z2881⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4727 u63 63) u127 127),(R (R Z7757 u28 28) u116 116),(R u71 Z332 71)⟩,⟨Z1455,Z5602,Z1455,Z1455⟩,⟨Z2253,Z6204,Z2253,Z2253⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7030 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z626,(R (R Z5020 u63 63) u127 127),Z626,Z626⟩,⟨Z1724,Z5700,Z1724,Z1724⟩,⟨(R Z2449 u109 109),Z6512,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3472,(R Z7183 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z856 65),(R Z5163 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z5776,Z1871,Z1871⟩,⟨Z2671,Z6751,Z2671,Z2671⟩,⟨Z3735,(R Z7303 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4249 u63 63) u127 127),(R Z7628 u116 116),Z141⟩,⟨(R u71 Z1174 71),(R Z5308 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,(R Z5972 u80 80),Z2159,Z2159⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z6922 u28 28),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z387,Z4926,Z7791,Z387⟩,⟨(R u62 Z1515 62),(R Z5629 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2279,(R Z6276 u104 104),Z2279,Z2279⟩,⟨(R u126 Z3302 126),(R (R Z7072 u28 28) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z663,(R (R Z5050 u63 63) u127 127),Z663,Z663⟩,⟨Z1752,(R Z5717 u109 109),Z1752,Z1752⟩,⟨Z2486,(R Z6576 u99 99),Z2486,Z2486⟩,⟨Z3545,Z7223,Z3545,Z3545⟩⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1926,Z5800,Z1926,Z1926⟩,⟨Z2687,(R (R Z6788 u80 80) u104 104),Z2687,Z2687⟩,⟨Z3776,(R Z7411 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z247,Z4502,(R Z7698 u99 99),Z247⟩,⟨Z1212,(R Z5534 u109 109),Z1212,Z1212⟩,⟨(R Z2188 u122 122),(R Z6044 u80 80),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2958 121),(R Z6961 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4977,(R Z7842 u116 116),(R u90 Z476 90)⟩,⟨(R u91 Z1591 91),Z5650,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2318,(R Z6340 u80 80),Z2318,Z2318⟩,⟨Z3353,Z7122,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,(R (R Z5737 u63 63) u127 127),Z1788,Z1788⟩,⟨(R Z2556 u117 117),(R (R Z6648 u99 99) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3632,(R Z7253 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z1049,Z5241,Z1049,Z1049⟩,⟨Z1969,(R Z5826 u109 109),Z1969,Z1969⟩,⟨(R u62 Z2781 62),(R (R Z6846 u28 28) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3824,(R (R Z7442 u80 80) u116 116),Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41493 ok41493)
