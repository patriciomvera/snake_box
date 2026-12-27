import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s37562 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 130849266532360) (lf 90117)) (node (lf 10773348921001831055364) (lf 94568469331992) (lf 118759604682840) (lf 10773348921001831055364)) (node (lf 57730333745161) (lf 918828887084318764) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498665) (lf 138004682096648) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1269899) (lf 119855827861528) (lf 747678908983590932) (lf 1269899)) (node (lf 130303739125901) (lf 918844280247222296) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513254010252525640) (lf 981884780365217846) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1859795) (lf 1130534359092019232) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 126452897726504) (lf 972859989864153110) (lf 10403111059)) (node (lf 11437512784544503480342) (lf 1116992773615976502) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882133) (lf 1117012562409111610) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 1130522267282505802) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397525) (lf 7114063883) (lf 828759099599880230) (lf 88521223397525)) (node (lf 14161584323) (lf 1026920777309929512) (lf 14161584323) (lf 14161584323)) (node (lf 6376054815) (lf 9150620998433449492552) (lf 6376054815) (lf 6376054815)) (node (lf 3506487) (lf 855774093314916360) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1138823) (lf 3309935) (lf 666609717644263436) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 109955994943512) (lf 999906875724660804) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 1116987273641459756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164155175485482) (lf 1130485979774369812) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7527046286980976582794) (lf 94568469331979) (lf 81370840432660) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 1026937269984591896) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 918834386655871030) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 1130511269750145062) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 1035922479140667403) (lf 747685504442744864) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 10469851200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 963882476215304256) (lf 14564368585) (lf 14564368585)) (node (lf 3162391) (lf 792710503452475400) (lf 3162391) (lf 3162391))) (node (node (lf 6375612447) (lf 1026930675263766600) (lf 855775195645329446) (lf 6375612447)) (node (lf 125907571876035) (lf 119852807749672) (lf 125907571876035) (lf 125907571876035)) (node (lf 14899970208) (lf 1035940071595622476) (lf 14899970208) (lf 14899970208)) (node (lf 3547567) (lf 91266444738568) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 7010501415318493364236) (lf 1409392645)) (node (lf 57727112224777) (lf 1026915279751708696) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 7896161321232462676012) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030076833871) (lf 1130511268676403222) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433739) (lf 116558702665812) (lf 7010510428015306260502) (lf 1433739)) (node (lf 35737416605737) (lf 100066027552808) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237781) (lf 109955995140154) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905708208312) (lf 1130534359763107882) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 963857191810515078) (lf 100064887128118) (lf 87967910199328) (lf 963857191810515078)) (node (lf 4094124077) (lf 963886878959517780) (lf 4094124077) (lf 4094124077)) (node (lf 12765561280206010400794) (lf 1035947767908483136) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244321) (lf 693636807732150280) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 963886877550231636) (lf 7010555475006696325162) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 1035940071326973992) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930430971973) (lf 1117010363385987158) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293515) (lf 111063023042568) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1237127) (lf 10470088728) (lf 855760901994168332) (lf 1237127)) (node (lf 95668988559498) (lf 112155286781976) (lf 95668988559498) (lf 95668988559498)) (node (lf 1062970472097415308) (lf 9150620983040286703660) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 958547) (lf 137999044706330) (lf 958547) (lf 958547))) (node (node (lf 5435957257) (lf 100064886702120) (lf 101165136936982) (lf 5435957257)) (node (lf 12416606373) (lf 918828892453175340) (lf 12416606373) (lf 12416606373)) (node (lf 103367511432038939215151174) (lf 1117002666804314170) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640652350) (lf 138001460625470) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10330573015638421454856) (lf 136348502523962) (lf 792723701350400036) (lf 10330573015638421454856)) (node (lf 12819218590) (lf 1117019161895043174) (lf 12819218590) (lf 12819218590)) (node (lf 1567303803656110156) (lf 7896161336625625464904) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3244331) (lf 882790193923571720) (lf 3244331) (lf 3244331))) (node (node (lf 3422871587) (lf 1035947767908483083) (lf 96762392526896) (lf 3422871587)) (node (lf 40136939708425) (lf 125351439925288) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616103) (lf 137998775795720) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424599) (lf 107759119400968) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 6051198665889813790732) (lf 155659)) (node (lf 11611185285) (lf 109961632350232) (lf 7969876249829001691198) (lf 11611185285)) (node (lf 14497161412) (lf 1026915279751823404) (lf 14497161412) (lf 14497161412)) (node (lf 66527500738633) (lf 1130488178260787212) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9887652990688889487364) (lf 126452897726488) (lf 855785094202769428) (lf 9887652990688889487364)) (node (lf 792728653582860428) (lf 1026930672914726936) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513254010118275088) (lf 1116992771199598646) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 991349) (lf 1130507971080994852) (lf 991349) (lf 991349))) (node (node (lf 14161240211) (lf 9329000488) (lf 7010510430214329516058) (lf 14161240211)) (node (lf 105015777091735) (lf 116558702215226) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882073) (lf 126450951569466) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244301) (lf 138003608223824) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682645) (lf 136348770959424) (lf 855785095410728998) (lf 121506840682645)) (node (lf 1017928978064244931) (lf 109955995090984) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 14967070879) (lf 8486457149184428113996) (lf 14967070879) (lf 14967070879)) (node (lf 3440955) (lf 90166933094408) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3391859) (lf 6124994649384040972300) (lf 1204363)) (node (lf 1035923583015338118) (lf 125351036780568) (lf 118753162035270) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 8043681230626878980140) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742765) (lf 1130507970007253012) (lf 7315742765) (lf 7315742765))) (node (node (lf 385041) (lf 10469457931) (lf 693636810684973078) (lf 385041)) (node (lf 11879702699) (lf 1026938369496236056) (lf 11879702699) (lf 11879702699)) (node (lf 51132995625029) (lf 8486457137089800208438) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 1130525563401519142) (lf 16577781975) (lf 16577781975))) (node (node (lf 47830433718291) (lf 1116987274916986924) (lf 792721502327144480) (lf 47830433718291)) (node (lf 16644513974) (lf 963880281889751112) (lf 16644513974) (lf 16644513974)) (node (lf 1117012018962530504) (lf 112157300195392) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293463) (lf 909804095508938760) (lf 3293463) (lf 3293463))) (node (node (lf 4228112407) (lf 1035937872303685643) (lf 909818389160575014) (lf 4228112407)) (node (lf 117111747322053) (lf 136347495432232) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 963886875604074580) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 882798990016725000) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 7453232280287582666764) (lf 4630814725)) (node (lf 1400875) (lf 100059450884120) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 9150539918246993887276) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 1130525562327777302) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695879) (lf 125354795688036) (lf 747680008495218710) (lf 1695879)) (node (lf 11215908654132681310224) (lf 112160655638568) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 990910679573217428) (lf 119852807749690) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 958557) (lf 138000521101360) (lf 958557) (lf 958557))) (node (node (lf 18143619768341) (lf 109960223064122) (lf 7010510435711887654948) (lf 18143619768341)) (node (lf 35738356244527) (lf 1117009266290393172) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245066907) (lf 125351439925312) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227941) (lf 101165136265224) (lf 3227941) (lf 3227941))) (node (node (lf 35736342700049) (lf 1035944469373550603) (lf 855785095679164458) (lf 35736342700049)) (node (lf 56630687899719) (lf 981901273039798312) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678058756990325784612) (lf 1035953265735155812) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440973) (lf 12348882952) (lf 3440973) (lf 3440973)))) (node (node (node (lf 40133852274697) (lf 94567060045848) (lf 828744804740546580) (lf 40133852274697)) (node (lf 26941055131661) (lf 125351036928024) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 918834384642457654) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 1130534358689366042) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 109960223064104) (lf 8191210135125922136086) (lf 10805715085)) (node (lf 12349489316) (lf 1026915283510263852) (lf 12349489316) (lf 12349489316)) (node (lf 122610110881943) (lf 1117004865827602490) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 138001863196740) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707987) (lf 109955995140107) (lf 7969849213937586257956) (lf 50031738707987)) (node (lf 1441187619047702576) (lf 900814488306286632) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832853149) (lf 954873079279550536) (lf 14832853149) (lf 14832853149)) (node (lf 3391789) (lf 999883785980035080) (lf 3391789) (lf 3391789))) (node (node (lf 12013838499) (lf 1117018060974129252) (lf 104465953325118) (lf 12013838499)) (node (lf 57730333745223) (lf 136347495776296) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798886) (lf 137999849668616) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359067) (lf 122052099489800) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 828743704692031500) (lf 548883)) (node (lf 1026915284114751620) (lf 119857237147672) (lf 972881980096708670) (lf 1026915284114751620)) (node (lf 14497161412) (lf 900814488306450476) (lf 14497161412) (lf 14497161412)) (node (lf 61030211084331) (lf 1130496974353940492) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 95117487743109) (lf 7113736203) (lf 882786895523250196) (lf 95117487743109)) (node (lf 1062946280693858444) (lf 954875276826345496) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 8043681236124437119030) (lf 6107619411) (lf 6107619411)) (node (lf 991351) (lf 137999715794980) (lf 991351) (lf 991351))) (node (node (lf 1243006692703223812) (lf 819749699509993516) (lf 101165405372442) (lf 1243006692703223812)) (node (lf 105015642841239) (lf 10469851194) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426767385) (lf 954873077803057216) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 1130534363252768862) (lf 3162383) (lf 3162383))) (node (node (lf 990879889489084564) (lf 954873077803057159) (lf 101166210482214) (lf 990879889489084564)) (node (lf 55530505183301) (lf 125351036928040) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245099679) (lf 963882477557563468) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277119) (lf 101166210138120) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3424633) (lf 7453160222693544607756) (lf 1597587)) (node (lf 26940786663461) (lf 819749693805658136) (lf 118754235842640) (lf 26940786663461)) (node (lf 981897982089117834) (lf 9150485875051465343020) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941733) (lf 1130488178931875862) (lf 1941733) (lf 1941733))) (node (node (lf 647215) (lf 10470121536) (lf 7010483406417541988374) (lf 647215)) (node (lf 11745452199) (lf 1026940568519524376) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632852) (lf 9150548930943806783542) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440295513) (lf 138001058709546) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 84022336846697872777953286) (lf 900819990092513334) (lf 999900283084193824) (lf 84022336846697872777953286)) (node (lf 34638576115755) (lf 109961632628808) (lf 34638576115755) (lf 34638576115755)) (node (lf 51133398278171) (lf 1026937269984591936) (lf 51133398278171) (lf 51133398278171)) (node (lf 3522841) (lf 792714901499052040) (lf 3522841) (lf 3522841))) (node (node (lf 10805829783) (lf 954875280248963148) (lf 91266445000742) (lf 10805829783)) (node (lf 125907571875973) (lf 981894675969933352) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913024067) (lf 9150566961834990714964) (lf 6913024067) (lf 6913024067)) (node (lf 3293511) (lf 101166881308680) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 7453250294686092181516) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 954863182198259736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 9150548925446248644652) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407076245678) (lf 1130493676758532122) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7600842271574581133446) (lf 10469851147) (lf 7969786155846221561878) (lf 7600842271574581133446)) (node (lf 1466419) (lf 125354795368488) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 136347495432250) (lf 1761367) (lf 1761367)) (node (lf 1711431637323710524) (lf 16845832262) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 48930482233367) (lf 117656804573242) (lf 747687705076613156) (lf 48930482233367)) (node (lf 34638576148527) (lf 1117010365802020950) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675162) (lf 136347495776320) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260711) (lf 909809593067159560) (lf 3260711) (lf 3260711))) (node (node (lf 10625612834976808763408) (lf 981902375839809622) (lf 855777394668585002) (lf 10625612834976808763408)) (node (lf 98531217785703672605851654) (lf 1117009263874179112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497435301) (lf 16845283336) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244369) (lf 972881979022753800) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605864921497911300) (lf 9328607256) (lf 6125039689778361270292) (lf 79791760605864921497911300)) (node (lf 90673421238059478307651620) (lf 109955995140120) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731147) (lf 1026920777309962294) (lf 7449731147) (lf 7449731147)) (node (lf 13651122103079349665842) (lf 1130500274231050272) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1204243) (lf 116557292929064) (lf 882787995705966614) (lf 1204243)) (node (lf 12349374612) (lf 100066027634742) (lf 12349374612) (lf 12349374612)) (node (lf 1108007568621101266) (lf 116555346772026) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3449251) (lf 1130534361507938372) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 116557561364544) (lf 90165322760228) (lf 85232590957989897410068490)) (node (lf 1441187618913386528) (lf 1035922479140667432) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832804045) (lf 963880278534307912) (lf 14832804045) (lf 14832804045)) (node (lf 3244337) (lf 101165807435784) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 126453166194790) (lf 107764488126532) (lf 15235080355)) (node (lf 57729796874309) (lf 7527091331768779194412) (lf 57729796874309) (lf 57729796874309)) (node (lf 135255904018658) (lf 138001460477960) (lf 135255904018658) (lf 135255904018658)) (node (lf 3490139) (lf 999910174259494920) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 7453151215494289850380) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 94560953106456) (lf 972885277557702724) (lf 88858040197222780681601030)) (node (lf 58829979607107) (lf 981879282807078956) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355938164705535475786) (lf 1130514566540247052) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 112711552966797) (lf 10470088744) (lf 81369229738004) (lf 112711552966797)) (node (lf 4228259887) (lf 112157300195352) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 9150485880549023481910) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 1130496976098770982) (lf 974951) (lf 974951))) (node (node (lf 14295408787) (lf 900814492802809900) (lf 738678306798600224) (lf 14295408787)) (node (lf 135801968320663) (lf 116558702215232) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043093) (lf 1035937872303685696) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293455) (lf 693631310173929480) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 963880280748900424) (lf 1071957877524906022) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 109955995140136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967054497) (lf 9150566957436944203852) (lf 14967054497) (lf 14967054497)) (node (lf 3408193) (lf 909818389160312840) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3539321) (lf 693631313126834188) (lf 872488965)) (node (lf 57727649128487) (lf 918828887084204056) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458688581) (lf 8412634126500250615852) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906676909) (lf 1130496975025029142) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 112160655638535) (lf 738672806958759958) (lf 1302673)) (node (lf 16040452263) (lf 1117018059967332376) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 1026920777712959542) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988130267224) (lf 1130514568553513002) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 100615985488019) (lf 981884783653765174) (lf 882793492593016864) (lf 100615985488019)) (node (lf 11584834534455804051498) (lf 981896879422521420) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232909840411) (lf 1026938369496236096) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 81368558239752) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 1035940071326973963) (lf 91266445082662) (lf 12819095707)) (node (lf 125908377182341) (lf 1117002666804314152) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 8412697199984778100822) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 96764002959368) (lf 3162443) (lf 3162443)))) (node (node (node (lf 73735) (lf 3539327) (lf 792710507210866700) (lf 73735)) (node (lf 783720904639398026) (lf 100062672109592) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 9150566939844758159404) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15973843120) (lf 138001058578458) (lf 15973843120) (lf 15973843120))) (node (node (lf 3288473613) (lf 136349911965816) (lf 101165136658454) (lf 3288473613)) (node (lf 1466531) (lf 819749700650844204) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 981894675969933370) (lf 52232641470535) (lf 52232641470535)) (node (lf 16779149532) (lf 16845832296) (lf 16779149532) (lf 16779149532))) (node (node (lf 48929945329673) (lf 126450682773515) (lf 828759099465662500) (lf 48929945329673)) (node (lf 96111964126363120197550110) (lf 1035953269090599012) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810525) (lf 8412634141893413404744) (lf 1810525) (lf 1810525)) (node (lf 3424553) (lf 82470351585288) (lf 3424553) (lf 3424553))) (node (node (lf 1335331) (lf 117657073172566) (lf 101166881488944) (lf 1335331)) (node (lf 1646665) (lf 1026940568519524392) (lf 1646665) (lf 1646665)) (node (lf 1062975421309026468) (lf 138002266234954) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3473749) (lf 909834881834975240) (lf 3473749) (lf 3473749)))) (node (node (node (lf 221195) (lf 112159246352408) (lf 828753600833699860) (lf 221195)) (node (lf 97318390292645) (lf 119852807749656) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 900819985864589366) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 1130514567882424352) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 119852807553031) (lf 82470351978518) (lf 10134659219)) (node (lf 65425170161703) (lf 963870386285101110) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568621101206) (lf 1117010363385823290) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3178761) (lf 138003608223814) (lf 3178761) (lf 3178761))) (node (node (lf 8043492070650799079562) (lf 125351036977163) (lf 828755801064947750) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 900819985864507432) (lf 5033746499) (lf 5033746499)) (node (lf 6376087639) (lf 8486529204579442917448) (lf 6376087639) (lf 6376087639)) (node (lf 3359031) (lf 747687700647411720) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 136348502524010) (lf 12348883014) (lf 1351717)) (node (lf 57729259970569) (lf 819749697295401004) (lf 57729259970569) (lf 57729259970569)) (node (lf 135255904018598) (lf 16844980232) (lf 135255904018598) (lf 135255904018598)) (node (lf 3211615) (lf 6979977224) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 5534689831825006821388) (lf 155653)) (node (lf 11611185315) (lf 100066027552792) (lf 122058139566174) (lf 11611185315)) (node (lf 99135754527523827993837576) (lf 954857684640153644) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500755017) (lf 666609718516678668) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1400971) (lf 119856096296984) (lf 7453250299084138692628) (lf 1400971)) (node (lf 97318390243469) (lf 954873077803057176) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 1026920777310011446) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 1130494776941264932) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 126450682626059) (lf 1071939182069088278) (lf 12013723795)) (node (lf 101717107957927) (lf 10469507130) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 1035953265466703930) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326217) (lf 1130525565817438282) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 9329000512) (lf 792724798580326438) (lf 88521223397517)) (node (lf 15235326147) (lf 100062672109608) (lf 15235326147) (lf 15235326147)) (node (lf 12913148743045081579550) (lf 1117002666804592712) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522871) (lf 90164651393032) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204359) (lf 3342703) (lf 8781316788803793485836) (lf 1204359)) (node (lf 127005875298467) (lf 112155286634520) (lf 107759119499332) (lf 127005875298467)) (node (lf 113813212455107) (lf 7527172396562072010796) (lf 113813212455107) (lf 113813212455107)) (node (lf 1941613) (lf 1130488178797658132) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 94568470110252) (lf 972858890352525332) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 116555346771992) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 7896161326730020814902) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 137999849930790) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 94567328989228) (lf 747685506053357600) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 136349911810112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 981896874993221696) (lf 16711885013) (lf 16711885013)) (node (lf 3211543) (lf 855760899175186440) (lf 3211543) (lf 3211543))) (node (node (lf 2080595991) (lf 1026930672914726923) (lf 882796791127900198) (lf 2080595991)) (node (lf 117111747289283) (lf 125351036977192) (lf 117111747289283) (lf 117111747289283)) (node (lf 14899937440) (lf 1117004865827848268) (lf 14899937440) (lf 14899937440)) (node (lf 3178821) (lf 1071947978161569800) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 738667311682322444) (lf 2483134469)) (node (lf 57727649128457) (lf 1035922479140667416) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 8412670155297269645356) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960527) (lf 137998776188950) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695883) (lf 117658213859339) (lf 747680006213517334) (lf 1695883)) (node (lf 35737416572945) (lf 10469457960) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307415701) (lf 112155286831162) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708208312) (lf 1130507971886301232) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 963870385950048390) (lf 1116992772206690358) (lf 972865487422292000) (lf 963870385950048390)) (node (lf 4362575917) (lf 981901277469032532) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287405265141786) (lf 119853881704512) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277089) (lf 747680004065902600) (lf 3277089) (lf 3277089))) (node (node (lf 8191210140627843104918) (lf 981901276328181844) (lf 792726997603581994) (lf 8191210140627843104918)) (node (lf 8412670172895966150788) (lf 112157300195368) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 8486529214475047567450) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342667) (lf 12348686344) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 10470121496) (lf 7969903243938975268876) (lf 1368199)) (node (lf 1417261) (lf 116553870163992) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1116987273641803820) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 1130522264061280282) (lf 958515) (lf 958515))) (node (node (lf 3288604689) (lf 9328607272) (lf 7231979443291280621590) (lf 3288604689)) (node (lf 12416606357) (lf 954857689472204844) (lf 12416606357) (lf 12416606357)) (node (lf 103367511432038939215151126) (lf 981896874993221690) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014640521278) (lf 1130525565012131902) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10330573015638421438472) (lf 136347495383051) (lf 999900283352629284) (lf 10330573015638421438472)) (node (lf 105015575691422) (lf 136349911810154) (lf 105015575691422) (lf 105015575691422)) (node (lf 1810651) (lf 8043735289215570313288) (lf 1810651) (lf 1810651)) (node (lf 3260715) (lf 84667093172232) (lf 3260715) (lf 3260715))) (node (node (lf 6644097059) (lf 1117012563684425818) (lf 96764003139632) (lf 6644097059)) (node (lf 48933703852103) (lf 1117018059967332392) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273252903) (lf 137999044263944) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490135) (lf 111055641034760) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 6124985642184786214924) (lf 286731)) (node (lf 15369347237) (lf 112160655638552) (lf 882809987549134910) (lf 15369347237)) (node (lf 1646788) (lf 1035922479140782124) (lf 1646788) (lf 1646788)) (node (lf 66527500738601) (lf 1130491476795719692) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9887797105876965343236) (lf 126450682494987) (lf 101165002440724) (lf 9887797105876965343236)) (node (lf 1062946280693907620) (lf 1035937872303685656) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 7527172402059630149686) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 1130511269615927332) (lf 958565) (lf 958565))) (node (node (lf 7748434236364146507923) (lf 136348502523944) (lf 747682205236772890) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 117658213859386) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 1117019159478976570) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 16845176912) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682637) (lf 918844284206678088) (lf 882806693175001126) (lf 121506840682637)) (node (lf 1613893) (lf 112155286781992) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 954875278302806092) (lf 14967038159) (lf 14967038159)) (node (lf 3473723) (lf 1071946878649925640) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3252619) (lf 828744804203675660) (lf 1335435)) (node (lf 1035927981061849222) (lf 126450682626072) (lf 122052099571782) (lf 1035927981061849222)) (node (lf 927853687049044106) (lf 8412616112101741101100) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693645) (lf 137998641971220) (lf 7315693645) (lf 7315693645))) (node (node (lf 253963) (lf 10470121530) (lf 8191048005539336503318) (lf 253963)) (node (lf 11879702695) (lf 1035945568885194776) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076869) (lf 954863183674900534) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781943) (lf 137999850209318) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650343447) (lf 100064618299446) (lf 855785095008075808) (lf 30238650343447)) (node (lf 34638710399019) (lf 981894680399265864) (lf 34638710399019) (lf 34638710399019)) (node (lf 1794139) (lf 1117004865827602496) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 76971182751752) (lf 3326231) (lf 3326231))) (node (node (lf 6375596055) (lf 1035937874786959432) (lf 91264834388006) (lf 6375596055)) (node (lf 125907840344261) (lf 918844280247222312) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 9150548947436481200212) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 93463186325512) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 8191102043237306908684) (lf 10000375941)) (node (lf 58827831877675) (lf 100059853537304) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 8043744281021662281772) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503516619794991923246) (lf 137998776467478) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433759) (lf 126454307283046) (lf 828759098526138390) (lf 1433759)) (node (lf 11879702701) (lf 116558702215208) (lf 11879702701) (lf 11879702701)) (node (lf 972894631594852500) (lf 125351036977210) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 893021) (lf 1130525564072607792) (lf 893021) (lf 893021))) (node (node (lf 13745439023113) (lf 109960491499578) (lf 747687702794911780) (lf 13745439023113)) (node (lf 35738356244511) (lf 981902376980660310) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245001371) (lf 1117018059967332416) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 855766396733407240) (lf 3162407) (lf 3162407))) (node (node (lf 10625612834976808763408) (lf 1117009264881107028) (lf 101166479114282) (lf 10625612834976808763408)) (node (lf 56630687883331) (lf 1026937269984591912) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678076771388835266596) (lf 9150621013826612281444) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490125) (lf 882809985133166600) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40134926082057) (lf 94567328481304) (lf 7010438369321756573716) (lf 40134926082057)) (node (lf 59926672416811) (lf 126450682773528) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449747535) (lf 954863182198292534) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 1130493677161185312) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 109955994943499) (lf 855766399552307222) (lf 11879456909)) (node (lf 12349489300) (lf 94568469839916) (lf 12349489300) (lf 12349489300)) (node (lf 135804250415255) (lf 963886874261880890) (lf 135804250415255) (lf 135804250415255)) (node (lf 3252619) (lf 138001863278660) (lf 3252619) (lf 3252619))) (node (node (lf 10404224882845061103626) (lf 109960491499584) (lf 855774096133701668) (lf 10404224882845061103626)) (node (lf 1441187619047702560) (lf 918828887084204072) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1810645) (lf 9150539933640156676168) (lf 1810645) (lf 1810645)) (node (lf 3457325) (lf 738678302235164680) (lf 3457325) (lf 3457325))) (node (node (lf 15235063971) (lf 1117018059967332363) (lf 972881985465417790) (lf 15235063971)) (node (lf 48933166964745) (lf 819749694074175532) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214755541699262988326) (lf 138000118136840) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391835) (lf 6979895304) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3539303) (lf 7010429357724455305228) (lf 548899)) (node (lf 1368103) (lf 125354795368472) (lf 999903577860980798) (lf 1368103)) (node (lf 1663051) (lf 918828887084367916) (lf 1663051) (lf 1663051)) (node (lf 59930564976683) (lf 1130500272888872972) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 95118293082253) (lf 9329000472) (lf 7453367392674450538516) (lf 95118293082253)) (node (lf 1433647) (lf 963882476215304216) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 8412616117599299239990) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 1130525563267301412) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981044251920580612) (lf 94567328596012) (lf 8191210137324945391642) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 136349911810106) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691760790363645214744) (lf 963880277192015936) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211535) (lf 138004682096744) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489084556) (lf 954873081225707592) (lf 972878685722574886) (lf 990879889489084556)) (node (lf 55531042054213) (lf 126450682773544) (lf 55531042054213) (lf 55531042054213)) (node (lf 1004422578034032798) (lf 8412697194487219961932) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309887) (lf 855775192826560520) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 3449251) (lf 675616915288408076) (lf 1597603)) (node (lf 22542605918217) (lf 94561892663320) (lf 1071975465952804952) (lf 22542605918217)) (node (lf 1679437) (lf 7822338316140471222316) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 1130491477466808342) (lf 1941709) (lf 1941709))) (node (node (lf 81605370723245044590002182) (lf 109961632866376) (lf 720658408449245206) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 119853881704472) (lf 12819226795) (lf 12819226795)) (node (lf 102762974708232082422267924) (lf 8412697182392592056374) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13872496543863466164312) (lf 1130507971483648042) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84023517438318590189256710) (lf 918834388602028086) (lf 101165808025632) (lf 84023517438318590189256710)) (node (lf 34638576115739) (lf 1117002669220626504) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398212635) (lf 1035944469373550656) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162395) (lf 101165002031112) (lf 3162395) (lf 3162395))) (node (node (lf 12819112095) (lf 954875280517398604) (lf 8191264187117543702566) (lf 12819112095)) (node (lf 125908377247941) (lf 1026930672914726952) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 1026937270387376212) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 855780690384781320) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 765688909446594572) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 963870381587218456) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 8412697176895033917484) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960177) (lf 1130494776270176282) (lf 16040960177) (lf 16040960177))) (node (node (lf 1187857) (lf 10470121578) (lf 792716004769005590) (lf 1187857)) (node (lf 3959873587) (lf 126454307012648) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 918844280247222330) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056429) (lf 138002266783818) (lf 2056429) (lf 2056429))) (node (node (lf 48929945346057) (lf 119856096297018) (lf 8781397866791225835556) (lf 48929945346057)) (node (lf 4228341815) (lf 1026940572277702746) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 7822338331533634011208) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 82468740972552) (lf 3309863) (lf 3309863))) (node (node (lf 10805829789) (lf 1035945571099918422) (lf 8781505956480817807402) (lf 10805829789)) (node (lf 98531217821732469624815622) (lf 981902372551442472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 129757741859012) (lf 137998776573974) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342673) (lf 104460584468488) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760605869320014209030) (lf 9060220952) (lf 828750302298767380) (lf 79791760605869320014209030)) (node (lf 90673421238059478307651596) (lf 112155286831128) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6375989319) (lf 1035927976698921014) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 138001058627616) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 116557561364520) (lf 7969876227838769135638) (lf 1543675923)) (node (lf 1499191) (lf 900819991501799478) (lf 1499191) (lf 1499191)) (node (lf 999917878962176150) (lf 1117009263874179130) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3514795) (lf 138002265882694) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 117656804573248) (lf 972867686445547556) (lf 120407194837147)) (node (lf 1597507) (lf 1116987273641295912) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 9150548940839411433544) (lf 14832803997) (lf 14832803997)) (node (lf 3260721) (lf 855771894291628040) (lf 3260721) (lf 3260721))) (node (node (lf 12013887651) (lf 1117019159478976523) (lf 107764488208452) (lf 12013887651)) (node (lf 44535120437257) (lf 7822239236948668891180) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846502) (lf 138001863180296) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539291) (lf 111057654333448) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 666609716033650700) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 100059182333976) (lf 999906875724578884) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 1026915279751872556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164705535475754) (lf 137998105182220) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 6346382602072256233604) (lf 10469310475) (lf 972858889278636052) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 1117004865827602456) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 7822338321638029361206) (lf 14698602707) (lf 14698602707)) (node (lf 974935) (lf 1130500274633703462) (lf 974935) (lf 974935))) (node (node (lf 10537312389) (lf 918828891043889196) (lf 6494001599448057430048) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 117658213859392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384969) (lf 109958276907072) (lf 14564384969) (lf 14564384969)) (node (lf 3326223) (lf 738667307118723080) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 981894678989979720) (lf 855775193363628070) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 112155286831144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832836769) (lf 8486529206778466173004) (lf 14832836769) (lf 14832836769)) (node (lf 3440961) (lf 91264834125832) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 7453178237092054122508) (lf 1409359877)) (node (lf 57727112241161) (lf 954857684640038936) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 8486421102795223040044) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 1130500273559961622) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433745) (lf 112160655638539) (lf 738672809240461334) (lf 1433745)) (node (lf 16040583343) (lf 126450951569432) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530389) (lf 9150611981338590085174) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775325369) (lf 138000118448170) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 118209782145171) (lf 1026920779927552054) (lf 882793493264105504) (lf 118209782145171)) (node (lf 11584834534455804051482) (lf 1026932875696308300) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 50033349713947) (lf 117654858416192) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326235) (lf 81369229328392) (lf 3326235) (lf 3326235))) (node (node (lf 14966579355) (lf 112159515033676) (lf 972868785957175334) (lf 14966579355)) (node (lf 8412670172896167502018) (lf 954875276826345512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 981902373625217110) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 104465953177608) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 9059893259) (lf 101164465651724) (lf 188423)) (node (lf 783720904639398026) (lf 1116992771199516696) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062962225558880396) (lf 8486529189186280128556) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1949872) (lf 1130507970409906202) (lf 1949872) (lf 1949872))) (node (node (lf 5435957261) (lf 94567328481320) (lf 101165136740374) (lf 5435957261)) (node (lf 1466515) (lf 94568469446700) (lf 1466515) (lf 1466515)) (node (lf 65427317907527) (lf 1026930672914726970) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986733119) (lf 1130511271360757822) (lf 7986733119) (lf 7986733119))) (node (node (lf 48930482233353) (lf 126453166161978) (lf 7010555471708161441828) (lf 48930482233353)) (node (lf 105015575691422) (lf 125354795417700) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241869909) (lf 8486421118188385828936) (lf 6241869909) (lf 6241869909)) (node (lf 3457321) (lf 747682203089190920) (lf 3457321) (lf 3457321))) (node (node (lf 2617548835) (lf 1117010364392734806) (lf 972878686393663536) (lf 2617548835)) (node (lf 44535120453701) (lf 119853881704488) (lf 44535120453701) (lf 44535120453701)) (node (lf 129757741613220) (lf 138003608412254) (lf 129757741613220) (lf 129757741613220)) (node (lf 3490133) (lf 107757508788232) (lf 3490133) (lf 3490133)))) (node (node (node (lf 352267) (lf 112159514787864) (lf 747678906701889556) (lf 352267)) (node (lf 97318390292621) (lf 125351036977176) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 918834384642506806) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 137999447359520) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 119856096297000) (lf 1071939182068809750) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 981884784794615862) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108007568553951382) (lf 1026940568519524410) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211529) (lf 16845176902) (lf 3211529) (lf 3211529))) (node (node (lf 981871590655615114) (lf 125353654517824) (lf 7010528451209908797478) (lf 981871590655615114)) (node (lf 5570650179) (lf 918834384642424872) (lf 5570650179) (lf 5570650179)) (node (lf 6376087631) (lf 1026930673317609544) (lf 6376087631) (lf 6376087631)) (node (lf 3408183) (lf 765702099425329160) (lf 3408183) (lf 3408183))) (node (node (lf 55528088969251) (lf 136347495776267) (lf 130854232637510) (lf 55528088969251)) (node (lf 57730333810761) (lf 9150404810258172526636) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365720846502) (lf 138003205521416) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277151) (lf 999917870841004040) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 5682263784414951669772) (lf 286725)) (node (lf 125905692565667) (lf 10469457944) (lf 130854232637544) (lf 125905692565667)) (node (lf 99135754527527676485861384) (lf 963864884029112364) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500754985) (lf 1130484879725854732) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1663115) (lf 125353386082328) (lf 7969786154746709934100) (lf 1663115)) (node (lf 130304007577741) (lf 963880277192015896) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396576851988690042896) (lf 1035927976698970166) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 1130496975964553252) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 126453166161960) (lf 6272640667264605274138) (lf 14161207443)) (node (lf 101717107957911) (lf 109961632350266) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 125351439925306) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178765) (lf 138002266128458) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 136348502523968) (lf 7969786164642314584102) (lf 86322065875085)) (node (lf 14161633475) (lf 1116992771199516712) (lf 14161633475) (lf 14161633475)) (node (lf 14967070935) (lf 7896161338824648720460) (lf 14967070935) (lf 14967070935)) (node (lf 3359035) (lf 972867685371379720) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 3482023) (lf 5682272791614206427148) (lf 1335431)) (node (lf 127005875364007) (lf 116553870016536) (lf 972885278631592004) (lf 127005875364007)) (node (lf 120410416455883) (lf 7822320301741961707564) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742821) (lf 1130491477332590612) (lf 7315742821) (lf 7315742821))) (node (node (lf 139275) (lf 100066027552779) (lf 6125012669280108625942) (lf 139275)) (node (lf 7449468967) (lf 1117009263874179096) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 8043735279319965663286) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 1130514568285077542) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 1116987274648551468) (lf 7453250305681208459296) (lf 1237015)) (node (lf 9076653868811560468630) (lf 918844285615964232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026697) (lf 1026932871938015296) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227927) (lf 882782497342062600) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 1026930675532202056) (lf 882796791798988838) (lf 4228112411)) (node (lf 125907840311491) (lf 126450682822696) (lf 125907840311491) (lf 125907840311491)) (node (lf 14765719712) (lf 8043744303011894837332) (lf 14765719712) (lf 14765719712)) (node (lf 3195205) (lf 792726996127137800) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 828753600296828940) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 94565113888792) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 51132727140365) (lf 8486457131592242069548) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449960495) (lf 1130514567211335702) (lf 7449960495) (lf 7449960495))) (node (node (lf 1302663) (lf 119857237147659) (lf 747680006884605974) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 10469507112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330671253) (lf 116553870213178) (lf 121510330671253) (lf 121510330671253)) (node (lf 16711876792) (lf 138000521019440) (lf 16711876792) (lf 16711876792))) (node (node (lf 963870386419851398) (lf 1116992772475125814) (lf 6494001601647080685604) (lf 963870386419851398)) (node (lf 1564735) (lf 1026937273742819412) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 1117012562409111616) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178789) (lf 765694402843820040) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 1026937272333533268) (lf 7453277332776530870314) (lf 1318945)) (node (lf 8412670172896167501956) (lf 1117004865827602472) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076773038304280644) (lf 9150612001129799385178) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375437) (lf 118759604551688) (lf 3375437) (lf 3375437)))) (node (node (node (lf 40133852209157) (lf 9060024344) (lf 6124994653782087483412) (lf 40133852209157)) (node (lf 26941055131685) (lf 117653516009496) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 100059853570102) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 1130525562596212762) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 9328656424) (lf 855766397270605846) (lf 5436088337)) (node (lf 12013838485) (lf 963864888726962220) (lf 12013838485) (lf 12013838485)) (node (lf 122610110882003) (lf 1026932871938015290) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162371) (lf 138001460822078) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 136348770959418) (lf 101166076461092) (lf 1269787)) (node (lf 105015575691422) (lf 819749693805658152) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832853205) (lf 8412670170690432434248) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 909811792090447880) (lf 3309867) (lf 3309867))) (node (node (lf 11208532131) (lf 1035953265466703883) (lf 882809992917844030) (lf 11208532131)) (node (lf 57729796874311) (lf 126450951569448) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 137999446966280) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178841) (lf 5369282568) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548875) (lf 3539301) (lf 6272559594774731063308) (lf 548875)) (node (lf 125905692565637) (lf 116558702215192) (lf 972881979022819390) (lf 125905692565637)) (node (lf 14497161412) (lf 94565114003500) (lf 14497161412) (lf 14497161412)) (node (lf 57731139051561) (lf 1130493675819008012) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 81000834017446539126980612) (lf 126453166161944) (lf 972878684514615316) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 109958276907032) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 7822320307239519846454) (lf 5839167571) (lf 5839167571)) (node (lf 958549) (lf 137999715713060) (lf 958549) (lf 958549))) (node (node (lf 1220629) (lf 136347495235595) (lf 7453232287984164061210) (lf 1220629)) (node (lf 135802102669479) (lf 119857237147706) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 136347495776314) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293453) (lf 138004682096720) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 918844280247222283) (lf 101166210400294) (lf 121506572181645)) (node (lf 55530505150531) (lf 116553870164008) (lf 55530505150531) (lf 55530505150531)) (node (lf 14967038111) (lf 9150539935839179931724) (lf 14967038111) (lf 14967038111)) (node (lf 3522875) (lf 765703198936973320) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3375481) (lf 7231799293808627335180) (lf 1597579)) (node (lf 1035927981531652230) (lf 7113867288) (lf 6979977286) (lf 1035927981531652230)) (node (lf 981897982156300426) (lf 8486403088396713525292) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315693613) (lf 1130514567077117972) (lf 7315693613) (lf 7315693613))) (node (node (lf 647179) (lf 10470088768) (lf 6125039690877872898070) (lf 647179)) (node (lf 12819243183) (lf 117654858416152) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 9150539923744552026166) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 1130534359494672422) (lf 16577650871) (lf 16577650871))) (node (node (lf 47830836387863) (lf 100064886734902) (lf 882806692772347936) (lf 47830836387863)) (node (lf 34638710399003) (lf 1026930676673052744) (lf 34638710399003) (lf 34638710399003)) (node (lf 52233044189259) (lf 963886874261880896) (lf 52233044189259) (lf 52233044189259)) (node (lf 3408153) (lf 675621309442588680) (lf 3408153) (lf 3408153))) (node (node (lf 6375858207) (lf 1117002667811340360) (lf 972868784883286054) (lf 6375858207)) (node (lf 125908377215173) (lf 954873077803057192) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778806307) (lf 8412697198885266473044) (lf 6778806307) (lf 6778806307)) (node (lf 3227975) (lf 909820588183601160) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 6494019602851450667020) (lf 11074117765)) (node (lf 58827831894059) (lf 900819985864507416) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 8412679162496524402732) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 1130534358420930582) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 126454307012619) (lf 7010555464011580047382) (lf 1695903)) (node (lf 11879686289) (lf 117658213859368) (lf 11879686289) (lf 11879686289)) (node (lf 990909030104334484) (lf 126450682822714) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 892989) (lf 1130534360165761072) (lf 892989) (lf 892989))) (node (node (lf 48929945346069) (lf 112159514787898) (lf 7969741127546529169444) (lf 48929945346069)) (node (lf 4362592315) (lf 1026938373254447190) (lf 4362592315) (lf 4362592315)) (node (lf 120410684874907) (lf 126450951569472) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 882787994900283400) (lf 3211559) (lf 3211559))) (node (node (lf 1297054836638023696) (lf 1117009265149542484) (lf 7231979454286396899370) (lf 1297054836638023696)) (node (lf 56630687948871) (lf 1035944469373550632) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304034852) (lf 1117018059967381604) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178833) (lf 104458302767112) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79790579942186610048679940) (lf 100064618266648) (lf 675621312663830548) (lf 79790579942186610048679940)) (node (lf 24741897609229) (lf 7114014744) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 963870381587251254) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 1130494776672829472) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 109960491499560) (lf 882787995034877974) (lf 11879587985)) (node (lf 101167016476820) (lf 1116987276057837612) (lf 101167016476820) (lf 101167016476820)) (node (lf 122609976631447) (lf 981901273039798330) (lf 122609976631447) (lf 122609976631447)) (node (lf 3318163) (lf 1130522266879852612) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033136959498) (lf 112159246352448) (lf 882795691616272420) (lf 10404368998033136959498)) (node (lf 11806208975238779502624) (lf 981879282806915112) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1810637) (lf 8412679177889687191624) (lf 1810637) (lf 1810637)) (node (lf 3522861) (lf 747685501624123400) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 1117018061242564708) (lf 999903583229689918) (lf 11476983971)) (node (lf 57729259986953) (lf 819749694476828716) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526567) (lf 138000520839176) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 130849266253832) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 7231790286609372577804) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 10469851160) (lf 1071961172301643838) (lf 56628540153895)) (node (lf 58829979623499) (lf 954857684640202796) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 1130507969470382092) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 136348502523928) (lf 882786896194338836) (lf 112711552868493)) (node (lf 3288719403) (lf 981896874993221656) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 8486403093894271664182) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 137999715991588) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 900814492534374444) (lf 972862188887408666) (lf 10537312403)) (node (lf 105015642742935) (lf 109961632350272) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 981894675969933376) (lf 14564384981) (lf 14564384981)) (node (lf 3244303) (lf 666609712007053320) (lf 3244303) (lf 3244303))) (node (node (lf 990878240020267148) (lf 954873077803057163) (lf 999900283486847014) (lf 990878240020267148)) (node (lf 55531042086981) (lf 7114014760) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967087321) (lf 8486484170782192386124) (lf 14967087321) (lf 14967087321)) (node (lf 3350935) (lf 882796790993436680) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 675616916899020812) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 94562295316504) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921925) (lf 7896125292435443646508) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941677) (lf 1130493676490096662) (lf 1941677) (lf 1941677))) (node (node (lf 1187979) (lf 109961632350219) (lf 720658410730946582) (lf 1187979)) (node (lf 16040452267) (lf 1117012562409111576) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726246480931749908) (lf 981884781439172662) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583272) (lf 1130511270018580522) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 84023517546408279848181766) (lf 954863185621057590) (lf 7231979448788838760480) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 954875281658249292) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 116555346772032) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195163) (lf 855765297221763080) (lf 3195163) (lf 3195163))) (node (node (lf 14966595743) (lf 981896878281670732) (lf 8781559997477323096102) (lf 14966595743)) (node (lf 117111747289221) (lf 1035937872303685672) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 9150611997831264501844) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 96761721257992) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 7010555458514021908492) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 981884780365135896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 8486484153190006341676) (lf 130305886822541) (lf 130305886822541)) (node (lf 1949932) (lf 1130496975293464602) (lf 1949932) (lf 1949932))) (node (node (lf 1140957193) (lf 136349911810055) (lf 855785094336987158) (lf 1140957193)) (node (lf 11289668611578869858322) (lf 10469851176) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 52232775720983) (lf 954873077803057210) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056413) (lf 16845832272) (lf 2056413) (lf 2056413))) (node (node (lf 18143619751945) (lf 125351036928011) (lf 7010528450110397169700) (lf 18143619751945)) (node (lf 4228341807) (lf 119857237278810) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 7896125307828606435400) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326247) (lf 972859988789870600) (lf 3326247) (lf 3326247))) (node (node (lf 10805813393) (lf 1035945568885194763) (lf 972870984980430890) (lf 10805813393)) (node (lf 98531217821735768226848774) (lf 1026938369496236072) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129757741858980) (lf 137999045009434) (lf 129757741858980) (lf 129757741858980)) (node (lf 3391829) (lf 1071961172301299720) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138699) (lf 9328656408) (lf 720657311219318804) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 116553870213144) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449731143) (lf 100062672142390) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 1130507970812559392) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 117656804573224) (lf 82468741365782) (lf 1812111379)) (node (lf 34638307680295) (lf 918834390011314230) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571222) (lf 981902372551442490) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 16844980294) (lf 3547567) (lf 3547567))) (node (node (lf 120407060603027) (lf 119856096297024) (lf 1071946878650482724) (lf 120407060603027)) (node (lf 4765294659) (lf 100059450884136) (lf 4765294659) (lf 4765294659)) (node (lf 14832738461) (lf 981894677043822664) (lf 14832738461) (lf 14832738461)) (node (lf 3309873) (lf 87965628104712) (lf 3309873) (lf 3309873))) (node (node (lf 15235113123) (lf 1117019160754192486) (lf 972885284000301124) (lf 15235113123)) (node (lf 57730333745221) (lf 8043600165833586163756) (lf 57730333745221) (lf 57730333745221)) (node (lf 130857387704486) (lf 16844898312) (lf 130857387704486) (lf 130857387704486)) (node (lf 3195229) (lf 118753162035208) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1335429) (lf 3506539) (lf 7969660049559096819724) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 3892641816) (lf 107759119417412) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 1035922479140831276) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164705535279146) (lf 1130525561656688652) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 7526974222789667537028) (lf 10470121512) (lf 81370840350740) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 963886874261880856) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 8043699250522946633782) (lf 14430134467) (lf 14430134467)) (node (lf 974903) (lf 138001058676774) (lf 974903) (lf 974903))) (node (node (lf 117108525670533) (lf 918828891312324652) (lf 828753601639006240) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 119857237147712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885015) (lf 1117002666804314176) (lf 16711885015) (lf 16711885015)) (node (lf 3178773) (lf 747674506507681800) (lf 3178773) (lf 3178773))) (node (node (lf 2214846487) (lf 981894679258415176) (lf 7453340380972290916390) (lf 2214846487)) (node (lf 112713432342723) (lf 116553870213160) (lf 112713432342723) (lf 112713432342723)) (node (lf 14899970264) (lf 1026932872340865100) (lf 14899970264) (lf 14899970264)) (node (lf 3506497) (lf 972868784883023880) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 7969687071156861091852) (lf 2483101701)) (node (lf 26940786647049) (lf 963864884028997656) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132458688525) (lf 918828889097732140) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 138001058545686) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 112160656154700) (lf 6272640665065582018582) (lf 1695889)) (node (lf 1450033) (lf 136347495776280) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 1035927976967716918) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712122584) (lf 1130525563669954602) (lf 16712122584) (lf 16712122584))) (node (node (lf 118209782210711) (lf 1035927976698888203) (lf 87966299504672) (lf 118209782210711)) (node (lf 11584834534455803985946) (lf 112160655884364) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765570287955625001034) (lf 1117010363385823296) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178785) (lf 972858889278226440) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 1117004866834595916) (lf 999890383721447462) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 981896874993221672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1035953273856082082) (lf 1026938369899003990) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244363) (lf 107764488110088) (lf 3244363) (lf 3244363)))) (node (node (node (lf 319495) (lf 9060024331) (lf 101164465848332) (lf 319495)) (node (lf 95669055742090) (lf 4295442456) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062970472097464460) (lf 1026915280154820652) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1933488) (lf 137999044624410) (lf 1933488) (lf 1933488))) (node (node (lf 2214731785) (lf 100064618266664) (lf 972878684648833046) (lf 2214731785)) (node (lf 12282388643) (lf 94568469495852) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1035937872303685690) (lf 52232641372183) (lf 52232641372183)) (node (lf 7449862207) (lf 138001460543550) (lf 7449862207) (lf 7449862207))) (node (node (lf 10330573015638421454868) (lf 7114014731) (lf 792723699068698660) (lf 10330573015638421454868)) (node (lf 12819284142) (lf 1117018062383415396) (lf 12819284142) (lf 12819284142)) (node (lf 6241869901) (lf 918844282260521032) (lf 6241869901) (lf 6241869901)) (node (lf 3522857) (lf 765696601867108360) (lf 3522857) (lf 3522857))) (node (node (lf 2885984291) (lf 1117010364661170262) (lf 101166881767472) (lf 2885984291)) (node (lf 48933166964805) (lf 1117012562409111592) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 137998104625160) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 972885277557686280) (lf 3539285) (lf 3539285)))) (node (node (node (lf 614411) (lf 116557292929048) (lf 7969741118750436147220) (lf 614411)) (node (lf 130304007577771) (lf 7114063896) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 954863182198341686) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 1130525562998865952) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 125353386082344) (lf 909809593470238742) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1026920781068402742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777753) (lf 1035947767908483130) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 138004682096710) (lf 3227913) (lf 3227913))) (node (node (lf 981870491076804746) (lf 126450682822667) (lf 7453250308979743342630) (lf 981870491076804746)) (node (lf 6644392003) (lf 954863182198259752) (lf 6644392003) (lf 6644392003)) (node (lf 6376087583) (lf 9150611991234194735176) (lf 6376087583) (lf 6376087583)) (node (lf 3424567) (lf 792723697592205320) (lf 3424567) (lf 3424567))) (node (node (lf 55528357437477) (lf 136348770959466) (lf 111063023288394) (lf 55528357437477)) (node (lf 48933703852041) (lf 94562295431212) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755045) (lf 138003608223752) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 118754235842568) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 5903624713299868942348) (lf 548869)) (node (lf 15369281699) (lf 10469507096) (lf 882809985267433534) (lf 15369281699)) (node (lf 14497161412) (lf 981879282807029804) (lf 14497161412) (lf 14497161412)) (node (lf 57731273269289) (lf 1130485979237498892) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1155085) (lf 125353654517784) (lf 792714905257377812) (lf 1155085)) (node (lf 130303739076749) (lf 981894675969933336) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010252492816) (lf 100062672191542) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1126035161941164210) (lf 1130500274499485732) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013756563) (lf 9060565032) (lf 828753601236353050) (lf 12013756563)) (node (lf 105015777091751) (lf 112160655638586) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106505241) (lf 1117018059967332410) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195149) (lf 1130534361910591562) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 136347495432203) (lf 792724800862027814) (lf 88521223348365)) (node (lf 15235375299) (lf 4295442472) (lf 15235375299) (lf 15235375299)) (node (lf 14967070927) (lf 8412670172889455689804) (lf 14967070927) (lf 14967070927)) (node (lf 3391803) (lf 999889283538255880) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3359091) (lf 6051207673089068548108) (lf 1597575)) (node (lf 819750800901554310) (lf 117653515862040) (lf 1071967769371164742) (lf 819750800901554310)) (node (lf 120410282221763) (lf 7896107278036934131756) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742797) (lf 1130496974890811412) (lf 7315742797) (lf 7315742797))) (node (node (lf 253969) (lf 100066028249142) (lf 7010456384819777716246) (lf 253969)) (node (lf 7449600047) (lf 981902372551442456) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369477) (lf 8412670160794827784246) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130743) (lf 137999850012710) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238247673875) (lf 1116987273641295883) (lf 7010555469509138186272) (lf 30238247673875)) (node (lf 16711622839) (lf 954873082634993736) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 1035940071326974016) (lf 16711885001) (lf 16711885001)) (node (lf 3277079) (lf 76970511663112) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 1035937874518523976) (lf 882796793409601574) (lf 6375596059)) (node (lf 125908377182403) (lf 7114063912) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 8412679184486756958292) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 855777391849848840) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 747674508655378444) (lf 4630683653)) (node (lf 10920940892388331913224) (lf 1116987273641295896) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 51132458639373) (lf 954857686116761644) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927759) (lf 137998776270870) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433735) (lf 119857237549146) (lf 7969741119849947774998) (lf 1433735)) (node (lf 11215841098488869093392) (lf 109961632350248) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 990910679573217476) (lf 117653516058682) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056411) (lf 1130514568956166192) (lf 2056411) (lf 2056411))) (node (node (lf 7896026205551422750854) (lf 9328656442) (lf 828753601907441700) (lf 7896026205551422750854)) (node (lf 35738356244535) (lf 116558702395476) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 1035953265466703936) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 792716001010696200) (lf 3195173) (lf 3195173))) (node (node (lf 35736342749209) (lf 1026937272601968724) (lf 792726999885283370) (lf 35736342749209)) (node (lf 56629748359235) (lf 963886874261880872) (lf 56629748359235) (lf 56629748359235)) (node (lf 107598678076773038304280612) (lf 1117012562409242714) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391821) (lf 122058139484168) (lf 3391821) (lf 3391821)))) (node (node (node (lf 22541666230281) (lf 2684551179) (lf 6493929535256949604372) (lf 22541666230281)) (node (lf 33538393350187) (lf 119852807700504) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465223) (lf 900819985864540214) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 137999044902938) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 109955994943495) (lf 7969849206241004863510) (lf 5436219409)) (node (lf 12416491669) (lf 981879287236476972) (lf 12416491669) (lf 12416491669)) (node (lf 119311441748119) (lf 112157300195386) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 1130534361105285182) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 109960223064128) (lf 7231979450987862016036) (lf 50031738740763)) (node (lf 35738356162593) (lf 94561892663336) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853197) (lf 8486457146985404858440) (lf 14832853197) (lf 14832853197)) (node (lf 3375405) (lf 84667764260872) (lf 3375405) (lf 3375405))) (node (node (lf 11476967587) (lf 1035953267949748324) (lf 104465953243198) (lf 11476967587)) (node (lf 44535120453641) (lf 1117019159478976552) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798918) (lf 137999715434504) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227993) (lf 118753161953288) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 6493920523659648335884) (lf 286739)) (node (lf 15369281669) (lf 117658213859352) (lf 104460584534078) (lf 15369281669)) (node (lf 1769673) (lf 1116987273641410604) (lf 1769673) (lf 1769673)) (node (lf 66527500509225) (lf 1130494775330652172) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9887797121270329483274) (lf 7113736199) (lf 7231979442191768993812) (lf 9887797121270329483274)) (node (lf 1062944631225090188) (lf 1117002666804314136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 7896107283534492270646) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 1130514568150859812) (lf 2023543) (lf 2023543))) (node (node (lf 46730922074117) (lf 136348770959400) (lf 8191102050933888303130) (lf 46730922074117)) (node (lf 135802102669463) (lf 125354795368506) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865689) (lf 918844280247222336) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326221) (lf 138003608305758) (lf 3326221) (lf 3326221))) (node (node (lf 720662262378037388) (lf 918844284475113544) (lf 909828290939273254) (lf 720662262378037388)) (node (lf 46734412161093) (lf 119852807700520) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245099727) (lf 8412679180088710447180) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244351) (lf 792724797103849480) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335443) (lf 3408249) (lf 675616914617319436) (lf 1335443)) (node (lf 8486322024707295297670) (lf 136347495235608) (lf 118754235842630) (lf 8486322024707295297670)) (node (lf 981896882577490058) (lf 900814490588217388) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315497005) (lf 137998642053140) (lf 7315497005) (lf 7315497005))) (node (node (lf 385055) (lf 10469507083) (lf 828750302432985110) (lf 385055)) (node (lf 16040468655) (lf 1117010363385823256) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632900) (lf 963870382929657910) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 1130500274902138922) (lf 2039929) (lf 2039929))) (node (node (lf 47832447000599) (lf 100064886784054) (lf 972878685319921696) (lf 47832447000599)) (node (lf 33539064422427) (lf 1035937875927810120) (lf 33539064422427) (lf 33539064422427)) (node (lf 52233044189211) (lf 981901273039798336) (lf 52233044189211) (lf 52233044189211)) (node (lf 3490073) (lf 747678904554258440) (lf 3490073) (lf 3490073))) (node (node (lf 10805829787) (lf 1117002668079775816) (lf 999890383050162214) (lf 10805829787)) (node (lf 117111478853765) (lf 963880277192015912) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 8486484175180238897236) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 999892582073188360) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 7010528436916257636364) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 918834384642424856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 963864885371519020) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 1130491477735243802) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 126454307315814) (lf 792716002487304214) (lf 1695919)) (node (lf 97318457409680) (lf 119857237147688) (lf 97318457409680) (lf 97318457409680)) (node (lf 990910679573102740) (lf 7114063930) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 761917) (lf 138001461477438) (lf 761917) (lf 761917))) (node (node (lf 18143619768329) (lf 116557561364538) (lf 8191102056431446442020) (lf 18143619768329)) (node (lf 4362592311) (lf 117658214023254) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956933029675210) (lf 1117019159478976576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227943) (lf 82468069883912) (lf 3227943) (lf 3227943))) (node (node (lf 1297071879269629968) (lf 981902375571374166) (lf 855777393057972266) (lf 1297071879269629968)) (node (lf 98530627489893313900199942) (lf 116555346772008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909316706469) (lf 1117019159479009382) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211601) (lf 909831583300042760) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760533807327459983364) (lf 9060171800) (lf 675621314945531924) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 136347495383064) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 981884780365168694) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 1130496975696117792) (lf 679987) (lf 679987))) (node (node (lf 96767761850508) (lf 112159246352424) (lf 7453367393773962166294) (lf 96767761850508)) (node (lf 11946721428) (lf 100066027585590) (lf 11946721428) (lf 11946721428)) (node (lf 135804653068439) (lf 1026937269984591930) (lf 135804653068439) (lf 135804653068439)) (node (lf 3350935) (lf 1130525565414785092) (lf 3350935) (lf 3350935))) (node (node (lf 10404369013426501148682) (lf 116557292929088) (lf 882795692287361060) (lf 10404369013426501148682)) (node (lf 1441187619047604256) (lf 1026915279751708712) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1810589) (lf 8486466154184659615816) (lf 1810589) (lf 1810589)) (node (lf 3178801) (lf 792721498568917000) (lf 3178801) (lf 3178801))) (node (node (lf 12013854883) (lf 126450951569419) (lf 104465953521726) (lf 12013854883)) (node (lf 48933703852101) (lf 7379517379178834346028) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941351) (lf 16845832200) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473755) (lf 111056043720712) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 666609715362562060) (lf 1106053)) (node (lf 56628003266595) (lf 136349911810072) (lf 107757508804676) (lf 56628003266595)) (node (lf 58829979639883) (lf 963864884029161516) (lf 58829979639883) (lf 58829979639883)) (node (lf 58830516477995) (lf 137998105100300) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112710479093893) (lf 136348770959384) (lf 7969876226739257507860) (lf 112710479093893)) (node (lf 3288719399) (lf 1026932871938015256) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 900819988146356278) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 1130534359360454692) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 900814488306286603) (lf 6125057710773940551712) (lf 117108525670547)) (node (lf 135802505322647) (lf 112160655638592) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441764553) (lf 1026930672914726976) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260687) (lf 675616911396012040) (lf 3260687) (lf 3260687))) (node (node (lf 990879889489035404) (lf 963880280480464968) (lf 101166210678822) (lf 990879889489035404)) (node (lf 55530505150469) (lf 136347495383080) (lf 55530505150469) (lf 55530505150469)) (node (lf 14967087265) (lf 981896876067078220) (lf 14967087265) (lf 14967087265)) (node (lf 3375425) (lf 91264163037192) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3506553) (lf 6125012663782550487052) (lf 1089541)) (node (lf 26940786663433) (lf 900814488306286616) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 8043699245025388494892) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 1130494776001740822) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 109961632899144) (lf 6125057705276382412822) (lf 1187975)) (node (lf 12819226791) (lf 125351439925272) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400518164) (lf 9150566945342316298294) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 138000118366250) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84023517546408279781031942) (lf 963870384875814966) (lf 855771897110446112) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 963882480913006668) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 1117009263874179136) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 882786895388639240) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 1026932874287022156) (lf 999890383050244134) (lf 10671579287)) (node (lf 125907840311429) (lf 109958276907048) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 1117009263874359380) (lf 15369789603) (lf 15369789603)) (node (lf 3490121) (lf 972874282441244680) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1105927) (lf 3506559) (lf 7453277316283856453644) (lf 1105927)) (node (lf 96218878664867) (lf 1026920777309929496) (lf 96218878664867) (lf 96218878664867)) (node (lf 1062970472097464516) (lf 981879283881033772) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15973843120) (lf 1130500273828397082) (lf 15973843120) (lf 15973843120))) (node (node (lf 2214731789) (lf 136349911810059) (lf 882806692101259286) (lf 2214731789)) (node (lf 1499315) (lf 136349911810088) (lf 1499315) (lf 1499315)) (node (lf 48934106488855) (lf 963880277192015930) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 138003608961118) (lf 1941725) (lf 1941725))) (node (node (lf 48930482233365) (lf 125353654517818) (lf 765702103586127908) (lf 48930482233365)) (node (lf 4228309039) (lf 1117012564825276506) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956382669815962) (lf 8043699260418551283784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375401) (lf 999881586956746760) (lf 3375401) (lf 3375401))) (node (node (lf 88521290514576) (lf 1035945571368353878) (lf 855785096081817648) (lf 88521290514576)) (node (lf 98531217821735768159698950) (lf 1117010363385823272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909249589412) (lf 138001460928574) (lf 125909249589412) (lf 125909249589412)) (node (lf 3424597) (lf 107756837699592) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106507) (lf 109960223064088) (lf 6494001592850987663380) (lf 106507)) (node (lf 90673421238059478307602444) (lf 117653516058648) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449862223) (lf 1116992771199549494) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 137999447277600) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 117657073008680) (lf 999881586957139990) (lf 1812127763)) (node (lf 34638307581975) (lf 954863187030343734) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068054) (lf 1026938369496236090) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3383707) (lf 138003205521478) (lf 3383707) (lf 3383707))) (node (node (lf 711654513434574986) (lf 125353386082368) (lf 6494019617145101828134) (lf 711654513434574986)) (node (lf 5033730115) (lf 100059853537320) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 9150566955237920948296) (lf 1826911) (lf 1826911)) (node (lf 3195187) (lf 87967909806088) (lf 3195187) (lf 3195187))) (node (node (lf 8338730055520019054755) (lf 136347495776263) (lf 12348686406) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 8412535047308448284716) (lf 48933166948361) (lf 48933166948361)) (node (lf 135255434215590) (lf 138002265882632) (lf 135255434215590) (lf 135255434215590)) (node (lf 3162463) (lf 122052099571720) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 8191020978444014092300) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 4295295000) (lf 972885277557784644) (lf 88859811120685952419553286)) (node (lf 99740291233317385855918090) (lf 94565114052652) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355929156955920744490) (lf 1130534357749841932) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 7527046280383705464964) (lf 94568469331975) (lf 909808493958610964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 981901273039798296) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 8412634131997808754742) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 1130507971215212582) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295474325) (lf 981879282806915079) (lf 747685503771656224) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 125354795368512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043081) (lf 954875276826345536) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195157) (lf 765688905285599240) (lf 3195157) (lf 3195157))) (node (node (lf 4228128799) (lf 1026930672914726919) (lf 8191210143922015158310) (lf 4228128799)) (node (lf 117111478853827) (lf 117653516058664) (lf 117111478853827) (lf 117111478853827)) (node (lf 122060556402848) (lf 9150611993433217990732) (lf 122060556402848) (lf 122060556402848)) (node (lf 3522881) (lf 999890383049900040) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 7453205258689818394636) (lf 4630585349)) (node (lf 57727649128485) (lf 981879282806915096) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710733) (lf 9150503889449974857772) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960551) (lf 1130507970141470742) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302667) (lf 116558702215179) (lf 828753600967917590) (lf 1302667)) (node (lf 35737416622121) (lf 94568469332008) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510599237829) (lf 1116992771199942710) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712122552) (lf 138000118644778) (lf 16712122552) (lf 16712122552))) (node (node (lf 819742003734659206) (lf 1035927979182309430) (lf 87967910117408) (lf 819742003734659206)) (node (lf 4362575931) (lf 1117004868243882060) (lf 4362575931) (lf 4362575931)) (node (lf 12765570287955625000986) (lf 1026940568519524416) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211553) (lf 81370839941128) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 1117004867103031372) (lf 1071947978162110502) (lf 14966579351)) (node (lf 8412634141899923931268) (lf 1026932871938015272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 9150611998930776129622) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 12348604424) (lf 3260747) (lf 3260747)))) (node (node (node (lf 581639) (lf 136348770959367) (lf 7231979437793722482700) (lf 581639)) (node (lf 94569476931722) (lf 109955995090968) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854107422429315212) (lf 9150611975841031946284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 1130514567479771162) (lf 958563) (lf 958563))) (node (node (lf 3288473609) (lf 100059182333963) (lf 999900282413105174) (lf 3288473609)) (node (lf 12282388627) (lf 900814493943660588) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 109958276907066) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640652382) (lf 1130514569895690302) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10330573011789929414664) (lf 9329000506) (lf 7969786163542802956324) (lf 10330573011789929414664)) (node (lf 12819284126) (lf 126454307045478) (lf 12819284126) (lf 12819284126)) (node (lf 6241820749) (lf 9150503904843137646664) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 855768595756695560) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 1026940571136852058) (lf 855780693203468336) (lf 2886000675)) (node (lf 57729259987013) (lf 1035953265466703912) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616135) (lf 137998641561608) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359063) (lf 999906875724562440) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155211) (lf 117656804573208) (lf 8191102047635353419796) (lf 1155211)) (node (lf 95119232770189) (lf 136347495432216) (lf 95119232770189) (lf 95119232770189)) (node (lf 130856783569098) (lf 963870381587300406) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056371) (lf 137999447556128) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 125353654517800) (lf 82470352060438) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 100066027978806) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603593) (lf 119853881704506) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260681) (lf 138002265931850) (lf 3260681) (lf 3260681))) (node (node (lf 981871590588432522) (lf 126453166161984) (lf 8191120071929467584550) (lf 981871590588432522)) (node (lf 13624713411) (lf 981884780365135912) (lf 13624713411) (lf 13624713411)) (node (lf 6376054863) (lf 1035937872572366920) (lf 6376054863) (lf 6376054863)) (node (lf 3473719) (lf 101166075904008) (lf 3473719) (lf 3473719))) (node (node (lf 10773096719422698307588) (lf 10469310488) (lf 12348883024) (lf 10773096719422698307588)) (node (lf 57729796874249) (lf 900814488306401324) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 16845176840) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342687) (lf 122052770775048) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p37562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19a40a686b727b14f969e89357035e0d8415d835ea6af2e545d3834d27a24d5c72d53e3906620c29f0c71901654f4e9e88b9527a64f749abd323262e0aec9ab53dd9cb64bbc71f5333a6464cca9e8cb9527a24f4e1a68ba6a7a34f449e98e4f25de4e947198e25145a052c6f253d3945a4f4c9e8890727ba4f840aa835d061237829f0d3df037a4bbc184813f01f2388a9efce31274a38829eece3d25de39629edc7e31002215a9ecc32717d14f5e42187d4a7a74f4c9e853d585d64e9472c53d3945a053c0a48de3274a377a9e8ce5b1cea4bbc71f8a2d279f053c6f853cd88623b7a9e2c2611d654efe9e293bea79730341a68c1ea7934f1466753c780ba4bc410c93651ca94f161a9834d190d4f0e19f93b327830da495cd2b90f094efe1a78c74a77b020412f825d005e032c96b53bb835e4ce29dcc5fd24a94bbe0db92eea76b020436393b4a76f020436380390076385471493b581f606140be53b385a60d4c19d52e581d24b929d8c02f0036084417753af891e4962930d2611bc54eb614a82971d314eae1bc8014a75306f49d3c30906c94e9607d9312a74715dc2d053a1857a4e7e369865ca5f301840de92f8a73b0b9c6ef5383a70638c40cd8e328c8f017438b87510166191c110539b84a202cc992875ea73320ac3a7539781be03646ee5395846208dc6f353938e824e4641586fca703017411b9380a71f1cf40e7538d88ea3a8a9c5c05b01664d4c09b538981ce02ca9c3c84f0f094e1607180df1bc94e0e0ce81a31c9d4e0601d806ca6ff3a942f28ef2a6fb20f438352eba5d60b1a92cc6710da24964413537b909a1b8a9bcc689258a2136368925910994c062e386712602200a9bbc04d01354dd641e875ea6a34d443a7536380ba4d8a9b9c71110761c129a6c04f013d1bbe3d986ed81661bbc38d46e78e961d4c37386ed0df21ec49a653718e2a02ca375c0b30e221c5437386eb0df21eb49a6d34d00e14dbe05983d10e2a4db641587aca6d709fc12e536980ba017c751536788f2164a9b2c1d904c14d8e0ef821aa6c319fc339832106b94d7e1bc84dd07ad4d760178260a6b711d476252ef81024bba9acc06d000604c29abc6d30cb14d3e9a780b2a6ab20ac39253538e4a4d464158714a69f1c5c94081308eeb1bb43ba534d800e0f429a5c07900f63952972c07f030e4b929a4c83b0e414d1e02d9314a68b016c01e80dd029e4d0e03692e981664ba437c5341856e018c18382268e73207c39c4e8b9d16379c1f08e8ca67f07b4130533d860e0d72983d3070e954cee0d18130a673060c98e533790761d2a99ac83d0e694cce369828d0522020c159933183ce0982997c83b0f514cb6233805f034e4cae059871126531b9c3e68482a64f1cd4992c83d0e254c8e0d99321855a0d8298fd2e90e794c76363931b810205ea98cc0b9059d4c5e0d98360a62b02cc38886e70e7a0732989c1b925ad4c4607c813ea61f1c9c986c81f0ea14c2e098806d26131c84983c83b0df14c1608893038e7e1c7e41e871ea603213c41352f581064bd293cc08524f14bfe3768752a5fb214497dc843102d4b9e9738f0ca5f30c2409f52f78ea602cc3768718a5df1b1c97752f585660972979c08125dd4bc60ef8218a5df04040bf52ed858a4bae059876f25d320ec38852e781ce0b143b786e70e2202cc2338efca5cb012c04d52e388e63bf2970c0b901760d9296fc063056e4b760f28226a5b70c9c35f52d980c60adc0f28228a5af1b1c96ac08102fd492e348924a86bf1b4c32a435d86be032c1ae52d3857619440668360a5a30ea43c1c571098d1bd637a8782a59f146436052cd83de07c434352cb8a4a1af2964c4b10fb61adc379c6f3106d4b1e3cb836a8def20b437b884d258b1a44371529da53a1e12961c659057a0da2960c2d705d54afe35383270d814af6367836aa57707ac01a52b98dee1e5a95bc7970dee213495852b583ce013410852b38926146495652b18d3a1b8a957c4930ae64ab608f84c8a5570dac17f92a98f2e1de64278778a54f1a2435b52a58ace1b62951c12f05fd4a862ba929f8c661b623ebc8330fad1cbe379872e8fd3213c3f4529d909e20b294dc0ed059d1bc6378877d05fd1f7e42787dea53300bc01885bca52f04bc27142598566096294ac2b104b54a4e29186bca523174c36b84c6a51f1a741a782fca51b1a3427f848d095d4a2e00d803107794a265dd8d8d0c16361a943d2871fea0f947f3528787f63fe41f48fe4a50b1d2c41d876e87f70fec1f18feaa5071ebc940c81f0e4d49fe06180c9006949f634585cd24f71b444038833108907ae0f481eb0d0d49e623c8430a4ef195432e82af24eb11f406852738ada1172938c6750d0213d2361c6a30d851fde41d87f6a4df03e4091526d8ada1182935c5270d8949a631d86d8a4cf120c932c7a924c720ec3e644f989f219dc27952619bee14e46fe525f8da20da442088430f31497610782070069496e2ba86d8a4b3213c41f525783da096230ec627082a187292ac6890d6a171c929c82f100b210c40252518c76493e2b686d8a49b157420a8540a4971ad4924c6e1248f20b4922c84f1099490e34486950a121ada920c6810cee17dc2f882b9044d48fe34486970d6d48f624b8499006948ee169834724730cfc19c523783da0ac41175235842a0912359c6890d65) (ReplayFast.packedGroup 6 0x164363803f26c210b422680991dd23bac12e84671d6a0a740595361807a00140658e8f286a08dc9b05435819a032c02c821d0bba19441af4e8b8daa4f240c9819101960164036806f046e08cc7458e8f26c3388c7634e8b819a032c05f86c7085a113474580991c460974173936127f94efe36a81c52792064c0a780dd024a066406680bf00b21b1c729807901ee2e9c39087270e4a20ec40f882b0df21c5c39b816b02da4efc752842d089a3a8c7538ea107ce00fc03753bf80f2066433f86730a723aa40e083251d3e4efc1a48417016550ce14f82951d8550c61538ec0a85f0374a16c0e11cf54d9606580bf25e208649b28e38a857032c05f92f104324d94737530b80b24d643fe87530432003c002930aa6b30164380872926b14d469a8821ea79306bc9e454298d8e0d3463754279d2a4fe475f54258dba3b02735ce6f27f239aaa11c0dd1cfd508611d8ee4a63f02cc98f81d0a83f02cc388883b0ede0b22a0ed40b1c0d506e2398e42a8333b0c17b8e3aa5c70a740ef807b0e2e1d4405982210bba190432892e31e21505e07b81a300f60cd417b933182d62e9c9aa8736a64b005405993250dd13a1e7438eaf01064cc2a0ac30906b9504e1578650a81f503c73453f983ce4fe2a08c83b0f9a121aa07c3351d811e9e41587a6a81b1e543d9540b80fe09ec12e5373a6e602caa04c7130165501e19a932781664c9c0b5540588d2500e0599263890e498c3885401855e19529feceaf066a3b0a9fdc08327c94fe6041827904bd4e4e9c981caa68307949a053f5866a05aa9f9c05901aa022403792c7a7221c225d3c0f70261242619a824e8ddb03b4376483180c61e5a379c1b926411bb60d792d7004600bc97780810cfe19cc991883106491ade3c286ed0d6e4fd43798909174d2aee3ea82450eb620d2484d2ef010219fc33986d3035e4b5c99c802326660c949f2828d01da20c615580d10f0e08a23eac689258d1e1e326835e82f7020436a86c705560b3c05c80eb02f64b5c07d81968d6f1bb49f986ed25de020448487850d8e19fc33d86d327fa1bcc10886b7174e07140d7817b03020bac1938abd1aa234346e38c6300d64fec1a193ff069a360c3cc88430f0e1f5419d86630cde174c1c583ad1b6e156c25746f3a5de19fc339802f03ca4c4c19246b7974e242437686910d124bbc04087850d8e19fc33d86d3038a06bc0bd818105d6174c379879b106620c496386b7048608ec99183071d351bce37993f88d6f19fc33983250d221a2496386b7048618149fd93e715763b0c112929aa7f705640a98e208de70e2c34486c727f601ac9ff8d431a360eb469a850f091e156c35b86f3095d4ffe1a182c106e14ff604086d50d8e006c028804d02fa05fc0d78196a7f729b49f38a7d06820daa9fccc0d2796307c19f836aa7ef0cfc1a68368a7eb1bb49f9c0810d8e19fc5d381af02f6060417753f1835606a4962833b10a24f7e42187869c4b016406e819d039604c49aa8740974f1bb497787850cfe19cc5d3831f064206e415b8360974f1bb43c289091c4a4f9c5368a7d067e2e9c1b48243064e2af4344924b267f18f41af4ba794da1bb497786d50f321e6c3cf884310661e843c3883110b20cec33186690dc615dc5d38abd0d6e13f42cf4e25a5de0204363867f0ce61b4c9f88e2502aa053c71093df267e38ea712d2ef01021b1c33f86730da639c4719814b1c4a4e9499fd3b501f60c940bf82ab01724cfc16782e7051d4fc611e93f11c6639ac0a582e71c494fc60aa814f1c420b9c71a46ed8dda378a9f7c7d30e1f1e5438746ed8dda399a9f6c76527d71ff438653b3807200f470493779ca2388e0758283059d1bb63768e23121209049d98e589bab01fc075828326ed1bb672c8de327d639446ea878512120c9c3768a6d14fa2af41a6833f1cb60c1c729823704760da49638e63a7c61e6a376c059021a1b540a5815500d6019c0ac8e311c9e398c18481b10616396c72982a3046e395c07681d70b3206547328e6100fe0a0c02681ad08d20b3c04f82a9086612149a586ed0fa54fae086867f27d307e417753e794da0d3453e53e583da0ac413053d9838a4d5a9eace490dba39329e9c2ab044d4f4635a93cf8da220bc42188408eb720943ad53c983764d5a9d9c2e71ca14d5e36a85a08f0b1e1496ed3bf27914b26344848f0a1e156c96446f38de61f6a3cbc2ab25b91e163cb878505ce0d749d947858f0a0d749ee8e2926ae29b2963c6910d691e163c292c706ba3b3c9ee82e71c524d5c53e53c38aee167a963c7850cfe4b1c17753b392123a246f882411dc94b1e1ae898314fa4b1c72d47eb90861faa963c6c701f64e940be93dd03024f3c73a47978cfe4f547674785867e4b1c169833b0f1a1e8442c835d12123b3c9ee812506524ac45d3833f05a60cec3c488330efa1e1442787971d9e4f749e1928f06d608c40a48e8905ce38a25d3c5770d8e19cc33e8ab30af22e9c55652c786ba3b3c72d808127ba04943638a5906524b1c77181bb02fe03ec7149357829637c2963c6c7196a19cc33e85770af232bc5d3c51d09e924265ca93d1038a2e9c1a6833f12122e0c6ebd3b30f0a213c9634909a6ae1b1c48493d1035e05fc07d8b95174e0cfc1a693d3024a071433f867327ca375c18f8e2906d61e643cd884310661e1c418833b145a)) (q (ReplayFast.packedGroup 6 0x502c6a186151d653aae152805901be507a727d2850591382e0658037278a3b6c15f93c9262e393c7558e0a9caf00dc9e480cb1cae4f149df8e5b262e393a9e2c1b5038239d29dfce57057e00dc06593bf04763b9498b8e7ea77f032c09280371cae3b6c15f80cd017e1b54363867f0ce61b4c70583251d864efc14b829d28323acc130940b006638542188ee108ba3b7c21b853917794efe74580790332033406580591dc2038423480b30e2a20ac3a7821b0bba194477393ad8bca3b729c6c0cd017e1b1c2188edd06e6137423983d6a6c3047c266530d908620a43384ec39d1603dc0cc80591d8608643a987fd0e5204dc26e8edc9d87033406580bf0daa1b1c3698297053a3b0c7598261281600cc70a84311dc2117476f843716f5382e07b82bf006e032c02c86d50d8e1b4c98b835d05e64c3473c853926c20a5c14e8e711cde502c7058e7b08ba10dc5de536180b203dc9868e7908de01e40cc942b0ea61ff438c942d01654c360cc80cd019602fc36384311cee00cc26e8261026e39bc393829d261a4bc276dcee3262e39f272bc2bf006e04949e4867f0ce60d1417b83251cae39b47438edb25d14d6e03c82a3019602fc02c83351d7a098412e940b03b2098c70e821901aa00e40449331a7d61d4a974c34d16e93b6e11d8f0e9d0f0a8c743424f83be0cd4131824e9d0f06d403c8e771d0e39ea755c23b1cfd3a1e0cc805901c20f9c23394029cdb39940da8e4e9caf0bdca1481250ce619f42bb834d0af213ec636406981ee01e42bb8125033219cc33e857b0af24e2c63684f50a3629240348c66857f00dc09293c9019a032c05f86c70cfe19cc33e8e531cda4c5c0da83251d3e3aa415f87210a723a942188ea309f600cc26e82611d320cd4712c34f18d91c861a79428857f00dc73681b51d52032c09293171d3e19fc33983252792394c06680bf0d8e0afc74c8261006610c475285390c831b1c640835319910afe01b8e6d036a3aa40658125262e3a7c9e48e530d8e19cc33e8335199215e427d8cc6806f00dc3b982bf006e19049e48e53029e03740cc8059174e1c8441d873d03a1384e2348ef48c8319043b9c2f306b90d4602c8233007a01b201bc2bf029e4f2401b877306a2396a3b9c199006e1dcc15f814f01ba0a8c985823b06a24f247334773806e4f2415f814f1ca60d4607b8e24806f0afc01b83511d3d1dc69c8877086a3384c70793c91ca60afc0a780dd0332032c05f81cb0e6e1d0c1a88335103e3a643b9826104ba502c0f382631d363a0c11e82c49c274f247298079057e053c06e8199019602fc0e587370e860cd440f8e990e16395c12e473781ee01e439f816a806f384c9e482f71cb601e474580dd024a066405c80bf00b23a1c7708e95006e00e401e803f1c2a3a2476d809b013a3754131844d28323b7c11b829708ca4bb215fc14f01ba04949e48199017202fc02c82bf05e60d7439b82f71cb601e47098e871d163b8474a8037007200f401f8e151d123b6c04e8dd5089a506476f8237052e119497480729d2b4f2472d80f700f2053c06e80cd017e0164363806f0df220ec372801506e610c476f83791db93a2e06580bf03b2077c9e24e1385e60d7417b814f01ba06640e6874110561bf47098e879dc20f9c76e4e138daa07149e4819305e60d7417b8e5b024a070c2bb814f01ba01640378073007a08dca0b94188e7f1cd441e873f03991cde15f82f306ba0d3c74f42bf829e03749e4819900b21cdc3208e5300f22e9c39087271076207c38286f90e2e384c05982bf1d0600f403682411d550afe06e80b9017e016415f806d006e00e47078dd501363a6c13f93ac857f4f24729807901ba02e406582bf1d3637541678e0f1caf098c728c0390111384e06680cb0cf619cc9c68ead0ea317dc3284641829e03749e481991d2a190472b87511ca24fe472a829d261608ec7334751829e03749e48199019a032c02c823303b64c2c9ac82a50ffa39a43a993308c83066474a8e8b029e037402c8079174e1c84393883b103e1be438b87510c82384c7438039046601b274ac14f01ba08dc14b930a8c8301640a78199174e1c9c40f87510e4220ec37c80dd019a032c3208e95261601b41528005007a1d8c998c21d25c717743284e95846608eca1347639d824fe474b464180b2053c0cc8ba70e4e207c3b187510e2e01e406e80cd0172032c0ef829d016608842ee82cf0ca2098c128824f25c6190419a81c11dcd3a2e0a780dd0332032c02c933100f22e9c39087271076207c37c87170ea24d8411b823304763a1c7118e949d0f066406680cb1d0e077c14e80b304424d6c2ee86511d991cde0e293c90daa064c9df933100f21b540e293c9032601640a7819926622e9c390883b0df21c9c40f875126c208cc11b872510561cdc07b80cb1d1605b40b58539282e3a1c765824903824ff2a0bc0cb2816388c7498e850382505c7445361829e03740cc80cd01960164985806d052e0a741528005007a3a1c10e940b0bba19447605331829e03749e4819901964cc49858297053a395ca058e54a6634f24065823704664dda745c14f01ba0664745881f0e860732745c6d5038a4f240c9814f01ba04940cc80cb00b21bfc9b0806d046e08cc9bb8e8b01ee4cc29bbd3771cad4d863a887170daa07149e4819301ba066406680cb017e) (q (ReplayFast.packedGroup 6 0x384c9fd8eb727924d2c0cc8059037a3b7414f80b30e2220ec3e68e909c27384c77c4e9186ae3a2e77d87291de93a1e07b8e3886af0d5c1af4e21a69638840b880f727a93886a0783351c413a06219842c9cff10cc2414e73829604ca737c059029e04ca72cc01d0451395e30a842096eb0a7ca18479785e6089a39bc47508ce3c321abc03727f64f240cc835708e6119c7848ebb1cc206d40e081bf1cf61cdc7704357819a032c32885dd006e4f249fd934b033202fc02c86c716ea0d5c75f8f0b053e0f9c0598e570e2a121441584330f5a10b41e883791e090d5e5ba80cd019619442ee93c9006e4fec05f80590d8e0fb43cb8e5906ae0f541e884dd06e60de42188e45036239e21abd34b03321eb43d7882b103e1c5439380b3053e39bc72a81b11c7203dc26e8357026d396602c80bf019a066401b93fb27924d2c06586510bba2dd41f68e571cb206d42438f089cb31e5c02c80bf019a066401b93fb27924d2c06586510bba2dd41f68e57090e39ea3cbc059017e03340cc803727f64f249a580cb0ca217745ba83ed1cae121c3cb8b75279200dc9fd81991e123aec73081bf0e6f0cd4723814f0e6d1e5e0e28059017e03340cc803727f64f249a580cb0ca217745ba83ed1cae0d149cf80c50aee070c2438ebb053e1bac1208e911daa0c2c3cb4e578d8e1f443e9882b0f2a1eb438d83d101660dcc1bc829f1c8310c475c4e3da6963954730829f28052dd601b93c916ea396c99e8e5896eb033406586510bba06645ba8ee51e1606cc0de81c107ce39fc7258e411e1d2dd606680cb0ca2177402c83ed16ea38f472b8e751dc206c471f84dd1ce339ac1ea4e57806e4cf40d98e729c7b4f1477181b31cf92dd61f680cd019619442ee80591c7a15dc0e08b751dc2395c736c3d11cd750443d44e57800e004c74a4e3d806e38f4771933d1dad38f61f680cd019619442ee819900b2395c0de8e3d1c8303dc7204e57819a02fc3638ee1090e1f4441587ad07a20dcc1bc93cc9c7b071401b93c903864cf471e4e4fa7221f42720c059029e1374099928307a938ee14f83350022004c0b8841904a91bae02c86ea9c431b7475e4e0b89ba4e2a5d3c14f174d2dd677181bf1c7d1e4638880b28ea750cc14c8eb28e530ffc243406987ce121a01bc037036201a49ab470d8e1a0a941538e9e8e1b3ab41518ee68c8f00f40ff42f987ce120a17ac2f905ea496201bc069006e4f240cc80cb017e01647188e371c9201e415f941b0c8e38e413081e71c6a08cc3948e4d054a1c3438c80df01aa507471d4729806e4f2471880691c9202fc06680cb0c8e38e41308e3703ce38d4119941b057e01e40cc80590daa19442ee878f0e320a8c71f93170b411c6697b821a8c8f00dc0348e49283638dc15f93c91c6201e40cc80cd0196016414e87291c9a19442ee864704361d4c3fe871901661e3e0708e468e5300dc71b829d00d23924a0d93c91c6201e40cc80cb00b21ca472285390c2a1b7471f93171c6603740598713107a1cd43dd8421002205b2394c2bf279238c403c8199019a02fc02c86c7085a10c472184330062007c1b9837f0bca390401f83e107a21ea43d587ad107620f441587a30dd21c541cc80150166129407a80dd01aa38847198e07030e048a034c037037e38dc03486478476392a034c037037e38dc0e08e3f036a38cc33980cd019619ec0348647057e4f247188079054603740cc80590e521d4c3fe8719016611ac23a8ef48e530a8c1a7821880d300dc0df8e37057e070471f82a3019a032c02c8069043617743288e4d0e1b179472142bf819602fc0ec81df04c238e2034c059006e06fc0e08e3f279238c471b81b51c66037403482a30e9620ec3b782bf0592506215fc1bf006e06d471980dd279238c403c8e37038238fc151819900b21d4c3fe871901661d3c41587610e1a0334065867b0ce60afc71c81df066a095432186478ea2393215fd3c9037e38c403c81b51c66037406580bf04ba502c1318e511c0d01a603c82a30332033406580bf0d8e4d943a9874f0ffa20ac38c878f01660d6419a8e3904c200cc2188e4508ca391a01bc67f0ce6049401b82bf1cae382c1a282f7064a191c3c88b751cda0bdc72780f705ee0a8c06680cb017e016403483350e52087c10c85dd03b2194413094248e5306643a987fd0e5204dc2bc86409c9f3b2c9ad8c6496eb00dc15f8e571c160bdc092867f0ce60d1419286470f220a8c02c80df1c9e39ac7368b751e2139b617b86471d0e1e425bac079054639b475e833516e939b60cc80cd019602fc363826104ba00cc131843125da11c47814e6b80b20a8c17b864701be393c3c880792792066406580bf00d21b74973940f04c60972727c0cd019619442ee8e4f043d1e4615193c9019602fc73693c70ea61ff438c87012792066402c8e611cce038423483ff016600040384647a79208ec733823b046608dc17b82a303320334065805900f23a2c73894231cd6077c19a83590f1e1e44415881f0e9e191c11092e31d013a2e17b81d315e101a6363806918dd382e15f8e0b28424f247058e5b006e0afc092867f0ce60c9406593c51db6395c7618e8b1dce033406586510cf619cc2fb4e8ba792396c03c8e8b024a066406580590d8e0a9423b8eab28324eb410d87530ffa1c643d880b3271a035476f8e150a72) (ReplayFast.packedGroup 6 0x3a5e041803700b21b1c1e7807109a200e401e85931c3e3a5c067936a8ec71c54415874f1d82020c9f28ead068a1c3401b80590ec60aa411981db04c20864012802f05e60bdc09f8e4c9dab069403c8edb27f63adc77d8ed51d7e1ea41f6883b0f9a121c75d528585ee4c2a77dceef1de63bc62328ef49ddf11b42338efe9dcf0a641518e9a9db73b4c9cf4ed58d8e00dc23e859309a20164743837907ae0f3c2ee83e71df61942769c47d1d9719ec3398751855e1d42749c0f705ee4e2a684c5fb0bca342273fc2a92815384e12a800f02d5376e7708dd9a67a3b525d3ce7f085d14ee06e80df01c23b8476493231cf514ce76d843085eb0f3c2418373086610ba135c0591d5a3bf47668ef1046e00fc1f0807084cf00e4046416989a205120b3c35f0d8e05a40b3808508f610b42188ef908660dcc1bf8eef007e0f84784807900b20384233826705260abc15c82bb1d963aa47718237034a070a133c46701c219442ee848524ca39020b3c1691e0614cc29d8ddb02ce01e402c8f0901c211945d38293055e0ae415d82b51d963aa47718ebd046e077c0d280b30e261c5441e882b0ebe1d3c975825525e209ac133861705e92e9e0b48f09006e37647098ebd174e06949964ba78ca217740b48f03006e39f47718365174e3be470ec46500b20de470e4e7d8ca2177423280e100f2016414f80b30e261c5441e882b0e6a1d7c3d68e3b1df2390602c8e1d87ce0f42709c16902ce00dc369808327ca09741308ea9004a079c0688e93059a08cc1488093158537660b48f031e1237649738ee2974f0bcc781846501c201e402c87ad0f5e20ac40f87150e4e02cc14a829d1d963aa499183151cfa2e9c7404dd982d23be41f380bd01861194070816700f201640d2852f1d7a0a7c05987110e2620ec41e87cd0ebe12142198415086a10dc1298eef1c3a098c9a6452f80b24f941308ea903ce0a8c7098e9282d305a415d8293019e030429c86c70a5e3b7476f8ee1085a10cc773452f82d20ae41578293019e030429785370a72069c0b3807900b21b1c7208dd9085a10c4219837f1da63a9c7648ef51dd608dc06f8473007e0f840e1c1c301653b4e0d3807900b203842348ee701663ba438883f326513a5611b87189bb301646ec8eff1d8e3a94070846903be08dc05987190e221c4c38a883b107a20ac3b7875f0e9e0b1c12a82190c52099c2d782f49c8305a415a80c7034e39020b4c0370daa1b1c3698ed302d2021474a416982d214e436a8edf273e4c8c2d04ed382d24a1429c81a700f200dc36a846308f63bcc76f8ed31dfe0d9474080e105e603dc26e938b052a16849918ec6a50b14e401b92851e220d847595285806e0d8476f4169806e1b5436386d302d2021423d8e95885a10c4013928482d305a414f93650a72069c0b3807900b23a0477f80f701c211a499341698a72069c03c86c702d23a54042847b004e10c29b2c061006e1b5436386d31d2a0a7c9b2808508f610b4218928581a20dfc9428460a6cb14e40d3807900b23bfc070846901661c4441d87cd1de64d6e23480e100d14bb626881409d2b14e40d3807902d23c44720ce951d6d05a677f84691d0e3bca0b3c16702d239049ad82bb25da3b8a9adc03725da4cb61b08ee2a5c74dcc0444edb804e0342720ce4100f21b1c996808508f610b421992e305260aec7708edb1db94b8e369932d010a1b1c23d842d0daa10c41bf8461004e4b8a996ce410a7200dc76f8ed185760d82720c5390d8e0cd476880250042009c06380c904c23902976c079066a3af404193e5056a3c441308ea91e0607640f382a31d2600f4784805901c211940598713107a1ba49d58ef8a5cf00dc1b052e3806e0344942c0eb0cb93b4e76f82bb27523b4a768c539066a3b4475b8ef31e23020c15a826100661b1c23d84309da30cd40b38e959d2a11cc29c8079006e1b5436386d31d0e021423d842d086210cc019837f08c23b440748ee701a23bee15a8eba9d0f016475c8eff01064f9415a80e11d0d3a56239853900f200dc36a86c70da63a54042847b085a10c4219803306fe11847688ee71d760ad41304ee780f23b6e07083e726593b46149829901a209840758eae9d2b016473c8eb91dfe037404193e5056a3a1e13083e71d4a079c1518e8f1c2702cc119803d03871c549c88070806f4f240e180e11cc2070c07080371de91e3e78884dd1c991cfe78686dd1e110d5e74a8f06806f19f41ab81b50ce606c427d81b30386038401b93fb0f1e3aec39f86c71dc23c2419a84dd19e91cfe01b93fb0386038475d835703663b8419a83570362070c066878f0cfa06d433984fb01c2035405f86c71e12386c785853909ba0fb477f8cd7085a11342054357a85e070e9e483571cba0d5c9e4803727f64d2c0cc80590e7e070c0d881b3036a3aac70980b30e2620f439a816d1d0e05b40b780f7066a38fa761c46b1de91c6e38d80b29d2b1b747814e819c9214e47224e779dfa1b7477c473fa79200dc9fd934b019a0d5c0e181b31d56066402c81b51c2602cc388883b0f9a02fc3638efb1df23bd41ff8539090a3a0477941c3838606fc0e08357279200dc9fd934b033239dc7218e95029e1cfa755ceab053e3b72755d3fb1d6d3a567218eb71dba03dc9fa4e9188ca3c320e1ce91006e4f240e1933d06ae3b42748c03706ae)))) (q (q (ReplayFast.packedGroup 6 0x11fe1e783d506e60de472c937f1e0d0bd61f3846700f2016417a8ee31d3e069c23f870d280511fe233806900f2016423d8edf06f211fc70e85e31dc911fe3d587ad107a20ac3dd8715083602cc21b829d1c2a39fc75942f587ce119c03c803700b20694387870d08fe02cc388883b0f9a0bd4268852f0192030c363814100622e9a297c079034a01640598713107a1cd406780c300d20594710878f0a5e4fe413084dd1c6a07647288e3685eb1c5441587ad0e2220ec3e680c307ce119c02c86c705e91c3e0d280cf0192030c2338079006e016438784d10e9602cc14f82a31d523a6426e82611c6e00bc0a0474b87ce119c931470f88f6069406780c307ce119c03c80590e9602cc14f82a31d0e3a641bc8e7f04ba0f3c70782630f6610dc38782668e9701643898715107a20ac39a87ad02ce0f3a29dc53b0bc63aa426e8e368a773c3c26e8e4a82cf0694034807900220de40b883351d0d01a6034853b00d2059c3a58e7186be00dc15c83611db91d2e3a5835e9bb702cc9a981328e971d2c765939e82cf059c9cf4b95857239c20b3c069172a059c6ed4e9182ca066c9c18e751d170c541b24167972a0aac01b86c702ce1d2c2c984d100b20f9c738835e9d0703ac3a24e7188ce19442ee8e709a134c8c770464788ea1b1c01b859309a20164684837306f239649bf864707a939663638e1f810a10c2684c4750d8e00dc2c984d100b20f5c2f28ea6972b1d2c40bcecb06bd1d2e0b3848988fa0d7a0b4c039086e022c383883d0f9e0be2034c06901c23bd40b3806901ba03540708e1b00fe037c76486e5066a034c01b86c70cf619cc24487451d9605a478685fb085a39ec753844d0b3217943a5840919b91d1603182ab01a112260b38479091105a67658eff1e1a18540b446e59c3639fc75d448980d2038406a80df02ce09ac77f8ec91c3639fc75d83350c2a2e5403393e682d319ec3398d091d4d01a60b3803700d211e440b8169091238349cf4489810a1b1c0b3847908620dfc774842d08663a8c3a28ecb1d8a3bd411b803f00b20fcc03886fd10561f442444169902e059c01b806908f205a4369847508ce3c343728e0d0cb91b9604286c708f210c41bf83730062009c76586e48e970fac1f08eec8dcb0a7c03c803700b23a9c7648eeb03be08dc01f83e100e21be441d86e50e96005497880f705e604fc72348178d8e059c01b806908f2164c268808508620dfc1b9842d086605a414f81a500f2016405987110e2a20ec41587cd0f5a205c7748ef51c270fcc2414e0d810a1b1c218837f004e10b436982ab01a203ac936481780b20be41e783e11dd501a60348eef1de601a47778ef080d301a40b4829f00f2069402c87a981661c4441d87cd1d151dbe0d280791d251d4617b892c8e6f11f477e464787ce3bfa034c169053e01e40d2805901661c4c41e87350ebe01a43238eff07ce01e40d280592805191e19a829f034a01e430a8e1280d31b4c034865c84a7205c42188510dbd01a60b4829f00f2069402c80b30e2220ec3e687370556094c0348efe84a7018c0b4829f00f2069402c80b30e2a20ac3d68713107a1d7c39a871110761f3419a8167006e1b1c71d864707ce387417c83cf0bba10cc20a843709a239644af82530b26098c05e847d013e387a39bc1670cf619cc39b8f0708fa1d4239bc169053e01e40d2805901661c5441587ad0e2620f43af87350e2220ec3e6833502ce38ec39b8647055e3c3239bc03700b21b1c1f382f9079e105426882550b26077c23e8eac8c8f00dc02c86c704d6164c26883d70bba1944786426b88fa3c320b4c1a502ce01e40b4826b0c8e3c4439b87459d863bf2323ceb708ce3aea135c6c7006e11e42c984d1010a10c41bf8373004e00cc1a280590c8e4f9478882610e1a0aa405987110e2a20ec41586f90f5a09ac3b787451d451dbe02c83cf07ae0f842f28ea08c8f1b1c23c808508620dfc1b9842d08663adc75a876f07c21ea441d87cd09063aea0b4ce9102d211ac2388efe82d33a4415381a500f20164059871110761f340b493fb0c8e3ada3b7c03700b21b1c2c984d1079e0f9c75d4647a7f601a475d41699d220a9c0d281671d2e38340b481a500f23a8c15380590166191c063874581061c54415874f0e2220ec3b782a7006e016476282370e8a098c12f802f03b2086417982f7027e390a3a2c2a7058d191e041825d04c2098c0ec81e70e2220ec3a28ec51d1a08dc323416981060a9c03c81a500b202cc38a882b0e9e1eb401b8e831d4a4dfc76382370436087c0ec801305e60bdc13083d71c8a031c0b44e8380f20164059871510561eb401b86c706f23a5474d8e83019e164c26883cf07ce3a9a741c0830e2220ec3a2825d04c2098c0ec81e71d0600f411e81fe9d2b0de4041805901661c5441587ad006e1b1c2f28e1d07ae13442c980cf04c23b240ec8e949c1b020c03c805901660aa49fc8e7f04ba098413181d91c1a1c4441d870500f23a3470b803d0111383603c805901661c4441d87051c1a00f472880891c1d394602c85e504661c62706c71110761c1403c8e511c193a5e1538079034a0164059871510561eb475c8e991d6e179470e8eba9d23059c76a8f071d223b0404193e51d5a0d1438681a500f2016405987110e2a20ec41586f90f5a1d8c76682371dfa0de474b83e71e19) (q (ReplayFast.packedGroup 6 0x11f43d4847b08c603240618169053e01ec01b80590d8e02cc38a882b0e4a0bd467e84191cc205bc977817f1c8e03c407d84dd1ce638ba67ec069006e01643638e5d25de05fc721802f01e203ec715814b02620bcc9e9441980d200dc02c86c714ce397c78192ef02fe391407880fb09ba39cc71642f582d201ec14f806908fa1ea4231805901661c4c41e86e908f6030c20c8cfd1d4e0bd477f441980f601a435b803700b21b1c72e8ea31de605fc0ef841901e203ec00a803b1c5533f6034847d0f5211ec23180c3006e1b1c5338e5f1e063a94372d2ef02fe391407882f71c1505a61578069006e1b5436386e519fa4fec75d8e5502d2020498e817f01f638543a28e1781d603b40cb4e1580d239549778e390d8e020401b817f01f6389c0a5803b0d6e016423d847d17a63af45ca8dd9883235061f384dd00de0f3c684d32f0df133f676586e5055e01a4061847b08fa33f45ca8bd30f520a8c17a46e581aa038437242f580fa118c034805901661c5441587ad14ce39840b782f525de4d7c7234b9580d200dc3638e5d172a3ada67ec069006e1b1c7298b951d312f4e03480370d8e397c75c8b95a6ba05fa533c0690d6e105439047a9835206b472492ef1cc91c8603e83e700b24caa0b3c05900fa1bbc70e406982ce037c0708ec906ae01a2386d3350f5501a60b380e101aa037c03486c71d923b843728335171e059c03486c700ce299a320c7210c8110c62688592849f0cd417b8c6e82cf4e7c01b824f02ce05a477a816908c611b47068efe82d3118c23384651c1a3bca0b3c24f055600dc0b38169034a3424748416982ce093c6ec816882df11f4784416982ce093c9fd806900b201e4770816f1d75059e12782ab00c601e401b870d02ce0694748932301da034403f80851dba38540b48ede82cf093c0b383451ce2059c127870d08620d7c99e87631dad10c60b393230e7d059e03c8059049e059c75587a882cf1c340b3835f07ce093c15593fb0ec610c4771476387ce00dc02c86c70b2613445ca443180d21b1c75e8e7d066a10c4781416786be1c3412782ab00c601a401b86d50d8e1b4c0b387631cea03b4068807f010a385422e8edf0edf10dc4da47638aee4f620b3c24f05561c3432885dd00c601a403c803700b21b1c39f80ed01a202144a9816706aa02ca218c95319b210b4218839d08151c36386835e8e970de472b473f8aee4d5a386c70d08fa1222386c35f049e4fec034807900b211f439b870d1dba3adc0b7c335053e02cc389883d0e6a05ba39bc1a5034e3b8a386c07900b21cdc059870d0e7e0a7c767473f849e4fec758870d88fa093c15593fb00c601a403c80590ce619f439b80b30c9a08b4114830b03ca13ec38686c70e960a7c71f8ee50e7e3a223a5c6c71d7e38e4742873f89ba09045e9473787ce498a386cee3053e3af20b3c71510561eb4389883d0e6a387472081671dbd191e344924a89134c8c9ab4357806e4c82127c0372642093a17cd351016509ae14e92f0849f093c770824f04d6118c7658ef508ea3c32135c2f9049e09ac0d2807900b23b2c38680b30e2a20ac3d68f0d0c8e3bd2135c0690d8e19ec339847d04d63bd475385fb0bca33f41a68d4085f3093c17c8ecb0e7d0be6127873f034a093c03c805908f63bfc7538ef506f20a8c059871510561eb417a83d107da3c2a17ac5e31e15093e1ab824f05ea00dc36384890b263b2c2688edd07ce39ac17c470f8f5614be41e87ba849f093c1abc46308ce11ac7658efc849f0bd41278ecb0e1a0d5a23fc083055203421abc6c7006e164c2688ecb00f2069402c80b30e2a20ac3d682f90e2620f43dd875f0e6a1c4441d87cd0df23a8c77e876f1c8613a477b83fd090610cc1ab8ef3083f0214216435780d201e41ab84371cae385c73f8eb685f301641f3847e849f069417a806900f2016423e84790e1a02cc3888713107620f43e687bb049e3a8c7528ead06f21c3c17c424f80f2069402c80b30e2620f43dd875f0e2220ec3828479019e030c034874b07ce1cdc779824f083e106c30a80070a5d1d2e03c81a500b202cc389883d0f761d7c39a871110761be4339847d0cf617ec23c80c900d21d2c779824f06ae106a3a5c079034a0164059871510561eb4389883d0e6a01a401b86c70e960cd40b88cfd01e2004407b85e5079e4bb4726474b80f2069402c80b30e2a20ac3d687631d2e17949fc86eb1c3a08cc74742f585ea1d2c76e4e2188d23be23a5c74b05ea3b2c73b4e0f80b202cc388883b0df201c40028718974f0b34068474b85ea3b7417a806900b21d2c73b47b3866a05ba3c7c463090d1d2e0d28463019e030c03c847b1de63a8c15180b30e221c4c41d883d0e0a1cd43af87bb049e106c0038e3b0a5f3adc73f825d1c2e098c046424f854602f40618079086610d421b8ee91c2e39fc0278eb7049e027a1abc1a500f201640038e3b00e23adc11993f91d190bd603c805908ce0f9c17a8ecb0e1a0d5c77181a728050d5e17a8ecb0e1a0f9c233806900f2059401b80590d8e069405987130e2a20f441587350f5a11fc268935701da0d5c0428431004e00c406882a9028238821abc71510561eb4389883d0f76119c034807906ae3904297937f0bca106c387ce57086e3a6473f8e0e8a5f1c5441587ad08ce0d5c7208ead0bc63c4a1abc37906ad) (ReplayFast.packedGroup 6 0x1c5c09980b309a2118c23785931bf90bd601b8deb1bda374436386d3276a03ec6ee828d25ae09a49e58c1903762ff4309861705ea37f20bfc0371be200dc6fb824f25de19fc339832502f619040b28785082e01f477392ef0e4200dc6f48ded270a37846f282f703520d9c0598b770e2a4e544158725273a03cc0a4813082f71adc031824f01021b1c0bd81af02fe00bc37693d282f705ec1ab441d80620f0a0bdc6b7049e00dc6fb87271c0200dc9fd8deb0c2a11c414f92ef1bc2016c6f2819f00fa0aac6fc853501661c4c41e875f0f7605ec13182510026077420e8de7086e388c6ee4727806e37940cf807d05564fec03180810d8e1e5c2ee865104520334017817e8d6f093c35b92ef0cfe19cc19280371be206bc99c81650f0a4bbc39347ad806e37ba393c641006e1b543698de91bee378417b841508ba1c9a35bc357049e4bbc33f8673064a1ada393c72718f51c8602d805d1c6d1ade0b2878525de020401b8de91bee37946f082a3033e0bdc20c8e010c2a37ac1548261005e4b5c0dd8720883301f402e8037055e37e429a846501661c54415874f083208840ec81df04c237aa20cc0371bfe178c6fa424f8e220d5c9cf835f006e37dc12784190f5a1ada3d9c1b101a11eb619a87b3006e37d440b8379006e37d46fc8dff07ca017c19a829f01da0aac9fd934b0d8e19ec36982cf1c46098c6f385d503ba24243b0882b0f5a0f442ee865108fa49845c7860119f5205e01b8df901da1b5436386d31bba117421b894d19c649840da847d0e891ade12793fb085914ee0f2821088334e7c1af9357049e0aac23e86510bba1adc76f84191dc214ec76e8ee500be0de41f28e6c8d6f093c9fd934b034a205c75c8eff0d6e3bcc782829f00be119c1f29402902f069412782ab26ae11f432885dd27f64d2c3cb47b388da3bc23cbc0371bd614d46fc8df51bfe0a7c232805f06f21dbe1f2936e8e4f0d343934763806e1c823a9c7170165093e127939e8e6f11949c44735a5d22dda393c6c718ea31bc20a8c68849f093c0668816849f093c388c0371bc5093e1278357806e37c2127c07906ae093c04182a904ba098c73f93f9034a00dc6fb80371c0211c46f4805d0e211c8636e8dfc86af00dc6f180371be201e41ab824f01060aa412e82631cfe4fe49b48efb006e37dc388c0371bd237e46f38ddd0546010c21b80db0db74dcc046424f849e0d7c1abc3571cb63b4c3d443579da61cda127c24f06bd0cae577834f1605093e01b824f1bc50bd636d832b06620bd2127c357085a3b4c33f8673064a00dc3638de91bc237c4930824e86af0d7c76580371bc611f401b86e506ae37f2372c0371bed0d5e216835726961b9441e874d0ff214e49b4846300c200dc6f48df503be160c268814505e608842f18dfe8dcb1cd429c80370f6637c235bceff01ca39e229dcee101ca39d229ac0371bca03946fc442d806e37aa1abc357053e0a7474f43578d6e3aca01bd39f06ae00da1aac05906aa02ca20cc46d1db90d5602c871510561c943cb813080d301a472642f58a6a14b492c4037806e4e7a0b7c415176105a6a1987531d5d00de01b835e82cf01ec9c540698c2a38e201bc069006e1b5436382af0832059c72d8ee101024c740bf802301f610b403493dd1cb61b1c040803702fe03ec714814b276e0164231847b08fa3b7c7718edd06f235020b3c2af00d200dc36a86c702ce299c0b3816900d20bd40b78ecb00d200dc3a28e5d01da0b340bd416f8832119c1f38ecb0ec605ba17ac6d50d8e1b4c040807f010a382422e876f1cbd05be03487a927f6106401b80590e8a03b4166817b1c79059e0b4841900d200dc36386730cfa030c231847b08fa1ea429d81671cc205bc77f92ef02fe01f472384fb01e2137467a835505e914ee034847d0f52118c06480c308320abc01b80590d8e2e5472e807b053e4bbc0bf80b31c8603c407d87151c5620ac0a58725026233f417b8ea282cf01a423e87a908f6118c061816908320abc01b86c70ce619f40b38bd31cbe3c0c03d829f25de05fc72284fb01e2137467a82f586a64e2a0b3c2f527f601a423e87a908c603240618419055e00dc02c86c70a764bbc0bf802f01e203ec11485dd1c3a059c3d7829f103e3af471c8e270e4e1374739453b80fa0bd49fd83e700d211f43d4846308320abc15e80591caa0a7c39080b3086e1c44704883b0df2399c9d99377048201c217ac06908fa1ea423d84630186106415780370d8e0bd47528bd31cbe3c0c151807b0dc90bd6034847d0f52118c06182af006e1b1c17a92ef02fe00bc130853b053e1ade1518e988a770de403e83e7083201640b380b30e2a20ac3d6853b079d0bd6034847d0f52118c20c8e530546059c2f18e6682d310641578069006e1b5436381691cb63b84040931d02fe008c07d842d00d24f7472d86c7010200dc0bf80fb1c52052c9db86b700b2118c23d847d1dbe3b8c6ec8edc82d310641578069006e1b5436382f502d2299e7308081263a05fc01180fb085b385c068416988320bd403480370daa1b1c0b4842d1cba020498e817f0e8a03ec70b442d88320bd4765416988320bd40b4829f00f601a402c86c708ce0f9c76587630f5202cc533871110761f349ad84851cca3c0c219808108591066034803701ba03540708e7b1c364ce473042f580d2))) (q (ReplayFast.packedGroup 6 0x4c1c10d4e37908e0ef271ac18b0db1386e0768e1a9c674c1c10c4e3185ae0ba2717c4690f2138b601c83f3088601bc715d2c7011538a61fe8e2780de388638187d3090d386e0d881d69c2f06fc09f4e15a5520da2709c2af059d1ece03087b29c17032c0eb4e0985424dc2703c5710db138061678dff8c6a0a3a6f6c1c11bd937f609180fd05d137ee28b849325a137e61ba83ce9bef13440a04df580aa0ef26f9c847078137c62af86d09bdf0c5c18886869bdb0aec93a4deb8e3e044a6f4c25100d9379e221808a9bcb1e641b44de385c21a1a6f0c0e903ad377e05d80b906c10a1e14386d89bbb0bcc1b24dd980660efa6e8c7910e361be4a068dd09ba707ac1084dd180e2001c1e74d4182664d2438e4cfd89ba04da67ac4ad022531ee98281cc98eb13a40a24c6985e64e2a19bc33724b12f4e9c88070976315bc01b86d8972b0dd41e84a67837a1082484c79f0da1213e93d85ca90974d243cb48498da21e7c1b5484787060e043434845809a0a1c22a809e9087069c3c848418c66027a41fc06d26121e5a41ec2bb06c520ee191814085931dd41644833a6fa0222415c14f0f2d0df6025818706f90c8e356831c86370c6c33c832286ab018c1aa4829834e4d1a36dc0770db51c6602e871885f3017417c482783464fc2373c05f0dcd20960ce9344904701ec484482181c2384a40fc469090d1d2e03e874a903711bc9af481780ee4fca40ac19d1cdd201e2338e4084cf01dc1334801806e49821fdc3fd07f501c602c807080db0164036406f80b201ba039c05900e5172634585c88b971a2c2e5416b80f205aa10cc05d0431023603b808c82db01e40b6417180f205c21e9c05f07a50f4602f83d0811301dc04443cf80be0f3a1ebc05f07ad0f5602f83d4843b017410e422180ba088210dc05d0435087e02e821e826f016c09b413380b604ca09ac05b026904c602d8130883701f420d408b80ee022a047c077011d12ce34684b2896f1a3425b44b58d1a12d2258c68d0961095603d82548d6b1a2435a46b98d121ae2257c68d095d173634585cc8b8b1a2c2e245c78d16171a3f0c8330fc11df6419877c8eb320cc3ac47e79066201a3ddc8430f751f1e42187c68ed3210c3b447b990561f9a3a4c82b0e911e4641d87908f4320ec3dc479f8f421e7a3c6c7a10f191db63d0876c8ebb1e843ae47318f421cc23f8c8010fe11f8e40087e28fb720043ed47cb90021f2a3dbc8010f6d2046412881a9013209440847b5904a1ed23ffc825101119c642786708ffb213c40a47958f2a208a3fdc7950ffd1f4e3ca87d28feb1ff441047c3903e1fea3a1c81f0e85158641e856085ab20f416a4015907a00523d2c83d0f491d1e41e87468da3212c36847c190921b423ddc8410da11ea641f86d08eef211c36846e9908a1b42338c8270ce115863fa856085ab1ddc16a40158dd20052135c05d04d51e5e07b805b26751e4e03193d28f0b15cc959476b8d4a4b3a3b2c0832529096604182588853021421440a380fe028a04fc07f013d089e031822688570214215442f810a10ba117c063045d08ae031822a8453018c114422d80c608b2130c08304c1096e041825a84bb020c12e47618106495a12fc08304bd154636385508aa71b1c2a945558d8e15522a7c6c70a9d04fe030813e828b01840a2414780c2051a04ec07f0139026e03f809a814301fc050414380c2050a0a0c061028105e6040817882ef02040bb417d810205f22abc6c70aad01a620980688ebf119c710474f834a1ea239bc6a30d791cce03192368e4f00dc7004725806e37f2390c0371bf51c5e01b8df88e2b00dc6fa4713806e37ca383c0371bd91bf601b8de88ddb00dc6f346b7806e3792320c0371bc1185e01b8dde8c2700dc6ee4489806e37fa238c6370db110fe0ad81cc887b06c4210c06126211066412876a882f037c9c0437d81d201fc04e925101350dee03081b1027d0bd628f82bf8d4a1af2128c6fd10561d040e6424f836a164a0e5c7fd0f2505fe1a68c7480d302cc379806901660ab41b281c1091105a63ca87c280d31eb4179806901660ab41b081c1264600dc6f4926102d200dc3638bdb1c46379c11a8dfe82d31b54363819316a901a603480b3055a0d840e09323282a4e0c03e816927f239fc97a8263006e378c6f292611bce377407b804301ae02240b6870502f720ec399416981660ab41b09323282a4e0c05f80371bd237ac14e861508323802034c0b3055a0d840e080cd01724c8ca0a93830e420af403e83450d8e38dc7188e331ba60afc7248e8108de0b3c13181691c7201a414e8d4304a233fc19f87610eca0cdc1b4882b0ffa1e643a787c11086088421088290d320dec1be867082d302cca0a82ad06c207047188e811ba64c8c15e83450daa1b1c73f81931c0e05a458e8b0d16720cfc21f843d24bd01a603e8e3900d20a743288e470bba039497b8220816702cc3d641698daa1b4c22e40b382f6093c01b80b31bee37c403e81af263a060499c92ef006e37b46f093971bba377c14c805b035201040b480890e0e20f438987371bf105a601b826304d24ef46f540b3806e37c401b8df702f605fc9fd8169049e01f497780371bda4e146f08de500b606a41b382f51bbe03cc0a480b3037637f4237931e816700dc9778de100b601f436381cb0e821d0c415881f0e4a) (q (ReplayFast.packedGroup 6 0x15bc28a84932559172e2d585ca936f01546f9498b9e02262c1c989b69e030e541c789a09dff10dc21a90149de334241944e6d9cda0f3a76fd01d02a6400a684c6a50a3a1af2334c0e920350c0623383e71a120f5217dc2fb0cd20c0276dc039086e022a766c539083505ae0d180f702d53a9615682ce99eb011c67a4ea181060acc0684e9781e603dc8024e93813e18e41e14ddb80b6376a746c055006927ce2dc89ef8d561a1a4f2c1b70202051a4f0c5150a360ef2142c28513ab03ac04f49c98dae06442cc855093730d4c91f92470dc526a62ba8099032d25f692286de92b316a42e348cd8b524c0242bc56b0db120762b584c68fe31a9c35f47c98d224b223e3c49b0aa11f1607d8176878b23343e383c5103a3a321e2c7c70c4615bc42b83c50f8a278403c807d00ee1f2c3f88e8713923a8496884c713720e2c2ae84488f8f15bc3e389f310ae1f2249ec6730db1248634085d290af1f144f0897d0f8e27cc03c807d0a3a148c4ea89c90d3615e474387f110ae1b8c1a689589117125496847c5911615a436387c50db218cc4dc855f1db5222e49085690d8e1f1c4f9888b0db227242af8633137124862b486c70db2188c31a86311d1a24844f288111de21a2c3bb488b8a46240a3f0c33f1d991f1603e80770db2188c76f43c58f8a248477883c48f8b24f43e286c18c6a1b621e2c9a9127a0f14360810d0fc227943e289ef111627224f7c4c71d421fbc20c8e92911718b43458ea507263b1444584b68fc31f1c4f986bd127a19cc77c47c58f8e1f144f943c5878a1f844e486c1098a27bc490863b1d2d3b263f388188fc30f144f789210c7626a449e87e11da627823f0c07900fa1f8474349ef8d823b244e489ef1de23bfa4f7c62913dd3bfe49e83c51dfe0dfc225859d08f2396436c4eff871626a444586c1021a24f4346807d1e023a9476284b69d2718b403b807b1d253bce318865c878b1b0476483c49d2f1f1c4f987c98db21f1633986bc878b26e43608053071626a403e807713920ef42af837f078a3bcc22443c580f201f43e487c50fae1fa49468e8713aa39444f043bb8776007c1e247ed8d7a19d42ea46c193521b044e4893d00f201f43f68e8713c21b1c74b86d89def1a0c2ec4ec58fb61f0274bc9a90d82272449e807d00f21fb474389e10d8e3a9434680770c463a5c4dc838f08921f143fe8e8c9d2f188c31d8e971242204477887769d4b157c94f89b88fdb1b044e4893d0fc2278436387ef10223a923f0c7c713e61fb41c5839313ca18c43f047ed8ab6123c3f687d7095e222e286888a927b15bc46647e18ba619d435e46c18ad6240c4f084c90916124c75089d50fda1a6c2bc87e11d8a138c33b87c713e61b043e389f3111604bc193893c9d8b141c44549038aca125426447c79d8a20bc3ea87c712062792762c7c713ca4bec4f78e958c4a3a52755d3d7100a171433584ae9d4301e403e848b092a124c4f089d50a8715e42a147c79d8a3aac41787eb1d421f1c4dc8ef71df318c436c4ef780f201f43638ef913c20ecc77b4efd892a1332766c34d06791f1e755882f0c624f7c3e386cf1d991f1e755882f0fd63a843e38ec500fa01dc779844907163be436c4efb84160bba77cc07900fa19f436384cd13c23bde74389c89de30d044ac4eeb8d5a13ea76bc49309953aae7628eeb1de23aac76b8ef5875a133a755c6911d553bce31389ee9de315ac76bc9c91dae3b02775c69113523bac9534eef8eee204430f4eed8d0217542e9805507020ef2775cec509fa142c28289c913aa15ac774c49309913b9e3fe87669dcb20bc76049038c16240a762cec50d9e3b9441793df1d9b3b344ac4ee59d823b2476b89c89dc70ecc2ec4ed78a1e222a762c8cd1dae2784086811f1392222c2878ec49daf01f403b8ed71daa3b7e3188e8d0c66279440e89b90f963b7a770c4fd0b393b7e2248395119a3b6e08f89c89daf188c76ac5631da71b1c36c4ecd80f201ec19e834d12f93b2e1d692909d93047c4664ec78b6e00d2762c07900fa3a1c24787ed1d871f5c2584ec18d224a9a75fc3ab08c11e963d287ce9d770e2c2e24eb7823a133275ac5b70b6a00d2759c4950a9d2e9e1658ba69d0f156c7434eb19cc60daa757c1d503a60342756c0ed03ad3aae27e92a69d5307e4753c11f05dd3a9636c8e8d8c463a32751c6230db13a8603c807d0ab2158c2b589e11d0e272274fc5590db13a6e9e786b29d33079c12d4e978c6e27bc4f28e9580fa01ec7444e9384ea07f44814e91a7c62062747d3e3254d3a3603e807b0c6227944f78e898b56187a743c48f0a813a1602e87b126da4bfc9b8800b04353a0603f80e901a139fe027809c9cfb107c70f837f24d939ee73e81a31cf539f673e90a70356444a73ec1a9034a06b48554e7b834e06948744e79a6fa1eaa73bc37907da39d61e88d099a1201c2739c05b09ba206c941813686b300fc06f824307f201c20e5c29906ce4f840e583589ce315bc0cb4e6f807e0f841e88e6d9a1201ba733c10106f5163e2c7849b0a9d39960db810102ed398631d845e9cb706dc09f4e5783520bdc0984e518936158c2c2854e9c9b03ec0d7818102ed392e10882d905d5392606d804508860232723c6530db139162de86869c8701fc0ca4e418ae61b6271fd40d079d38f603d829f280d38ee2b684569c73) (ReplayFast.packedGroup 6 0x46968d194709fdf009c00b91a523e2130c1de947122de4e847f751f18e261b628d2cfe12347130c89d516f8192018c0138e5922db01a43724fef8e0e1b62795c7df09c23cec89c8ff8938b3fbc21d8f2a9363262c4d88391138944e61ec8027002e0f941ef8fdb0e2e51fa3efc4e11e760f6401380170e2a3f943ef83f128fe3f5a876c55b263d1f7e7f584e19e7613841f083f30716018c030946f245646ac87a8599227a0b9c06e814f033a51548b844e19e7600dc1ec8027002e1384a3f91f123e5138679d921b0b3244e42ca9449006e13f487685150a46130c43f86d9112a138490b83ed24451386311869507ce0ffc359882f105a20143ef84e10b8a18c444250ed81ba00dc1ec806300c20b9c36c913b22de0f9c87691a3244245b28b7c0dd00c6018487891a522de48860ce9454a277009c00b83c10c6e0ef289cc03707b2009c00b947f22720f9c89d521b806e0f64013801724360f9ca3f9220a437009c00b921b28ff130ca35c3c1077a18dca384471804e005c1e08471077951561288350a89300dc1ec80270046005ca2484c307820ef4091863724b55126030944907ce486c876859928d5512691090f10b32053c89d522f9f920f7c7de497d8d6625f441651ad87f248ba850c063235a51248d5509da13a0ff41ff922ea13b48a4200922c9e773cec84cd0991e720ffc84e4f3b9e76078e1f383ed214107860f181e10ce13ceea2a8f3aa8fb1ebc9b6928126e20024099547b87be3f6aa3cc5ab0c4a171aa3bc5b30ba951d6340867509ed50d6a1a8fa0a8e70d8419254718046005c92d8122a88b16a42e2528585464a122fcc6a9288917d62fc86750be944b686b814f225951be8fb83e123e551b69a48130a8d7053c89c54698d221b7aa33c23310c9519631d809908c1518e01380170c6618c41df54618e1e106aa2fc34d25895176064802728b1516e1bc841aa227068c88954598c6610aaa2bd1f11f7d515679f83e51e7139d600980051ce9514e30383c91fd5514631885d2a70718b49c1543f80c250faa27c3931f7947c61f383f323e139e673c808aa89b18e436c544b891a12ba8c1c6a7064e50a2737c3751cdd452e8a5823d2305512603183e307fa3e5aa23c23104663edaa22c061092613daa21cfc502a23d22a1fd073287e3ccc030944182923d22a1fc0611ee241ce839814f02aa41a2839d073029642baa1ec221261e04da465d25b119544c60a79130a8770d3c958943986d250de3cf8858a86b08c47dc5433a84e0f02a18c06307da08ec8d54f6f9eda08e47b7511b8476090c88d47e384f20b3a3c0c7e30f0150be2b486d8a85b421c798823b20ed50ae4448877079221fa8acc2370466456277bc63904163bdc174542980c6018416b8320a84f018ca12c5b30bed508e37f87af07ce0f3c003806ea8430a5c38c46e78dce086aa0fc37507ba0f3aa0ec2a504352f4e2418bd30fa144a6894823722453a2e15b8e8aa83702f405d8650a8331134a0bc37f0851504607a816c8a93152496a540fa59a089aa05c53902e1501e0d180f7026d500e1c38686a7fb0a7411053f580a60efc1e184c3081d4fce0c287c4a7e306a409b458f8ace10942c753eb88f60e1c21553e79d5e4f129f2c777102218623f7c8110fdd4f760a08324a7b3018c114802b01a14f5641788050b894f4e34986b2a79f124c9e6c6ad0d0d4f2e24b83bea7930e4c9e3c5ab0b894f162b785a09d4306cc750425384a618629dfc5b30ba54ede35684f0a76b0b6c08c82eea76718ec04c828ca75b0e841d88034883b006c20e53ab8c5a0d0c0fe82c104ed4ea61a78f04a73b013c05153979f22462c1f0918ca72b18fc2f44e399c7201c29c6d1cb20ba09a48ee47898fce1e229c4c5d50d060ba29c1c1fd0b9940ce04280810ad2154a816d383206610d48165383886e10ec8785381853a1e429bfc6a30d7d4dde0158226a6d71a1417553538ada4d4a9b4c0c1017e0d929b2c7db095d4d7e2ba845c937718bc4dd535d8c7a1b829adc7bb26af20bc35c53538c664cea491c62712454c0603f80830c724c029a8c521098d4d3603f80810ae6047c0ca53478d5213da9a2c5011d1d492e2b585151dd145ae344835324954186830826d22d53a3e74786e8a0ab09b41329054a0834104134915aa677021403f845ca67316ac2e3532d818202fc042836501654cae37493e31d8126ee31489baa653105429e531f891e12c2951c0850102159498f46a18d424a8a993c48d0a0612c2990c4150c3d4c7e24a8554a63b1b5c0c953118c6a0a32985c8110f154c1e3bb87ff0b894c16408861a9cef11b473b530184160a3a426c84d0dc1498e1a09262a5eb1a0c17752ed8d2e4bb2978d3df0ef51bc63788852a5db0bfc95386f510714ba601c806f258e099a955c33f0d2e0b4c1a392aaa5cf00a405f813e9d873b0c37452b39d8a12ba74dc6891d354ab615881ed0451170e1fc82410b862eca94ad30902614a461559256a4eb013c04f4bbb97962eec1c88bac89c3199433584e0a4c718a412587a9270e0ce2930c1f303ea1a1a92bc1e5045148de2f283d4a22703dc6ed50e98486465a855c2a3035a4dc2853c23303b607fa789c311027d09ee075827b013d3c3e0dc81769e1b1a643704f0b81da06cc0684f0981da06d40684f07a4a61ad2782c34306d53c0e03084f89e03))))) (q (q (q (ReplayFast.packedGroup 6 0xf841f383ed03c6488a347c57109990fc60f183f0878f156c24784ae83c73cec6f58861082e078c3fd83c707b2518c0a583d90d1e12fc46586d88d1f232c013801707820ef489d868f0b66509c8d186bb0a51232e89c86b68d1f018c7fc88cb0bc63e6a1e3cdeb078e148c4308deb078e1aec1ec8417004e005c1e094270a3a50aa1e3c85b0ff63cec1ec838b1bd613f40f180f3082e009c00b88950d1235041e085290d1e4a9c41a882d0f6a3dd4a138889078e180c202803b1fca06ac0d491f29fcb134402b81330e4600540318061237245040f08599091613ea7bac3d91a8244ec7f1893c9a83350444a47fb83c605246f58861082e0f6401380170ff61aec28e8523286650aa3fdc1e302920f640ce838b1bd613f40798417004e005c44a8d41078214a443e84d102661cac3fd868f1eea4a9c2398583105e156c2478f268d1f1a3c349942711113dd61ec8deb03c6052444a8d410a52134442d819d1e760e2c27e80f3082e018c9538835105a1ed492286e30dbe18f423a82a70bea376c44480dd0bbe10126a0cf751bd613f420b81e3021a0f64031924b1a820ecca1584dd09be22142fa86090c7a25f27bacdeb09fa105c0f1810d07b2018c0138017077a27842918d412856225426e84df0bea18f479ec6df248e4a9a79dc3d9082e0f947f1946323e13cde1f092229e4f4f5c2574deb9e76105a6f4c6770d0a0c926a0d24b10fd218620b8d4110c248ba6a0c3d90f5a518c7f186d890c33cf420b445383561374099441788a6218420b474984de35043848749214d3506137808890c321841ec946318f73cdc1f983f92459218684e859b2359105e2298417227e0ffc89e441788a601844308417033a43d41ff90f8882f114c0f180dd0076018c0308417235643d48f082371bd1105e22981e302aa037403183ff039a1d049c891e3082e46c2430c86108a60ffc0f1815501ba00ec6a080f3033a31ea6a0c06121f12186430845303c6043403090f501e6055406e803b07b2031c05b8027002e0b3c4d4922d07f250c490b806d077a1bec2528dea90c3114c0f1815510c12106119915c88a7078c42084531eea3f940308f4f033a03cc0a4813326aa1d04238c0e50399114e2298fe708e235044ed908b1fd535062298fe71e4e15bc1ec85151a820fc2793c0c5016e075a229c3d9004e005c22984a5095a3f5c1de856d1a8344ec8d6445380c23d3c0a6810d1ff635047938715016e005c7f4809d013618ec36c84531fca0fbc7eb4fe980c23d3c0a684fd021a21f443f85731dd135060308f4f01e6486c7b181a31a823fa290dc0c500464b527fdc4fd00c2240c4e0858509f121067f2884107f63f9a7f4c04102253f8e01380170ad63fea420cfe503c601847a787151fc604bc0a4812d1eea166c2cc8fe90db218d423480631f2e210490d8297054a3ed43298feca43748840318f97018e015c01293712732486c90f5221818e009403d921f84b63eaa420c0b7002e036c4208f26a437077c14e826b28a60882238c59b0e2a0f6429184709fc7486c2b58fe50e2a0f6436c863310f2518ca2e8fd7086a3f8a90dc71507b2486c2b6847188e20fc290dc87d07b2009c00b8879077a0e3c7eb44e18d0213320f1c4e103c60fc690d8fd71fca0fc47f5521ba436426c7f0521b87be0f6c7fc521987e23f928d2c1c52745468e03186a90bed45be0308f4d07b63d4a84dc3e528f526c61ec89b0939f15dc06480c500c2009c011867d0ce61b1c3208e5925ae13ec26e8801139d37a60a78de8a12f1aa427d44e1a12e0fe41f984e124594266137808ca12f13840f18f37a42e0ffc90e47df8c624efa270c3ed07ce0f8491181e39e6e13841ec8027002e425c3ef83bd0986078c1ec8027002e0ef426180611e5a3cfc26e89e10a46276c845c60f11e91f7e8458f3707b2009c00b90990986468c1e082e70baa19ec3ef509987b2185c2b691a4a12f425c84c420183b6080284bc7151e6e0f64013801728fd4246125923aa1170f6484587ad2349422e3d683d91e6e12fc8488f3d22de422a848c7ad097e45bc7994f3d87ce0fb48ff4f37a4320f640138023002e15b42b7856b077a3cdc0918f3c9e731a549534f378046005c0918f371e720fdc8484f3787d60f7479b4f3d9e7a426c1f09096a43313842bb859ca3e3122436c51ad8e2a1b621fac3e907ea3f5a89cc0c9018e009c72c93170165428626e88f49e773cac9438f3b07c63fe2200d0a12432100490e50a187ee46b27fac3e107da0fac9124f2b87d63caa79dd2871ff93cae1f383ed246113861ec8f3b09c23cac7fa83e707c20fac8509139243d42867958ff509c242828b8c1df0e3142861f583ed07c200dc1ec86d928c648927facf3b09c23cac03090a11fea0ff48fb90f505ce054ca3391709feb00dc1ec922907e647c490c4fef853a4d8a795c4e11e760f647958fef1fea3f9c7f283ef23e23f5a7facf2b1fde0f6490d8ff507b647c47ee521b9e563fbc1ec83e307ba47c47ed51f38dee1f528f8d139234b518c36c516f804e005ca355139804e005c2628ffb8ada0ef27fbcfeb07ba3f827f7c0c9018a018433e86730d8e13dc2c94707a2de1c1a795cfe91ff60fa47ff47df89864692270c4e11e760f6401380170fbe3cac3928ff707b651fc7ef4f2b9e7613843ef913907b2165479583db1fdd) (ReplayFast.packedGroup 6 0x53126c5cd8b0c5e189c6234d8b9b1618a4619551583220654074809ea49b123c9265513803a00cc1de49ef8b6627baa88c2c106d121de0f188769d1f1a2474753618ae618c42e9868126c1390e0408e42aa1f1a5c34a8c7ea8cf107ca3384faaa1b0aa412d411382264c0c0e6550b8f521fa4926550986fe10aaa83d5070c4e18a461f550798c618bc6d15439a8721b82a82c48b098d540e2bc9468a86718dca19550186fe10ba777c4931ddd53fe09f84faa9fb18f432b54fb96b618b457554f985822aea777c5191ddd53de32785f50556195aa7ac6ab0b761a1aa79c04b01d6026a04bc571012e0ed423054f18c122e62a77c38b099953b692986b2a9d7159424a84c7120653a61bf94e780a60efa995c689265553963548686a9c718943148ae8a97b1894a5e52b7a56e0daaa70c565092a537e02a8051099953761a7925ea9b70b0492f4daf9b5e15746c452fd8c7e528497e8f0ca9b318c432a54d79dd614a2a6ac6551fca196aa69c63d057a1962783c6251e0e4f1a9b1c625294217f49b154d18c5a1eea9b2d365278d3fa61c98fe926cb4d9440554cf8ab6157c6c9546b868651aaa66d49b083d532e3f3879aa99301541e054c78c7e1a6436f54c5891e4acaa61c3951d5553060fe9254a97f09241474ee18ada3b82762c62b072a3b12a5ec629183552eea009488a97311ec32a54b78ada1672a48d491101511262af834308914ee62af87769d8f16a434993b8876f176c2ea83b71d8d52d615e865ca96718f43e55401a8021972a09d4130cb952c63cf93fea76f126c9db54af81da382c16752b38d1a4acaa56c38b010e1182a55c6a909e152a63048fe8a94f18f432a54a58a4e1af289cd49b08551f2e15e865a88930e54313868d0f821ba489c87cb0fce1124136909aa8070e14a0154a3a8ee17d432d909d10615276312949ca937033c05e949aa94316bc31f8618a6bb4d7432a549f8fce426a6cecd9d0c5a18ac61e4d9d98ba18bc6ce549d8c52189c61c549b859e523aa4cc2bd0515525e31386251b3d525692986b8a927189c3128b3aa9231f6c25b548f88f61962a46c62b082d522e35485f0a91311ec3285487869e3292a42c5ab0c4a520e93d85c6a9030aec32c53e58b5618949f2522fa45e13e2a3fc60f0c062f7aa3dc69b0af24deaa38c0cd06c53ade2b883b51d6d51be1a3941e935b078c4d6496783c6259aa35c34f283d519e066813ea8cb00bc0188261019e387aa24c0cb019a5122a31c1b906c151561d58e5aa8a71a042f84e898c4a3a229fec69d069e1b82777c6a509e119863ed880a8a833bbc32f86610c3e1fbc2a04eef8f523bbc3f493fc8db7010436d41f583ea079c2ea544984c200cc70f53d3a7a6214aa19c3ab277d50c62d9942a9d8b3b1425a542b8d4617c2795c49f0d0d0fee79583faa3db15e48f6436d92120db237bc6f7254d509e2d7863f0c41508e1a68d06a83f3ac491f540b8756102a9e9d3e30fa94f260d780d0a70b1eec41787d492fb178c4be53639d224f4a9a8c69124a94d2e41786b29167078c459523783c6264a8aec68b227318942d58eee97a703845e949b98d3a26e271ec1a51c7944a60709138882f17f420b511b81c2508a82ad11b2251410682a9040a1570174855443f81ba10fa180c0e1060139ce0d58e72a13718948ae5099808642627fac3ed213510067fa8400a42f069ca054fe98c4a4f22788c475246d379e06d8de69e170ab478545438922150a745c6330cb938b606d8e2c90470a7c411481f81ca207a3a5c46d0e95206e02f881a902f00e440b4e698ad64d4272fc1ef242d39762328fe89cb715d4a324e55836205022e5c6250b95394e0de8e8a98d30d3c958483d838220f24e7c1011cb5099e06a82668e4b01e403e8e5f1cba01ec72a93fb1ca63c44734867b0ce64d8a388c6c702fa00c498d80cd1c3e06e40594707804a031c1308023018a4b5c9a580610c821c4407b8715004e1b1c0648e1f0dca11b438380630dfa0a5c4e787250b2613440d180b3262e4e1463483648a9306ec2a449238c5e248a9eac45105024f5404f801d003e096c067842aa83b179437353fd8cd615029eac0bb017a096c019842aa6c717942fd83c4a63f14842ce528783ca089a917d3b7087948ae28b84c6a4531484911c495103948863b48272a43f18040fe862d12b1486e155822ca42f0c0c1154e7583ca08aa10ece75043947c634185f6a3c7053c94251e181be1b9a8dcc685064146c6984806e8dcf39d437351ad83be4ff28d1cb09067e2c628b7c33f1635452e2ad914aa2bb0e542e5514b8abe2ce28a0c56b099144fe07685a2a27b0f9c63d509d8d5616cc2f84f2b9e564a1a1fdcf2b1ff20fec7fe4f2b9e56427289dc39507262eaa2a4c1090a9144e61fe8486a1e32b84574839515c5429e2b184950aa1422e0dd87c49ff716ec01a497d8d2225f27f4c377086a106a3b2c1ed0ec91536084854d25a921068a5823710813f9631a82ce9fc703b40eb8f75859e3cee2b786c09bd703e4182813e9a830aac11448cb809e026a3d2c3ef0886036c23383750f4a499ca0f47a587de110c02280db0a060e643d2848290c318ac2e244178d2616a49ea86b487e31794a0e41e383c6105c1ec83f128c6105c0f183f100c20f647f186410db11fee16b82ee87e301848b783e107ce43c20f1c41707e2)) (q (ReplayFast.packedGroup 6 0x196aafac62f0c5234a2795c6a91e5545560408034a09f41048e0904f04de4552989c085262557ce1a7834d17d557c61a6833a97172e2c2af8b8cab2b02d406082ce82eb05d4aca55ef855209729e6c49b2799379e0678de6abdb092c19c55eb836e0502af4c2c1048d4c6606593189bbf377c75255d9a836384aaddc0550ba554d631885d49bcf02f41674045808a379aa88c1e704bd4e963838193032e02043af80fb274a014c059931386fe00d2977c0f30265499615982608ebf00cc01786c725aa4c4c066871f9cb202ca35bc3850851044631895bb022215cc08f84cd0cfa560a320c321063a06f40a04535abba572ca9a442d86865442088d5bb0c625764ac1867b0cfe1764a95820704be10b408883ef85ce1eb2088c7170e26185c088872107de12b466a8d6904963092088c7170e2604440ea85990a52027c3af84d108661c541ba83db079e499424041118c2e011c38b856f0d6e14d40c892ef0e2a190423383db01e6052424381110e3e1f3aaf3c6810aa9557605c955c8a6f4f7c98685370675579615b8228a227137488955e3a836196a9adc68926b5578619f834d06d5577e1f98246abbb0b5c9e655db884e115a41dc83b06355766add95d78c62082c2ed4fe787be3f9a93fc569094605d493f959baa3e155293fc5692b361544215817524fd57560b98550a91f523c20f55d383c63ec44745159a4ba57148ac55d18d5656cc34355a78c62082ca3b4c89ab4e32228acc11505d52e1e1a68c668e6b2e1c39a4fb19f623dfc8ac9146ab9f041434355bb809e18c4add8ef301d6027c167844d055645b4ac155cd87ca0ffc7df55cb8d5a3caaae4c5d50d0616d42db82ef2b8f045401a55c585b20b6c01a55bd874e56f2ad9c2dd2b89565e03180c72b2d13ae27584e70d0d3ec6ad98fb0ab8b0b7c01a55bb841656eaae1c6510cb557067ac84dd1fd52e1e1a78353170d56fe0f188e8a4934b4c05951d58d22492288ad1d524220cd488a4f3d8d223cf2addc04f00fe18c4add83a72b061c1cadec11f2b6932266688353191156ee02780990c6256e61de85b50ba956de19f943aab6b4ed417782d9006956ce11e82311f2156c61a3833f283d560608f82f09a7b560469e51dd9f92477411b9196ab5f1ab424f82df0d0d56b62b9923d006a045c26455ab85e20bbc16b8328a6bf02649af4e25869a389291cc34d24713ec68c091591f61569602995a5077956a6662835318f9569e1a7834d18ed569616b8846ab471df442955a181fa03fc343559f8d4617da75fc5751d7d564eac9918104763ec2acec5751cc1566e2b4854ea51f0b4c10a928eab33040c27b559780c203141b0831aab2b128c2a855938472090c7c853d3a7a651a2ac1c56f0db129deac195930a1a13fc53b55839a5a34442838a749a7b34f469b5581ab061404ac1850f14ed2a9eac085010a1e2a9aac9ca710a06344aac8c6911e0d563e348868b1e0e12ac9c2558dab1a14042878aacab0734b42848a74ab032a7c2848da4aaff560cac04dab9b5655fc28685031ae5108e21192729a7b34f42818a7e884739f4211927895472a8c285850f15192a8e6b4851115452a762858511153928f6ac785010a1e28f2ac7cc410a1228eaac6cda90a122a8aac5d58b0a1614046b8558b9ad214146d455899a221414696558787265272abcc88b2af1560eac18aad09fe2a32ac2c6a90be5560e28685031ae156066d48aa30a0e35a26d5cdab154a141c6b5557f951e13fc557557d989231442818a46aaf713dc70b84f0aaf315bc1d492d1099e125c2b785a50b3a061c93c8458aaef078c48a5575849255d255acab50aba2a6aabac4130c3d18662d586188a6711ec2995573823e550a94bc579252d32762ad855f193955c609790dca6bb1a44428935caadf146c203556d83f255a294bc491252d55ae28d85a4aad30ca41745567a7d204342595565a86e1b82ab1c52f0f9d558635194a4aabf149c2d2555d817a164a6c6d55d0ab615746c6555d9b62157c6cc555b872218349c155598ae61322a33d53128cd542e2ae950aaaaf1aa43438ffb8b723feaa7ad4f5006954161c59504aaab1a5ca60555387461332aa8c055077e00cc10853db8d3604bc63484e3a7b6138aa60c5ab0c4a530237bc6910ded5256a4a85c6aa470d0ca9155458c4a5512aa7c5171dd1553602a8dd2a983182ca60554b8ed21e62aa4c49d0b725392a48c3952922426aaa3c62d0c4a318a3d0d3ef09051c163d08704a67307f499c86b88f6f1a2c3db55458d664ce69299338aa7f20149eb93392a7e12c2aa1c32905d524261a189091e0955061a783688f871d4c3e185828a67021429944058c1a01ac2029382aa7f04349f4553d8d4e4b6aa9dc38b08bd43460a590d0a93f16ac30d549da4f64f1a982c7770b564c12a01cd3f0686314a405c47b2806387a3f7c7ef0c31198625a8661278d1edea4f86e8880b202c3db84049b3b52746ce5539983207f45d054858d1652129b2c39526c954de15c940ea49349249535535893a4972a99c105028552c6a5886d0aa6311e420f552f893a1a1aa96c4130716115aa95c11b041e0bbaa94d515009e0652a93c6991add54961d885d6aa470b04a1d552183ca17daa8fc47908554a361c7928caa3b16cca45551b8b66175a9a2c695268954663189476aa2f18c42ed54c5871e) (q (ReplayFast.packedGroup 6 0x27d444689e7120a183420789aa911b24144f380bf005218344d582f50282275c4468fbf1e9e04bc35d92db127d0ede31b83b6ad6f18dc2e944e18ae20ecc2708ee2a9db53b49e356b58d8e33fab59c28f01d60272ab2c34d2aca5782b58c59d2d5f1b5c32a5253872a4f1a2e4d2530b915ab628d853f8b0a1672196c32d0a7d499e23392672c9539e606d964b086e39e2b55c0e122355276312949c9d631a5c75856a9a8261952b53c50f15515a963278656ad471aac19256a1986a486c32b569fa32e438417b91eead3b0cfc1a3923b06d20924a4c569b868e0cfc92f5599ab3255eab4cc1fd28f10e161c285471c3d56261a095889bb300746ec40a38096028ab4bc033044d5a5616c82e8ad2718e42ea56458ae20ecc26355cbab9600d2a09c47d282550d624d86b6a30f0854b224d4d983a35341258ccca2a34544a1a8f88a2a3454411b823322c145468a8823d230d5a461e18521077d5a3e02c805b00be3d3a7d0c23f04623e82162d66f047a0b12271c69b09c61b8a089c0f3033a044ab2cc5732cb15a3638f837f01655a2e925856b0a2a5a2602984c6ad0f0d4c1698338a653124499456858c6e176ab41c573099948ae249922aa3cf479c2f19188884f109c1c44c85999a0d4c642541d88ea5072b40c0d500e159fe15a8260a78348ec1a393c0a44f15c426751b5a44e46a42ef91b4a44f178c2f09226a6ef4ddc068566f807a59bab3ec24300e559ee01e806ea887510c0ad814f21b959e601683beacef03dc099567581ee05b2b39c4790a96505ab38c1c50ee315ac2d042c58ee20b12b37c23d00d959b6a758554acd70de423683d0acd300e4037566580365992b33c2d3067559260dd8176ac2706fc0a24f31ac92584c798566580620efab19d18d05ee479ab18c6390ba557ae0f682b1044d4e86065813ea63f1a8c352822d019605120c8c1b103213b4e08095ea8e33003400987189d3f049c3fc4c3b86fe547a61cc0f9028530d615c822c9867161c2ce4b6b8f3e0dba48dc56b263d0bee17d8b6b123619cc35186a9187e30d4305860f1872308c3ef8631075a0e2c6198e9f2c65246e17d8b6b12363b4c61f860b187630e2769c2fb16d6246c61d8c390c1a55846114c3b8c6254642d9865d106217da17dcb6b12362fc461d86050c0e180410a8c3f184630e4a5282f5186a28e40978c130ce619d4a28838b075a0d3c77c8c3305f6156428196310ef5246e48d953d187d246e5b5860518761aac5b5891b186a4b6c61f860b0c1e30e461187df0c620e2c1d68c332c6615642ad8ed3186d246e355891b25b630fa48dca3905ae246c48e8c1316d61814305860f187630e461185b30fbe546429a838b075a30cc600850f067e4e82b31c5b90bed598608f92c0acbf1a4c31f86deacbb1a042a88555070e547aa17c6c7285d596e23c8428aafb047c4814a3d947a55f23fcc58302da4cd43fc5659a47a131a42ac80910a9595e24f84f6a54b1b1c9525655a4f213c2b29c05526254c163459304ac671404b198ec0a3c30a5c8f046f18d3a1bc495856519b9a18ac6d1564f835e05da047c46d00be01f40d1940926fa023ab26c0e70909070e02c81c291b74b341154289810601fc14488daac9711b41bc83ce99fb06ac67e564982aa053c833513181be01c286fd0df22623f1ab23d48d1109591616982fcac8718f479e497d8bca25f293dd27b10c15906031918d09ba4652b1fc14b02923ddab1ec06300c21a0c33a8320ac77037c06e836eac730b4433850ad80c601847a190c9215a09040aa90b705ce4192b1bc2d3068e0bf2b1ac625100a4bec4ac949f03f2092414544bb8d0e12ec1775633905e58c69eb944aa8531aaca14559f8b66018cacf562f8c6258b61d693be9cfb107c3198e7cac570ad4b14d26104c14bbe0a492eeab3b0264ace46198c4a1862a4fc625293d4f1e31293c69dc718dc771509981b24262a20c563288105d62b48174840b18e4102547d81f239523a4c0d50e914d3e02d934e8397067c0e5482980f220a222dc05b28f9116622d86d708b14bbe0ce92eea2370fcc01f806e9cdb053c88d83e72502205400880031cd9534634594d0ac4f1574374528b80a64a2c09156258d2a1424359528d8abe4a32b11c0530779588616d82eaac3f07e42e64eb19d621ad2a09c2af1e114236a0986549f8b42347e2814b21b9117e03f808508bd587604080850aa93f9e2008fdd1fce3ff2a3ac13b28e9586e09d8320ab9756ccae556198cee19e408556178b6a0e9c2e949b58ab6157c4da55b9ab72176ab0acd190c7e346ab09c15502923d1ab08d3230165583e2f78686ac1b0d34524549b83820d820fac6ab0bed0446088949b041607d2adec3b92b79582e21780b2840b16dc10285d4ac13193c1305607835e4b52b02c41f016507d6318828f03ea580aa97c5b72a6946ee356952ea2e745cc7fe82332375580e1478291059609828acc20f22b145560cb8193022a4552b00c2d713e557fe12587e0ab13092c13854cdab1214042858d12a88316143e35073a0e63dc4a208f32a93718c408894cd24da49cc1d2949b1cb2496aa66c6312b061b1ca6695fd8166377c9cf440380d6100a9d0c6c70d224a9c41c879f105e4f5cafe95ff069a4e841b455ff98060f1c60355fd982a0f1c60c55fb874e125c26655f98c5e18a467355f79bce) (ReplayFast.packedGroup 6 0x1944a5294d9134901d6042808100ea158c2a94075804202fc06180b501824ddc11d885f06c60214041808100ea44148be917b0a72254c4ba8347127101d601080bf018602d406093770476217c973808106c639ec02c808500fe01d417a910d221640dc852910908de0fb406a84dd053e1bbcb2542f5a5ce030405f83630476008406180b526ee02142ab919d2182466c29c84dd07da267417a89d090bf030405f8363010602048bf919f0aae443a1a5c021017e030c05a80c126ee0214014808126fe1afc3528751028e164c328834b0476465485f918f220e46348cc85df1ef50d2e05f80c30b2603041b188e511c2238c47d88f7068e47b21a4c23b048609048a2424d8496259201bc98911b2243c4fe808f048608ec02c80c1016a021403f8075010600ac4768965006e0b3c494824b22ee47148e1904d238208a41f6846d06f203541a583490bba4dba01bc037018202d47ba807f01064c420b5c5e31fd9023e0b5808f049a4c04041953d13fa243c4b2892904963e941608988811f023c126d595260205aa047d369011d036649d80d91e36099479040d984d209b47be408f810a01fc03a8083010224b442f894513fa26249738965120a0d1c7af8fa71e463f3c7d98f4b049a092c06c846d034603dc0478753082a1ce40b6492d82d6030c060892d0ca218c432b492d818218c44964905810602047d589051ec524b62d986a30bee4a1ca3b48ff80fe020c827488d8cf247c23a8c085010219dc2b18554881b18fc8e9416b881a05ac3a8953d13e91efe7c982351f011d46206816b0ea2178c3df86012a7a243a3dfc0c1017e00ac4ab836112f60d341148f92881b05ac20687508edf030406186508aaf0cd44a3834f12591036060802b045e02fc1b2840d128227c44af85e306a63e4a206d2e7018200ac11780c30106194420685570ede178c49f835312b51dbe7c686151f45155e7d386151fa91036060802b045e02147e78f511f3246d417b893e82d7030405f816b081a1aac1b2440d8f7e10342ab812502d61d4406080bf0ede1a0427d836525b602144f189fd13ba13747f8841526a626fa3b7c5f70ede05aa3dfc16b010a02042b185550cee1a042fb876f91fe26ac35f89ed121e18344d745578bba1d44042807f005a00642ab876f1e2e3d44206852b25461efc7a689ab07811efe1bc846d07be10eca3083d0881b1dbc3a880c3017e00b400c85930e1a1aa43de840d0a360f047fa89ae881b4d4c20647bd8926145427b476f82d600b43b784ed09d21ef438689e30f7e4d4c20684c727ea3ba2206c9cd13da1d440168019078626fc2068395135e0fa47ee47bf8ada15ac44689fc8f7b0204a20476f818602fc04280290102051c2c983150ac6579c0fa455782d6021404180810ede3d747d68f451f5e14e42ab476f8ede05ac05f80290f7a04fc04283091f811ef60b585570ea202fc01487bd082a1efc0a386ab06121afc4fe47bf93ae155e05f8029027e021404086ab06120c540fa86810aae1afc4f147bd8ea20de4236816b0bba02fc01487bf131e106c3de936d27320f5c1e884d107be051c1798315235a3e524c7c37908da177405f80290102275c0a3898f0eaa50341e883df1ec214e47ef49d786f211b42ee80c1017e020426883d70f624bfc4c783648f7f1d441bc846d02d6177405f802901021efc4f383d913ae0f424f3c02d00324d4c1df49d78f624bfc09f898f85e60c548d68f5b0a723e7a3dfc37908da02fc014841b0f7a4db46fb83d68edf17743a88085005a00640408f411eae3d4429c8473034e0de43b7841b0f7a1efc9b6873907ae0f44a0884d307b20f7c7968f551e9a206e26183c08edf02147a8807f1e2e10dc7a9416b8bba1d44042807f00ea020c04089d713ce4b9cb48881b1cf605ac78b8f451eae3d4414f847306f23d4c02f80db0edd206eb48870d2546206c7b28083010a3eb403f8f1f005a0064ab083c1131e3ea27b2c70d2546021403f802d0032020419a8f191eca55841e08f61131f11647fa898e90371c34951802d003255841e08ff512951c3606180bf1a12164a0b5c6a313ce4b9cb4885dd010602043868f691f5e0cd40b580851fe20de4236802d00320f441ec83df1ece3f7a386c6a30bba021401680190106020423984dd0e1a3d947d6833510360f5c1ea837507b23f647b3d2930781206e04080851eca05ae3d5933502d51c362ee807f0102206c3d593350e1a3d9c78c833501ee485a386c81b0f5e4a0426e808301023d7407b940706a61c327b3c5dd10364db423981a900be01d4040829f1ef64dc406d8f66ad2302147e7807f1e461a8c01680192ac24a4c1e08ff51f9611644c7c43b131d3dee0d180f70a72206c3d5933502d9279e35192da93af27b4487860d135626ba386c08301023d747a28faf10361c3490b493b9e3e3dec1378fa4911b27344f68085005a00644df83c3072a10547ec4751911a1d440408f6301063eac4b288ed120b0cd47e648ff818202fc183836491db030405f83608ea31a8c35f8327018200ac1138f9701023d8c0418fab017e00a409f835b1e9e3f3419a8750911b22344eb88ff0c0217fc4d588ec91ff2414060802b11fe08a47cb8215064e24ea4ebc9ed0c02243a4d5c02d00324d4c20796910815241635f80c3018200ac3538651045e3fb42f08f96911b)))) (q (q (ReplayFast.packedGroup 6 0x4032054cf1501ba404c054900503762692412c8251eaf57ac03d900c9d43037426e84731cda406a054c0a903323c5403c90170bbe11d41f686eb1d4209040f290089d4303dc03c819901960d52054c0cd0172032c0628f1501520a84153829b201a404c80781ed1d4206f40dc9007200640140a793f9201200f4120883f1eab0bcc1134f5381c2070a78dc1e5201200ac012901709ba135c80f901d1bda3c6c2cc80ee9ea30a5478d900e9e8b06f40a3421d87da08ec2f1821c9e8357ac8064f3598e609048049011061620c2797c0ed0f651e562ee901b0562403403d82ab201e0ae4811805b0526033c06580e708d61c6ca048795266a192c30a86dd2032407c2c9852b0a96401474b833502e1003e0d4805b05ee3cb49b8938b2732003c1104f2d8012002ca1e4f21a0060c548094f179e2a405c81080d3007a0fb412080710df21c0478b8775201e0a5413282c69e2f406c78b80ed200e406c06980b926924cbc01e85dd00f6381480b8301100e13440088f21015e0a7c1509013204617b42f78f2d2006053c26e8131203e0bcc41e4f2d862a051c791c1032b9d3c8602c88250f22400c0cd819f200a404c18a89e49e3f3c5c80d4f1ba0363c5c80b80ed200e3c540a7901b01a60f9c710967a9e2f119c80b4eff829e04fc8014c7b89a2137463d4e678356069c0d09003200a399c8034733a65e27b439990170bba3bc673d83d49d8b40449a090089d1b197436b85a49cf70f9c80d4e6b833e0a643c84e4380f60a7c9b84e39a0220c2c8054e29908e3a32700d0111bff0c2c8014df7837e05026edc5e3204132163348f15176208f401e8c7298f7051c80141ef83ca07bc1774c7381c201c2638c0e7090d2ec61f38f14970f0c2c80849f188f20e124f6c3072021279e03d917093bf08e481049dd8bca11d49b6939907a2004c1f849d781ce0a9411b83e7283927460da901e938f11ac80d49418bc22504000800b1c7126ae4d59010938726cc81049bfa55a40324d9c9b304863c524d9c5df07ca039c23389b31cd60f424d9c0e707ca119c4d989b58fa2121a4d9c00701ce0f949c880711e2926be233901a935706647788144934b1b7480f40938126065a4ced4231a95263e698834d19dd25fe4bf8c8306a6332a4bfc34f069a31c244ecc85069e22724bdd5f317da0d4c5fe4975a25e3dc40a990ae89eb04f435684f492d715a4aea495f8aea115a4add12d1f79255e77f909492a7254c84f843b2035254e22184352031253e0a78134929758447f14947803a02724a2c0d525d12506152823b1c1d24fe0708e289277376c22d8011079d24864909165232e08cc7e44921924208ec11a8f7e9243451c1208f9091e7564c8ee45458376151498d48d3ac1a292a467d0551ede3dda464c23504763e2a45ec8bd222e08ec7b548bd848208d47b648b78d32559242fd42d10be3cfc11b908090bf217c11c8f2e8693454445e8349116e454445e83491ef9231e4638b410a1a2ca2463c5070a062c9a460c34f170d22f68a8823f048208d47c748b784723de2458c33f160922ae34d9526914f18ac61148a386862b7a44ec34d18e5221e1f383db1fc1218e313950a8fdf124ca7246678d12497a2e0c41904e5063e2468501096100de31b8886804300dc00c85c100fe00ac010802d0ade455201bc0370b82228c3f788b12546063c06080bf10c622ac460833f0a1e199c453835b05a60d1c976941f0292053c79a4667a5462304363889d05ae00dc305860f0c0a232445b88cf0c624c044f793bf2866122c1c586672565228e45188f3006d228e4909353118e22f446984150106021498088a311a622ac1258eb9127318c442b4921a602231c2e09353003200a409180850106218c45588bd11a6228c20a824b210644940aa8fac831f008403f802d003200ac2ac818f22aa231c2ae8920831f01fc04092a30fde063c460855f12434d4c45e48ff8a421692479c8c90c162272472c3ad124239a2443c5710766117a43dc3ad245521c64a9894d082a257a3eec07f010637fa398c5212281199e4dd892305f5170606180c1017e02d401681d70b8218c41b0871f2b05170601b85c112f6182c47245c191fe02fc05a81d70ade390c08f810d006e221c30588f311fe02fc05a81d70ade390c086811f10e20cfc9a98905038a00dc34485c1110621ec2478ec48b831a242878731096212dc33385c11d1d1cc63ee87db0e621f040b186231761221e44389df0f92271a496c6d10f3e5782438c871006d0db619f836c920b26d44e1855d136521c64a788710f92254a47fc0bf016a075c06080bf006e00b400c90330b324a8c36381c51fc64d4c32d8ef3078618f420883fb129625ac348956491f715a436386c08fdf4a8c010807f005a00a400c802b024615a48aa453d882a189c3f7853c91ef021403f83ab08b1238e319865490bf08ec12190768ea30c9c99680c1016a3f9436c470d8ac61b62377c6350ca9165634593e48aaf18c4846440d849610321a5c6790d0617c217ad12b029e4352047c14b211101d61f68c7a806f023c01b953d00ea0d2c44e88e111ca030405f80b500fe020c17a82e706b6238c1a38e0111fe0a2217ac56f1c8501d61218021010a00ac04080750aee1c3417a855724821cdc2ca85548aaf24fc4bf95b712b50bd62ee86010c0e1c343a880c30182) (q (ReplayFast.packedGroup 6 0x76405380cf00f20c6407880310e9a4e6499a8f7b26e1019e1b286eb201e0aa4155900d201605c43a680670bba26947f7406782e21d341b286eb201e0aac805805d0202401415690130552403419a81df014e01e418c89c72812405c2f283f11e2a019c5354171820240141b286eb201e0ab480982a9201a0cd4155900b03be029c067831901e200c49ba933504aa05c430a8f788dd7405c4ee900b03b23c5463a9011020240140818105063200bc18586eb045531d6121902093bb277c0ec89dd203e11dc63a49c39386406a63ac0a700ba0404802807906324dc49b693e125fe02a480b85e507e20be400982f307ae13440a249dd938e076478a80a700ba0404802807906324dc405490170bca277417c83eb05e631d480e40a786ca033c05d8101200a0c640118029014e069c0cd81a5203e401c8098ded1e160adc8118f15201e402c11b90171cf650727b7cbb1283a3c5278bd00b134b3dd4810436586ca404ca0a901086cb040480280f1005e269478b873906ca11f423d8f6f203d0d9678b87391cae04048028365201600bc7b885dd202e40847ba89ab034a0c640788031066a279c7bdc17108da3de62958e1f20313dd611d8f149ee319444d24f6fa032485c19a89aa9ed3387c21585670aa13c5e72b8101200a06941b2900b00ba01e418c8f1f0ea526964d28e5793a2406a4d5c261201926968118101200a06941b2900b00ba01e418c80f1006200bc130900d03be0cd44d582550c2a40644e387530e7205c42959279134926ae03c831926ea271ca044365970e0d92375ce051ed6408c23a85dd00f240841f689ab0dd5394e017822886cb00bc11343199ed20a4c01782271ed20c6481182a7026904de729813686333da414980f1005e3c5c23e847b2036405c80f901906ca08bc1798bb10632400c26e8cfd1ca74a0cb254319805e3da41498365045e38140828319062a404cb158e5686cb3c5c2ee847b203211f480f90171ed20a4c078802f01520984806829f20260d9472982f31ce739cc8014f179ed20a4c0118029005e02a40688261201a0a7c80982291e2e3b127b5c5ed2c1d3da6805829d201a0a4c01782609ecf0a4c05493a69ecb393c6384f6388d224fa7b0c0a902813d7e0d094049ebb18548064e57853e40324dfc1a92722016c4e88e43201a1be4997800900221e44151900b1e2a395c95648078352016c4e8814f1d423d7437c9391265e4d240988011202e119c4038e430bba26fa7aec9d1033201ba750c1a9000e000c01e813120121cac948940d1caf177440390169c1f08dc898476181520d6a22dc0dd02b601ba162c07b04ca4baa150c45b079d02a678a80a9203606661ff90208153406c4e880a920160664234901f1e2a3a5c15041999e2a3a84803901b13a202a4805819900f200040049005036e06e48019013029e46c472b41999d42401c80d89d1058a02a48058199204208ec1508e0f203e0a8c809876100e63d6e38187d3103d3c6e3e984829d43406c4e882c50152402c0cc81af03663c54802901300f20a8c7078e97847640824e8c0e11e290b1678a85dd0152402c0cc80cd019640841628651204525061ed8df88f2f39b478a4761836606f4803814f20051c8e14e879685930cfc9e042c584760a944a042a18152402c0cc81bf038206d4801901323c6401a0f7c6d70cb9076606f8f14815302a45c381ee826b27b480940a9a006032c0548227026a0bcc80b8f15029e401c0d781b50366401474b901f2026076467e40a99e2a0a8480380a913a10a86150900281530794804803d03da403403d80a90332401c0d99013053e408480d83ff01c211a40e141d98e461cac9ba940d058a07640f281ed20124034411826304ca4a6c80742c58452177480b902108e60fb41c242a19e2a02a406e814f0542408c09a81e5201200f403686f926920b140cc81b91e363a5c09942a19e2a053c06e8199138e0b243b08001000600f49a7900905360a843cbd00f27f240323b0c14f01520b2406e81990ec201b400492948ec31d8402c80a903320374164883f2686401415381b9202502a678a80a92006032c8088c3506164a1a054c0cb0f2e0bcc78a80a9029e01ac8038c35035e06d492b8e97203e177480b8cfd09ba11cc395940d07a91e5e065822703ca30d478a40a9a0423c540cc80cb1c0a3a841208243203e4024808900f250e0c2c183830305e60c3480190130152401c0d7929b200a3a5c13c8797201a1c8c19a9335242e05c436e90190a56202c8114135819608a48109017044e0bcc2ee81991e2a0fb4750901f08e62e1c80184dd070a4a0c09a4ea1837e07040da90030152401a61ad009048240823b0c761029e400c0de9013037e2692415c56b09991d8680381b3202606d44d2438589ba0f52164c2f303df032c0f78226858b4084054cf1501ba032c16280a904824024943929105e6177480b83ed1d42407c0dd900510561cac940940d0dfe01bc0038807203502a616280a920463c5406e90130332033406580591c0a0b241798831201200f461a82272bd601b42ee85ef201a4e4496690171c8639dc2399019070a407a164cf1501ba405c1f68ea100e6407c37c81bb269220ac80242c59e2a037480981990196403c14c836704860b1417982c926b10b1678a901306ce0a6406e928720120b1413182650ec2) (ReplayFast.packedGroup 6 0xd960078f6086ab119c1ed8b948633068480342c5a04611f480f805f13a2118c0f281ed2012403414a82c51cce0be60d581ad1e410ac6710807084d702a40b88744843f053c7004171a43603b4803901b02cf4044179830b060e400c4039012826b00f4069845b00e2401c11e80ed201d042600780a909a2135c8018315028d017615589dc801f405c4d7901b001e0174803400fa02e04d48058bb10052008c00790230212407ca09900f02ce3c546ed91e082cf003c81181352016042480f80230052017480394131e2a08dc807405d9cae05c480b805d0f2e400a007ce5702e2405c02e90032036003c3cb9006801f087c0078109203e008c0b3900f203605c409a900b0632405c2f280291e122ec478a84791bce3c4411990190f6240243fa82791eba192a10fd01b202e04d48058e5706323dba0b3d017026a402c78a89d72035003e0b881352016405c02e90030632395c0b390230bca003c80982ad09bd059e0b8813520160174801831901e20aec15a9013201a06a417b816682e3395c80b805d2006135c80e8109203e05c40ce875282e304d48059017043e404c0b882ad05660aec807900d204601ec0ef85e513be50820b8c17105e6087c3b0901282e3405c268813502e2402a10fd01700ba400c268813520160bdc0b8c17106f2376c18c81352016269417c41718212407c0b890050152033c10f807d203209562a58592843f0954807813520160174801805b06324dc49cc821f20460ad480689df04d5087e80b83190bca277c10f4255826a402c80b805d2006016c18c82af0552408c80685e500f64bdc8d641358212407c80b805d20060d54803813509ae166480e41359e2a09542ee805d2006016c09a82ab201e076418c82b1201a01ec15b901303524dc49b68ef1202d0d5609a8109203e0ac480682b9204601ec18c82ab201e076402e900300b60adc80981a90e3605a41aa937126aa033c07880a90862205478a42558212407c09a82b1201a0ae4811807b06320aac80781d900ba400c02d82b7202606a438d816906aa033c078802f015210c412a435582e2401480b852b0a961d2c80c413586aa406c80b805d200603c40178f1507ce394c2ee83d50f5e4a0411382f327e204d21aac109203e405c02e900309ae40741aa8f15029e1d4a1aacf1500ba400c80d8e57063203c4017836506aa06a4809802f13b90d9680b83e70212407c0b89005006201f4000901900de11e42a584290e0610cc78d4109805e0d948058109056e3d541b2900b00ba400c0d5901709ba0c640788e57271601ec9fd900c8213395c809901701e20174801810919fa4d541b2900b0356137402d83192716390c80682b106f104261b2900b05e6017480181ab0aee05c48028109005e08ac11390970f290d9602e900307e20bdc1b2901287e3405c38c90230bca017480181ab09ba0c640788e571e5a4e2a1b2c365201e405c38c90230bca0fc40548ddc87e3405c02e900301e20aa4156900d20260bdc1f88cfc8e330d94807805d200606ac80b84dd063203c405482af1cae0de49c582f305ee0d6c8094379805e01ec4d543659e2a076402e90030356405c26e8319046e076e6ed8e850e320f5a0b8d017135e0de480981db201e0d940548ddd00f205c4805805d2006068c0ed900f03b2270c2ee831913be0be21bcc1db201e05c4805805d20060bdc3ab41db83b6408c0b8900b00ba400c0d18079202e0c640788023005202a41578e5706f203440768f15200e406c0a7846722264d3c80f82f305ee20f4809437983b6408c02e9003034601e480b805b0632118c23d847d0e36406480f901b281a0de426e8bb1079d270e02e900302e2402c4e182f720260bcc80783650ec1270e80b89af201e1d5c80981d903b6408c02e9003034601e480b831901e2008c014938b09ba407ca0d8dec8eaf0d940ec802f1e3e271c4d5436583b2076c811817120160174801901705760ad4809900d05ee26bc4e341dba02e137c0ed81712016017480182ad20260bdc72b836483b7395c0ed44df9386403a0edc05d200605c4805836505ee404c0ed876086cb405c23a805d2006068c18c807900b61c6ca0693e125fe05c480585e501e24d3c17c822100260f440358f1483b7405c23a81712016179402e81652006068c03c805b063203c470182f305be042c2458e5727c21c6c9a7938b05f24bfca0684df13be088400981db03c20f443ab901b00d60f941234171805e0d940b881d91a82403a0b8c16506ca31d40178e7b05620adc155900d2026403c0b889c69cf70d947294c75a02e01740118029005e02a4231847508e6408c80f82b9045e034416f810b0946127caae49dd93da089a4e3d01700ba400c03c81a301e20c649c584d7203a137480f805b066a072c3a9c599200d0d9680b89af00ba05944e382b91cae17b480181a300f2405c02d831901e200c400d8023005200bc0548e050ea64a041b28cfd280e407c268847d0b26128cae88226938f58641a585f10d02042a394c14f200d1bae394902080cf019c80a4615846e383c002821887e34c3c8d64365805e3d5212ad38b02e30bcc11540a79e2a019e1ac902080bb405c1b2806720460ae4805805d056a40340ef8319055e403c4ef8ddb043501761b2806720460ae4805805d0202401415d9013056a403419a82af201e))) (q (ReplayFast.packedGroup 6 0x405c81081ed07da59f404986f91096401202ec067201600240099003000601b48098065201a3d4480481e500b90196036901300ce402c032801320063c540779007029e000c069800f015207b40499005107e00f4804827904b101b6001901b00ce402c032801320063c540779007029e002405880af01a63a8403686f9137e51b2049cf0f04b24b542b4809280cf004c8018f1501de401c0a7800301a6019c80483510e061f4c004901b01621baa033c009052e1c8a032cf1701de401c0048f1500ca404c14c900f2036059c03340ef8012000c076900f0532404c14a900d052e402c058801320063c5480b80ef0df21ccc08484dd04364072077c00301da403c80b80090532404c14b900b190a3b12004cf1f0011029e077800280cb27b478a92df186900260048003017602a41b040098026400c00180d31e2a404c0d48065201e03b4803814f001204dc80540098026400c78a800300ca403c0769007001220c4804882500cf3c544188c3480cb002478a8065047a08dc098900903ca402a032c00301a63c5402c80132006404c0d4806726e24e643c886f9014e402c17b92850c2a406c0328198814f002478a80a7007a40240f280030176089a053c0090026400c80981a91e2a016400180d300ce1e4437c80bb001e02a49a18eff200e19a494381db2011019e00490130026400c00180bb016e003c03d807d0002002c806901900ce40240f39653202a04c405386f9266e04d4943900a826b0bdc10c4131800602ec78a8237044e402a053c00301a63c5400780a9043a01b4334821e80cf0024009900320263c5411e806720160bdc46f40679eae002680981352016019c05390152036003c03d900d03da01f480c8003016e594c804800900020bcc00990030352034c78a8171201e03bc0988edf03b61be49a4901719fa086e2cc901e83b73c5411e81998006034c0cc8070826304c4984966e814f019c004800105e6004c80181a90006034c78a80a7201e03b480d900707e6053c94a806e814f019c03d900d0006034c78a80a70e021dd48108243058e098c3b240678026400c0d4800301a63c5402c87910df2406c0b881db00ce403a0edc013200606a478a800301a602dc05a800f1c0a05c4807901106060c340ec9009007a08f40cc81c283b30794714417180063c540768354826b004c80190130352000c0698f15026a04de74b9284826b0bcc0099003202606a400180d31e2a053c803866901da403c11b901707ce04dc000800b1c66383a009c013058a402a009d01700264cbc80d836509a23c541f384671bb60f52009c00300260d9478a8e0503b2402c0b886a9026a407427392cd0f26076471c413586ca000c78a801303b2402c0b886a90df203b4803901b01a602dc05a800f1c0a0ff40ad81352236402480a883103ca0c4c71441d98df23c5474b8003002603b4803901b06ca13440698f1503b240742749017203e119c0d081db054640447b3901283b30ff40ad80728027405c80782c520160a5c78a823706ca13440ec86f9265e4cdc1178ddb0436004c1e9422f83b21be480782c520160a5c1b284d11e2a0fac80e8ddb09d208bc80f41d9801e02a409f8f15201e0b14805823706ca134400180d3016e02d40078e0505e61ab417c901f09da13a480e83eb026a01c4804803f03b207ac714901485f30a5c78a8237000611cc0ed81a1200e19a45d8826b0c2a001c71f875483b7000c06981da858b003c0548b87027d08be239932f0006034c78a805907aa0f5c1f3800d0cd20c643c840038006405a10ec03f07e631ca0ecc00f015204fc18290108007406c10e800320160a5c78a823703b20f9c2338ddb0dcd04de02c879126e2070c6e886f927320014039812f0431000e00182b90f960872001d01b00c6087478a80a92042008412183ff01a210c480b89b320460b1423e847b045e407c80c82f305f2380426e81372c96000ca06870304d510c681090170bba118c78a83ff043a26cc811847b203238749b687d118e10876807821d20410fc615487e286f357ac418828e86ab059c803426b87ce31ca10fceff200d087678a800f0152008410e85dd0862087c805826b2522395c804803d202e177c1f6902300e211ec23e86f92032407c997964b202213746ff8c7a843f08742f19016843b3c5410e8063201608ec0309003018e3c540548e0507e2219210ec0211e2a003c0548e05043a08ec120900b201240443a282ab1062079418684630606395c7149015202e39bc10f8fe3200d087610e83790bea0de410e802101521d1480b834b20363c541f68021001e38144e884df201220c40f286ab1c5240541aa803f281a1c0c639437980423c541bc900b04d64a448048e57202e137e78a83ed007a118c00780a91cee01c480c86f908f24cbc80f83d5070a380463d4379843a408c78a82a51cae405c23a83ed0dcd08760108f1501520abc80d80d113a2118c23d847d202e406480f8e1d00fa1ec49b692ff06f210c473b803d20124a4410e900a88633c5411d824120164a4480443798152008480d8f1508f6406480b8e1d281a1c0c3d892ff26da01f423e901f08c60ffc4e882af1c0a087480585ef06f23cd4037900307e33f8c39443799e2a003c7028003007e00f480a90091062079471482f3062639ca10ecf15015242ac10e8ddd2025) (q (ReplayFast.packedGroup 6 0x4f0a78ac34710913c461a396669e1f49147864effa0ea58fc85a4ef1951218945464edf9a6618fc69a49e793ce3b02766c585296d1f1e151829f22f113ce24d84f30f8d3b161a686f69d8719e433f86852c513afeb3383391bd64c3c7f74eb382063d123bac7750aa9035e0cd80d6960718ac581496b8d3225aa09ac2a302690e162398384929f06744a7488787ca221a750c6292b113a5e2ae93289d0b08f47d040df81be59f2619c56318653a0e235964c9c1700bc7054e7b8c6e3afa73bc5212af139ce11b90e888db11b4a2d494188ce2502737c63b25490d9635483649cdb09fc95a4e678ae2554a732c07f1d0538ee3198e3a9caf0354b344e5380725a02720c6a92cc538fe2b28eb28e33061c38c4179830205e271cc4932d1538ce0db92f29c5f1894ac74e1f8d1a4d1270ec6352c051ede31587b68397038c0e54e0b803649fa702c69b252d380e19f95f09c03159caed4dab8d8e4f324d9c9b31b5537fe304947e9bdb014495d40d781ae07326f5c1a32ced019e14180669bc7013c1bf844d077d37762a59278856b0ad474c4ddb8cee46e26e8c6310c9a528a6d9d45723ed350608e81171ff50ade15b822c99fb4fa42e6483d979e182c6d9476b8a3220f43b54c858c6a390263dc34717751a7e34f918698eb08a494885b70ba9079e0f3967e986b15cc9154c298d4650c4a12947705724a1a0fbc22303ed2eee16986a097631a347614b958d360d349fb94370dc52e1e40285a70b892c0e2af94c2953b1aa424984f093db1a249c2412d825a04a499249e79cc657824efc56d0b4127762d485ff0bcd275e363849529c2374a4e8c3bb0782013c93942f585ea3eea41dc83b027d271e312862d183d25ae2d793948b2316444b549c38d161a346b249bf841656aa4d9c9b30a0a2a724d9c9b30a12143c6b049b39506140454249afad5219724d5c07b2735206e029881a9233125428a8585288213ce73284f291b713dc07c957a919315bc2d2466192ea23246128b6911be28dc33088db0cea1a9435186bb2a6a309c6168c2b0a0618048b948db91be23245f78b690cc20d2498c8421146e0b8c35e84fd11b61a04a9a89b3185d236e4648b6911be198437682e311b61a1c31885db0b6a17bcb1146ed89121bb411a86fc91b730ac46f88c917de2da433082e3184a1d2c34388db185a085430091a7072a26ba46dc919122a1d4c56f4661821a232446f8c11184a26ac35d86612a3226fc46d8c3909ce03e49d0940e91b726fc0868c25182226ac35d8661185e13f451b82e316d22fbc48c891513661a1ca0788db0ea6032ca7b848f0f8a1b5c319965d185126fe99e897b06ad236e0868c250cc230bc6158b6917de1d2ca0788db29ee18cc61149b398563094086848b0cfa1d2c46d89af8bde308a46dc6250abe0e54a48936504823d340978d09184d19865b48c2d2d42188c36986310c66236c6158c23185e122c300855f0cc126ae51b8bef0e6e1af411686a5263e0adc613834f0a0604bc87349a5a23a42fc0a78f9092eb0c9c71848df85d2234e33c86be9193047c56f4861825e4352425c5230d8920fe28c82be907b124c77484c700a60efc018838306fe13c427b81bf25f204fc6f580b3279d14d616b8534904b4aa417e481585a64c32403c46709091fd616b86868fc7119c73647cb833a07323d8c68305be0b749d694508f5f1894ac3479787565a123cac79515ba0cfc56d479586860d04581479388f20d423bac17702fa06ec2a747619fb610dc7ec473ba05a43ba1c7c73b071e2efa3abc01d005e048a3aac0bb1c150ede01780332a260edc1e0438f97761cec1c78bb28ea7046c08a8ffa8e97014c6f9473ba2762eea238c4610ace387c22c415782ae11c49818cf488df11bc766473980a201340ca4661872a198230dc61b26160ce2399c2d72c0253d2394ceb52c611c8e10595b482f303ec0d781788e3303a4385c04b01391c066f186be8dd7571438f86868dcf389463f46698c5e18ac62945898b1225aa325c02f0036084230ac571253d17be319924e8baf189498244df89be46fc8ba82332001137e4648fa30482454a218d14f04763e1a20dd2f50bad0ff61ca8860876b0ed434743d78b6654921e9c11b05dd091e30581fd0c5a0b042e39495101a1e7c3ae93ff02b6091a1b2c5b90be10d568f791cb066a44421a8c37f1c3d0c6619f8b0c80bb017482c904304ca414a186c1bb25a90be67e282f920d205647a442f982a6053479942c7819608a20ecc06303b10b1614e89e684f3510c4ba425989265912117c2db022a3bea10fc3a9244d086e340945083db18e42ec41e589fa55f20edc2ff09aa4ac20ccc35305a604bc28492ec82e3092c169835306820ce20b4c34f0859059e28080b0826f0bbc098c38b2c3d04261c58e5a81df0d148ea40b1891a0e542af84ae815f0d0ca6840a980360454a8a40a78412048417740938c764d7a036c469035a1e42033c0eb009a027c92d8dd480cb234c1a7835314b9001e23480db086e14e40b6873b0e7205a4385841b000e022a02ec05d238e09b48b0405d84de09a48ab401381ca38ba007c2ab059d002602793128007003c17980672016004c80180090006017441890091ea23d0202ec0ef014d003e033900b0026400c78a80ef200e053c004800301a6003c054805d201e0a5414c900d2026) (ReplayFast.packedGroup 6 0x5c091856f05ea07e438385ef1df226f44fc909b13d10bd6047897310e6031c06280611c62250c1ad8961068e0bd2047c2f712e60be4047883313b5023e4b9866f05f2272c06280b703ae023c0c3810d0ade0714439870700c60184396812f12860c6c1a2879d0fb64c9c430c55f0bde26f23cec7070f3a3c1436089248e5b140c0e282f707b221cc031806121b23d2485f815d20561cb4397803921b64f5c3ce8467264e1b3c2af8371046e2f4a17cc93105f20bcc06281c50cde21cc063836310c204bc4e089510a1e279a498c83305ed0be617b82f91067146c20742f9811e043433789732b2e1c1c7ee8937126a294c953882f27ae063c2af85ef1265023e06281c505ee25cc43980c700c20be496084fd0a360d6c419808f13ce24aa047c873018a031c1ad8861069e023a430c061069e4352419c06113b625844a1834d10c119be17b80c5016e018433781d70a42047c17c466f85ee0184290827885ef25cc43982f7071620cc3378915116519be91b8fdf021a26b40f1806110ee09e428785291d8220bc9ef93d70cde43b4367899b2882161424d816512923bac78889308cdf4f7c9eb90ed0962266c337944102ca380c4a4483385ee0e2c4b989ad10e6031405b887703ae20cc48ac11f26d65a0a419c1c503c648dc287883312622454a359576922b0e2c77b8e5b131520ce0f1806300c20c6cb1e834510661b341a18915285238c410589a703f23b1c4d0483383c6018c1b5879b27c607d49538693134d0bde419897305ee256c03080631bb626b406280b7004e005c43b81d72cc248dc1e0850f132647d2419c97305ee256c06280b703ae598441949938b32535a419c0c510e625cc17b895b2c7a01840318ddb03c61c1c06389932bba265c2948fe31065256e7ef963d00c2018c6ed870710ee09e44ad84c32bba14a24adc06112b50bde0f180611e5a26847f082f704f221da17bc973135a078c4988873018a02dc03081c510ee075c17c811f00c221dc34b8063246e143c4c992a721ba464c41c82f716d5264e15e81e311d2264c160820b12293f867f081c512e626b40f189310d2e21cc27e92a710721e7caf089489fc3078c4988873018e0314030887706c60d3c17a4fdf80c23fb2796c1e3126225cc4d6887300c2009c2df8f2d1fbe13f440d8fe1038a3fb683988769fc3078cad889489fbf078c2df8fdf246e3f844cb89311fda04bc43b4fed92e626b403090dd0a1221da4d8c0611362435426b91ea9fc3078c4988973135a21cc06380c500c60d8c1a785150bf23c0c4d3857723ce47ca796c1e31262031c062806300c23cb27efc1e31262031c062806300c2009c00b84a507823cb68c590d705ee0d8c8f24973a30625ca4d8c06300c23cb24c9c0632ba5262e4c589b1132525ce93580c7018a0d8c4b988729e5b58cc872497380c6078c498834f12e61afc35191e7134d261627e840e92ef15ac2ce497380c60184b4f496f8c4a54fa4b6c2f30651259e1a2806300c20ca416b96a2915b08f47ce4873819203144568fdf130a1a44796897312ee164c4b3850910e5259e79689731fbe2614953882f27ae259c4b6957d12dd259e4b3852112da25ba4bbcfdf130a3cb44b988ad0ade259c2ce887309fa1484921896f105e4f5c4b6c56f0e0e17bc77c896d016225da796c9670a363cb27efc9670a4e3cb247fc56b11fd3f7634a8697126d3cde1a08aec8c0f3cdc3038dcb0c1a3602303c6070c0235f279bcbb917c617fc5f34887910e3fe479b922c86971a0c33c867f0d0a17dca9b834a9c97015472542b385663b0a7edccd30c123392443d13d110e3faa765c6012469133e2b984ce8a4b19d433b85251d953f66ad084bd1bd93f5621b82669d934f1c76486189f9f02049e4476d83fa1db4750493b87820ef431b9476854324ec00682a08d6f01dc03e903a8a8f151c23c86b69f8b2d5c2bc8b5088eb11d41ea4fc18d161a346da4fbd88ca10dc24193ef01193ebe31a865c9f5b14847d4c56b099d3e9e8dd95ca906720cc8ed4fa58d8e1a1c25184a100691cee816873b2062110c87e4fa18f2a1eea70fcb35167e2cdc8a58e1e9067476426b90ca8f5720cc3d54f9388d6121a29fc5630a7d3e3e2d281b50b393e3628e859c9f1757047ff408f811e3eea7c3c68927a13dfe23d842a9efb49c4ac2484380f2210a6c4cd5b1b120e4c6cd4cb1a47e491c9fe4ca38abe2c9a52dcb490abe2cfa529cca31962296c2808a529963140c2878cb099472944651850919593dee03d829526e11c3e236870f2c95115e2b6865d08ba03ac22b420d8c72083410293ac8a8b152484585450991232e26984d521c906ee0dd847925ae00c472c445788ba232c22b4f799ef2367c3178c5e9ef318b43158c3e9eeb551c62f86291b993dc6b2286811dc52096412836a867b092419e4e15868e38549474f6f9e224bc49474f678d1652727b0c1bb2635375e1a38dd69ebb0064b3c4f578d26181435a4f55869a3d027a8cb2f0c0a2b1a1a8c47b06a13d361a382d3247e507c976883902920684977879f26aa0da43a080e303993d160e2884889eb163427a42ad86c20ab4a404f4186d6398c3ea420d841a174a79ac13b02153cce799860b0c1e345a799d4f11745083675a820d0bb53cb620789669e430d3c95b432b86560d341a98af09e3f124c40e4f17838a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c75386852d05018608f8ea70d0a132202bc12b035a4bb2011c02305dd0096300944480471a148a040178aca3bf2003d0d1210900160028707018e031405b8063002e009401182cf0692084400381d70ade3be2003c0b7018e001401182cf00c6023c1a482e710be001c03088cf1e62052402b8239215901c694985230cee4502013c8bd22323ddc1199122804718d438380270046005c42b95830bde048c459840f0a4e102c4df83c280af01840a481551eb1001e43b8007002b149c2074007800e221443b800510e6225430587d5105a20e4922879f00ae4b14216857710d218d400a887f0a363c0a02bc873069a21ba00ac895000e2214002860b0faa20b49228707258a15e43868880800f21dc207887709fa146c293852110fe225443e8695254e20bc9eb8007021a063c2af940b10f1001e43b8527112a13f4439851b10fe1a5495388390f3e00144df886905824fdc437400590ca56fc2bf851b11ea15fcadf852111e2001400381490afe13f428f879d2b7e146c038882f27ae1c1c993855f0bde23ba003c57f2b7e1484478800502ba04a4097879d0d2a15fc27e851f10e656fc28d807110721e7c41b872f105e4f5c41680070d12078c02b848d0192052c087890103fe078409a874d02c6217400a83cb02c2031c012833104c23eaa0b1c1350e9a0b5402b813502c61d320ffc51f000a56fc2bf851b120221cc0f184fd0f3a001c038882d105e4f5c41b872f10721e7c0ae812f0192043c24681290d2a1a2402b836b06de0cfc14b81e104321d3416a8163a61a16c442e801482c316c498640c98d2a03240b1415d8afe56fc28d88f481931a243969327091a0a8c36781e1096608641b8803f266e1be47074071a54e3ce434989d28017119c1e7400780c60014003814f0afe56fc29081491f3621cc0e4800b113215bc3ce87070db201c40318707113215bc36c945d1f3101c60318f9703c601c424187d10f9e4db4297966b08da1a4c96488f080e302dc0318027002e10cc21a84371f2a3a4c78e40078afe00140058899011e078c031800702ba05840a58071224241c407082e7222e00f415840718192018c0138599236e41fc0c08187221e412c0d180f70072394c5e986f9086610dc0bd8071236505860318f6d0b323e7a0aec57f000a56fc28d90a0800f0324031802723563e5c88f814b0b3241ec8d78181030e06ac885904701ee00e4729800717a61be48d4843302f601c6214852b02d9002e031800b08ce11a47cb91af029e166488f400b80c63e6c8d5814f08e644842cc91b6800b018c03080052186002c23390c48017018c03080051e86023c0f18873001607240aa906505ce42dc01e80710e061f4c24390c480171e742bf84fd00161a4c95388370e5e018c03080051e86430c0f1815d00761f64862400b8a3e2402002c51f120201840028f4f0bc63d62002c57f2b7e21cc0b081c703920714047806102aa0014005803d03fe41b417390b883ff146c1e688f4801715fc3ce81e300e21bec3a3800b0f3a023c03085fd0bc641b417382012171002e27e806121f211cc4be40058afe1e7427e88730d264a9c41c879f03c60184002800b03fe085c152902f0bc640d2152c0710df64df403b87490112070c1a182a306d1085e03090b90bc642ea0ffc08f11320b9c738400b811e018401e803900060b9c81340058afe56fc290879d09fa21cc34992a710721e7c41793d700160004002803f03fe0a8c14b83690d9e12dc47841ff8f3a1abc047805726e24e644b68218801715fc44c856f054a178c2f2879d09fa21cc0f180710df21bec99b874703fe070c0058cb1043107fe2bf808f0f3a13f44398693254e20e43cf80c700c20a8c14b821706d20d0c0ff90bb05ce388c83342a59132023c0f1870700c241b41738185217242a401e807903860a5c15290cf1c8e43ea0b0c79d0afe13f434992a7106e1cbc0f1806102ba058401d885b2166166487a90f701c211a4158485b8f3a15fc27e8693254e20dc397815d02c200ec0f180610bc643fc3ecc0e108ce0ac23cec90b2b7e149c2bf466f8c5a24222c0c6850999147e0f188e9120e147c2c0959f11f9147e031808f0bea18f4439851f10a2160419393fd11b916062c0890a8a3f147c0318581111a15fc27e880527ae149c29089db13961234205838b2ace172a28fc5810afe147c48545f98aee3cf22c0c08f0d5e259c03185f50c7a15fc27e91d48aff103cadf431b823e133a17cc6851d4d0a4604c863b05210bde31c958285eb18ac2d4927a811f023c17b8973112a0be443e831b10fe148417a959710d90c6e2b585211bf63c7c2fc887b10f20e2cb23888885f3023c4b98895011e0bdc439806300c20be41a2831b069e21b217cc7d910fe140479c88390f3e20b4922879d10b6018c030805710c24b148ea82f90b0215fcb1d9315054a19ba430c5770ded1f6628d8f030aee261437b479d8a023ce441c879f06d60cfc437472d8a023ce4417883927ae1e7c95e818e8cdf590485f435b8342073217cc0611e9213747df42f590e6031c06282f3069e0d8c4d8408f811e018417c82f504f213f443986f700c601841a2831b1d8a0d3c49542f9811e008c3378017287e048c2b793a285eb25cc33789cb0e0e21844b9866f1396023ca1f810d05ee018413c851b13b64c9c3ec87ff0046) (ReplayFast.packedGroup 6 0x189419f82d30d160d4c6b589371aee1b1c79d85ef1862357c2af92628dc721b441441258ad6049226ac38b02cf145478f41258a2a167202bc1670ff22bcc1e1890b00ae2c1458a856b165a0b4c27e8697024a07142cf857723e61b8ca1d86f10bfa182c428885301c6209c0a893df0efa0734b4382fd12561d02092c2d309fa1a5c7a08f212aca4aac41285fd0aee18f409284d504262cbc7be8b28910b1254b36405787862c145968b150ad6015a3fcc1670ff222141e1890b124a2c12495d3991fdd249627e8b27165a2c542878501124a07144148b2506e218ac446492585a61a5c1b58f41255620943cc85fd0c164f7c75f488d8d121eec92f937910a20af42bb93fd0b3e18f436b8656910b059c57947f982ce1fe457948298ada16923fcc3c312162c1458a8829164d085e27e85a482cf059c495890b042e22343fc8a7103323c0468947f98ae6249402b853789fa049e08f88852281015e1698689247e26e465889e70a6e4bb441793e30aee015c23b81c50332049c9ef859f13be380c28a8d55018a1fe2492ca8903323c046b6488d91ea19fcab9482985a61a5c91f89b91962279c9768537105e11dc0d081490332049c9ef92c90ff2380a10bc92b1216059c4468925042d14de169923f137232c44f392ed105e20e423b93df0f3e5a1c70193f7052a20a210bc56f05a61a5c10b8a711a22346c28781990c4a48fc4dc91d525da015c747882f08ee049c2ad93df0ff2599a10bc2d3042e26544c88d69150618942d5853709fa256c37881511e41256e0cc82d30d2e1a242bb859f296e07146a995652556375c424855d08ee209c74f453783320b4c34b8689247e26e465889e700ae20bc23b8645039214dc3e1421785a61a2410b84fd0a1e2a8c4d98e2f1de217f454589310ab6157c5438ecd1501085e10b89b8924b15bc34b8689124a0cfc0ff86350d821b1c68d8d150b56123c40a935c911b35944468d171346267c6bd8a8912a31a5c2878199137232c44f38f4d034211dc32281c925921f0a495c35d1216059c66d856f0d2e337c4748bff29822e22474c63506ae1b62224c0990aea064a0b3cc931216319c0b3857318f2319c4748ec5042f46944f34167991a31e419f8689192e189410b86c71e7617bc5f78c8b0892157c2098e5102cd085e3128c8d067e1a443448c911256085c9bd8e8f191615dc77046a1825e0b4c1a989510d41250e1a99245270e250c95849518ef61bc49ef89438aee250cb334949825e15e4378494382ca429a2c4ca8f023e125464c83531e0216246b98145177604bc3be906b1e961e6c0aa95e08f0333846bb811f0ae632645478885099213f43c08f011ae51e061a98e050f022eea414c0e3105123a608f8573149a13f477488e8926f0b4c34e8d7d1ad6270c247855b24b216ac6c142c586a60b4c3488cb1247e51bc417882d107226e40d093df0ef21e7c23b968705fa4fdc07182c4926b157c4f64933991a143c52642b185622c9a498c69d0f764dec3bd88510aee0bf417f86e10426049431e8f7c925732342ad8c90924b335419f8d109217230463c88c106a63302483c68b260d24060fe8ec691fb015423648f583fe32141e148f18c0a35e2477c24b293d23a664c8509191d23762498862919f157459248b182160ed401a408f899a023c24c84970412080c01a43c391620f0c66048bd817a03340eb470f8a721c3a095c12b138a10d42218f2883c307840ca48b3840611b2453c573023e0184267914100aa4f2a44ccd7d151214246b648958a123552446ccdb067e345a444c24b059107fe0ff8cc106862ffa442c11f0d0a550a440c75705dd21fe07580a08ebb07f490f82c1101a1d747654005800a3f6243ec0051f9d21e60028fa490ef00147d34873800a37b2106c005041921be0028d4090db00144d74723800a1c8a3d8c0050f611ca60028728876f00141db4869800a4f9a432c0051ff5218e00295568ea700143a946eb800a1baa399c0050e650026002800890c30014714485d800a594a42dc0052ba1208e0028eb48f3b0014b2c4761800a504a3a6c0052b911d2600293128e8f00148ac4535800a14d2396c0052b591c3600295c48e0f0014ade46b1800a56ca349c005275911fe002847e8c6f001478445b1800a3c2a2c0c005174d15fe0028e808a5f0014757451f800a49da259c00524b9034600280d0806b001401a446d800a48f2214c005248105be0b78bb6884b228c58a43cd8ab6157c6ab43cb872a2c921e1c33f16290e8e31688a6873318ac3128d5c86e3157c59241678dd21ea43eb938706e2343c68e81671a250dc61b8824b247632646458167191d0dc66ae8d8302ce35c21b7c1f928f10cde31992a486632c0c9a542018a1e080216ac62d0c4a30ba158c55b16550a9631d8099051d0a8e34b8f86852f0d04af642198c1617f45da42178b56105424783950abe0cfc959949d10c64574358833684032c0c9ab41ff86820cfc60841e3872a34420f0d607032d0776319926c835b06bc0c081d6831f0e8c3c14043808609b40ee808927da208a0b1c0050236571a0b0c00501320a4416582cd0aea26a40ca8fcf0126109470e802f2c0d057607c8140826b3c8c0a0412b8ec23c92094c3750731043e2468bb08193082c31c9388818f18dc92740c58c56589a05bc48d1029023e2c082ee80c7)) (q (ReplayFast.packedGroup 6 0x17c647186332976115a2f6cc1b0682332a2c8cc1d0682333227ad2992b5d111608687c8881b0e7c39640918122103431e836b84321a44222836b0c0a351c681834d2aca47540e28b5909fa23221b5c69117222e8c1a6833f0dc2475442c84fd06d5111634885fd0c162e4c5158ba5069a4754ab2850f038a23fc5e6436b8f3e0daa206c09111c6195432d86230c6a09ceaf782bd0d12377c22284f5081a18146a38d031b9209cc62d440d97222e8c5ef8be116de0d3420644458d1217f43058bc117262e945f28b7104e70d349fb833f24be092c3cc91cf0ed2111413945539a8e18145d145458066007c10844f9a14e11e420544f59b3618145df44a38936164210ccdff043237fc4788bb2827b04f45c4440b892a1594203c77501f61552127c55b0abe2ef2077c55d168502a632685f0812302a4048840b049e0b5c010812102322194355836501de128c28b8406849f102c16b80a901221aac27a836501de124c28b841c81df23fc12780cf0c9a03ba27ac0a901221a0439844a38d560b5c0108121023221941b2839f075212f427895010d0e088c189449d814e22ca20ec6870daa1322205c0a9123602421b2c6c7092a1a1a189d16d273d089600e820905de05260258e1c815302440548149081e13f42bb964283b313f479e41498152193c326863d012220cc0108869081e13f40a4809101520b5c20781d909fa1934327859b262e0c4c360929b04490c4eb46840a844b0084326864f10d23ebc745939f1ed613e425084a30856593c2a941d9812220cc054840f09fa0084326864f10d218f435581d9029316842b191d51e7a08940a48579163908961a6849c83b30b5c0109317064a3cbca3e8e551f5e4ec2054c021012220cc1af865b0caa1b5c31a86ab11c64c646f380a90b4217d4732859328a6088c16b86ab00425804343840b044a597420e817682932e7c3058d3881530b5c2d880ed0e8a075c1928ed301520502048c091062605240ec85770c7a19342b58f3d09fa262c4538545110a3e3c2c941d9829215ac16b86ab0d5e008447185f50446195436981d882930c4c2bb80910292590c18980912d5e0524357852911c615dc39086c11b3a3ccc34886f71d8a25b47ed855f1d1e0d0c2f681fe862713d4327864d0c7a0c4c0488f33004225dc27e91d51e7a0d341b28e8b13be21a494d8e6f09390d967998091062613d4326897709fa3b0441788050c7a47541a6834527c615ac16b83651da65a8c2fc86c72c0917e62b58f6b09321254b0385a086cb3ccc34490a7083e3f6c05986c106ca0d0c47a85ed8c1e2d9a2c6c5090a22335a27ac35f0d5617d411188e3062615ac16b86af004207662f886810b7213c426695ab2cca0762278c12112490c4e04886af0a5202440a48f3313160eecb58863d23aa0d347f383128733268c1cc8d7a89cb15cc340886f09911276585857916190d966ce9627180e2e3c66c955b19f50d86561860b161d0c4e5c4860b19b505264c881490c1635b42808d6482932ebc2808bac81df02f4a6a409181de18f404883131e7a15dc28a84f0827b18245c840ef81220d9471c85151e3e238c1df40918292193432784f505ae02442c684e909ca03bc7b5939f06c2383405940ef8c9e0b5c355947281230b5c27a81490d5602442f68dab01de13ec33e849d101604f431989d11c7504f601082d70122088c0a485ed0d5613d407784fb0cfa21dc2458dab0c9e193431e831310d204f432e8ee50bf20b3427c45f9859e1b64104855905de043438594bf0d5e4f5c97d84b1251220f430e949f1b5904f631186350fdd03be16b84e706161eb47b5409185ae052418986ab012203bc19240918292193c3268313004204ec09e80d103ea19ec2dd886510d217bc9f58e5104c2024427ccd9d0fdd024631a809104120a3a27ac1490c7a0c4c2fc84f882930c4c010836509ea238cb5781490b1616342c28599291617d432a865b0b76188c31a874501d61fbc112c163032d052627a86ab0d5e17d4112894b0f7a05224a5d6af06ca04f4a45867b0d8257dc4b9865b129616823f7cec10d5e1a2441793e30fde4a248d188a3ac4e2d0a3f7d14b1f411ef634084fa89eb2684b5844f189261aac278431389fa1aac4c5899f0c9a193c45184931e3e259c27a85b91c821ef41b083132d1a1fba451c991133e193c326863d09fa262c799868900422a8c4d189a70aee16342c2946901a2214492289970dae15642b7865d0f7616044514997931600842d281d50c6e4e7c43686c1084a265a4d3c4fd09f2267a4d1c3990c4e35624cfc4fd133e26862c685f5044a195432d86d30dae3f8c2d249679c72259a4cfc4fd2d61266eb4484c8932f188c36b87a90b4a07543be436b86d60da40e282bd1d1913e6327864d0042264c068813d09f1264e89f81ef83de16724c8c60f0c12142c5e5498b80421b8e31986e3296d25f62ae8a9092e7516432a496d931e182466a4967877e3c7a4b0c8730999256e32685f481df18f407749378af2517a495c585276d249608c8034919f0b049fb48638ac61692429c5090a022a82413c55b16a5209611181f4864303e419047f9a7fa534caa04781893a218a3bec8cf16550dc61b88ca31aa50526a4585288227052408946f190923c5c9bd458980ae2ccc02b8d1d19c20d7464c8d830de216243c046f19afa) (q (ReplayFast.packedGroup 6 0xca4767436186c202a41668fae86c302a41bc83610aa613f44c545538aa61b821b0c36106f21e1c2f7437981520de42a9c0910d5e03221bcc091015218d41b083790d22033401085530dee13f432a851f0c7a168c0e295650c091bde054836101220de4370c5530d224a9c41c879f1f5e0af49fb860486f3033c31a864d12b6196c113894706f10d8605480910d5e032437b80a90d2218d44d68faf0caa0af431e86af23aa1b8469e88590f3e4fdc1b046f7815218d437b88dbab4e423237bc0a90c6a423405480910d5e1aa41a5832905d60ba43ab82090852048c46d80f909fa13ec2bb89ad0ded267e2fe8aa88b2316441a1833f181525b6a678d870aba36b247ac96d194d17b6677855f19c909ce4cf85ec815309cc31880a911e91a4e349945086d7047caa7427381520dac31e865511c6196c31182728c0b18145c885fd1725181630586051a0517e62fc8b1e8aa7154c2fe860b1749274e564862715a9026e026809a930b047c48a88f185d620c61d7839f0e191d1635485170926236caa740a9815204f404887450c6250cc6e887df2a320e84215865d106223c4ac14745827a26143a249b99372292a4e8c55f1a491d164d68ec1105a491434880a900421b8437b863d0aee196c9e28de7263207543a285f482eb128c24d817529fd272e1a08a34938b1a14acc49c185d20bc408d870c937b058c17749af82c61c3417549938cb620c42fa436386c60d0c19f8bea86c731941a08bec85f72c642af8b16815304f44d780a90ab2024417d86311ba21f7c32e940126320d8cb468ef885f702a417d86030c16076a17dc98b09fa238c31e89ad23a9076e5a2855f167502a63ca81db1382024401080a90d221f7c1c5813d1ba250ccb178631138a18f432780d10cba03b417d84fd1326218c2c942fb81221a24953932b23aa20bc17d89bd1c492716a6c81da938318c498c865c937b4f5c3dd944b1b1526464c88c14937329f451a817114b926c64d88bf70c4a2fe24d8c6290c5a32e24c8ccc502e234d2498ccc302e234a20edc0910d5e0ca40ed4667938e52f46a441db932e199c4c8869701221a243ca832b06c20d7474787bb23ae0b4c27e877b10a20bf449881db04722b32333c091132e0af43ca832b06c257bc1ae866723922c841258adc935f148420749ad81221cd4305897e932f538ca7d499181222b043058afc91030b644404723aa4210a2307caf70abe2bd2301c723159504f609e86af1322180c09e8f508c0704f430186af1321032619480c88c07180c307813d15a504962c281249323044410c47ef8ae6047cafd806109921264259413d8fde265c09e49738816240a446c88d1846189c617488d8c5218bc6ae413d827a2642304c2d5185618a46bd43e98c76381a162c3a705b213c209ec88d2b4e1fbc44685dd0c1202444bf835d0c6a183c4b9813d1e660cfc16283e91dba215a03ac0751fea48647eb49a1ab9a3f0c1f691f6911b1fbc4468997812215ac3189519040e1b644d08673284923965a9855d167522363f7888d0c1e18247808bd50a0a18243078973247e4a744cb488d8c12183c56847ef91ca569c472888d0d5e04443f749a7994a157464d488d91ca024405489a72b16533427e850b0a02262c44649a78122239431886550c7a269c307890b23a9269e34892a7105a49144d340a9aa32081c3ef80210b661aa41a580a906ba5a34343849f10c1269e39a86e0911b309c314888c8eeb158c3ba49a38a520fea4d0c8312d4a089a446c4fd0d1214046478c27111a3552472c5dd11c9267e19f83431811265e5b78be102e204f2472c8e51e65264604880578d5e015a4b9c0911702183c649488d869e0d0c2af8f45111925b62ad8cb292cf21942f948e581221abc02b860f132204f4472833f058923960488b790c122e02464c0f91bed22162e7888490f322f42d143a5874a5ada0ecd2ad03b120f6ad081228f93013402881968f63124c2d995dc85f757d417d8627183d1c8e2af8ac888af16d43e44139861e04e409a41d984520aac14540918122008431881d90cba115c1068205059a117400d822f0416027470e4457812218c447a80910c62076432e9401059e4a6c01087b111ca50cc9df86ab2a3216cc1c583b1040e21e4419955d1326168427e86d50ab227bc24593c50f2a23220ecc0910c62008422b856b2c2e20f40ec820509e21c8a4b0c56b019a11f40eb85a083b3024431886550c7a500432e84570ad64a6c2d085a50aee076241ec01b077220f4b0b80210ba61a0433d867512c1115e22b80910416115c048845d0c62252e2ed85d52b721a0c0298efa88bb18c4471845d297649242f7445d91c61f7ca8c864d074a17bc22e871e88af0244357811108ae24963188ef31167379c846445780421f7ca8c805508ae00c41c0837f2bfa1cca22bc7df2a3201542d986ab0c6200842fb88b30d62088c4718e8b08ae21e43268dd51cf923d632a95d90cb912de9eb87bb096e362a478d16d1de52326760932b105e3c9c6c5409b81363754af148b38c6251446fa85d4910b12e4343485385ce545a0dcc1b91da110763568493083920f601085db0baa0ee4411480b896616d429a47ef964e183c565447188e252e422c47c98b6e13c222ec6310daa39641568ef308ba0a0c98c47bd82820c7a396c8532d4e369a2fcc34315d1) (ReplayFast.packedGroup 6 0x27049ad897b05a21a44700833891c31abc4708b65068618a49ad892f0e8e044401980310b6a1a4a497cb650c52238435c882f100a0e245c08b7d0b5652549e38b030ab607e41c58b7b16fe27043198e00920b0ed405b86af06522ddc5f6892f0152227c64187470066097c632824b2395227e3149338876b1abc194889f029202a405b889f120a2bbc30783b526b6189457e460f8c6a1abc194860e920b02dc44f8af091ef5154088489f81521abc1cec3290739117e5dd938e859f24549a683a70e8d05a62458e68816f1abc19480b708be0b3c357814901521a5c35988390f3e20bc9ef890511ee02a434b86b3105e4f7c3578149120a20e43cf81690d5e052431888a1113e183c3ca8ae312a22b6a482cabf21222b0a47bc16914010b3e16786af0652117c0548b15158a281c0358fc88e9b08544b542cf8d5e0ca405b845f029218c405483d92402197428d94010e9a4a6c167913301a603ac7e4819d20ba053c1288e5682934c0410589bf1dee0ba4162814889530e9c386445f816e18c4357832901520cc208ec3a511ee1d1a08bc11d022e208a0a4d5ab110205246fe439d9db23cea1c4d581023e392c48a43319db2560a05bc0b70d5e0ca4054835d12fe47ba05bc6970152189405b8331071248fca769545105e20e41c592fb0f3e1e54151839d08be18cc71d84130c3218f432c82bd151d117e30181fd21e10e7605486af06521a5ca76838b08be0e7402b445f8a4248021c4c331016e1a5c05486b3105e20141c49478873b36cc1ed83e11f850e2656e81fd15890cc631a80b70d2e1abc19480a90d6620bc402947903f256ac174867f05b2387402588571bf902de31286970d5e0ca4054839d247e53b4aa2882d071607e448a95690d0a19fc16886790d060b6c63d85ef016e05d4a33833101521a5ca76838b122a55140fc862516ce0a8c4828389138102de91f882d0ef220bc9ef86972a8a189405b82a30952276c84881fd17190cc619884a918b60a8a1cec6970d5e0ca405486b318f620bc40293df27ae4beca3c81f92b0256ac086839d18ea07f460a833118250e76054947903f256049e3838b0d5e10cc2ba863308be26444e094a921da1624a9c839d126131ee05486af0d2e18d4359882f100a51e40fc95690cfe560a63acb9d06622e6a307c7ad10ad0ed63078e6f076931b6125863f293d1fe631987f895432a845ad4c679a3e10546974931926218cc4af84130c323a2431f8d4c98b70cfc1a18c00989b304c1a08cc2983f0a8c43c88e4938b19e44e24c1b94824244534415fa60218e42ea8683045d04b6096815e98172fdc5818bf0974f07e41c582a493cb0d0c571474d974e4382089c0e5022506460a289e518720642117d52b0e990836117820c95df0cfc5774c05989a424467b44e19dc600dc2704bfdabf23032270c45709c12f961ae83568e534ed439481ed0d06029a303c33f1edd086610c860681cf039c7c9453f8a3a14fa1dbc02b076d073e07281ce8fc703743f147078e0e4d824c2d34d13091fbe9a687ee80c315cc0304bdf8062382a5eac6d527490e962da83a48d6f01e435b4bcd8d123f025e5c3111d652f0624b8e66825b016c096476b8d4a1daa5dfc2ab18e90ede00e83b69777038c73540138342004a29ec55d0a79073e0d081ce8f6f157c3db4729a6021ca23a3c74713810a9615295752b392ec60298dfc974f30e4b108142974b45bc5854ba386860cfc5194b9f973e143c2858a70973f29d42888d1096cf2d9c60a834119892d9e1a1833f18052b96503833f140925be5728b1b0a12281a383d34d0e0d02de5b386b3105a1de441783630f2a1b3c34494ed2a8a16ac1c581f900c62e7c05b8341198a25bc66340b78d12276c60b80b717f92e7e3ca8b6729da0e2caa281f900c616ac359882d0ef220bc1b186cf0d120d0c19f89db180a25be246963912dd2e4e5c88c1f0682333a5c8c343067e3032572c343140214245724b7196420d0c5754b6f96de14042878a6496df298c2848cea96d70cfc502850916152d9e34a86972a1e0cfc6364aa395462c5a5accb2116570cfc5884af58a2214145564aa3867e2c1a550c0a9167a0cc45a34a9d8c6a215a27cd20f1fa60f84905440b881610ac06687c509f124162ac961d12092a463438847097a588a547c32b06d124c64988c12826304c448a44a98d1216ac78384a90ce127e69a6806310623a9a4f4c14b220114c60fc82e729de17321dacaf70ab62bea19dc6851cce0ed219cc6890d6620bc9ef930d06760ce4298824b17e90ed616c84f1076a1c324edcc151806310463d8a3a93ab2d542ae8b3c935b0ebc1cf84f108da1cc23a2c0a913d91286587833f163d109e2b5874486d715cc1b5439d8b720e7425084268937146c24d498b952214246c249618aee52aa0bac58502e9256e14189d4928f00cc21448798b0a394443c842a8def14842a9d223111630cc4b9839f08550f5e28b8a9c841f083c1eb449b89361614a55436195921574567413d968e157c59e40ef8d9e452c0778e1e815304f404886af00420d840548329130902a62a98361015218d47d78655211a0b344b046e18a2e3b5a302c3ad2a2d154e048813d01520d8431a962d135a0d742b588e886c30d8405486350aa63ebc79d86550596522492445538152569c1b080910d5e0d744d68f3b06f3)))) (q (q (ReplayFast.packedGroup 6 0x32a4354943302ea326cb138ca485471f544169245105e4bec31f94a1298e191c209852d1ca2521a0bfc343041a2fca0b4c0a902121abc3488ca7073a2fcca608b7c829331fc63c8c7d186a1a441c583ad1e0e320a084c16902921a5c054817f0d6a20bc416883927be49143cf82c502120a8c8488065085a2872151d3fd0c7a18fca8e8a42821302dc0a4816902fe1a5c05486b5105e4f7c4028109076a0d0c31482a3095612ba1dac0a914822e8c7174109829204240b4817f0d2e02a435a882f27be28ec8488a62858b05fc34b80a90d6a20bc9ef8109029202dc3578a3d21222dba0bfc169029202a43ea882f27be26e20b4c10902921a5c05b80a90a22143c1da817f02d21ad4416924509aa0b14251862919aa02a44f286971f0e156434b80a90d6a20e43cf84a689ab143c2848b40876b1abc1628111015205fc05b81490212143c34b86b5105a491416283b5094620e43cf856f094f4ea40e2956a89474ff431f863d2a3a31121dac109016e02a40bf816916dd0b1605b869702920424287817f015205a46018cef29822e3212cd4c1178d05fe05b850f0212052434b80a90d6a20bc9ef89908213052434b80b709fa02a4344810902fe0ed425184a70d6a4f8c26a82590b02246416245818c52189c51c44d5868e1a5c05486b527c6129c27e8689075a488c5008629054615642638ef501fe125c162803709663dc2251c3b50212281a1dac17f016e0e2627e87ee82ff04240a48697016e13f4054817f0d6a20bc40293df076a124c25183890f060e2c257d3c718350e262538697015236741c444a786862802251c4fd255d0ed608480b704360d1c05b81490212086c4b780a90d2e13f4500862907124b4433e85ee87131ad49f1868914263c1c1c59223058b2844b138a0a843702dc27e81278d5e049a0bfc109029228d453d9555143d04260a48697016e13f405486af0a2204242b5817f04b221ec4468127084a24643be8f8682ff02dc0bf80a902d2163405b810909fa04720bfc109016e144428481490d2e13f4054856b02fe21ec60886b5105e4f7c0b88cc082ff344c08ec3ad04362072084c0b70a22052434b84fd01521abc34486b5105e2014093810902ce0e2c9e380570bf2059c6fd839f1b3a21e447287ba821302dc34b80a9023a1ad441781690a1205240bf81090b1905fe9ef8c04823b02dc284869709fa02a4357812702390526357817f058a0ca40a442c5858a0e240bf80b701521a5c35a882f0d12284c50685ab1e0e129c40a8a04858b02dc27e86af058a0e240bf869701521ad44178805076a059c1c593c714250ed61c4817f016e0d1c1c4817f0d2e02a435783b5142504262d586250d2e02a4357810887130e2405b850f02fe02a458c816916110e2605b84fd0d5e0e24162c20b2602008c39482c52ad10e2605b85110712015a1dac6250b560426084925505a255b21c4c69701520e2435a882f100a02dc0b4850902fe13f41da8b0b02ce37ec1c5839f29264f1c60f43b58d2e02a41c486b5105e201405b816902fe0ed40b3838b278e2c3a1dac389016e05fc5b54389816e14440bf83b507122c521dac0a90d2e05fc05b8509023b2c6c08e8b1e8713082c1d6872886f32a4c2828a80868f283c2828a08867318943138a9685ff3cec032835d06f1083610589c52ad105fe34b817f01521ad4416924527fa18f41af8f3a82ff02dc054817f0d5e13f40938b9f10ea29d434b87d5105e4bec17f820d14f50bfe31285ab1e0e49541ca838b03f20a94539417f8d5e02dc27e81271a7a2e7c287897102fe0834698417f8d2e02a435a882f0d1216ac66295a9102a45ac8f9848b12c23b7a0b4c6970d6a20b43bc833f05a60d1c17f81511d61047626a8f0682131ad441786890b563c1c986838b02d102de05480b702122e0c64386b910721e7c08e8bf902fe10b208ec0b70212047457f43318d8e158c360410981521a5c35988390f3e02dc084833916e20cc41c4834716210e261b48ad505822baa19cc10901521a5c35988390f3e20b492280b70d5e0ca41988b2b0292183c3fc8aa08663042405b8b2082131abc194810901520cc2084c0a90d5e0ca405b86970d6620bc41c879f0212047419c8b91105a49143fc433982620e2419c8be118ba10b41a38d0486730ce45818c3d19ce0d1c2164389979e311c216834719e1047605b86af0652047219ccbcf16062f0a08ecf3b25ba0d7476741098d2e02dc357832902122e4c0988d3501520cc405486b3105e3524333811d160618cc6944131859e0e22084c0b70d5e04240648d48821302dc3578329021218d405b898301521a5c359882f27ae4f7c3578329023a1b2c3158d29013204c469a8339095e0e2c0ee4339930612342478d3b1a86128c2c78581199e4ecc12496868263047c19d9572823b02a4359882f100a047469a89ed0ab650bc6a1410981521a5c359882f100a1b34367811d1a6a2c0c75581091a5104760989580816f02a419c86b910721e7c05b811d15820ed4195842c876b02dc1da811d15b10ce605b8af1023b0ed405b86af065202a448288e10d5e0ce431489b10c4e2fc408e8110867302a419c83318c620cc219cc0a907120ce41a1889f26b623d465386c70abe17bc64f433981521ae4417880512222fdc5f985ab292a4f1c60581f906c62fac1c5863305d2) (q (ReplayFast.packedGroup 6 0x39a20bacbfd2bf205d211ac431048208d47cf44078ab2101a0f0c2c12381013644281e1009a2702144c0bf010602d406080c327b20a22565c84712b52afe0f88823018208a2556c08305112aa603f8e1c8513008403f805d06920a22118c8411f2e08c47da4aa19b3e371420a8dcc952f0d0c138954b0859256e0f58e44910b1ce4a8a432f8fd64bec3dd832f24991876026895a865f0cbc30e47078e0e0b3c3f7936105c22212547d4972ca129ee11882fc94b32d5c2ae8b3e932307f44c84a57a54616cc1fb83648d2f0ca434b4a55845639d4b4a42f5872a0bd2386c0a705d2080c3864a53840e1a4a528d1192176053c7c445e1825e08542f0469390461a4a527cd8b0c5e18a41e38d969497048446e4a0f83c2283ca9448f194962c8a25dc86509751f16a3193170325101e203842b2a3e03343e28550909f1a2c42744cb8a2e124c47884ca93b7276c6e64a4b867e2c4a521c6891d361acc10dc13d22964f8c10d426b807a09aa520c5a71d7528ee1a6817e838307041564a398c5a2b8244cc6af0b1a2262518cdaf0ab6157c6ca45e98b5217a2507c04f13812836571855b15cd281e31586d0940753ac4b94a01a98e18fcb1a885093d319a46c949bb8c5618b4609492f867e1eec36887990f1a5a7239dc73b02b605447a5473b9ee6054c858412b925e04ac0a5873a935f053c875490589860f8227cd08f1f96055489a44018802241479f43f9937626ba1efc3df09f10fb643082ec87972c9c1e58b2c87bf0f7c7e583ed240d0f7e1fc83df1f9912a683091d087c3221c44843dd89520f741f049e58ab62d2a254d2071f960fac90443f7877212a21eec3f707ba3f324edcd070496317a4e0c9c103c109b68e6916704da417a4e0c09f01724b524ddc341068633424dcca7f067e29ba4d8c0cf28e126be607833f1841269e62d8c4c8dcf1b9c1a98e25198d0e8e1d18d590c5e30aa4d0d6b305151e0e3c18b4882d305a458c4923ab520d341a78c6a923b26ec491891c849b093449449918d16520a1f0cfd107c248324c1c50f131525ee506855b142125c67e49133029e43824b7c9c1040608244d744618daa1b1c36980b32d1a11824b0cf371625255e25996170dae57ea4a9d0a313d23ff24a8cefb04161a0cb49493389864a2a498c2ab281d21e60fe8c3088033bfc0aa814f20dd0fd67f3840107ea21e23c0cf2b0f0200d2497c95312ae424a47ec0310781176631885d8899324bc1dd8f5d1bb2047c03088fd099124be2b985750775244608f83ba920b58fc7ac48f78c2a0efa3d7c8e11f211c3638687ae91eb464c0a990be8bc73d4c0e180d520b5178685b90bd04da40a22efc5df0bc2178c8fd45dfa31a177c8cc416b82d63e5c2ef8fa291c346341f39190915b450c7fe814f2201228e45194471f0a08dc8af48a3a30a22b48a6489f80a620f2448c0530781001e4488237000d224683e814b218d05ae2f0816a911f2ab42bc8ab288c3118420f48878062007c091487b90ba0dfc10383c083a303740e8407580ea221a178c05300aa0bc243cc4011fed1c8e34086770e4521d638b871307b61c5242dcdbf0af23712413c9a11f9247fc1f391f88ff31a0c2dc85bb0f5f13c417547838ab62d5a3bec68b0f5d1ca617482eb00a249ba34bcef704162ec417846718b4a3e3c756421b8d9e086c59a460f8ada52dc71d8f8f26cd17162b6882908463e3c6f0458f8b5e18fca6384d30bcd16362888505155114de6c78509152d14b6570855d15cd142e583855d161905fe0bf8b1689e7301c2ad8c0289ab2b3c2ad8aca895f201497d93c72a5a1862253c8271689108e21194b68947125408e837f0aa9109e4f9886510b50ed664e89a6873b20149eb85c50cd612d217fc08300fe0a3a162c5ab1e0e2e9ca3c42a38ac61614279421b8c4e228a106c6271a49078e1c881e282ff157458e40ef8d9603ba0bac627180105a62ad8b1c8293082c9808ef705d20e841d8870c824f16ac2e295050ce1008e7d689ad0406008a08ec4952b36429a084c38b00c502de05b8109023a296428485110a1e32bc64b8cab1bf615ac0b38427194221ec1c58cbd291a32e208ec109023a2854084811d0d2e02a453e86b510721e7c4169245111e22441a793fd18d211dc09395411d62038c14d81a12629049e08e810914fa1abc1a182ff1489047608480b70a1e049c5a38127023a02dc28881091662059c1c5856b1bf6109c43d8b3d16be52345ad4127816e143c08484fd0152086c69a856f069e049c75881c50b49049e08480a9016e143c10d8d350d5e0d0c1ce8c46823b02dc287850902121abc6d48537169d042605b80a902120474093814914ae280c528850b149a1abc52984fd02d205d44f686af0c52189c51888f7149d05d62ad855f14aa293ca2085851cf6060c2d1416994960d0c1068a30829304740848a03023a042405b812714a2292c05486910b56189478386b51c5e49541c58395105e0d0c0fc8a4f25f60a9451841278212047405b84fd024e280a08ec109016e143c0a48af7029202dc288810902d204742b5887b15e50476288850909fa04746474169829202dc08480a902d2059c1c586911e0e2bf20b4c50915f1052605b850f0a22142408484fd01521abc0a4821b14a624cc0b4817f02ea18a43138bf311ee326a0bac0a90faa4f8c34489ed0546) (ReplayFast.packedGroup 6 0x8d611a8651065108d656381ed0bde0e8c1948c390cc219dc1b888810456270c21283490f6a4c646f385a50ac613842c98ea512161b8c11a88cb0e762a1233bc6bd0cee20723dac1c50eaa4a6c45194b114ed05362b9808e800f217c3da8007029a05647a382391e85001e0038f9d04723eda3dec59d025615dc6458c232a46343a3dac953029a05647ac426594a2474413291de8f3b006c47e4235846a484a371c3f506ba242c908920922d2170c7e841ed8c62560c0f686e307ba254449246e38dc60ca2397ca21146e2934a918a708dc718c43f6820b1249194617786790d790f76063893283db214c0f6892486570d7419583dc83db3bec105868303d917865798a09165e2ca42f08ade88e746342399194863f0244323424dab2a020c487898912ca24a4126834d03c1093612689fc858f082c718429d85ae1a9c16392c102320c7c71841df83be0a744d54117875a045c2e946418d6200d443b871105bd186635686188a174c646f3859285bf0b7c28544b583ba53cc745431d8232292a176c6a7259e1a9c25a42c785ae0bb496082c7040638c2176c2d70ca20c74176864b063f190496c9257063e032c0a0465185ae38c4960811b022a14ec3204321869a2e2218ec757058f0b1caf283210c810b1e18f831d058e057230fca23072a289230cc2df2c350bd6345855f05e913fe1dd8074891b123427f8fe88c0716fc6c483951081179693089a08ac31a2c466453d891217ba285c49f1e6912d616b8029017e23b43de444587163b2221cc0cb019a1942206c40d0f39102e31689908807483c2f291a0875315b41d4891b0a4239a47d685a513e24b9422c43b98c7a12ba1cbca0d071b0ea416142fb8c7a238a161c521081109264ac8f0f100504b60ba812d167609240ba812d094109260ba812d049202a416188e50faa20e43cf833115a22ba44678b0e858702dc04889ed025a05d43138b5a849305d458f812d825a2a8c09680b705ae0bbc1618121071a0bec3ca8ae5174a490c41792fb16b218d41b289a1006609242058e89082a0c621c6c12d016e0b5c17782c302420bec36680910f2a2b945d29625105e4bec5ac85ab0c6a0d944d080330492102c30f841516390d961dc960285f702dc09680910586059c1c5959116b10b0e09680b701222b9410091a2843715e429e41fb82ce29049e7417f872a12d2096c1fb02fe02dc096809113da1f5441c879f105a491434884a5162e22ec59e88b9160e282c783834d1eaa4fdc1c58647038e072414d81670c86502459b89370ac107ee312812d167905fe09680b7167a2b2434894c105ae2cd4570833105de2ce42228a0a825b02dc10d88a705ae02443ea88390f3e04b4285817f14764fdca598646825b02443ea88390f3e20dc397882f25f620143158403092a0d9437184fd0a4222341c5839707220e3421c8b31162a2ca456388b514124fdc00b861928f207ec14d82c3047a0434321812c843702dc315809105f61a4410d42fb8122229c2af82fb0c062c243ea88390f3e233c19887b4914f18ac44ac09113d90d9620b80912b2202445af87d50d5620bc5c38364911b0e2c1c88e69160921061c88d668f6b2b8c2af8ae0873b04341ce46e38a2a24aa359d3530dc5128e2b284a2823b159408e469785ae27120fbc5bb03ed057e105815e831f125c0c745258a4a4b2a349cbc11161176e0728f5e8bb31fbc453453d892214f22dbc6350cad16d61ca85cc814321fcaf180a08b03158cb5644e1aaba44fa25bc55d1b09101e06d8fbc8773012c1dc421b8d121ad410d8f86846321041188f82822f1a0408b9682880725cc481922306fe102a0fbc2dd03ed0d1e1a385110a122ca21bcc3790a2222521fbc98b1306140454943c78dce242c1e4889c82eb05d4980828903b10896356868709ee0c2405941d98d5e076416b817526021a0c0f683f70d2d07660ba822509c2220470e86392a3207642ed844d078d08960ba82ef0c72089410283b91c390f1e2f7924922da19621dcc9a10e1602ec1304289851254d20bad51902e90a2634185b50b6e26f20bac1750d5e02dc16b952b05de045408895352a5e1a4caca8289104505d6a8c9517077202dc0ba86af01520ec41d5939d078e13f431895352a5e097c2018ad928ea048a201ca3d116601721e3c3b9015205d41d595350d020e841c587950d121a4456c810d0d6620bc9eb83c7080e12da1dcd51702ea17c435783b8878f290c5278d8b078e30dc3138c5687734a2cad54175aa3202dc16b817505de048408c85d902ce2afa0bac0b7075a138416b86af02ea1aac2d98a572a0257f454841758f2a0e9c1d684e101521f5441c879f13a60ee427e817513da28d4205890282eb22340ba85110b0229f44678a448773274c05487d510721e7c3ca83a709c21abc1dc89ed146a102cad543b993a602a405b83ad07720e2c27082d7123a05d420187b5276a208a3dacdab279e5404afe44038faa20b492288350f6a100ca2f89e70aee59c24e9c0a90faa20b49228795074e13843188a7313a627b2539cad315aa597c31f8f0d227215dc71f8a3a946b05fc51d842d0a59100e539862f182e307451a8403182129ce6938d211a1e100c5394ad98d5e56aa51dca3b0a152afe16b867510462afc05f88ed27b92a4654895aa88070f2420149c18c5618b45f844318716))) (q (ReplayFast.packedGroup 6 0xd0c16083cb191e385466b43cb8796344c5d783711ade10b43cd953d27c60f7a195c3711156344c05083271ae6024435a882d248a35bc20d832b1e19106e1b88d6f080718fc6b843e1864e02821efcf571ae50f761a9869e879b0d4c30d437186e218f41e38d730152191c1e5c32b1a250f1e35183b7aa7a0eda1dac0a926a10dc61b883c7016e35ca1b8cd7105ae1aac6898baf2a7a35cc05487d50d2220bc41c88050f3e0f2c6b694c128f2309c0fc863505de0ed41b843cb8d56344c5d785b32b4e05d42f98c2703f2084ca7c43c78d460ede05086be876b335c9fd949927ed0dc64cc85f30ea62ca2195c34d19ad0b8e68e82db869a338216cc68703d6041c42e42b181ba01ca152cba9069a2e5a143cd810c7e360a111c0f9108e21ca0b0c34329b5025e05480b70d56025a0a6c573120655642678499141d025e08f80970ae616fc35795ab029a192c4eb804c829b1abc08f80b72b5607e416b934d04060534053846d0716556427e84890d0e169c1434097812e1a042d3867b0d063adc9a684e510de13f4347838b044605840fc82878b921ae2111c5bf1ba63a9a04bc489012e1fd405b40978c6615cc04b933b016e11b411185f682a305440a98f7684ef092c7508ee7293d09b6312868b1ece52143bb838b03f2204415242658f7608fc6f2425f8d1a4ee2121c3ad26c108d6345862f100a1da43dd9383088e09da116c33f0eed08ae1ae80b2843f148410f41e183c2558c72e42278fe236020f0c465086a20820b9c3db100d05ae03d9380825700fc03796ab01ba4482051c2871109028619480a10d46028c33d835d016650ac2fb847b05725a5c72c40a38652028435180a302d604ac38385b302e60782095c329014204ac051816b02e61a0435186bd0ade4a8479d864b009a374c3e485990a9e4fac4c941ed83da3ecc120915a82d7028c19480a1025605cc2d9807102d505ce35187230e0105ae09582e10652028435189b701420ca435180a302d604ac17087230d0e16e42f7868700ea05cc2b18ed52cba0cc4325877502ee0334a2c417386ba0f0c4e182b112162c540b982d8825702841a5812a83c31a8c20d9425076e089c15c943082e707142cd8ea31091053e1608a9682570bbc051c32901420b8c1738c39014605ac08d811f0d4607840b98687128e24ec27e80750d46046cac181e10256242c1ae81730d0e122c35181732bd650ac21482b900563cec330864d10d214bc2bb872f04ca053c0f68b7917324f6c5d741ed847e090c7c0414fa24e43340a78fb282e71a043a980c1281d04ae095863312620aac1428fe5017a07540b9886883c317dc3a9812b155905ce2a4931c81470b9c0508329014600ac00c80290182048c113873709821d4455640a385ce0b8c19480a10d4605ac0b980a3276a048425d40a38146241403a417385ce0f74a8d40a392160d742f78905110205cc32e865b0c6a193cb0486610146089c1368349071d05ce15e83990786242c1b889c3045505ae1948737014302841ae8357078e1c52095c7dd2b2902860f680a105ce05ac950812b190a15ccaa8864b002e0132095c0a1065205ac95081ed07760b9c170822d0d7615bc79d88850c961514026807502ca273c4ad817303fe15342a481e1278a060c0958c8b1ab6343c5d5860719a508b60b592a103da0eec1fa816b01420b9c0f692a1077639d42b78f3b110a192c2a2804d03fe273c61981e1084a10ac003861d0f7905ae05082e705c207b4194816b0d7608b402a8234845b148c11685ef12160d7412f82d883c3078451042d994120f2c27c425f917a1d542cd86c1295e570a0b5c0a103da097c0b58615056f2a74aa8425f81420b9c7d481ed0bde0cac485835d04be231c50441e195122a2c30081e084bf0f2c90440d98a460182050c32901b2148c1fd80a0846b211c2f783be845b0d741ef889d12461b9c4bf83c9072617fc90e40d9814207b42f784fe8143028406c8f3b03da1b0492883c31216270c2ac86350cba0af41cc822ba4be2c520f0ca8915062a2c17a8a8081b32a74050c0a103da03640b5c5ef0775036606c80710651036605081ed01b2043e950891081b302840f6890507c2131430a8dd904562b1c1a494af0b4902860f681e101b2242c1ae80a12542018c17782db1cbe560c0a1810f14422de45d7838f025e438a087c2ef05b2097c031856f05a21a141d1835d03fe242c1a48e4709be043c6158c2d0c02100a087c4df06920af44e1810f02d64f142bb96152876497c646855f191505ae26f89c3038a060c4e4961512120f341da8d611ac62524541410f84da12a4270816b0c0635e2050cac70652036403882ef110217bc72f80a105b6050c1a4950d0bc1036619481e10d7613f40f6810d0cc208d4950806302360e8cac180d9175a2e645d78bab0686157c08740d98a0657ac90d822d056e02ec04f890b00ba036482082432381140e1a4828512160d74af7826d09521efc270c23b0b86452211ac661252612d40508ac70eae08ac25a834912160d74a8683cb04d907861948651046a018c95081ed18720784212cbad14422de45d7838f025e140c87941e183da08d403183290cc2046c95084252bd6486c11682b70176242c371809f2082078453b442583da08d403183290ade19841a48e470b3a137c2bb86e314ee55fca91863f1929) (q (ReplayFast.packedGroup 6 0xf483c9147231a1f8c85f84ef09da088a25dc441208a037c074800d10c65572212c05917761092224c7d322510a5622082952089110606f9193232212ec8c584410f4a4632220c485016a02f400680bb0882447431b91811f221ebc22444bb890a02d405e800d0176110488e863723023e443d784bb08932514131826f04d211248a344bb890a02d405e800d0176110488e86371f22037c8c9919101723a7447a815920f2057407c84ef09da211c439847d231912160069191086610dc221918f1876462a237ce9d0db111067c8803901be464c00687af2322116c0ad86fb0dfe4df43a180d7220e12148c58441086610dc23744859f22037c8c980390f5e116c37d937d008a464223ed181228e0254963909881bf003406f918d00da10d62cc911c80db41147c8919108ce1ebc06981c500da0c5c3a087d1086a462c24180d7086610dc23ad10708df59cc8c7444181a6022a21ac4670886121206fc00d0f5e03ac0748f9123020c5c21a80df232d10d68c8918d08ce1ebc0698e20870b134427487e3217d0d66268964a862f44742208f90852b3e448c680eb2302464423387af232e3d941ac400da32a46340069045052a44740768013080e463a009cf91007203b48c08013232211a43d780d3062e120c5e987cf1f624df4133826304d2111a18bd191017a10cc221950923150ad69c884a8852b06ac7c840e78866110c07341ab8026464423487af01a601b43e88483086610dc221918f01cf462c1bf8f7e80db00e40e287af232202e405a8e9d26da4e4472b845b134a0554214919320f203e40ae84d10d5a139c005837310e638c2009d199002646047c880ed223a017c3d7919100da207c3e886490f5e02e49b6939108ea0e1472b84d1217e055421a406da23a01dc8c887af0bb5004e03b805f232211a43d780d3017a02e474e82bd0536039c3e887cf0f9a4e449be879100da210c04a81ab2312441c7c88407217e00e48c78101011610cc221813f1da6462c18b943503d62172006d18d232a00348ca918f00fa03a488e80eb2302017c8c887af002645e4135c2950bb5004e07591910026025413f9510812b3e447d8826b228d003600680138e061f4c009400da32211a43d780d3001a121a009c7af232211a4237400d81d244747c8805f232211a43d780d30fa21f349b68095002611f4421800d134a441c1e7821d89a23b4a04ac0eb230202f414d8295233245e404a842b006659fa04ac0eb23020a548bc829b23323e448c88095089a0ad48c58fb1043912a67398e5288fb01643e887cd2722004c000806e88df034c24344079f2200e48c0919108d21ebc05d8437080e2f4c13182691f62112674c9178888f0ad48bc4441934a055427488c920f110e62a58e32886b057483c4429a23a3e444d28155084241e2212c7cd22510cf6a65921e85231f547aa834d105e20e40e293df0f3e11241b482bd02ca0cf49d941e78522079c9d9441b864e1eb20ecc4b303b10c8e3588322880719ec201431381660c4c9a087ac87bf512496b408f8ae6047c04742899a1627d45f3841b03f22d841ef8c6103fa0a246e5441b87be2f9c6a78c61119e0b043cc87691d42373a201c20b2a690fc6105894a87bf2d8437786351e7652ec9244117822e04420a7c34d029d082606e931483df0d3c5bc40578c7a16741fd840f00ae1cdc2b78b150ade168c0e28b2f116e2c1202bc3fb00ae103c2ce856f1665015e1fd859d0dae19740f785a3296e16742b7812d0daa25dc157913f081e384c11e82030412015c35782d71c3626cc7f19271017e21da0f7c59d0ade52dc2ac89770b4607bc89f83fb081e0abc709823d077622f411e812d07e221f402b93170786024488a935b244a48c42208cd28797152cb2d437786ee10ec237870501150f0625c83c086e301ec704434b85b608ac00f803100661d2443a42db86ba242c1ab42d5805a0d2c3c042b98a461762124c69d05fa568c958423d841605d2119c3cb0c7a08cc6c083df063d08ce1e5863d047a08cc5cc8bb906420c7a11ecd171afa0c7c1a68cda84670f2c31e832b0d3608642d48233047a4f4c92a857905aa18941b8423d9a3a360c16d824884670f2ca0d84390c7a0cac34d821905ae07e4177815d083634746c1823308063e2c15c847d27b108ce11e823312d6204c3cf93f719c1106e35a93d3106a570440482330bd1100e21c82d70692194c846847d05de05747c543cb86561a6c1e5842504320f2c195869b0d6a0c7c9e9841b106a20b4404924507be100c1a68d171732346ca608c10884b08646c08d7d1b0633849028bb91a3a0d3419f9215049250e41838e84883708641e5832b0d361ad418f93d3106a20b42bc8809248a0f7c201834d06623452201ccdf065615e42bb858f0b5e48cc2f3852909ba440c76990a719b10f7e68c834d19b90f2e195869b04320a1c35a882f100a0f2c6bc8bb51afe53049e38c2d0c6a122447188570c050f2e195869b04320a1c35a882f100a585431f8bb71af6487c61783cb069a337a1e5d1f30af20dc61988d7486570dc46b78403175e0dc46b783df068a0d741e58d6d0c020cac323829d1ae5092631f862504910f7e66b8baf06e235bc1e58d6d0c020cac689834d23dd0f2e1958d13175e0dc46b783cb058e29546478215069e0d748c443cb9a262ebc1b88d6f184e) (ReplayFast.packedGroup 6 0x1b42cc804a80db1b140548bb880a30f648c09045001644747c89593007231cc20787030b321f4c025c47318e100f606d803c808b01141f98f90808b4114221838b00164474025804526460142022c00b223a004c22180db008901468c4808101060214883917908b20cd44a6404b9f22460482282b508861c243e8826721323a0c1318269228e111c8cc40439caa42fa009c46b08d246643b0919480173e4400581c502b6464c18b919502aa41e44d2918d08e6010c009804b0e521294261918b272e00fc0de9189220e01e40d080f901ba016417481f900a2375498c93f9208a098c3e392e280a30dd401f80790342037402c918105322eec9b881c30f464db4ac9812907360f3c1e8862b09a2136426d81430ac20bcc19981ca809706f40658473232a068406e805905d246248838079038a15bc0c98e2323020d9c22f4013808607140ad9193062e11cc00591950342055483c89a501f2037402c8e9d0852050435684d109ce13ac028904500fe012c411807f231a3a7417481eb1cda374c141886122f246048c5939700263dea028ce9d01f2050427584e70d5a465406e8039220e0ba40288021232d014674e81eb10e621841c3918b06ee463a021c1c502b6464c18b84730016055483c89a501ba06dc9f990451da6139c4e780f9007213443568081231a3a7417481eb00a2202c4308dd323164e5c13187ab1bf1002e16b800a80274db46fc400d80ee096cb3f82632332022415393728017002c82281c502aa41e44d280dd0852299c4e780cb220e4624172914700863b0c8bc400b8d0619e40e2815b23260c5c8ca81a102aa41e44d280f901ba01640048e9d009602340de81b7220e0b5c61c800b013a0b9441e8ee30986145c77793970b11002e239918d09a201e48c4804b00fe3a740c6800b03e600d41b987af079e4db49b88299054e46047239198801746348bc8e3d1c8600449b687af079d002605c800d0016023403690451f2203ac8c08009232a002c88e91910f5e02ec8bc801304fe3ec47ad82b08177016403d826a8027003405d8012811b0b5c214406d801246548c884690f5e034c24284830f9e4df404580391f2100f63d0808a8017003405e80b9017615fc0769045230207a4005401383e6096a005c0130e1202e405d80bd0afe41147c88039001646440698e491faa02348c5918f0866505a009c03d20f202e405d80bd0afe41147c88009232a00343d7936d2722395c0a590bf02063954268918d2c96004a01ec00b001246540068179220e069c17280b9017602f42bf904500ee3e4401c80ed23024644004919508d21ebc0698fb1228e394c2f1826f0df60a6c9be91991faa0234073918e801714ac01e911d01da002c8228009232a101c8c680138026463a022c7a1008900f60049195001641147c881ab2319002e8c88009232a11a400680d3017203ac0748f912302447402c81a1001600f48c483670532073c39e87f71086160c10e9106807b040c789400b81d2447406990bf134a1f2c3a0939101f9002600687af01a6002c01e911d00da00248c58f91026a0944095400980123e42036c19f033a46245e590be801300f488e8135028e42fc0ce80090446464a004c03d223a051c85f819d026a0164006919101a64634233806d01d646040d493911ef645e40f981d100fa01e48c79107020e00220e8c00d007a44748c6806d01d6460402c8147217e06748c8846701a604d40d493911ef645e40e882b3231106a600687af2322034c0378095007606a20e8c03d223a463403680eb230246442338147217e067409a805906ce2eec39e81d0828f003400580b902060b5c0a34135807a002c00686830cf202e474e8135134900f6005800d0d0619e405c8e9d1f2200f405a80bd017618dc8c080b90afe41147c887af102e003405d81e984c609bc134914722f207a412d403d826a166447a400ba3221344005918b007a3e44b5586f901bf4cbc4a0918c807b002c8c5800d23224634233803d020613a470b919306221e948c480df208900f600686790d0a13dc2cc89a48017464401e800a84470a5407ecf910f5e395c158904501d623ca005d1910016464c7c882230869002e005800d09fa3e4407e815b11ea056488e8311087a41e207ec00b001a3e4407e90bf06224b8207ed19101fa112439540fd81fa44742688773129d03f626887af017a02e405d857f208a395c37c934901fa42fc6f59463220d03f600683110206385a005c4d1001a1a0c33c86850f5e464405e80bb016a3a748c480df208a109488e86371f22460414c80fd23260a840d29107231a10fc72b86f9265e002cb258373231e0f2c16c843308f910fe0ac8e4d20f10a867c8803900b201dc00687af01a61e440e186f91f62395c0ac81a985ca41e207ed189016a02f405d8425223a18dc8c0829901be41147c8803900b201dc268800d0f5e034c274918d217e06a4150871b0386052ca068fb120f2592c0f480fd10ba463a212d1891f22067c06f90450f5e464401c822323260e1622d82958dfe1d0c21f40df8f5e464406980eb01d23e448c0911d06ce067c111919301be00042124223870a463206fc15b2726116a006d191001a00f6233918c801b110482280df23263e44074911d02b6464449f84bb09a20a548c58441208a03a488e8f91001a464405a8e9d0076))))) (q (q (q (ReplayFast.packedGroup 6 0x3c1a022c3132a31010e5a883c9166501066f3931908fd00f647b94c880773f4c4d7913680730d3418f400d8b5e18fc006401f939e584ca998550802715b42b7812c801b18a412582d30799002e3cb951707620e844f0840e801346448cb800d20f23e4401d8009231e002c23280e1007100461f584d700de004437c400980824474005919101ca002423c804280134644020911d007a462c00f800d20f2011400484d109d2463485f846707b637e494192ee801346347c8800b232200f48c596ab0dfe1d0c233805f008a010488e80e5010a002400980d10526011c12a9106808f01e40cd8208808b010488e919101ca002c021d1950342073401e918b0016016a020d191231a002c01e918b1f225aac38187d32722038402c804b0082411400f8043217e395402281b10036441c03c8051034e011a028c467007a462c042800926e20a4c068847b23320dc414d917902e64604219827a8087007c0258043001600f48c58f912d561be49a48453008d010e006907901e203cc021404b807a462c005804b0df20142025c4d1007a037c8c540478b324652022c1011ca9007e00f80452329007e00f8041208a1144227846e803f011c00f951e808f00f48c5854708f2003483c8047220e03d402090452326002c0048e9d013a33d438e817b009644740c5841f17be5974295816d0346069485f91891bde0dea025c00d20f2464c023910701ea066c0ab9190807b010401e9044808f46448c98041208a01148ca84790a9650648c5800d20f212b4023804b217e3d840c181132239012e0228439232901168c9800d20f23e4401d800b1ec64642020d19101b6002c7c887af1cae1c0c3e9918d08ce121a01ec009089a39fc042837f12de49d201cc3ff1c4d004e00581bf036a42fc3e5911c801b46348c8800d2316119c01e8f90801b46448c68041232600e4005800907c600343e893910026463c02290451cae3e42022c44d0e1500368c6800d008a01048c983e308ce3e4407084830866103cb1140458072221a009c04123260f8c9b680452c9500368c6804123260f8c23380390012004c1bf818f231e39fc82280db086e120c3e8800d26da0d62009c04b001b12948c6804123260f8c233800b00260cac289926b075a1f948cb932f001a0f52025c4bd094a4634020919307c6119c00584d10a261f943dc932f0fa2592c8c780670b0a012a033d22f0b45012e23c965b283210cc82280db090501067c8918d009646443d7846701c200f48c584c300ce10cc24180410fa1019e01e918b01c200e400580091cfe588c822837f1cae463c38184371e35012e8c6919107b23e4423380e1007a462c02089b4807b00e4005803d2d56393c4104039801600e48228187030a4474883819b0096462c8c880e5039a016e3a0939100a35aac7c8404b9f2200e48228187223a0614883819b0016464407281cd0e824e440048e9d11c259ec8a388452b0500e6028918b1f2200e488e91910f5e03540058e5700961bfc8ca874306b5013e77c83ba80733e4401c80512316002c0c0910700b642fc21e947d2882464403687af009e10cc21b842f231d016e7c89191232e068c01c80d500160ffc0278e57086610dc37c8703231e05ec3e996750a561e3ca0b40519f22002c7169190809f395c06a8e2a80234cbc9a483cf002204ca025c0e5001600e472b86fb0dfe4df43a1808b1db6035c2198474808b134400940419f22002c0048e9d2722395c039904511e624844228066807b002421984430e164112009c4d309ae465446490be801b267c557400ba322004c005911d0012075c005911d036242fc0068e9d1f22052c1be907880270034005911d030e41e47c88159232603840c1910703164634233805f00123a742cc91950db2069c009918b009e211422a8285013e02548c0828127223dec8bc4013801a002c88e8183220e061c83c8f9102b2464c2cc919500761ebc8c687d9007a004c8c7403d9d3a002c88e800d03161b647c880e1030e41e40c1910701ea4634233805f08a24f5405191791f6238f49919188802714e40f0400da08a002c88e8013035e441c0da9195231a1ebc00690bf09ba01048c7804523163e4447a814b20f2130c02981b32312012c0668e9d007a01440c48e4680a3048c44380ff1ed1010621b870e8027003400988f51f2100f636e91988027012c00690bf00b6411406d800b223a002474e8f91029641e4991918903ae06b40c48599220e1b648ca80f708d238f48bc82a904fa0972006c04b001a01443d7800b223a51f483c9045036205040148013008205140049197012200f48c780890bbe17d4113405187b2002c88e800d28fa41e4822804b036205040148013008205140049197012200f48c780890bbe17d49358288807b10dc01e400da08a002c88e81b100a2012c09f80290026036c8c6805f001644740d8842120f201044e79107027e03c4017808d2312069471e917905520032046c1b1027e00a44d885b080a3012c005911d26464114022918b0096014483c80410c321344005911d036220ec16e9197004200248c683e51cf2463c42e89211f220c042ef8089855e11ec3d9406d9d3a01b2028c0452316012c005911d1d3a465c010805100db0e041c195dc80a3014c99183228097465c7c89181208a002c88e959300a20ffc25487030fa6) (ReplayFast.packedGroup 6 0x76a084c109024713f4359411389fa154c0028b4d0d660426365812d027a07e42d583b481870c9ca5280c2820f0cfc78a408fa69a023a081c1fd0c1a1e643cd88050eb2577c9c140ff81fe03f452e800d14da041c95f8a490012040a083ca5d020e03f45728ba314da1b3c07f85230a4e1474531805714ca0f8424687ad05ee29a2083c0fd002a015c07f80fd000a29a40838a61072229b47b3855f14c60ae4502410781fe14f2082c5210819040e39b8a6a81ff03fc00680fd0c1a180402b956114d50406b4c800c81fb03f407fc00514d103f653780fd140a02a43ea882f25f6201434880ff1466025453640ff94de003405487d5105e2014b4c8a6c81fb281453780a914c229bc3ea882f100a1a44536947924a63c1c0fc810914c503e631588050abe0e541ce8cfc81ef024435a40f5867a10b202bca8d00ae18f437780570c7a03d4a6c807281eb28dc00681fd14e2297c038c62900cd015e504805714e2297c1a68635285e2a1c79d872706ae4b4c15d949b0f0e01c4a31841f1001015e006800500ae28dc0398a71058209dc52f4071813215d4327864d03ce1f142308e46803f148c2b5800d257e01c404485d906c22b0429f8acd003e0f84283957080e3148c2074063823e01c2006c00d00c6003451780b7011a20e43cf8a1f143a03ce74582bd27ed018e0028a29144618ac517869113fe28b405485ab076a3c1c0fc838b00c6187a006c9ff000a28a42b780f30d461a9449e8a2b144e003450e40f3a94a032c35f40f181464dfa076c9f9130a0c6c08f82e1026d003631a8a19145a16fc2ee84d101d6003450d40eb864e0a72011c521004503a636383de81cf0e041e040e18abe05fa06fc5bb104902f69dd93330d8e581c1ab80310e3e033c05e81af016614cc39381bb0ec50366312812681af18cc2e240d580aa21ea05cc633084500361a0800c81470c9cab080c281132e6419080b9158e028c5c482b917320cfc002807301722eac04481f9175a1edc5db40d38f0a3214050813081a31b1c1a5960a8173028c56392a10f5a0d5c193835c81132e6456380a312ea07bc0448be5254102260028ac7014625d45bc8b9900e602e45d5862b01a22edc044942f0c6a2da41a186d10f1a42445c44089800a01cc5d5862b176e028c5cc897503de05bc97e80891769034656380a30abe03645d640b9958e028c345868d00e62eb405c82ce81970c9c061cd09014102ee42580b9864e20fc05040a3958e2edc5dc80a9016e028c0fc808d105e2014a3c811100e5028e04e8bb7177202a40ba80730d223c1c1c58063071d027604e8ac6813f0014039409d977202740af8073016e024404c869103ba0e2c7838bb6813b2e645dc88e711d62da41a18633016e0244046882d2b06491438b8b89176e00e47aa945f0c8a176a04ac6250589023604887d480e7336c5d98d17069a01cc6be85890d22024435a8039107218f43cf93f7085a0af42db8c2a80e701cc044cd09078d01ce68b834d00e654f46498635067e2ecc6bc928f1c2a1bd415e885929fa3c32039cd17176630ac467879927be01cca9e8c9280e742446bd406f8c4e4c82036c631022d017e3ea882f0fd60cb44f6405ba1a63ee40a5908680b310b41a192210f31015e54481fd146d011619386a705ae1eb41788df2805b04640908a530c0900662d5884e800b18c476a8004801318fc3a6885527f90016004800508ba017c318804500ae540402c95350032016c016856b0a46167a02dd37f0d46016ca129341016500b6022953d0c62016402b800908ba00641de834b0059016e22e863126fe1cdc3518523284a38dc1818c28805b0164a9a820b005901660228d090012016a02bc0451a120024318805b0ba5011622e80450c6202a42448009016e0b5c11e80571dda27bc016c6310db200b432e4057891224e2022c0090222001422e805f0c621dc41f889612a0e168c27e8a5916662d5c59f94c5169100b6aec96ae803356ec2ea400980be117400283d91de618c432a82af00324f1402b8527029221fc01685a10daa146c02280591f8e2b5c50b82410476437c8b180092632050408181051ed64a4202cc05f08ba00141ec8ef30c6219541578019278a015c293814910fe00b428d8fc4808b3f14901402d82ea02a49fc91ff1f92472c899905d2406039440f805900f611a40d087d10f9a1e449c8816b053e395c00491ef12e20c549434019800a017c31880570a4e4f14779845d00320b3410289bf04161c2cb014019800a017c2d085590daa18c402b851b0a4e13f49e28ef3057a23fc32a845d0652565498c95d905ae54642d987df041e27bc0fc82e714a604e4036838b091637a410980190152100455d89fe80331e54a8392b31691001600280190c6200b40228631019a236a022c0050a163bca016d55d0a3d001622e9531003200142c58556800b1aa43ef85b32a3211743188045106600b49259617000900b602a85b3077a3bb4a8995dd05a90066980845d2a6201bc6848833022218c4aca80190ede195a00cc02d00321f7c02288d9077a1ec405b406f818602fc2c9406d8c620ab2033c24b029d017e318805f280219742cd929b0806513202fc63100be165c436865d0caa0214b088e4680bf18c402bc0570ca9016e33a83b680a32b5c0218230809f303c1a68c2080974a8402740478152)) (q (ReplayFast.packedGroup 6 0x22ba001c8d70003000400187670ffa001400840038002000c493898700ee00144f593ab1219000e000896300061e2c408815f002327ac74a89fa8007261c03c807b0fc100062b780010d8201f403b807b0d8e1c940018e11013a3862001c7250ebe1b1c04c93bb0006499413080b3019e107a001c72500fa01ec75c873f03763af2000c07d00ee01ec0008725277a384475c93bb03764f12000d583000618cc00080110a3a0f8446982ea8023560c31185d9014a0fd405683ba800700042b795610a4e4a8400895290096000c0c185a4800715bca94807d00ee01ec0cb800303aa02ac8288f29255a01040ac904920ae08dc433404b8a4e012a055c07d00ee418c025d6730b39004629384108003560c055804b0a4e000400888290896060435b404b8156047c2b7804a815b174468483e111bd02ae08f95830c4600549508075014b01dc03d8969122e02244ca898d06860b042e0825e802315bc0c385a48003149c95f856f07b2045400880010302167c072854b0619004638c85a48003029400080ad015601e403b8193207a3c6421e902502a6004481c40e5800202ac03e807720c640fc1c28f28813b519407440858e221c92014c02900621c3432540358c661962013c00502ce14547808027123252dc3c98034804f492c013816729d200d6005822b153900be1f48027289a1daa013c51700160dac0138d09016a02fc0eb8029027e0ca413c80b7112d009e013800b0406059c1cf84f1005e132a013c027001600be28b82bf0651009e28b869705d1002e005801b8a2e103a005c01b0016048c08982d70d5a124c00e8acb02cd007610c8488803715ac16b801b0016124c00e84cd063a0b9c03f8085254623b473080fa803b006c00584930246537c16b89f3077e492c261831d023e4a8c06b401b80161eb4173924a8017009c1b580270016145c6fd82d70926006c263899b073e38c401793cf003a00d42dd8aa8805f1ab436986c706ca2684a8082570166526c18484fa803b37ec09182d70d5a124c9e78635005d006e013800b1bf61ab424986d70daa0072005c5171bf6048c16b86ad0926553c00d86e1083a556436b86d5075e002c17f88dd005d009e16b82ef0c6a009c0b386ad0926130c27b403589260424213402785fe048c08982d70d5a124c268813b02ce130c0298127279e211c21383bf006a49840f8828f06fa378c10c843307f6027402b802722e6056c7fc8ff31fd6039493341278d8e049c1bf9654803b00741b241278f5a4be4059412385ae3bec16b8403279e18e410582ff08ad044e28c86ad0d7900be2de895b003b00742f2401b873e1b82005c51b0276127c9a3810905be1c4427a800b021200c400d8029005e173c320410982761ab4b2b851b0062001408c889081b322b40a880d88103008403f808301020d549c6891281f70084042808301020d5443891fc81df16a4300840a81c357ac90d828a81b33d640ad90b480bf0ff433580e0806f0014077805f01b200dc054810913da1634093838d01f5042602f858d024e036427e84a11cee047c0a68061011e4d3410189ac81f70ce431385091b1d03be06c84fd15ea049c02f8123075a207424c849702ea03ec28480ee81f7224c25940ef93b212ca02fc0d9006e02a407d8af5024e017c077850913da18ac1c68d9081df02a44f6862b071a2a6202fc0fb15ea049c077811301b200dc05486cd02121424248888f23e6017c53641098d9a13f405487d5105e20140768b4e81f70364077813309fa0e2c161860f024e0e441bc40ef81f6042407783f70c4e158c363803709fa02a43ea89ed105e201400285a50e5a16747c792530aee4f4c31e865b16ce0b2c7f140fb821203bc27e92a31206488c1c584a301f604ac0938691008e16340ba83a7096504ae27e81e50aa5042627e958d15ea042409341239b7a142455b4109aafa154a077c4fd01de02a40848567024613f43388e8a82471a44357803701521f5469e882f100a4bec002872d0c4a0b140578a3c821313f424a9223111659141c581272b221632077d58d15ea222c0934037806e036606c80050e59036627e86910d5e26ccac680470716104201bc0d909fa55f401b40d98256048c06c855d01de13f401b81090a12364418d838b02671a44023410981522a64549869502123c1a095c0ef09fa00dc084803701de048c73b81270a2214143658417012e2aaa093c0570a120caa091c0ef09fa00dc0918e770fde2262091c0ef09fa00dc3f780d90aba14da084c38b0635036608484fd006e02a434886b5105e201441680ef0ab21a2408980d928f20b4475441139b761424559410981de00dc1c48db90a122ac2077caa70aba0fdc07784fd0d5e1cb44d983ab081103beac680a901de12acac840ef81de042425b8da4821314244be8aa681df00dc27e80ef013202e2077c0ef18821a4412c40ef89fa1a54023838b0c1d00de27e8109006e044c09185010d2a2d1c023838b0d5e183c0774113806e042427e80a90226142434a86b5105e201450a804728f20e2c0fc860f0259044e0848b4b0aba2cdc1c68346806f042427e811302462d2c5a6855d006e2cda091c9e51681044e08484fd0a1228444bd855d1416284c01bc18f006e591424c81d882130d1c27e81130a121a54084922307160eb450a8047142504260848123000a) (q (ReplayFast.packedGroup 6 0x3c00e802b0a7a3cec2b783a32aa200ec02a803d11e60b9c4428017076a169c6d580850a52001a01ec03b004200a4a9e8111001e0074ac18f3b0a8a379c32994591ca217d4119403b80420224014953d0222003c00e802b2b063cec325853d074615bc03981f900763b1c02695952632194c02987d51cc600f2029c6ab12ce4b5439c404d8ade23cc173804c8077022479d8044805754f4088800f01220084044801d00e63cec02a401d8ce619ec2fb801c801f54f4010800f00561eb2007c0212a7a0444039802903f2015c04482d71e7617bc2b7864b0a760e8c3e4811b0e72074c0ea82eb001e0c2c96a81ff008a5384048807f00b60b0468882011a1d00a6014803b1e7600ec4ba80210bde04b4599403b92ea38c401080890dda00ae244933d06ae0244171402992ea008401486750d5a1aaca9a8232805300ec010808905ae0bbc1a493191bbe0c940ae80a50dda25d4af780292a3207dcaa4807300a6058c02a84b5025900a6010808905ae1bb41a489752bb2137c143809102ea1f540398609105e20142f781fb005200aa01dc9751c62008404483070076347461882c105c601d402a80730c6254645df403b9c620c1c185802100ae0224048817500e60174155929b14a200ec0fe8c11069a2ffa02ec02102ea01cc16b82ef01221224718830b00ae02240ff87650bde04b41d18ea700fe01740fe92e514a101fe6118935184901d60f691de80ab21e4022cd1d1b0630c40388ce0807b00840448cdd1a32233c616402ba706511461640298c06487c31f8c2e804301d4015803d0d560084014830b284900a62d986ab05ae1eb44f792c105ae211c16384bd113e1d1c47695950101008601e86ab05ae037c02287ad108e01fc01082e900a60fb401489b6808b00f402280df0d5600ac16b830b03ea19ec1c1808300aa02aa041c03d00560c2c0fa838307f6206c33d86810d560b5c028407fa3f23f241f5920110360baa022c6ab05ae0c9c02286c30f5a0bb425c87f90d0d00f601e953d000a0864244810f000a029a01ec0052a7a00ac16b821909124b041878847007a5324177403d80564b04185830f2a7a086424482d7007a002c2498051aa9a0bba01ec2190912211c76980511d4e15cc39c803c80a30fec10c8489108e12fc36080550be204b4b32828902824c64028405580aa00f2029c84709e21d2a015c02b104e0c9c16b809d0d56037c0498489108e02ac177805312763a9c26184f1010601fc05a80bf2b2a075c02e80d910d502ae42395a72b561d2ca7384f10c760bfa049c021013a1aac0158827064e0b5c0498ea707a656ac49d875306fe211c0fa933d0165024e049809d00565464053c90507f5027601582d707f6027426182ee813b0fec0158827064e0b5c04e848905de0c9c29486ad05ae1d2c06395a481271fec015c827064e00ac33986ad0d56001410c83fb0a5214f415b402b8056024c2e8820b014e4b4c6ef8656814f209c01583270126029c2e782d7064a495c06080cf2d1a14d44d140a78ba2081c2e7805505ae0e9c053832524ae0304067846d0dd5029e10382e7064e0b5c476895708da042c34381170e21024e0158827064e007402a80931ba6039c1fd409385ae00744db8055108e0fa41df402b80aa0b5c002802b0f3a37cc06a83128057001441382e72d1e0b5c01580ab04c6080c04980a710ba378c1bf9665021610cc6ee80ad2d4617bc30b871f06ae184c38b93fb08c611ec3a78b7501b61b6a056c63b24ca1bcc14640ab80aa037c10840a7904e001401582e705ae080c053966506262182053c2d701261a4c05383070bde19ec0dc85fa814f02cc2f7402b80aa00ac7ae82110ae218ec99d40a5ab2a2ab204ec0050431026673a80e08127029c2364085939e3b4c1828daa80fb0014547402d8486236401683ad1f59010631a8e5b01260d4432a4011808229fc0088a16808301040028ab880f71a346f84079868603ba03bc60105e900460af8ab900222a9403b8a9b072a157c315868d001a2af407f89b91ece1edc1a6826480ef29fc04c85ef03ba2f5499980ff069a0d5a008c573023e01dc00880991352065405e85ee8023047c03b821f14fe225c0368ab9001a015c3068a47002220340808abc80ef225c0368ab9023e003454d862b00ee015c1c8860d2b5607e44dc927d156a0cc40204077912e01b403b802f93f22614170802e80ef2ae4020ca47157a00340fe8a7f00e203fa017c0a71d4e080c08240118f3e233c07f40038716023a000c02f000202dc001807900f600440008041016d00be0008011016e00bc03c807b0083023441793df008100be00080b7005e20649f1808c805f000405b802f0cca19b407b882f27be0014008807b24722552017c001016e00bc1e2807d00f6188431e8077010a20bc0464085802201e403d93df0fc2255203bc001213a02da017c07d00f6509a008c00512f2000405b8981000702347488e94800300044578011114201dc03d889b0582000c452834f005e1b2c02c4003aa7a000a017c001115e0044450802f117e1a3444d82c10686537431488d0805f0004457889b00222284160800300f6148c95f88a5059222a2008c01100060cc400088c5010a01e403e8e870a8622fc461856b005d00463f9878d0021012e3458a0680831f844ae4011800201e403d88a90fc2) (ReplayFast.packedGroup 6 0x14840494099811231646808341000a37145ee81fd00ce3664315868b0eee1ffc20c8dc7049645742e5843b04e9024e00380a081130014033800f0126026404d8db1011e27e46ec80888137019c6cc855f0c6a026465b80931a02019c6cc80051b8a18ac345892f1a8902660498d01001e019c6cc80051b8a18ac34582d71d4e35146c6833f069a497c15e8fae8127371c03380991b1a36c40fc8d011b3200146e2862b0d16426c3ff80928133080c007808f013202265ee89e3135a022204cc00f13c600bc0034093845a3512033c067000a3712033cd45012631643168d0117ba371c0fe80668127003c03ac0411e75003e03a8015001d01d603a8b56801f01d4003800f17ba02261948046810307f4af4404b8d1618ac025925f120e49f437a866d14f5003e0028b5301762b3c04480450102003c4bd8a9f0efa2aca007cb1d000e2bec05d8acf0112001c022834f16860e4c28680930ab2452c0078be524d1003e506800f0582040c202409381021df45aa4089808a00143068b52810b18c43cb943307560e9404d847080eb01d405b8007281602dc04688390f3e20bc0038075011202040418ae729a20ea404284d481072f6467d808318a502160448691016e001c04294c116a901d6044869100ea14b41b0800511ca53044ea407580ea02043a240758112001403a4089812602243128b54812702dc04088950ab20224046882f100a024431a86c101262d541dc835e812704b41b789d4811308f45a94085872e14b2040c319163901fe03f805f01521a4435a88390f3e00846c986271a7e578419f81c513da23fc4b6407f80be02a434886b510721e7c010807f28162f640408083919e34fa040c081067e34fa040cc53052234fa03fc05f000a2d4a02fc0a90d221ad441c879f016e017c03f8081163a4fdc01c8035857a00d2040c0a90d221ad4417880528f220e43cf92fb012a03cca9c407f816e02a434886b5105e2014a3c81f900be3c1c41c879f004204b44fc8081072a01fc691408181521a4435a88390f3e004c03fd3f7296600e202fc0b70d2202a435a882f100a51e40fc82d727ae008403f812d13f20bbc0868ce300be33b203fc69101521ad4417880528f216ac97d8b0d012a301ca9c8247171d01e651c8b3a80eb27a4334862d186d01ce19886352b06523c3724069805a001a02ecc8900390106363804080b70cfc496404d9646262408f85210046087c0a6404780220114003806b19120d747dd404580b601149bf8047009a2cba02dc0cb0089011e003804705b6560a02bc68b0c5a0582026c05b000e0134407800500e6022430080570e9a2bca02bc05b1661013602d83c3000a01cc345800700ae01342ee80470f760e643128c970112026410a86fd24a1016e0038047008a50bc02e8c9100b615dc2bc832b0ade3e3202dc04700ae50bc02e8c9100b618fc2ee8089000a01cc30085a9013201d4366869904a6280420a80692542322a02dc5dd00ae0224023809900b6325a03ac08900ba325c31f85af00ae01340238005285e01cc64886010b2a10541368c8a80bb011c2ee80570132022402dc2150dfa560a02bc00501120134039805700f2001c5f78601001230ba02bc00500e63044026808903fe03ba026c559009a015c0038bef12160d74474405785e6156402382db0db1014e2d4835305a61a6410a860107ba09243bd877f102a202426c85ea809b0134044800500e6014c07a80071181014e0038c78809b022404f921f0eba200c3bc83dd1981011e02386d30dae1b02023c089009a01cc0ff86d70da6011494f80531822343c68d8cc12a7a07f4023824b18f2172c3c4968680a71b5c369929f0112013403981ff0c46015c6118c2f17fe0d3402d8c250abe097c1ca87b700a61ffc11f93c680b70114a9e86d301a62b7a02bc6d70da6011494f80890582015c66f8d5d2a7a0d340298b310abe034c6b440578112013403981fd0dae1b4c022929f03fe54f402a8cd30f6e2c140698cd480ab07f40384053809a01cc34581ff0c46497c3688c111a361db4660404d8dae1b4c77c40479a3616ac21985bf0dae01141c581e30ed6148c19587372446585410d8d14808b001c0028588806b18f401a403d841a3522015c0130ab63062014c1c50ab24e8a00ecbe51e75004e0028d31003a34cc0158d370bfa00a431a803d18fa023441792fb008a07e400983311a6a3b7c31294a1095e319a022c02b1a6e00f463e808d105e20140028d31003a34cc2fe94791a6900f60158d3700770bcc05b402b94ea0014698801d1a662e7430080290c6a3424696833101d634bc63e96a10af2085409791bd2c264322014c005182a34c400e8d33173a487c40187790052001c63e83dd198900a60028029002a34da014cd31182a18b400e8d3312022e7200ec0051a6203c469b8b9d0d22007460a94c11a6900760788d37003a008600380b6803b0cc4697863501e234dc0028d31173a182c3ea882d248a1a4432a8d350c7a011ca81838b2ade34b2000c0012629005e00087c2801f1354506842d02d1001e010953d000e2ccc0078029002e122454e853d0042082c039800700ae2c9c1008b24802f0084003953d01222cca007c005000e54f401481f9004201cc304800f00420ed42d58b30801f01140444007aa7a00a40fc802100ae022416b811100e6)))) (q (q (ReplayFast.packedGroup 6 0x7e421885cc80bf15cc4fc85312cc10126024801f005e009c02f8f010c6a025c0548d211a4e1f54416924510ae1b1c69480010af2597a02fc0b7012200bc09681f9011a20bc40294791a52012605b802f004e012467386350131012605487d5105e201400f802f004e4f1ca3c838b03f2023c096401f816e0244046882f100a01240fc805f003e009ca3c8635005e34a404c8ce680bf004c048808d105e201402481f928f2009c31a809919e10126013802f012204b401dc6350912560a017c0b7012214f2015d0a70001009e013804900c60184017868900be18cc01d89c70f763b54015403b80be18cc0248063016e0184017868900763b543dd802909e5017e05b82d70092018c0488061005e16fc6ce805f0052300407c8c028093018c05b808d10721e7c41a875b012201843b48805005e18b42b7802105ae0f64024805f015e019cb4c81fd085a487c9ff82c1275609141a281c5046a021c10985a12ad6368473888c92d45019e0148b8a809318b404886330bde3b540008049278e4e0c01c8bce809310cc31680910e2e1c54233837509021f449b687a707a2256402480390251018e02c85bf00ad0186417808d016d017e2df8021015202dc04682d7105e201401f801301f22e6c60996991a51015e010803fa69a005a01dc6250c5a00bc2df80b7011a20b492280910c4615bca1780010cce30340108f55126e0714ab58c4e804f008401d838d0b7e009c3158078804f1a2401780b7012202349f1882f100a00ec010838d007e04b40fc85cd00ae2b24013834d160d00fe56e8ac513762c5c02b9382807702dc046882f100a024401d8add158a5a64590403b816e0b5c046882d248a20bc048803b005e00fc56d8ae31eaa517c07c81c50aee277c570403f816e023441c879f106a1d6c4178769100a0244316805f03fa4e0c216921f27fe0b0404093ab0b8e08d41388245007e037404585ad053e4cc4110405f8c5a02dc561802981220d340144059871a008202bc38b0722589c0229229000100e62ad8894805f00e4046882f05ae024401786cf0d9a1abc3ca8b6701f2269c02c850f00ae3aac2c8838b0c66257c20993631725015e0178b670d5e016428787950072023441782d7012203e44d385750d224f5c40286cf00ae0bbc1e9810d022a4b24258800109161b1cb0e873280b303f45d189ca80af07e4a3c8b92807300ec1b1402f8d22008429080a900421b3435a882f100a03b43ca40278076269c30580270052188c4e0808d063e20e431e879f258500a67a089ed005247ca013cc130d225304694401f8c5616d200bc521002d00766218013131e3c12007cb5d1a0e26740074017823e0c6c0309559029a1324418849c801f352c5f1833f1b9a003c00086c711f617bc62f8f751b3e0b04216807111121e7c0fc8cbb00f60b5c7538db4801f15bc6a5833f0a56005c0b2801d00ea367c03e8aa1001e1e641b482bd00e5003e2ae8dcd1a960cfc97d87bb0cbe003c037401d9b9a2f8c62f89db1eea0b042168071111201643cc81f91976021c9ef82d703260a5c75381c50cc636d42ad836c802f37346a58be3002e317caff92b90859005e2958dcd1a960cfc03a800f1b3e01f4550855d0a8100560e2956b000d003e29589db001e276c6a5834d000e0d741ab8f3b16b9003e007869b106636fa007c6350002352c0078dbf10b652d45ca400f9b9a352c1a6833f004e146c6da8bcd0ab6003c03e86f10ade2d72007c34d067e15b441486f1038a1844ab2400d997e0d4c6864009969a2c3c0cc8afc8003001400080091a7e007c640800d008a29e400a80130726143400783bb19920d741a992090a3a005a007c009003e3204007863319920d741a9835724b5005600f800d0002003c00a811f01a60f8433f82ea802f002453c800d008a000400783e117422454035944f002500560008785001d003600a800080130034002801f0012003c659834f003a00246e18bd9003e32cc62994030582385467d4009802e002400f8c6e802f0004a9e8009002e2dfc5fa81fd00e232d200bc0012a7a005a00fd53d0001005e1a6801d001d00261a782f3001e0074004400d81e20002004c001001a2db462b800901e23152004c60100110036006834f05e6007c3ae8559000203c400b8001001e018c518401f801a1564000834f05e6005c127801f1791005e5f2929e801b0d3c3458017007228fc0b0800c802f00041a7869d0d16003c01783430c5a015c02f937b29ba1ba442688f9038a07240e3857705361f5c23b856f13be557c2cf8017177a0114291928d179100be007800105e62db42b78c571a1200bc0c880670c1a1804022956118a9019e5b68001001243840518c5480bf1a2c33740398c4a2aca017cbf5147e04bc625400180ce02dc03386910136000401794c100ce017c006402f800a0004131806701060232000c0010136019c046882f25f620140488691001e08f40038039012a017c441802f152a494c54f403980ce33ec03f8ab08003301c60c833f00ce02447aa808d10721e7c9fb80e3123e20b4922945f034200e414d809b0c860004002807e8137026c033808d10721e7c6a18cff18ae233c5ed408390721e7c041409b801e026cb5a8f3a8137350c31a80670133023441c879f011352d49fb406780ce003c04480991b1a047c0988f01029a) (q (ReplayFast.packedGroup 6 0xdc010803900821a341a1807b0abe1e343e087db013e15bc024805b038a01440178007000a55ac0018217016200ea028d0910019011e102820b02be0d944a84045800a009600186250019006e1d595d70109002e28a800a80330064006400b803620fc00280030016022c957809e8017006c41f800b06520112005c00b004a1494003402580d2002e356800b0926014409080530006002c003836b09261ab4028812100a6032c249800b0d5a0b5c028800702420464036851700a60e3405d800d00ee009439983d710ca00fc04882251c61009606d868b06d6008c3d487fd0dd21f9c023922b0716009401c8c6d009101de47680d480db0fbc6e940538836374c4ba40518d5a002c24982d7000e553c37086d500a1011e2b780db0d16156436b80cd00a618ac023807701b21a64a53884c80a715b404e40478ad6007a000c0732a3e011c000402b801200ac036881d00a6542204ac03f0bdd024623c8078811f3c040498130808b47fc7e491f907ce0112046c3ff008901ae03580448117183402240798a56107a039c52b085d00062a8800080db155400040538b0e0002023c5690001010e2b28000807f1b1c000402d807e14940164029800e02da011c09f0052034c3638023153a026c0028003013a1b3c02b86f7008a556c4018943000e009a014c02900460e3404f80070142011a014c0230052246428a80d68053010c01480230a2a034c24d8a028087008c0b3851507660a8c06940298046010c0698125000a000c014804300ae008c06980db0d92027c02980270dee001a021c0230086145435940438046036c2ac8699000a000c021863301b601b42bb94a7071a01142ff86df10a212bc006406d892a0e3402285ff0b4238fc85384131c9a0034415863f0889010e3198023071a011406d800500061a6406e8043294e277442a86de804702fc19b80c6803b193432a4015836618d4156400d8132003400a808f023e008c003805c801b026403c8015011e01b400180c50d1602340008073003a1574052838d0022024404a8515011615e424880070019025631980b910521c8471a4091802a0e34022801109fa141c05c88290116061c925408d80f201cc070808f002a01b404b83430022049404586a10122005c0034015802a037c04640158132037c03c80950d1a0054039801d812e0d0c3dd8799119e007200ac015000202542af80a501c31b1c95040df802a01f61988000802b005403e808d800a031203ec097002a01e41a180950ab61a343dd8799003a233c039401580e602542ad868d012e0cfc1a680990ade0234048807d28f6016c00a808a811b098c04b808d001e01f603a807c801f0b4c34e834d067e1eec3d4937b2d36041c3bd93870afa15ec07182fd03be48ea001c003001d01a60018068808f000c023405d80060172026c003009901f6001807c805b000c016401180060042027c003009d010e001804281bb000c7e240db80060a2206cc00305490356001824c81a7000c52c40cd800623c2065c00312c1031e0018782818b000c7ba40c180060fe205fc00314b502ee0018f78816f000c64440b580062352057c003139902b600189888157000c67c40a980063342053c003187d02960018da28147000c695409f80062b5a04ec003167d026e0018aec8133000c5b140978006354204ac0031b6d02460018cbe811f000c4fe408d800627da045c0031b81020e0018cac8103000c624407f8006308203cc00318c501ce0018d0c80df000c67440678006303a031c00318ed01860018cf280bf000c5fd405980062c8a02bc003162501260018b968083000c5e2403d8006314201dc00317ad00e60018b72806f000c5d4402f80062e12014c00316a1009e0018b008043000c5e8401f80062d22006c003197e003409784e2803b000c5f44009892a0002001c0050042009c004801f003a0e340968545000600a408e4003800602a41c68d9d11ca27b2014c01f00120e3400e812d0c96592400f801d00120e34096864b005238fc0be4029803e0074004838d025a1514325842b019a05da013c01f003a000c2fc4009803e007400185f9003a00a400480a9000627b401384a68053007c00e8996804f16040104009803e007400180090bf200a40248026805300dc054935b000600a42534009803a0022014c33703b5002600180091425007e05b8635003a000c587800301322c7a00ec0a9016e0074000801f007602349f180030d1209cc01396270072339402c8cee803f007405b80291e76000c000808d105e1a24020805712da007c3dd833f00263524692933f065d007e001801f007900a6001800104e600bc0148049803e199a014c021071a00e40148012805f02349f180030d12367402b96270072361a00ec6c70bde015c76a86230d8e17bc79d80b7011a20e43cf882f000602a4344802f038a09cc00e87bb0abe17b47aa8d24805f1b1c2f78ed50c463cec05b808d105e15bc00180a90d1209cc3dd85a10aee000c2f691f3003e27444c740279a0a18a4604401f867e02643118028800702dc048808d105e20140178003025a07e4a3c93e3003e017c24a800100921a245ac80c48007000c0fc80608007012405b808d003e009c4178805012218ac00185cc80c3017c17c801e80bf02dc00f80490c560244046882f100a008402f802f025a) (ReplayFast.packedGroup 5 0x15ac00c800b000e00a41ae80d10d82005400880931f7601ac04f40138002006400b8013009a000200bc059003202b40008017011d006e000800b069a02aa00cc01900020e342b8800b24d2024c3d64019803200041c680030d16002c0038011012600a41ae8fbb00d600e401b862d00950066000838d00164d3408f833b01260baa00ac08f0001004e003835d01a22a72007c00f009e0162007c00f0136016405d802300061a2c020400f80020e34001800f01160364000838d0006022c0098001001600ea009c0cd0d363a2c47182bd0c7a50e401b400f80020e340058007016e0d7404991ee8003003c02b8013001e018400c80030c6a3cec03e80750cfa01bc1ca8021278a005405e80b300020dfc389400f802618d400d800f000e0b5c00f856f1e7601d449e8021278a167400a851b016601e403980cf003a00cc01882291caa0c92010c091038202ca00fc01300322f3431a8045004603343dd879901120162007c0130032006c01080cd179a01140018263003e123c013802305a61a7402c80b524b216ac007402180ba004a00dc07d00250066064815f0032006c00340198c6a011a009c03d000a2f34001802f0026030431980450096560c01f80190ab6014c0104019801a0014001856d0c6653443d487770f321ff420c801900924fdc01a88ee803307f49d594ad0031012e025804f869a015a025c0230083058404f403d805e004c060804f007a001c02f8041001900f60338081000a2f342b68633008a026cac18055007e016ca3d81c52ad600f2020c005000616ac0338081179a011434e82d3013618ccac18055275e00fa009c04100fe00bc06080a9001a092c009802305f6175a009c02f01820034025808700fe02a4125803703fa004c31980450aea014402ac55b01290146006915d0032104ca9d404b80fe00dc0fe802f008a02a412582750ece1ff417d88ee805f012c02c8005179a012c0658023005e01143dd87990136233c02b404b800a00bc0018053179a000c022805105e602dc34e80c1005e01543dd86d10ef61e643c68063085a497c0538067072a58dc11c804a80c702a403f817100190146028802f0d1a2f34057808100c2004c041863105ae08bc00681f900e10146060802f000a000c029805500a1014e040806100a6004a02ac02f0abe001405380a300de000c029c05500190146022856f005e1eec3e087990fb6014403780670152018c9ff8007038a0014ab58003042e02c40554051808a1f043ed87bb0f3215bc02880a700be01fc003805b038a0014ab58003042e02c401e4051808a00bc46780a3008207f41ca801880830014001402f808a))) (q (ReplayFast.packedGroup 2 0x47a404691ee800f49ac0004003aa7a000600280250026001c001868b0002003c01180cd001221240e288fe8013003c001868b0026033401280230f521fa4004801b001615e474b800c801f001c00c802d0001002603e8001000e006400780090086148439888ff030200aa005c01300320d3403740078002) (q (ReplayFast.packedGroup 1 0x60008002800b0014049400181860002003c52700010016352800080070004935800700061cd4032806b000a25fc0458fc8800f000c1ae8fbb000e) (ReplayFast.packedGroup 0 0x8007081e000600080050005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37562 : (runProg 6 (evenMask 217) (s37562,get4 s37562 0) p37562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h63 h64 h68 h76 h84 h90 h93 h94 h96 h99 h104 h112 h116 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37562 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R (R Z6883 u68 68) u116 116),(R u1 Z4 1)⟩,⟨(R Z888 u26 26),(R (R Z4734 u14 14) u76 76),(R (R Z7764 u28 28) u116 116),(R Z888 u26 26)⟩,⟨Z1838,(R Z5224 u93 93),Z1838,Z1838⟩,⟨Z2670,(R Z6028 u68 68),Z2670,Z2670⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4018 u76 76),(R Z7105 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,(R Z4838 u76 76),Z1112,Z1112⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z5435 u96 96),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 Z2961 121),Z6348,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4170 u84 84),(R Z7288 u116 116),(R u65 Z424 65)⟩,⟨(R Z1366 u28 28),(R Z4964 u14 14),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2245,(R Z5564 u93 93),Z2245,Z2245⟩,⟨Z3357,Z6660,Z3357,Z3357⟩⟩,⟨⟨Z679,(R (R Z4455 u96 96) u117 117),(R Z7578 u28 28),Z679⟩,⟨(R u65 Z1694 65),(R Z5096 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2420 63),Z5700,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3578,(R Z6797 u68 68),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3824,(R Z6899 u116 116),(R u65 Z24 65)⟩,⟨Z943,(R (R Z4756 u76 76) u84 84),(R Z7809 u104 104),Z943⟩,⟨Z1897,(R Z5245 u96 96),Z1897,Z1897⟩,⟨(R Z2745 u61 61),Z6104,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z297,(R Z4055 u14 14),(R (R Z7165 u104 104) u116 116),Z297⟩,⟨(R u7 Z1145 7),(R Z4862 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R Z5460 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z6420,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4235,(R Z7418 u104 104),(R u90 Z486 90)⟩,⟨Z1391,(R (R (R Z4987 u14 14) u96 96) u117 117),Z1391,Z1391⟩,⟨(R u112 Z2279 112),(R Z5599 u96 96),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3422,(R Z6720 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z714 7),Z4490,(R Z7603 u116 116),(R u7 Z714 7)⟩,⟨Z1741,(R (R Z5119 u84 84) u96 96),Z1741,Z1741⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),(R Z5743 u117 117),(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,⟨Z3620,(R (R Z6816 u68 68) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,Z6950,(R u1 Z40 1)⟩,⟨Z986,(R Z4778 u76 76),Z986,Z986⟩,⟨Z1936,Z5268,Z1936,Z1936⟩,⟨Z2837,Z6204,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z325 71),(R Z4084 u14 14),Z7218,(R u71 Z325 71)⟩,⟨Z1193,(R (R Z4906 u14 14) u84 84),Z1193,Z1193⟩,⟨Z2175,(R (R Z5509 u93 93) u96 96),Z2175,Z2175⟩,⟨(R (R Z3120 u122 122) u128 128),Z6492,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4356 u117 117),(R (R Z7481 u104 104) u116 116),(R Z541 u76 76)⟩,⟨(R u62 Z1509 62),(R Z5012 u14 14),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2320 u61 61),(R Z5627 u96 96),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3471,(R Z6748 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),Z4554,Z7634,(R u71 Z751 71)⟩,⟨Z1762,(R Z5143 u84 84),Z1762,Z1762⟩,⟨Z2572,(R Z5812 u117 117),Z2572,Z2572⟩,⟨Z3668,(R (R Z6842 u28 28) u68 68),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3974 u14 14) u76 76),(R Z7007 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4815 u76 76) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1976 u104 104),Z5305,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2936 57),(R Z6276 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4132 u84 84),(R (R Z7255 u28 28) u116 116),(R u7 Z341 7)⟩,⟨(R u90 Z1316 90),(R Z4926 u14 14),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2210,(R Z5530 u93 93),Z2210,Z2210⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6584 u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4414 u93 93),(R Z7520 u116 116),(R Z571 u28 28)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5049 u14 14),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2370 u14 14) u48 48),Z5663,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3521,(R Z6771 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z825 1),Z4631,(R (R Z7713 u99 99) u104 104),(R u1 Z825 1)⟩,⟨Z1822,(R (R Z5179 u84 84) u117 117),Z1822,Z1822⟩,⟨Z2620,(R Z5964 u68 68),Z2620,Z2620⟩,⟨Z3719,(R (R Z6861 u68 68) u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,Z6887,(R u1 Z12 1)⟩,⟨(R u90 Z907 90),(R (R Z4739 u14 14) u76 76),Z7772,(R u90 Z907 90)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),(R Z5229 u93 93),(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨Z2680,Z6040,Z2680,Z2680⟩⟩,⟨⟨(R Z268 u14 14),(R Z4030 u76 76),(R Z7128 u28 28),(R Z268 u14 14)⟩,⟨(R Z1123 u94 94),(R Z4843 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z5441 u96 96),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6368,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4176 u84 84) u117 117),Z7323,(R u65 Z431 65)⟩,⟨Z1373,(R (R Z4969 u14 14) u93 93),Z1373,Z1373⟩,⟨Z2252,(R (R Z5577 u93 93) u117 117),Z2252,Z2252⟩,⟨Z3375,(R Z6680 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z691,(R Z4464 u96 96),(R Z7588 u28 28),Z691⟩,⟨(R Z1706 u99 99),(R (R Z5103 u84 84) u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u112 Z2431 112),Z5712,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3593,(R (R Z6804 u68 68) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,Z6904,(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R (R Z4762 u76 76) u84 84),(R (R Z7823 u99 99) u104 104),(R Z966 u84 84)⟩,⟨Z1919,Z5250,Z1919,Z1919⟩,⟨(R u62 Z2781 62),Z6136,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4067 u14 14) u93 93),(R Z7181 u99 99),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z4870 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2141,Z5468,Z2141,Z2141⟩,⟨(R u121 Z3058 121),Z6440,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z497,Z4248,(R Z7442 u116 116),Z497⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z4993 u14 14),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2292 u76 76),(R (R Z5604 u96 96) u117 117),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3428,(R Z6725 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z722 7),Z4495,(R Z7612 u99 99),(R u7 Z722 7)⟩,⟨Z1749,(R (R Z5125 u84 84) u96 96),Z1749,Z1749⟩,⟨(R u57 Z2509 57),(R Z5757 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z6821 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,Z6965,(R u1 Z45 1)⟩,⟨Z1023,(R (R Z4799 u76 76) u93 93),Z1023,Z1023⟩,⟨Z1949,Z5275,Z1949,Z1949⟩,⟨(R u63 Z2843 63),Z6224,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4100 u14 14),(R Z7225 u116 116),(R u71 Z329 71)⟩,⟨(R Z1207 u56 56),(R (R Z4910 u14 14) u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2185 u122 122),(R (R Z5513 u93 93) u96 96),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 Z3189 62),(R Z6516 u104 104),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z547,(R Z4374 u93 93),Z7492,Z547⟩,⟨Z1555,(R Z5019 u14 14),Z1555,Z1555⟩,⟨Z2334,(R (R Z5639 u96 96) u117 117),Z2334,Z2334⟩,⟨Z3491,(R (R Z6754 u28 28) u68 68),Z3491,Z3491⟩⟩,⟨⟨Z775,Z4571,(R Z7643 u28 28),Z775⟩,⟨Z1773,(R Z5149 u84 84),Z1773,Z1773⟩,⟨Z2584,(R Z5853 u117 117),Z2584,Z2584⟩,⟨Z3674,(R (R (R Z6846 u28 28) u68 68) u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z159,(R Z3982 u76 76),(R Z7043 u28 28),Z159⟩,⟨Z1079,(R (R Z4820 u76 76) u93 93),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z5420 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z6292,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4142 u84 84),Z7262,(R u71 Z362 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z4931 u14 14),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2222,(R Z5540 u93 93),Z2222,Z2222⟩,⟨Z3319,(R Z6604 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z618,(R Z4423 u96 96),Z7535,Z618⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5061 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2384 126),(R Z5668 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3528,(R Z6776 u68 68),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z845 65),Z4686,(R (R Z7736 u28 28) u104 104),(R u65 Z845 65)⟩,⟨Z1826,(R (R Z5188 u84 84) u117 117),Z1826,Z1826⟩,⟨Z2635,(R Z5980 u68 68),Z2635,Z2635⟩,⟨Z3733,(R (R Z6866 u68 68) u99 99),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R Z6891 u28 28),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R (R Z4743 u14 14) u76 76),(R Z7792 u116 116),(R Z913 u84 84)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5235 u96 96),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2723,Z6056,Z2723,Z2723⟩⟩,⟨⟨Z285,(R (R Z4035 u76 76) u117 117),(R Z7145 u99 99),Z285⟩,⟨(R Z1128 u94 94),(R Z4849 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),Z5446,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6384 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4196,(R (R Z7360 u28 28) u116 116),(R (R Z461 u14 14) u26 26)⟩,⟨Z1379,(R (R (R Z4975 u14 14) u93 93) u117 117),Z1379,Z1379⟩,⟨Z2262,(R Z5588 u96 96),Z2262,Z2262⟩,⟨Z3382,Z6708,Z3382,Z3382⟩⟩,⟨⟨(R Z701 u94 94),Z4473,(R (R Z7592 u28 28) u104 104),(R Z701 u94 94)⟩,⟨Z1724,(R (R Z5109 u84 84) u93 93),Z1724,Z1724⟩,⟨Z2440,(R Z5721 u117 117),Z2440,Z2440⟩,⟨Z3610,(R (R Z6808 u28 28) u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,Z6911,(R u65 Z32 65)⟩,⟨Z971,(R Z4769 u76 76),(R (R Z7844 u104 104) u116 116),Z971⟩,⟨(R Z1923 u117 117),Z5256,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6172,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4072 u14 14) u96 96),Z7193,(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z4877 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2159,Z5479,Z2159,Z2159⟩,⟨Z3079,(R Z6456 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z514,Z4322,(R Z7450 u28 28),Z514⟩,⟨Z1458,(R (R Z4998 u14 14) u117 117),Z1458,Z1458⟩,⟨Z2302,(R Z5611 u96 96),Z2302,Z2302⟩,⟨Z3439,(R Z6737 u68 68),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z736 71),Z4514,(R (R Z7616 u99 99) u116 116),(R u71 Z736 71)⟩,⟨Z1754,(R Z5130 u84 84),Z1754,Z1754⟩,⟨(R u57 Z2521 57),Z5766,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3649,(R (R Z6829 u28 28) u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,Z6976,(R u65 Z69 65)⟩,⟨Z1046,(R Z4803 u76 76),Z1046,Z1046⟩,⟨Z1960,Z5283,Z1960,Z1960⟩,⟨(R (R Z2877 u117 117) u127 127),Z6240,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4107 u14 14) u117 117),Z7244,(R u71 Z333 71)⟩,⟨Z1235,(R (R Z4915 u14 14) u84 84),Z1235,Z1235⟩,⟨Z2189,(R (R Z5519 u93 93) u96 96),Z2189,Z2189⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z6544 u28 28) u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z553,(R Z4386 u93 93),(R Z7499 u116 116),Z553⟩,⟨Z1564,(R Z5027 u14 14),Z1564,Z1564⟩,⟨Z2344,(R (R Z5648 u96 96) u117 117),Z2344,Z2344⟩,⟨Z3503,(R Z6758 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R Z783 u48 48),Z4592,(R Z7658 u116 116),(R Z783 u48 48)⟩,⟨Z1788,(R Z5155 u84 84),Z1788,Z1788⟩,⟨Z2605,(R Z5874 u68 68),Z2605,Z2605⟩,⟨Z3691,(R Z6852 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z164,(R (R Z3996 u76 76) u93 93),Z7069,Z164⟩,⟨Z1098,(R (R Z4826 u76 76) u96 96),Z1098,Z1098⟩,⟨(R u7 Z1993 7),(R Z5425 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6308,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z387,(R Z4150 u84 84),(R Z7267 u104 104),Z387⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z4953 u14 14) u96 96),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2236 u99 99),(R (R Z5547 u93 93) u117 117),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3333,Z6628,Z3333,Z3333⟩⟩,⟨⟨Z625,(R Z4432 u96 96),(R (R Z7547 u99 99) u104 104),Z625⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5068 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),(R Z5676 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3547,(R (R Z6783 u28 28) u68 68),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),(R Z4696 u117 117),(R (R Z7741 u28 28) u99 99),(R u65 Z853 65)⟩,⟨Z1830,Z5211,Z1830,Z1830⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z5996 u68 68),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3739,(R Z6871 u68 68),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,Z6895,(R u65 Z20 65)⟩,⟨Z938,(R (R Z4751 u76 76) u84 84),(R Z7799 u99 99),Z938⟩,⟨Z1888,(R Z5239 u96 96),Z1888,Z1888⟩,⟨(R Z2740 u61 61),Z6080,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z293,(R (R Z4050 u14 14) u84 84),(R (R Z7153 u99 99) u104 104),Z293⟩,⟨(R u7 Z1137 7),(R (R Z4855 u76 76) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z5452,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6404,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u90 Z476 90),Z4208,(R Z7409 u116 116),(R u90 Z476 90)⟩,⟨Z1387,(R (R Z4981 u14 14) u96 96),Z1387,Z1387⟩,⟨Z2271,(R Z5593 u96 96),Z2271,Z2271⟩,⟨Z3388,(R Z6715 u68 68),Z3388,Z3388⟩⟩,⟨⟨Z705,Z4480,(R Z7596 u28 28),Z705⟩,⟨Z1734,(R (R Z5115 u84 84) u96 96),Z1734,Z1734⟩,⟨(R u112 Z2487 112),Z5730,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3615,(R Z6812 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R Z6925 u99 99),(R u1 Z36 1)⟩,⟨Z977,(R Z4773 u76 76),Z977,Z977⟩,⟨Z1929,Z5262,Z1929,Z1929⟩,⟨(R u126 Z2816 126),Z6188,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4077 u14 14),(R Z7208 u99 99),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z4892 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,(R Z5495 u117 117),Z2164,Z2164⟩,⟨(R (R Z3097 u28 28) u64 64),Z6472,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z531,Z4340,(R Z7461 u99 99),Z531⟩,⟨(R Z1469 u61 61),(R Z5004 u14 14),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2310,(R Z5619 u96 96),Z2310,Z2310⟩,⟨Z3446,(R (R Z6741 u68 68) u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),Z4535,(R (R Z7625 u104 104) u116 116),(R u71 Z745 71)⟩,⟨Z1758,(R Z5136 u84 84),Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z5790,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,(R (R Z6837 u68 68) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R Z6990 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z4809 u76 76) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1972 u104 104),Z5290,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6256 u28 28),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4116 u14 14),(R (R Z7250 u28 28) u99 99),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4922 u14 14),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2200,(R Z5524 u93 93),Z2200,Z2200⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R Z6564 u28 28) u116 116),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z561,(R Z4403 u93 93),(R Z7512 u28 28),Z561⟩,⟨Z1574,(R Z5042 u14 14),Z1574,Z1574⟩,⟨Z2348,Z5657,Z2348,Z2348⟩,⟨Z3510,(R (R Z6762 u68 68) u116 116),Z3510,Z3510⟩⟩,⟨⟨Z811,(R Z4608 u117 117),(R (R Z7690 u28 28) u99 99),Z811⟩,⟨Z1818,(R Z5166 u84 84),Z1818,Z1818⟩,⟨(R Z2611 u122 122),Z5930,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3712,(R Z6857 u68 68),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4006 u76 76),(R Z7097 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z4830 u76 76) u96 96),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z5431 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z6328,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4157 u84 84),(R (R Z7276 u99 99) u116 116),(R u65 Z415 65)⟩,⟨Z1359,(R Z4957 u14 14),Z1359,Z1359⟩,⟨(R Z2240 u99 99),(R Z5557 u93 93),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3351,(R Z6644 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z647,(R Z4447 u96 96),(R Z7568 u28 28),Z647⟩,⟨(R u1 Z1672 1),(R Z5090 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2413 63),Z5693,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3572,(R Z6793 u68 68),Z3572,Z3572⟩⟩,⟨⟨Z864,(R Z4714 u117 117),(R (R (R Z7752 u28 28) u99 99) u116 116),Z864⟩,⟨Z1834,(R Z5218 u117 117),Z1834,Z1834⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z6012 u68 68) u104 104),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3752,(R (R (R Z6876 u68 68) u104 104) u116 116),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,Z6884,(R u1 Z5 1)⟩,⟨(R u90 Z895 90),(R (R Z4736 u14 14) u76 76),(R (R Z7766 u28 28) u116 116),(R u90 Z895 90)⟩,⟨Z1842,(R Z5225 u93 93),Z1842,Z1842⟩,⟨Z2674,Z6029,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4020 u76 76),Z7112,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z4839 u76 76),Z1114,Z1114⟩,⟨(R Z2052 u48 48),(R Z5437 u96 96),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2962 121),Z6352,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4171 u84 84),(R Z7292 u116 116),(R u65 Z427 65)⟩,⟨Z1369,(R (R (R Z4966 u14 14) u93 93) u96 96),Z1369,Z1369⟩,⟨Z2246,(R Z5572 u93 93),Z2246,Z2246⟩,⟨Z3359,Z6664,Z3359,Z3359⟩⟩,⟨⟨Z680,(R (R Z4456 u96 96) u117 117),(R Z7581 u99 99),Z680⟩,⟨(R u65 Z1695 65),(R (R Z5098 u84 84) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2423 u48 48),(R Z5703 u117 117),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3579,(R (R Z6799 u68 68) u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,Z6900,(R u65 Z25 65)⟩,⟨Z958,(R (R Z4757 u76 76) u84 84),(R (R Z7810 u104 104) u116 116),Z958⟩,⟨Z1898,Z5247,Z1898,Z1898⟩,⟨Z2772,Z6108,Z2772,Z2772⟩⟩,⟨⟨Z298,(R Z4056 u14 14),(R Z7168 u116 116),Z298⟩,⟨(R u7 Z1146 7),(R (R Z4864 u76 76) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z5464,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),(R Z6424 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4240 u117 117),(R Z7421 u116 116),(R Z488 u76 76)⟩,⟨Z1392,(R (R Z4989 u14 14) u96 96),Z1392,Z1392⟩,⟨(R u112 Z2280 112),(R Z5600 u96 96),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3424,(R Z6722 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z716 7),Z4491,(R Z7605 u99 99),(R u7 Z716 7)⟩,⟨Z1743,(R (R Z5121 u84 84) u96 96),Z1743,Z1743⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),(R Z5748 u117 117),(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,⟨Z3632,(R Z6817 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R Z6957 u116 116),(R u1 Z41 1)⟩,⟨Z989,(R Z4779 u76 76),Z989,Z989⟩,⟨Z1937,Z5271,Z1937,Z1937⟩,⟨(R u63 Z2839 63),(R Z6208 u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4087 u14 14),(R Z7220 u99 99),(R u71 Z326 71)⟩,⟨Z1199,(R (R (R Z4907 u14 14) u84 84) u93 93),Z1199,Z1199⟩,⟨Z2177,(R (R Z5510 u93 93) u96 96),Z2177,Z2177⟩,⟨(R (R Z3121 u116 116) u122 122),Z6500,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z543 u76 76),Z4362,(R Z7484 u116 116),(R Z543 u76 76)⟩,⟨(R u62 Z1515 62),(R Z5013 u14 14),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2321 u61 61),(R (R Z5628 u96 96) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3472,(R Z6751 u68 68),Z3472,Z3472⟩⟩,⟨⟨Z754,Z4560,(R Z7636 u99 99),Z754⟩,⟨Z1763,(R (R Z5144 u84 84) u117 117),Z1763,Z1763⟩,⟨Z2576,Z5823,Z2576,Z2576⟩,⟨Z3670,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3976 u14 14) u76 76),Z7023,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z4816 u76 76) u93 93),Z1076,Z1076⟩,⟨Z1977,(R Z5308 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2937 57),Z6280,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4136 u84 84) u93 93),Z7257,(R u7 Z342 7)⟩,⟨(R u90 Z1317 90),(R Z4927 u14 14),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2212,(R Z5534 u93 93),Z2212,Z2212⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6592,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4415 u93 93),(R Z7528 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5052 u14 14) u117 117),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5664,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3522,(R (R Z6772 u68 68) u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z827 1),Z4644,(R (R Z7716 u99 99) u116 116),(R u1 Z827 1)⟩,⟨Z1823,(R Z5181 u84 84),Z1823,Z1823⟩,⟨Z2623,(R Z5968 u68 68),Z2623,Z2623⟩,⟨Z3722,(R (R Z6863 u68 68) u99 99),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,Z6888,(R u1 Z13 1)⟩,⟨(R u90 Z908 90),(R (R Z4740 u14 14) u76 76),(R Z7774 u116 116),(R u90 Z908 90)⟩,⟨(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),(R Z5230 u93 93),(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116)⟩,⟨Z2681,Z6044,Z2681,Z2681⟩⟩,⟨⟨(R Z269 u14 14),(R Z4031 u76 76),(R (R Z7130 u28 28) u99 99),(R Z269 u14 14)⟩,⟨(R Z1124 u94 94),(R Z4844 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z5443,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6372,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z436,(R Z4182 u84 84),(R Z7325 u99 99),Z436⟩,⟨Z1375,(R (R Z4970 u14 14) u93 93),Z1375,Z1375⟩,⟨Z2256,(R Z5579 u93 93),Z2256,Z2256⟩,⟨Z3376,(R (R Z6684 u104 104) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z693,Z4470,(R Z7589 u28 28),Z693⟩,⟨Z1712,(R (R Z5104 u84 84) u93 93),Z1712,Z1712⟩,⟨(R u112 Z2432 112),(R Z5713 u117 117),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3594,(R Z6805 u68 68),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R Z6907 u28 28),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R (R Z4763 u76 76) u84 84),(R (R Z7824 u99 99) u104 104),(R Z967 u84 84)⟩,⟨(R Z1920 u117 117),Z5252,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2789 62),(R Z6144 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4068 u14 14) u93 93),Z7185,(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R Z4871 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2147,(R Z5469 u117 117),Z2147,Z2147⟩,⟨(R u121 Z3059 121),(R Z6444 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z499,(R Z4314 u93 93),(R Z7444 u28 28),Z499⟩,⟨Z1449,(R Z4994 u14 14),Z1449,Z1449⟩,⟨Z2295,(R Z5606 u96 96),Z2295,Z2295⟩,⟨Z3430,(R (R Z6726 u68 68) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z723 7),Z4496,(R (R Z7613 u99 99) u104 104),(R u7 Z723 7)⟩,⟨Z1750,(R Z5127 u84 84),Z1750,Z1750⟩,⟨(R u57 Z2512 57),Z5759,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R (R Z6822 u68 68) u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,Z6968,(R u65 Z66 65)⟩,⟨Z1032,(R (R Z4800 u76 76) u96 96),Z1032,Z1032⟩,⟨Z1956,Z5277,Z1956,Z1956⟩,⟨(R Z2848 u56 56),(R Z6228 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4102 u14 14),(R Z7238 u28 28),(R u71 Z330 71)⟩,⟨(R u120 Z1212 120),(R (R Z4911 u14 14) u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2186 u122 122),(R (R Z5515 u93 93) u96 96),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 Z3191 62),Z6524,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z548,(R Z4376 u93 93),(R Z7494 u99 99),Z548⟩,⟨Z1556,(R Z5021 u14 14),Z1556,Z1556⟩,⟨Z2336,(R Z5641 u96 96),Z2336,Z2336⟩,⟨Z3498,(R Z6755 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R Z779 u14 14),Z4582,(R (R Z7650 u28 28) u116 116),(R Z779 u14 14)⟩,⟨Z1779,(R Z5151 u84 84),Z1779,Z1779⟩,⟨Z2585,Z5855,Z2585,Z2585⟩,⟨Z3677,(R Z6848 u68 68),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z161,(R Z3984 u76 76),Z7044,Z161⟩,⟨Z1080,(R (R Z4821 u76 76) u93 93),Z1080,Z1080⟩,⟨(R u7 Z1987 7),(R Z5421 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6296,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4143 u84 84),(R Z7263 u116 116),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z4933 u14 14) u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2225,(R Z5542 u93 93),Z2225,Z2225⟩,⟨Z3322,(R Z6612 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R Z620 u14 14),(R Z4424 u96 96),(R Z7537 u116 116),(R Z620 u14 14)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5062 u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5670,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3531,(R Z6779 u68 68),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z847 65),Z4687,(R Z7737 u28 28),(R u65 Z847 65)⟩,⟨Z1827,(R Z5208 u93 93),Z1827,Z1827⟩,⟨Z2637,(R Z5984 u68 68),Z2637,Z2637⟩,⟨Z3735,(R (R (R Z6867 u68 68) u99 99) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3792,Z6892,(R u1 Z17 1)⟩,⟨Z917,(R (R Z4745 u14 14) u76 76),(R Z7794 u116 116),Z917⟩,⟨Z1871,(R Z5236 u96 96),Z1871,Z1871⟩,⟨Z2729,Z6060,Z2729,Z2729⟩⟩,⟨⟨Z287,(R (R Z4036 u76 76) u117 117),Z7146,Z287⟩,⟨Z1129,(R Z4850 u76 76),Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z5448,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),Z6392,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4200 u93 93),Z7367,(R Z462 u14 14)⟩,⟨Z1381,(R (R Z4977 u14 14) u93 93),Z1381,Z1381⟩,⟨(R Z2264 u48 48),(R Z5589 u96 96),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3384,(R Z6712 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z702 u94 94),Z4474,(R Z7593 u28 28),(R Z702 u94 94)⟩,⟨Z1726,(R (R Z5110 u84 84) u93 93),Z1726,Z1726⟩,⟨(R Z2453 u127 127),Z5726,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3611,(R Z6809 u68 68),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R Z6912 u104 104),(R u65 Z33 65)⟩,⟨Z973,(R (R Z4770 u76 76) u93 93),(R Z7851 u116 116),Z973⟩,⟨Z1924,Z5258,Z1924,Z1924⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6176,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4074 u14 14),(R Z7195 u99 99),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R Z4879 u76 76) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2160,Z5482,Z2160,Z2160⟩,⟨(R Z3092 u64 64),Z6460,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z515,Z4326,(R (R Z7451 u28 28) u116 116),Z515⟩,⟨Z1459,(R Z5000 u14 14),Z1459,Z1459⟩,⟨Z2304,(R Z5612 u96 96),Z2304,Z2304⟩,⟨Z3441,(R (R Z6738 u28 28) u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z739 71),Z4516,Z7620,(R u71 Z739 71)⟩,⟨Z1755,(R Z5132 u84 84),Z1755,Z1755⟩,⟨(R u121 Z2535 121),(R Z5775 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,(R Z6830 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R Z6980 u116 116),(R u65 Z70 65)⟩,⟨Z1047,(R Z4804 u76 76),Z1047,Z1047⟩,⟨Z1968,Z5286,Z1968,Z1968⟩,⟨(R u120 Z2908 120),Z6244,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z334,(R (R Z4108 u14 14) u117 117),(R Z7246 u116 116),Z334⟩,⟨(R u57 Z1248 57),(R (R Z4916 u14 14) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R Z5521 u93 93),Z2194,Z2194⟩,⟨(R u126 Z3197 126),(R Z6548 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z555,(R Z4392 u93 93),Z7500,Z555⟩,⟨(R u63 Z1566 63),(R Z5030 u14 14),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2345,Z5653,Z2345,Z2345⟩,⟨Z3505,(R (R Z6759 u68 68) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u112 Z788 112),Z4602,Z7659,(R u112 Z788 112)⟩,⟨Z1789,(R Z5157 u84 84),Z1789,Z1789⟩,⟨(R (R Z2607 u116 116) u122 122),Z5886,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3696,(R (R Z6854 u68 68) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z166,(R (R Z3998 u76 76) u96 96),(R Z7072 u28 28),Z166⟩,⟨Z1100,(R (R Z4827 u76 76) u96 96),Z1100,Z1100⟩,⟨(R u7 Z1995 7),(R Z5426 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R Z6312 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4152 u84 84),Z7268,(R u1 Z389 1)⟩,⟨Z1341,(R Z4954 u14 14),Z1341,Z1341⟩,⟨(R Z2237 u99 99),(R Z5549 u93 93),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3337,(R Z6632 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z629,(R Z4434 u96 96),(R Z7562 u116 116),Z629⟩,⟨Z1659,(R Z5071 u84 84),Z1659,Z1659⟩,⟨(R u126 Z2393 126),Z5678,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3548,(R Z6784 u68 68),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z854 65),Z4703,(R (R Z7743 u28 28) u104 104),(R u65 Z854 65)⟩,⟨Z1831,Z5212,Z1831,Z1831⟩,⟨(R Z2661 u116 116),(R Z6000 u68 68),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3741,(R (R Z6872 u68 68) u116 116),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R Z6896 u104 104),(R u65 Z21 65)⟩,⟨Z940,(R (R Z4753 u76 76) u84 84),(R Z7800 u99 99),Z940⟩,⟨Z1893,(R Z5241 u96 96),Z1893,Z1893⟩,⟨(R Z2741 u61 61),(R Z6084 u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z294,(R (R Z4051 u14 14) u84 84),(R Z7154 u99 99),Z294⟩,⟨(R u7 Z1139 7),(R Z4857 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z5454,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6408,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u90 Z483 90),Z4210,Z7412,(R u90 Z483 90)⟩,⟨Z1388,(R (R Z4982 u14 14) u96 96),Z1388,Z1388⟩,⟨(R u112 Z2273 112),(R (R Z5594 u96 96) u117 117),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3390,(R Z6717 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),Z4482,(R Z7598 u99 99),(R u7 Z707 7)⟩,⟨Z1736,(R (R Z5116 u84 84) u96 96),Z1736,Z1736⟩,⟨(R u112 Z2493 112),Z5738,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3616,(R (R Z6813 u68 68) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,Z6926,(R u1 Z37 1)⟩,⟨Z980,(R Z4774 u76 76),Z980,Z980⟩,⟨Z1931,Z5263,Z1931,Z1931⟩,⟨(R u126 Z2818 126),Z6192,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4079 u14 14),(R Z7213 u116 116),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z4894 u76 76) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2166,Z5497,Z2166,Z2166⟩,⟨Z3107,(R Z6476 u104 104),Z3107,Z3107⟩⟩,⟨⟨Z535,Z4348,(R Z7463 u104 104),Z535⟩,⟨(R Z1470 u61 61),(R Z5006 u14 14),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2313,(R (R Z5621 u96 96) u117 117),Z2313,Z2313⟩,⟨Z3449,(R (R Z6743 u68 68) u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z746 71),(R Z4540 u117 117),(R Z7628 u116 116),(R u71 Z746 71)⟩,⟨Z1759,(R Z5138 u84 84),Z1759,Z1759⟩,⟨(R u121 Z2548 121),(R Z5792 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,(R (R Z6839 u28 28) u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3895 u76 76),(R (R Z6996 u28 28) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R Z4811 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1973 u104 104),Z5298,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6260,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4124 u84 84),(R (R Z7252 u28 28) u104 104),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4923 u14 14) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2206,(R Z5526 u93 93),Z2206,Z2206⟩,⟨(R u63 Z3230 63),Z6572,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z564,(R Z4404 u93 93),Z7513,Z564⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5043 u14 14) u117 117),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u62 Z2354 62),Z5658,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3512,(R Z6766 u68 68),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z814 1),Z4614,(R Z7693 u28 28),(R u1 Z814 1)⟩,⟨Z1819,(R (R Z5168 u84 84) u117 117),Z1819,Z1819⟩,⟨(R (R Z2612 u116 116) u122 122),Z5942,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3713,(R (R Z6858 u68 68) u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4008 u76 76),(R Z7100 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R Z4832 u76 76) u96 96),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z5432 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),(R Z6332 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4160 u84 84),(R Z7277 u99 99),(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),(R Z4958 u14 14),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2241 u99 99),(R Z5560 u93 93),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3352,(R (R Z6648 u99 99) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z649 u93 93),(R Z4448 u96 96),Z7569,(R Z649 u93 93)⟩,⟨(R u1 Z1677 1),(R Z5091 u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2415 63),(R Z5694 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3574,(R Z6794 u68 68),Z3574,Z3574⟩⟩,⟨⟨Z868,(R Z4715 u117 117),(R (R Z7753 u28 28) u99 99),Z868⟩,⟨Z1835,Z5220,Z1835,Z1835⟩,⟨(R Z2665 u99 99),(R Z6016 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3754,(R Z6878 u68 68),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,Z6885,(R u1 Z6 1)⟩,⟨Z897,(R (R (R Z4737 u14 14) u76 76) u93 93),(R (R Z7768 u28 28) u116 116),Z897⟩,⟨Z1844,(R Z5226 u93 93),Z1844,Z1844⟩,⟨Z2675,Z6032,Z2675,Z2675⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4026 u76 76),Z7124,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z4840 u76 76),Z1118,Z1118⟩,⟨(R Z2053 u56 56),(R Z5438 u96 96),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2963 121),Z6356,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4172 u84 84),Z7320,(R u65 Z428 65)⟩,⟨Z1370,(R (R Z4967 u14 14) u93 93),Z1370,Z1370⟩,⟨Z2250,(R (R Z5573 u93 93) u117 117),Z2250,Z2250⟩,⟨Z3372,(R Z6668 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z683,(R Z4462 u96 96),Z7584,Z683⟩,⟨(R u65 Z1703 65),(R Z5100 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2428 112),Z5708,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3589,(R Z6802 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,Z6901,(R u65 Z26 65)⟩,⟨Z961,(R (R Z4758 u76 76) u84 84),(R Z7813 u116 116),Z961⟩,⟨Z1899,Z5248,Z1899,Z1899⟩,⟨(R u62 Z2777 62),Z6112,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4063 u14 14),Z7175,(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R Z4866 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z5465,Z2136,Z2136⟩,⟨(R u121 Z3047 121),Z6428,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z493,Z4246,Z7428,Z493⟩,⟨Z1393,(R Z4991 u14 14),Z1393,Z1393⟩,⟨Z2282,(R Z5602 u96 96),Z2282,Z2282⟩,⟨Z3425,(R Z6723 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),Z4492,(R Z7607 u104 104),(R u7 Z719 7)⟩,⟨Z1744,(R (R Z5122 u84 84) u96 96),Z1744,Z1744⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),Z5753,(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,⟨Z3633,(R Z6818 u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R Z6961 u28 28),(R u1 Z42 1)⟩,⟨(R Z992 u28 28),(R (R Z4780 u76 76) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1939,Z5272,Z1939,Z1939⟩,⟨(R u63 Z2840 63),Z6212,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4091 u14 14),(R Z7222 u104 104),(R u71 Z327 71)⟩,⟨Z1203,(R (R (R Z4908 u14 14) u84 84) u96 96),Z1203,Z1203⟩,⟨Z2180,(R (R Z5511 u93 93) u96 96),Z2180,Z2180⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z6508 u99 99),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z544 u76 76),Z4364,Z7490,(R Z544 u76 76)⟩,⟨Z1553,(R Z5015 u14 14),Z1553,Z1553⟩,⟨Z2325,(R Z5630 u96 96),Z2325,Z2325⟩,⟨Z3488,(R Z6752 u68 68),Z3488,Z3488⟩⟩,⟨⟨Z758,Z4566,Z7637,Z758⟩,⟨Z1764,(R Z5146 u84 84),Z1764,Z1764⟩,⟨Z2581,Z5826,Z2581,Z2581⟩,⟨Z3671,(R (R Z6844 u28 28) u68 68),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z156,(R (R Z3978 u76 76) u84 84),Z7040,Z156⟩,⟨Z1077,(R (R Z4817 u76 76) u93 93),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R (R Z5418 u93 93) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6284,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4140 u84 84) u96 96),(R Z7258 u99 99),(R u7 Z343 7)⟩,⟨(R u90 Z1322 90),(R Z4928 u14 14),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2216,(R Z5536 u93 93),Z2216,Z2216⟩,⟨Z3317,(R Z6596 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z599,(R Z4416 u93 93),(R (R Z7529 u28 28) u116 116),Z599⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5058 u84 84),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2380 126),Z5666,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,(R Z6773 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z840 65),Z4675,(R Z7733 u28 28),(R u65 Z840 65)⟩,⟨Z1824,(R (R Z5183 u84 84) u117 117),Z1824,Z1824⟩,⟨Z2632,(R Z5972 u68 68),Z2632,Z2632⟩,⟨Z3725,(R (R (R Z6864 u68 68) u99 99) u104 104),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,Z6889,(R u1 Z14 1)⟩,⟨Z909,(R (R Z4741 u14 14) u76 76),(R Z7778 u99 99),Z909⟩,⟨(R (R (R Z1868 u68 68) u99 99) u116 116),(R (R Z5231 u93 93) u117 117),(R (R (R Z1868 u68 68) u99 99) u116 116),(R (R (R Z1868 u68 68) u99 99) u116 116)⟩,⟨Z2682,Z6048,Z2682,Z2682⟩⟩,⟨⟨Z270,(R Z4032 u76 76),(R Z7133 u28 28),Z270⟩,⟨(R Z1126 u94 94),(R (R Z4845 u76 76) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),Z5444,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6376 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z440,(R Z4183 u84 84),Z7326,Z440⟩,⟨Z1376,(R (R Z4971 u14 14) u93 93),Z1376,Z1376⟩,⟨Z2257,(R (R Z5582 u93 93) u117 117),Z2257,Z2257⟩,⟨Z3378,(R Z6688 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z696,Z4471,(R (R Z7590 u28 28) u99 99),Z696⟩,⟨Z1718,(R (R Z5105 u84 84) u93 93),Z1718,Z1718⟩,⟨(R u112 Z2434 112),Z5715,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3596,(R Z6806 u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,Z6909,(R u65 Z30 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4764 u76 76) u84 84) u117 117),(R (R (R Z7825 u99 99) u104 104) u116 116),(R Z968 u84 84)⟩,⟨(R Z1921 u117 117),Z5253,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2790 62),Z6148,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4070 u14 14) u96 96),Z7189,(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),(R (R Z4872 u76 76) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z5471,Z2151,Z2151⟩,⟨(R u121 Z3060 121),Z6448,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z500,(R Z4316 u93 93),(R Z7445 u28 28),Z500⟩,⟨Z1450,(R Z4996 u14 14),Z1450,Z1450⟩,⟨Z2297,(R Z5608 u96 96),Z2297,Z2297⟩,⟨Z3433,(R Z6731 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z725 7),Z4506,(R Z7614 u99 99),(R u7 Z725 7)⟩,⟨Z1752,(R Z5128 u84 84),Z1752,Z1752⟩,⟨(R u57 Z2516 57),Z5762,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3645,(R Z6823 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,Z6971,(R u65 Z67 65)⟩,⟨Z1038,(R Z4801 u76 76),Z1038,Z1038⟩,⟨Z1957,Z5279,Z1957,Z1957⟩,⟨(R u120 Z2857 120),Z6232,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4103 u14 14),Z7239,(R u71 Z331 71)⟩,⟨(R u120 Z1224 120),(R (R Z4912 u14 14) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2187 u122 122),(R (R Z5516 u93 93) u96 96),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3192 62),Z6532,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z550,(R Z4380 u93 93),Z7497,Z550⟩,⟨(R u63 Z1557 63),(R Z5023 u14 14),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2339,(R (R Z5643 u96 96) u117 117),Z2339,Z2339⟩,⟨Z3500,(R Z6756 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4584,Z7652,(R (R Z780 u14 14) u48 48)⟩,⟨Z1782,(R Z5152 u84 84),Z1782,Z1782⟩,⟨Z2586,(R Z5858 u117 117),Z2586,Z2586⟩,⟨Z3689,(R (R Z6849 u68 68) u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z162,(R Z3990 u76 76),(R Z7046 u99 99),Z162⟩,⟨Z1082,(R (R (R Z4822 u76 76) u93 93) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z5422 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6300,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4144 u84 84),(R Z7265 u99 99),(R u71 Z368 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z4935 u14 14),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2228,(R Z5543 u93 93),Z2228,Z2228⟩,⟨Z3326,Z6616,Z3326,Z3326⟩⟩,⟨⟨(R Z621 u14 14),(R Z4426 u96 96),(R Z7539 u99 99),(R Z621 u14 14)⟩,⟨(R Z1630 u64 64),(R Z5065 u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z5674,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3534,(R Z6780 u68 68),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),Z4688,(R Z7738 u28 28),(R u65 Z849 65)⟩,⟨Z1828,(R Z5209 u96 96),Z1828,Z1828⟩,⟨Z2652,(R Z5988 u68 68),Z2652,Z2652⟩,⟨Z3737,(R (R Z6868 u68 68) u99 99),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,Z6893,(R u1 Z18 1)⟩,⟨Z926,(R (R (R Z4747 u14 14) u76 76) u117 117),(R Z7796 u116 116),Z926⟩,⟨Z1879,(R Z5237 u96 96),Z1879,Z1879⟩,⟨Z2735,Z6068,Z2735,Z2735⟩⟩,⟨⟨Z289,(R Z4042 u76 76),(R Z7147 u104 104),Z289⟩,⟨(R u7 Z1132 7),(R Z4851 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z5449,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),(R Z6396 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4206,(R Z7393 u116 116),(R u90 Z472 90)⟩,⟨Z1384,(R (R Z4979 u14 14) u96 96),Z1384,Z1384⟩,⟨(R u112 Z2269 112),(R Z5590 u96 96),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3385,(R Z6713 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R Z703 u94 94),Z4475,(R Z7594 u28 28),(R Z703 u94 94)⟩,⟨Z1729,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1729,Z1729⟩,⟨(R u112 Z2481 112),Z5727,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3613,(R Z6810 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R Z6915 u116 116),(R u65 Z34 65)⟩,⟨Z974,(R (R Z4771 u76 76) u96 96),Z974,Z974⟩,⟨Z1925,Z5259,Z1925,Z1925⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6180,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4075 u14 14),(R Z7200 u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z4881 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2161,(R Z5484 u117 117),Z2161,Z2161⟩,⟨(R (R Z3093 u28 28) u64 64),Z6464,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z518,Z4330,Z7453,Z518⟩,⟨Z1461,(R Z5002 u14 14),Z1461,Z1461⟩,⟨Z2306,(R (R Z5613 u96 96) u117 117),Z2306,Z2306⟩,⟨Z3443,(R Z6739 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z740 71),Z4524,Z7622,(R u71 Z740 71)⟩,⟨Z1756,(R Z5133 u84 84),Z1756,Z1756⟩,⟨(R u121 Z2541 121),Z5777,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,(R (R Z6832 u68 68) u99 99),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,Z6983,(R u65 Z71 65)⟩,⟨Z1049,(R Z4805 u76 76),Z1049,Z1049⟩,⟨Z1969,Z5287,Z1969,Z1969⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6248,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4113 u14 14),(R Z7248 u28 28),(R u7 Z335 7)⟩,⟨(R Z1256 u26 26),(R (R (R Z4917 u14 14) u84 84) u117 117),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2196,(R Z5522 u93 93),Z2196,Z2196⟩,⟨(R u126 Z3198 126),(R (R Z6552 u28 28) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z557,(R Z4399 u93 93),Z7503,Z557⟩,⟨(R u63 Z1568 63),(R (R Z5032 u14 14) u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2346,Z5654,Z2346,Z2346⟩,⟨Z3506,(R Z6760 u68 68),Z3506,Z3506⟩⟩,⟨⟨(R u112 Z799 112),Z4603,(R Z7683 u116 116),(R u112 Z799 112)⟩,⟨Z1790,(R Z5159 u84 84),Z1790,Z1790⟩,⟨(R (R Z2608 u116 116) u122 122),Z5890,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3708,(R Z6855 u68 68),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4000 u76 76) u96 96),(R Z7080 u116 116),Z194⟩,⟨Z1101,(R (R Z4828 u76 76) u96 96),Z1101,Z1101⟩,⟨(R u7 Z1996 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6316,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4154 u84 84),(R (R Z7273 u99 99) u104 104),(R u1 Z392 1)⟩,⟨Z1352,(R Z4955 u14 14),Z1352,Z1352⟩,⟨Z2238,(R Z5551 u93 93),Z2238,Z2238⟩,⟨Z3339,(R (R Z6636 u99 99) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z632,(R Z4440 u96 96),(R Z7566 u116 116),Z632⟩,⟨(R u1 Z1663 1),(R (R Z5088 u84 84) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2394 126),(R Z5683 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3550,(R (R Z6786 u68 68) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z856 65),Z4704,(R Z7744 u28 28),(R u65 Z856 65)⟩,⟨Z1832,Z5214,Z1832,Z1832⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6004 u68 68) u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3743,(R (R Z6874 u68 68) u104 104),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3808,Z6897,(R u65 Z22 65)⟩,⟨Z941,(R (R (R Z4754 u76 76) u84 84) u93 93),(R (R Z7801 u99 99) u116 116),Z941⟩,⟨Z1894,(R Z5242 u96 96),Z1894,Z1894⟩,⟨(R Z2743 u61 61),Z6092,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z295,(R (R Z4052 u14 14) u84 84),(R (R Z7156 u99 99) u116 116),Z295⟩,⟨(R u7 Z1141 7),(R Z4859 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z5456,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6412 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z484,Z4212,(R Z7413 u28 28),Z484⟩,⟨Z1389,(R (R Z4983 u14 14) u96 96),Z1389,Z1389⟩,⟨(R u112 Z2274 112),(R Z5596 u96 96),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3412,(R Z6718 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z710 7),Z4484,Z7599,(R u7 Z710 7)⟩,⟨Z1739,(R (R Z5117 u84 84) u96 96),Z1739,Z1739⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z5739 u117 117),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3618,(R Z6814 u68 68),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,Z6928,(R u1 Z38 1)⟩,⟨Z982,(R Z4775 u76 76),Z982,Z982⟩,⟨Z1933,(R Z5264 u117 117),Z1933,Z1933⟩,⟨Z2825,(R Z6196 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R Z4080 u14 14),Z7215,(R u71 Z322 71)⟩,⟨Z1182,(R (R Z4899 u76 76) u117 117),Z1182,Z1182⟩,⟨Z2171,(R Z5499 u117 117),Z2171,Z2171⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6484,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z538,Z4351,(R (R Z7469 u99 99) u104 104),Z538⟩,⟨(R Z1471 u61 61),(R (R Z5008 u14 14) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2316 u61 61),(R Z5623 u96 96),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3469,(R Z6744 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),Z4546,(R Z7630 u116 116),(R u71 Z748 71)⟩,⟨Z1760,(R Z5140 u84 84),Z1760,Z1760⟩,⟨(R Z2556 u117 117),(R Z5803 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3665,(R (R Z6840 u28 28) u68 68),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3903 u84 84),(R (R Z6999 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z4813 u76 76) u93 93) u96 96),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1974 u104 104),(R Z5299 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6268 u99 99),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4130 u84 84),(R Z7253 u28 28),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R (R Z4924 u14 14) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z5527 u93 93),Z2207,Z2207⟩,⟨(R u63 Z3231 63),(R Z6576 u99 99),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4407 u93 93) u117 117),(R Z7515 u99 99),(R Z569 u28 28)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5045 u14 14),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2356 62),(R Z5659 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3515,(R Z6767 u68 68),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z817 1),Z4616,(R (R Z7695 u28 28) u116 116),(R u1 Z817 1)⟩,⟨Z1820,(R Z5170 u84 84),Z1820,Z1820⟩,⟨Z2613,(R Z5956 u68 68),Z2613,Z2613⟩,⟨Z3715,(R Z6859 u68 68),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4010 u76 76),Z7103,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R (R (R Z4834 u76 76) u96 96) u117 117),Z1106,Z1106⟩,⟨(R u71 Z2023 71),(R Z5433 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),Z6340,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4166 u84 84),(R Z7278 u104 104),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z4960 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2242,(R Z5561 u93 93),Z2242,Z2242⟩,⟨Z3353,(R Z6652 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R Z650 u93 93),(R Z4451 u96 96),Z7572,(R Z650 u93 93)⟩,⟨(R u1 Z1678 1),(R Z5092 u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2417 63),Z5696,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3575,(R Z6795 u68 68),Z3575,Z3575⟩⟩,⟨⟨Z877,(R Z4716 u117 117),(R (R Z7757 u28 28) u116 116),Z877⟩,⟨Z1836,(R (R Z5222 u93 93) u96 96),Z1836,Z1836⟩,⟨Z2668,(R Z6020 u68 68),Z2668,Z2668⟩,⟨Z3756,(R (R Z6879 u68 68) u116 116),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,Z6886,(R u1 Z7 1)⟩,⟨(R u90 Z899 90),(R (R (R Z4738 u14 14) u76 76) u96 96),(R Z7769 u99 99),(R u90 Z899 90)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z5227 u93 93),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2676,Z6036,Z2676,Z2676⟩⟩,⟨⟨Z247,(R Z4028 u76 76),(R Z7126 u116 116),Z247⟩,⟨Z1121,(R Z4841 u76 76),Z1121,Z1121⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z5439 u96 96) u117 117),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6360,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4174 u84 84) u117 117),(R Z7322 u28 28),(R u65 Z430 65)⟩,⟨Z1372,(R (R Z4968 u14 14) u93 93),Z1372,Z1372⟩,⟨Z2251,(R Z5575 u93 93),Z2251,Z2251⟩,⟨Z3373,Z6672,Z3373,Z3373⟩⟩,⟨⟨Z689,(R Z4463 u96 96),(R Z7586 u116 116),Z689⟩,⟨(R u65 Z1704 65),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 Z2429 112),Z5711,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3591,(R Z6803 u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,Z6903,(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R (R Z4759 u76 76) u84 84),(R Z7822 u99 99),(R Z964 u84 84)⟩,⟨Z1902,Z5249,Z1902,Z1902⟩,⟨(R u62 Z2780 62),Z6124,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4064 u14 14),Z7179,(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z4868 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2138,Z5467,Z2138,Z2138⟩,⟨(R u121 Z3048 121),(R Z6432 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z496,Z4247,Z7435,Z496⟩,⟨(R u90 Z1424 90),(R Z4992 u14 14),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u112 Z2285 112),(R Z5603 u96 96),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3427,(R (R Z6724 u68 68) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),Z4494,(R Z7610 u116 116),(R u7 Z720 7)⟩,⟨Z1746,(R (R (R Z5123 u84 84) u96 96) u117 117),Z1746,Z1746⟩,⟨Z2507,Z5755,Z2507,Z2507⟩,⟨Z3635,(R Z6820 u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R Z6964 u99 99),(R u1 Z44 1)⟩,⟨(R Z996 u28 28),(R Z4782 u76 76),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1942,(R Z5273 u117 117),Z1942,Z1942⟩,⟨(R u63 Z2842 63),(R Z6216 u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4092 u14 14),Z7223,(R u71 Z328 71)⟩,⟨(R Z1205 u56 56),(R (R Z4909 u14 14) u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2183 u122 122),(R (R Z5512 u93 93) u96 96),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6512,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z545,(R (R Z4372 u93 93) u96 96),(R Z7491 u28 28),Z545⟩,⟨Z1554,(R (R Z5017 u14 14) u117 117),Z1554,Z1554⟩,⟨Z2332,(R Z5638 u96 96),Z2332,Z2332⟩,⟨Z3489,(R Z6753 u68 68),Z3489,Z3489⟩⟩,⟨⟨Z764,Z4568,(R Z7641 u116 116),Z764⟩,⟨Z1768,(R Z5148 u84 84),Z1768,Z1768⟩,⟨Z2582,(R Z5833 u117 117),Z2582,Z2582⟩,⟨Z3672,(R (R Z6845 u28 28) u68 68),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3979 u76 76) u84 84),Z7042,Z158⟩,⟨Z1078,(R (R Z4818 u76 76) u93 93),Z1078,Z1078⟩,⟨(R u7 Z1984 7),(R Z5419 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z6288 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4141 u84 84),Z7261,(R u7 Z344 7)⟩,⟨(R u90 Z1328 90),(R Z4929 u14 14),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2219,(R (R Z5538 u93 93) u117 117),Z2219,Z2219⟩,⟨Z3318,Z6600,Z3318,Z3318⟩⟩,⟨⟨Z615,(R Z4422 u96 96),Z7531,Z615⟩,⟨Z1614,(R (R Z5059 u84 84) u93 93),Z1614,Z1614⟩,⟨(R u126 Z2382 126),Z5667,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3527,(R (R Z6774 u68 68) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z843 65),Z4676,(R (R Z7734 u28 28) u99 99),(R u65 Z843 65)⟩,⟨Z1825,(R Z5185 u84 84),Z1825,Z1825⟩,⟨Z2634,(R Z5976 u68 68),Z2634,Z2634⟩,⟨Z3727,(R (R Z6865 u68 68) u99 99),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,Z6890,(R u1 Z15 1)⟩,⟨(R u90 Z910 90),(R (R Z4742 u14 14) u76 76),(R (R Z7780 u99 99) u116 116),(R u90 Z910 90)⟩,⟨(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),(R Z5233 u93 93),(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116)⟩,⟨Z2686,Z6052,Z2686,Z2686⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4033 u76 76) u117 117),Z7137,(R Z271 u14 14)⟩,⟨(R Z1127 u94 94),(R Z4847 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),Z5445,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z6380,Z3018,Z3018⟩⟩,⟨⟨Z455,(R Z4184 u84 84),Z7329,Z455⟩,⟨Z1377,(R (R Z4973 u14 14) u93 93),Z1377,Z1377⟩,⟨Z2258,(R Z5587 u96 96),Z2258,Z2258⟩,⟨Z3380,(R Z6704 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z699 u94 94),Z4472,(R Z7591 u28 28),(R Z699 u94 94)⟩,⟨Z1723,(R (R Z5107 u84 84) u93 93),Z1723,Z1723⟩,⟨Z2438,Z5719,Z2438,Z2438⟩,⟨Z3609,(R Z6807 u68 68),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R Z6910 u99 99),(R u65 Z31 65)⟩,⟨Z969,(R (R Z4766 u76 76) u84 84),(R (R Z7828 u99 99) u116 116),Z969⟩,⟨(R Z1922 u117 117),(R Z5254 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2792 62),(R Z6152 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4071 u14 14) u96 96),(R Z7192 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z4874 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2157,(R Z5477 u117 117),Z2157,Z2157⟩,⟨Z3071,Z6452,Z3071,Z3071⟩⟩,⟨⟨Z503,(R Z4320 u96 96),(R Z7449 u28 28),Z503⟩,⟨Z1455,(R Z4997 u14 14),Z1455,Z1455⟩,⟨Z2299,(R Z5609 u96 96),Z2299,Z2299⟩,⟨Z3437,(R Z6735 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z733 71),Z4508,(R Z7615 u99 99),(R u71 Z733 71)⟩,⟨Z1753,(R Z5129 u84 84),Z1753,Z1753⟩,⟨(R u57 Z2518 57),Z5763,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,(R Z6826 u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,Z6973,(R u65 Z68 65)⟩,⟨Z1044,(R Z4802 u76 76),Z1044,Z1044⟩,⟨Z1959,(R Z5281 u117 117),Z1959,Z1959⟩,⟨(R u120 Z2858 120),Z6236,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4104 u14 14),(R Z7241 u99 99),(R u71 Z332 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z4913 u14 14) u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2188 u122 122),(R (R (R Z5517 u93 93) u96 96) u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 Z3193 62),(R Z6536 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z551,(R Z4384 u93 93),Z7498,Z551⟩,⟨(R u63 Z1560 63),(R (R Z5025 u14 14) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2342,(R Z5645 u96 96),Z2342,Z2342⟩,⟨Z3501,(R (R Z6757 u68 68) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z4590,(R Z7655 u104 104),(R (R Z782 u14 14) u48 48)⟩,⟨Z1787,(R (R Z5153 u84 84) u117 117),Z1787,Z1787⟩,⟨Z2596,(R Z5864 u117 117),Z2596,Z2596⟩,⟨Z3690,(R Z6850 u68 68),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z163,(R (R Z3994 u76 76) u93 93),(R Z7051 u116 116),Z163⟩,⟨Z1088,(R (R Z4824 u76 76) u93 93),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5423 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6304,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4146 u84 84),Z7266,(R (R Z386 u68 68) u104 104)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z4952 u14 14) u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2234,(R Z5545 u93 93),Z2234,Z2234⟩,⟨Z3328,Z6620,Z3328,Z3328⟩⟩,⟨⟨(R Z623 u14 14),(R Z4430 u96 96),(R Z7541 u104 104),(R Z623 u14 14)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5067 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z5675,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3545,(R Z6782 u68 68),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z851 65),(R Z4695 u117 117),(R (R Z7739 u28 28) u116 116),(R u65 Z851 65)⟩,⟨Z1829,Z5210,Z1829,Z1829⟩,⟨Z2657,(R (R Z5992 u28 28) u68 68),Z2657,Z2657⟩,⟨Z3738,(R (R Z6869 u68 68) u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R Z6894 u99 99),(R u65 Z19 65)⟩,⟨Z930,(R (R Z4749 u14 14) u76 76),(R (R Z7798 u99 99) u104 104),Z930⟩,⟨Z1885,(R Z5238 u96 96),Z1885,Z1885⟩,⟨Z2738,(R Z6076 u99 99),Z2738,Z2738⟩⟩,⟨⟨Z291,(R Z4044 u76 76),Z7148,Z291⟩,⟨(R u7 Z1135 7),(R Z4853 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z5450 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6400,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z473,Z4207,Z7398,Z473⟩,⟨Z1386,(R (R Z4980 u14 14) u96 96),Z1386,Z1386⟩,⟨Z2270,(R Z5592 u96 96),Z2270,Z2270⟩,⟨Z3386,(R Z6714 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R Z704 u94 94),Z4478,(R (R Z7595 u28 28) u116 116),(R Z704 u94 94)⟩,⟨Z1731,(R (R Z5113 u84 84) u93 93),Z1731,Z1731⟩,⟨(R u112 Z2484 112),(R Z5728 u117 117),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3614,(R (R Z6811 u68 68) u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3863,Z6919,Z35⟩,⟨Z976,(R Z4772 u76 76),Z976,Z976⟩,⟨Z1928,Z5260,Z1928,Z1928⟩,⟨(R u126 Z2815 126),Z6184,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4076 u14 14),Z7202,(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z4890 u76 76) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2162,Z5486,Z2162,Z2162⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6468 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z519,Z4334,(R Z7459 u116 116),Z519⟩,⟨Z1464,(R Z5003 u14 14),Z1464,Z1464⟩,⟨Z2308,(R Z5615 u96 96),Z2308,Z2308⟩,⟨Z3445,(R Z6740 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),Z4530,(R Z7624 u104 104),(R u71 Z742 71)⟩,⟨Z1757,(R (R Z5134 u84 84) u117 117),Z1757,Z1757⟩,⟨(R u121 Z2542 121),(R Z5784 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3658,(R Z6835 u68 68),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z6986,Z88⟩,⟨Z1050,(R Z4807 u76 76),Z1050,Z1050⟩,⟨(R Z1971 u104 104),(R Z5288 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6252,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4115 u14 14),(R Z7249 u28 28),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4919 u14 14) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2198,(R Z5523 u93 93),Z2198,Z2198⟩,⟨(R u126 Z3207 126),(R Z6560 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z559,(R Z4400 u93 93),(R Z7510 u116 116),Z559⟩,⟨(R u63 Z1571 63),(R Z5034 u14 14),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2347,Z5655,Z2347,Z2347⟩,⟨Z3508,(R Z6761 u68 68),Z3508,Z3508⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4604,(R Z7688 u28 28),(R (R Z805 u76 76) u96 96)⟩,⟨Z1791,(R Z5163 u84 84),Z1791,Z1791⟩,⟨(R (R Z2610 u116 116) u122 122),Z5918,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3710,(R (R Z6856 u68 68) u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4002 u76 76),Z7096,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1102,(R (R Z4829 u76 76) u96 96),Z1102,Z1102⟩,⟨(R u7 Z1997 7),(R Z5429 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z6324 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4156 u84 84),(R Z7275 u99 99),(R u1 Z398 1)⟩,⟨Z1358,(R Z4956 u14 14),Z1358,Z1358⟩,⟨(R Z2239 u99 99),(R Z5553 u93 93),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3341,(R Z6640 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R Z646 u93 93),(R Z4446 u96 96),Z7567,(R Z646 u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z5089 u84 84) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z5685,Z2401,Z2401⟩,⟨Z3555,(R (R Z6791 u68 68) u116 116),Z3555,Z3555⟩⟩,⟨⟨Z859,(R Z4713 u117 117),(R (R (R Z7749 u28 28) u99 99) u104 104),Z859⟩,⟨Z1833,Z5216,Z1833,Z1833⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6008 u68 68),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3750,(R (R Z6875 u68 68) u104 104),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z6898,(R u65 Z23 65)⟩,⟨Z942,(R (R (R Z4755 u76 76) u84 84) u96 96),(R Z7808 u104 104),Z942⟩,⟨Z1895,(R (R Z5243 u96 96) u117 117),Z1895,Z1895⟩,⟨(R Z2744 u61 61),Z6100,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z296,(R Z4053 u14 14),(R Z7158 u104 104),Z296⟩,⟨(R u7 Z1143 7),(R Z4860 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z5458,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),Z6416,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z485 90),Z4221,(R Z7416 u99 99),(R u90 Z485 90)⟩,⟨Z1390,(R (R Z4985 u14 14) u96 96),Z1390,Z1390⟩,⟨Z2276,(R Z5598 u96 96),Z2276,Z2276⟩,⟨Z3413,(R Z6719 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z713 7),Z4489,Z7602,(R u7 Z713 7)⟩,⟨Z1740,(R (R Z5118 u84 84) u96 96),Z1740,Z1740⟩,⟨(R (R u112 Z2503 112) u128 128),Z5741,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3619,(R Z6815 u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,Z6940,(R u1 Z39 1)⟩,⟨Z983,(R Z4776 u76 76),Z983,Z983⟩,⟨Z1934,Z5266,Z1934,Z1934⟩,⟨(R u63 Z2836 63),Z6200,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4083 u14 14),(R Z7217 u28 28),(R u71 Z324 71)⟩,⟨Z1187,(R (R Z4904 u14 14) u84 84),Z1187,Z1187⟩,⟨Z2173,(R Z5504 u117 117),Z2173,Z2173⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6488 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),Z4352,(R (R Z7472 u99 99) u116 116),(R Z540 u76 76)⟩,⟨(R u62 Z1504 62),(R Z5010 u14 14),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2318 u61 61),(R Z5626 u96 96),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3470,(R (R Z6746 u68 68) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),Z4548,(R Z7632 u116 116),(R u71 Z749 71)⟩,⟨Z1761,(R Z5142 u84 84),Z1761,Z1761⟩,⟨Z2560,Z5805,Z2560,Z2560⟩,⟨Z3666,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3966,Z7001,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4814 u76 76) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1975,Z5301,Z1975,Z1975⟩,⟨(R u57 Z2935 57),Z6272,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4131 u84 84),(R Z7254 u28 28),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z4925 u14 14),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2209,(R (R Z5528 u93 93) u117 117),Z2209,Z2209⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6580,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4408 u93 93) u117 117),Z7518,(R Z570 u28 28)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z5047 u14 14) u117 117),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2365 62),Z5661,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3519,(R Z6770 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),Z4628,(R Z7703 u116 116),(R u1 Z823 1)⟩,⟨Z1821,(R Z5178 u84 84),Z1821,Z1821⟩,⟨Z2619,(R Z5960 u68 68),Z2619,Z2619⟩,⟨Z3716,(R Z6860 u68 68),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4014 u76 76),Z7104,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R Z4836 u76 76) u96 96),Z1108,Z1108⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5434 u96 96),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2960 121),(R Z6344 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4168 u84 84),(R (R Z7285 u104 104) u116 116),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R (R Z4962 u14 14) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2244,(R (R Z5562 u93 93) u117 117),Z2244,Z2244⟩,⟨Z3355,(R Z6656 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z651 u93 93),(R Z4452 u96 96),Z7575,(R Z651 u93 93)⟩,⟨(R u65 Z1692 65),(R Z5094 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2418 63),(R Z5698 u117 117),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3577,(R (R Z6796 u28 28) u68 68),Z3577,Z3577⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z4733 u14 14) u76 76) u84 84),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z885 u26 26)⟩,⟨Z1837,(R Z5223 u93 93),Z1837,Z1837⟩,⟨Z2669,(R (R Z6024 u68 68) u116 116),Z2669,Z2669⟩,⟨Z3757,(R (R Z6881 u68 68) u116 116),Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37562 ok37562)
