import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s14626 : Store4 := (node (node (node (node (node (lf 286725) (lf 35738356162593) (lf 130857723248842) (lf 9150503904843137646664)) (node (lf 7600842271574581133446) (lf 13490495625) (lf 2040054) (lf 1117015860944044118)) (node (lf 10805829783) (lf 14698569923) (lf 1117009265149542484) (lf 8191246156226359771144)) (node (lf 12819243183) (lf 140202833862815) (lf 900814489246040108) (lf 891795196571336726))) (node (node (lf 1597587) (lf 13624713411) (lf 13503584176538181550126) (lf 8486484168583169130568)) (node (lf 945840594210685075) (lf 5167988804) (lf 3187075) (lf 9372063002007264231514)) (node (lf 1008894837821505680) (lf 53332287348821) (lf 1035953267681312868) (lf 7010483400919983849484)) (node (lf 12684927125) (lf 15101272225) (lf 7527172404258653405242) (lf 104464342564896))) (node (node (lf 1237127) (lf 117111747322053) (lf 7584153648) (lf 9372062992111659581512)) (node (lf 5972877321) (lf 16040714443) (lf 3219847) (lf 9372063014101892137072)) (node (lf 1324083581831888902) (lf 66526963769417) (lf 1144050654123114616) (lf 87970862596116)) (node (lf 34088820293674) (lf 57181383442468) (lf 9150620990736868098106) (lf 792723701350400036))) (node (node (lf 7527046286980775231620) (lf 1035937878814244998) (lf 8121147479) (lf 1080980466318360660)) (node (lf 1286173) (lf 15101141137) (lf 1080969472745799744) (lf 7305631303900850290696)) (node (lf 11745468587) (lf 51683154083914) (lf 9150539909450900865052) (lf 7969714098252183502870)) (node (lf 12684992669) (lf 62129454243941) (lf 1116998268757917760) (lf 882809987549134910)))) (node (node (node (lf 1138821) (lf 35738289045536) (lf 130857051963562) (lf 8412670170690432434248)) (node (lf 10805715081) (lf 1663051) (lf 69826908110942) (lf 1144039658134208598)) (node (lf 12819095707) (lf 48384216547396) (lf 136348502523990) (lf 999873891047030792)) (node (lf 16040452267) (lf 1008928926708908190) (lf 954857684774584364) (lf 87971265249306))) (node (node (lf 11074084997) (lf 14161600707) (lf 16175194287) (lf 8486511190180933402696)) (node (lf 14295408787) (lf 13758931085) (lf 3162407) (lf 9150621011627589025888)) (node (lf 2886000675) (lf 53332287348809) (lf 1117018060974129252) (lf 765688909446594572)) (node (lf 12617810068) (lf 15504023779) (lf 8265042167208377647162) (lf 10738270240))) (node (node (lf 900799099506311300) (lf 8412670172896167502018) (lf 974931) (lf 8486529206778466173004)) (node (lf 1269787) (lf 13893214409) (lf 1116978478823964700) (lf 6124985639985762959368)) (node (lf 1368227) (lf 123709622493385) (lf 8486367050803601473564) (lf 720657311219318804)) (node (lf 104466222637226) (lf 1062975421309026468) (lf 7822320312737077985344) (lf 792726999885283370))) (node (node (lf 1302673) (lf 48933166964805) (lf 17114800375) (lf 9150611997831264501844)) (node (lf 18143888187405) (lf 1008919579920498832) (lf 109960223178824) (lf 104462731952136)) (node (lf 26941055131685) (lf 122060489244874) (lf 9150566931048665137180) (lf 104463671476246)) (node (lf 12953575611) (lf 62129454243913) (lf 9150611986836148224064) (lf 972885278631592004)))) (node (node (node (lf 1138823) (lf 106115557105825) (lf 1941677) (lf 981894675970048072)) (node (lf 1319057) (lf 12175202411205714526218) (lf 140204310388927) (lf 1117024657037197398)) (node (lf 14966841503) (lf 119311307530389) (lf 1080983766665396314) (lf 7305577262904345001996)) (node (lf 12953460911) (lf 1144036915530023070) (lf 9150566939844758159404) (lf 90170288537626))) (node (node (lf 11074183301) (lf 8338874188302428700867) (lf 17114718439) (lf 8855464086054305038408)) (node (lf 954848892909928580) (lf 6375989319) (lf 3162439) (lf 9372063005305799114848)) (node (lf 15235113123) (lf 5973401673) (lf 1080990363735162982) (lf 82473304375316)) (node (lf 16577257623) (lf 1892579) (lf 9150485882748046737466) (lf 8191237162221244547104))) (node (node (lf 1269899) (lf 8412670172895966150788) (lf 64877763379250) (lf 9150621000632472748108)) (node (lf 120409073885339) (lf 16174932169) (lf 1026922978950807610) (lf 7969660047360073564168)) (node (lf 11208532105) (lf 1117015867454554312) (lf 7822320292945868685340) (lf 7969885233938512265236)) (node (lf 12953559227) (lf 57731273252903) (lf 8412616123096857378880) (lf 118760007204926))) (node (node (lf 1433739) (lf 48933166964745) (lf 2089207) (lf 1008926169741606998)) (node (lf 720662262378037388) (lf 1080987069563076752) (lf 1117002667811340360) (lf 122054918258696)) (node (lf 26391299309604) (lf 1826911) (lf 9150611967044938924060) (lf 10067181590)) (node (lf 12953575583) (lf 66527500738633) (lf 9372062987713613070400) (lf 972886378143219782)))) (node (node (node (lf 1204363) (lf 106115489988768) (lf 15906676941) (lf 1080973869248593992)) (node (lf 14161191059) (lf 14698537163) (lf 140204243271870) (lf 9150612001129799385178)) (node (lf 53330676293661) (lf 117112082825364) (lf 1035951068658057312) (lf 7305604284502109274124)) (node (lf 12953460881) (lf 6510329888) (lf 9150666019036560490540) (lf 891797395594592282))) (node (node (lf 73735) (lf 55531042054213) (lf 9372026984762097385646) (lf 9150620998433449492552)) (node (lf 1543675913) (lf 1827023) (lf 3318163) (lf 9150666049822886068324)) (node (lf 1417381) (lf 6510288981) (lf 1144040758518464614) (lf 6125012668180596998164)) (node (lf 16510140566) (lf 1876069) (lf 1026922976333447226) (lf 972865487422292000))) (node (node (lf 112711552966797) (lf 98531217821735768159698950) (lf 16510632146) (lf 981901273039814740)) (node (lf 8043492070650799079562) (lf 16175079629) (lf 1026926277217255488) (lf 7305586267904576503816)) (node (lf 11141415048) (lf 136354476007624) (lf 8412616103305648078876) (lf 972858890352525332)) (node (lf 1581245) (lf 1108016365720846502) (lf 9150503900445091135552) (lf 122060286967896))) (node (node (lf 1695879) (lf 57729259970569) (lf 8121139304) (lf 1144034160575987798)) (node (lf 846764701413179532) (lf 6107619411) (lf 1026937272601968724) (lf 7969876220142187741192)) (node (lf 3154468903) (lf 69825364451415) (lf 9372062967922403770396) (lf 882787997316579350)) (node (lf 17114325167) (lf 16040960171) (lf 8265060189303468556360) (lf 17114325167))))) (node (node (node (node (lf 548869) (lf 35738289045536) (lf 130857723248810) (lf 954873077937373256)) (node (lf 1140957193) (lf 119310502109321) (lf 1941693) (lf 1035953265466703958)) (node (lf 12819112095) (lf 14698569875) (lf 1144030862645379156) (lf 891787499989942280)) (node (lf 16040468655) (lf 140202699612367) (lf 8265042159511796252716) (lf 8191264178321450680342))) (node (node (lf 1597603) (lf 14161584323) (lf 16175194343) (lf 8855419050058031251528)) (node (lf 1220629) (lf 5167939596) (lf 3318163) (lf 8486529217773582450784)) (node (lf 1008911880453079196) (lf 48934106603593) (lf 1035953267949748324) (lf 7305631306099873546252)) (node (lf 1540260) (lf 123709958062240) (lf 7822320309438543102010) (lf 108862389141536))) (node (node (lf 1368199) (lf 117111478853765) (lf 16175194289) (lf 8855392030659290234956)) (node (lf 2214764553) (lf 14966972615) (lf 900805696441352220) (lf 5534689829625983565832)) (node (lf 10847144907794593103878) (lf 6510288969) (lf 9150359765465805717532) (lf 7010483405318030360596)) (node (lf 34088820293658) (lf 55531914428452) (lf 9371981919621785370682) (lf 104464611000356))) (node (node (lf 81605370723245044590002182) (lf 1035941177416278150) (lf 8523800679) (lf 1117009263874195540)) (node (lf 18143888236565) (lf 16174882961) (lf 1116998269764829248) (lf 7969714090555602108424)) (node (lf 12550774955) (lf 51683154083866) (lf 1026906483659030556) (lf 90170020102166)) (node (lf 1564735) (lf 66527500755045) (lf 9150566950839874437184) (lf 7969885260326791331908)))) (node (node (node (lf 1204357) (lf 4362469408) (lf 1974509) (lf 8486457146985404858440)) (node (lf 11879456905) (lf 50033081294923) (lf 69826908110910) (lf 1080990361923141718)) (node (lf 14966579355) (lf 48384216547348) (lf 136348770959446) (lf 6124985642184786214924)) (node (lf 16040583343) (lf 1144037465621479582) (lf 9150539918246993887276) (lf 7010483408616565243930))) (node (node (lf 13221568645) (lf 15235342531) (lf 140203907735783) (lf 8855446071655795523656)) (node (lf 10537312389) (lf 1062962225558880396) (lf 3227943) (lf 9371981940512506298464)) (node (lf 11476967587) (lf 66526963769431) (lf 1117018061242564708) (lf 792710507210866700)) (node (lf 12819161239) (lf 1876195) (lf 8412616119798322495546) (lf 130852622024736))) (node (node (lf 352267) (lf 7822338331541218279556) (lf 974899) (lf 8855464088253328293964)) (node (lf 50031738724379) (lf 15101190349) (lf 864785695515344940) (lf 81372987424776)) (node (lf 1433767) (lf 136904298930389) (lf 9150449837458353291292) (lf 96766955749396)) (node (lf 104466222637210) (lf 129757741613220) (lf 900825484362317888) (lf 11409358890))) (node (node (lf 1433745) (lf 57729259987013) (lf 16712130791) (lf 9150621005030519259220)) (node (lf 17594132414484) (lf 1080977173958426768) (lf 1008916276754251848) (lf 107761266884616)) (node (lf 26941055131661) (lf 122060489244826) (lf 8486511165991677591580) (lf 108861718052886)) (node (lf 106115691405471) (lf 66527500755017) (lf 9150620994035402981440) (lf 999906876395864132)))) (node (node (node (lf 1204359) (lf 106115624304816) (lf 16175177957) (lf 1008916274136924232)) (node (lf 1450129) (lf 13758980291) (lf 140204310257855) (lf 1144046255204073558)) (node (lf 1318945) (lf 119311307415701) (lf 1117012563684425818) (lf 6125012663782550487052)) (node (lf 16174686383) (lf 1843297) (lf 9150593961442522431532) (lf 792718203792261146))) (node (node (lf 13221666949) (lf 1613893) (lf 17114718415) (lf 9150611991234194735176)) (node (lf 10671546515) (lf 7449731143) (lf 3211591) (lf 8855473108646722584676)) (node (lf 1017906985415508131) (lf 8120901719) (lf 1117019160485757030) (lf 7305586274501646270484)) (node (lf 12752044182) (lf 15504007363) (lf 9150503897146556252218) (lf 882793494874718240))) (node (node (lf 1400971) (lf 8412670172896167501956) (lf 2023651) (lf 9371981929517390020684)) (node (lf 120407194820755) (lf 15101173961) (lf 1035930178205564986) (lf 8191020976244990836744)) (node (lf 11879620745) (lf 123159866671304) (lf 900805693153017884) (lf 8191246162823429537812)) (node (lf 1548475) (lf 61029808136231) (lf 8486403099391829803072) (lf 12751536190))) (node (node (lf 1695883) (lf 57729259986953) (lf 2023655) (lf 1035947767908483158)) (node (lf 846764701413228692) (lf 1728595) (lf 1117002668079775816) (lf 9127657480)) (node (lf 24741830492172) (lf 53332690034775) (lf 9150620974244193681436) (lf 130851950936086)) (node (lf 17114341567) (lf 66528037642313) (lf 7822338331533634011208) (lf 999907975907491910)))) (node (node (node (lf 1335435) (lf 4765294659) (lf 15906480301) (lf 1117002666804428872)) (node (lf 10403111059) (lf 14698504387) (lf 140204243140798) (lf 9150621008329054142554)) (node (lf 6510092321) (lf 48934106488855) (lf 1080987065200279648) (lf 693631315408535564)) (node (lf 16174817457) (lf 6510280736) (lf 9372062976718496792620) (lf 90170691190816))) (node (node (lf 319495) (lf 55531042086981) (lf 7584202856) (lf 9371981927318366765128)) (node (lf 5972877333) (lf 1958095) (lf 3309935) (lf 9372063007504822370404)) (node (lf 15369347237) (lf 66526426865737) (lf 1117024658043895920) (lf 7010456383720266088468)) (node (lf 135252682260630) (lf 57731139264581) (lf 1080966172667199546) (lf 91270471270436))) (node (node (lf 6346382602072256233604) (lf 127007083520195) (lf 2023543) (lf 1008922871206690900)) (node (lf 8043618172539944263818) (lf 15101173905) (lf 1026926277485690944) (lf 7969669054559328321544)) (node (lf 11812520072) (lf 1117015867454554312) (lf 8486403079600620503068) (lf 999880488116797460)) (node (lf 12953559197) (lf 1071983720075411622) (lf 9150539929242110165056) (lf 14496366680))) (node (node (lf 1433759) (lf 57730333745161) (lf 8121139288) (lf 1026943867054456918)) (node (lf 6375612447) (lf 14698586323) (lf 1035944471588290644) (lf 8191237149027105013768)) (node (lf 4228243495) (lf 140202833862875) (lf 9150422824656682041388) (lf 7453376400973216923670)) (node (lf 17114325151) (lf 16040878283) (lf 8412634141893413404744) (lf 17114325151))))) (node (node (node (node (lf 548899) (lf 4362584112) (lf 130857723052202) (lf 8043735289215570313288)) (node (lf 2214731785) (lf 14564270217) (lf 1933500) (lf 1080989262411497558)) (node (lf 14966595743) (lf 981901281160872082) (lf 123154362794070) (lf 8191327221019652587528)) (node (lf 11745452199) (lf 140202699612319) (lf 9150485875051465343020) (lf 972859989864153110))) (node (node (lf 7158066364012550996100) (lf 15235326147) (lf 17114734831) (lf 9150566955237920948296)) (node (lf 5704491029) (lf 13758980293) (lf 3178761) (lf 9150612004428334268512)) (node (lf 1008911880453079184) (lf 66526426882133) (lf 1080989263955099748) (lf 8191075021639542636556)) (node (lf 1540244) (lf 1859683) (lf 900822185827434554) (lf 118757993938976))) (node (node (lf 1630343) (lf 125908377247941) (lf 132507124990128) (lf 9150539935839179931724)) (node (lf 5972860937) (lf 16040714439) (lf 1026906486276390940) (lf 5682263782215928414216)) (node (lf 1324114368627269638) (lf 8120967257) (lf 7379535384781250838556) (lf 7305631310497920057364)) (node (lf 105016045559979) (lf 57181383196708) (lf 9150666026733141884986) (lf 11140923430))) (node (node (lf 1187979) (lf 1035941177349128326) (lf 8523800663) (lf 9150566961834990714964)) (node (lf 18143888236557) (lf 16175079569) (lf 1116998270033264704) (lf 90169080578056)) (node (lf 11745452195) (lf 122610245066955) (lf 1080949679992782876) (lf 91269531746326)) (node (lf 69823350956091) (lf 57731273498697) (lf 9150593972437638709312) (lf 891820485338775620)))) (node (node (node (lf 1335429) (lf 106115691421873) (lf 1941733) (lf 8855392028460266979400)) (node (lf 1187977) (lf 50032947060803) (lf 69826907979838) (lf 1117019159478976598)) (node (lf 12819095703) (lf 46734747664404) (lf 1026940571136852058) (lf 81373255860236)) (node (lf 1450033) (lf 9371954918371161129118) (lf 1026915279752052780) (lf 7305631313796454940698))) (node (node (lf 10000375941) (lf 14161633475) (lf 140203907735759) (lf 9150593976835685220424)) (node (lf 14295474325) (lf 5302214727) (lf 3309863) (lf 9150666047623862812768)) (node (lf 11476983971) (lf 6510288983) (lf 1144039659006836836) (lf 9396092940)) (node (lf 16577454247) (lf 15369789635) (lf 8486403096093294919738) (lf 8191210140623480274976))) (node (node (lf 614411) (lf 8412634141899923931268) (lf 811091) (lf 9150611993433217990732)) (node (lf 102815008792731) (lf 16174932173) (lf 1116987274916986924) (lf 7305577260705321746440)) (node (lf 1892519) (lf 136903762026697) (lf 9371810766343270563868) (lf 118757188632596)) (node (lf 855787295844155546) (lf 61029942616135) (lf 8043681241621995257920) (lf 882798992432857130))) (node (node (lf 1695889) (lf 40136939708425) (lf 2040055) (lf 9150666041026793046100)) (node (lf 17594132365324) (lf 1080987069697327248) (lf 1026930675532202056) (lf 108860778528776)) (node (lf 24741897609229) (lf 122060489179290) (lf 9150593952646429409308) (lf 118757322850326)) (node (lf 140200686117051) (lf 66528037642341) (lf 9371981922920320254016) (lf 1071964470836527172)))) (node (node (node (lf 1335431) (lf 106115624304800) (lf 16175177933) (lf 1026930672914841672)) (node (lf 10134659219) (lf 14698520779) (lf 140203773386943) (lf 1144050653250650198)) (node (lf 4362346525) (lf 118761551708356) (lf 1026943869403299936) (lf 84671790792716)) (node (lf 12953460909) (lf 6510329944) (lf 9150611975841031946284) (lf 10335617050))) (node (node (lf 13221798021) (lf 46734412161093) (lf 17114718383) (lf 9371972920119112007752)) (node (lf 86871553228934) (lf 1695947) (lf 3293511) (lf 9150621013826612281444)) (node (lf 1351717) (lf 53332287332425) (lf 1117019160754192486) (lf 7969669061156398088212)) (node (lf 16510337190) (lf 1859779) (lf 8265096210403906191418) (lf 7969885240535582031904))) (node (node (lf 1663115) (lf 56630687899719) (lf 2023635) (lf 9150666036628746534988)) (node (lf 120409073868947) (lf 16174915785) (lf 1080966174479351866) (lf 666607518621007880)) (node (lf 96768164659336) (lf 136354476007636) (lf 8043681221830785957916) (lf 891794097059708948)) (node (lf 12685107373) (lf 131407143297191) (lf 8855337980866691924032) (lf 118760544075846))) (node (node (lf 1302663) (lf 57730333745221) (lf 2039929) (lf 1080983764853276758)) (node (lf 846764701413228684) (lf 5839167571) (lf 1117004867103031372) (lf 130851011411976)) (node (lf 97318390292645) (lf 69825498701915) (lf 9371981903129110954012) (lf 7305793441184017317910)) (node (lf 12819325087) (lf 16040960227) (lf 918844280918343752) (lf 999917871512141912)))) (node (node (node (lf 1597579) (lf 5033746499) (lf 1957999) (lf 8265123239698251857992)) (node (lf 14161207443) (lf 8043708269824413548682) (lf 140203706269886) (lf 9371981937213971415130)) (node (lf 123708011454621) (lf 52232641372183) (lf 1117015861950873696) (lf 6125039685380314759180)) (node (lf 16174686353) (lf 15101321433) (lf 7379562422871689527354) (lf 91270202834976))) (node (node (lf 581639) (lf 117111478853827) (lf 62129789796400) (lf 9150666034429723279432)) (node (lf 2214780937) (lf 13893198023) (lf 3252619) (lf 9150666050922397696102)) (node (lf 1351813) (lf 5973385289) (lf 1117024658312331376) (lf 7305604288900155785236)) (node (lf 34638576115755) (lf 57731139018789) (lf 1116994970223034426) (lf 93469494558756))) (node (node (lf 7527046280383705464964) (lf 927851487757353094) (lf 8523817079) (lf 1026937269984608340)) (node (lf 8043618171440365453450) (lf 16174915729) (lf 1035933476472012864) (lf 8191029983444245594120)) (node (lf 11812503688) (lf 1794139) (lf 8855337961075482624028) (lf 87970996813846)) (node (lf 1548461) (lf 1108012517094375590) (lf 1026926274868330560) (lf 14899019870))) (node (node (lf 1695903) (lf 119310502125765) (lf 8121024600) (lf 1035951066443415638)) (node (lf 4228112411) (lf 14295916739) (lf 1080980468130512980) (lf 882780300735184904)) (node (lf 7449468967) (lf 123710025195679) (lf 9150449846254446313516) (lf 7969885235038023893014)) (node (lf 9371810785588751483038) (lf 16040878251) (lf 8486421118188385828936) (lf 9371810785588751483038))))) (node (node (node (node (lf 1106053) (lf 4362584096) (lf 129757540335786) (lf 8265096218100487585864)) (node (lf 1187981) (lf 972888033719779464) (lf 2089087) (lf 1117018059967332438)) (node (lf 10671579287) (lf 46734814781461) (lf 126452897726550) (lf 972852293282758664)) (node (lf 12819226795) (lf 1144037465621479630) (lf 9150503889449974857772) (lf 6125039693076896153626))) (node (node (lf 10000343173) (lf 13624729795) (lf 16175194319) (lf 8412724213885960978504)) (node (lf 10537312403) (lf 15906480325) (lf 3293455) (lf 8855473106447699329120)) (node (lf 1008911880453062800) (lf 5973401685) (lf 1080989264223535204) (lf 738667311682322444)) (node (lf 1343636) (lf 6913040483) (lf 8043681238323460374586) (lf 122056528871456))) (node (node (lf 9740205138888510980100) (lf 125907840311429) (lf 974947) (lf 9150593979034708475980)) (node (lf 5972959241) (lf 16040845519) (lf 1080949681804935196) (lf 5903624711100845686792)) (node (lf 11745419427) (lf 8120901705) (lf 7379562406379015110684) (lf 7969714097152671875092)) (node (lf 105015911211163) (lf 129757741858980) (lf 7527172407557188288576) (lf 882796793409601574))) (node (node (lf 1187975) (lf 1646665) (lf 7986798679) (lf 9150593983432754987092)) (node (lf 15944730714125) (lf 1080987069697327304) (lf 954873081494143048) (lf 91268592222216)) (node (lf 6862972516324592599178) (lf 122610245066907) (lf 1116978477548617756) (lf 93468555034646)) (node (lf 11732417495893935505438) (lf 66528037642343) (lf 9371954901322555981888) (lf 909834883848290372)))) (node (node (node (lf 1597573) (lf 106115691323553) (lf 1941709) (lf 9150539933640156676168)) (node (lf 11879587985) (lf 99739700883462732043010058) (lf 69826371108926) (lf 1144040757645852758)) (node (lf 14966579351) (lf 48384216432660) (lf 1035947770123173978) (lf 7010429357724455305228)) (node (lf 62126769446957) (lf 1144037465621381278) (lf 1116987273641639980) (lf 8191075029336124031002))) (node (node (lf 11074117765) (lf 15235375299) (lf 140203907735727) (lf 8486529204579442917448)) (node (lf 14295408773) (lf 6375989323) (lf 3244351) (lf 9372026976508780085344)) (node (lf 15235080355) (lf 66526426882121) (lf 1080990363466727526) (lf 6124994653782087483412)) (node (lf 16577454231) (lf 15369789603) (lf 8855337977568157040698) (lf 7305793446681575456800))) (node (node (lf 1155211) (lf 8412670170696942895236) (lf 679987) (lf 8855473095452583051340)) (node (lf 120407060603027) (lf 15101190345) (lf 102263910219834) (lf 7453151213295266594824)) (node (lf 11879637157) (lf 136904298930377) (lf 7527172387765978988572) (lf 7305793440084505690132)) (node (lf 103366643761306) (lf 61029942616103) (lf 8265042170506912530496) (lf 118759067680816))) (node (node (lf 1302667) (lf 57730333745223) (lf 17114783975) (lf 9372062998708729348180)) (node (lf 88521223397525) (lf 1080987069697294480) (lf 1080973871060746312) (lf 118756383326216)) (node (lf 26941055082509) (lf 120410617757850) (lf 9371954881531346681884) (lf 122055857782806)) (node (lf 12953575599) (lf 62129454227529) (lf 9150666030031676768320) (lf 8191327255104513048646)))) (node (node (node (lf 1597575) (lf 106115624206496) (lf 16175177901) (lf 1035937872303800392)) (node (lf 10403094675) (lf 13893198019) (lf 140204243271902) (lf 9150593986731289870426)) (node (lf 6509830173) (lf 118761551708308) (lf 1026943869671735392) (lf 7010456379322219577356)) (node (lf 16174686381) (lf 53332622901280) (lf 9150620983040286703660) (lf 882790196339834906))) (node (node (lf 1105927) (lf 55530505183301) (lf 140203773452495) (lf 8855473093253559795784)) (node (lf 2214780949) (lf 1695943) (lf 3195211) (lf 9371981942711529554020)) (node (lf 1351843) (lf 66526963769429) (lf 1144040758250029158) (lf 675621314945531924)) (node (lf 16510337174) (lf 1859747) (lf 9150539925943575281722) (lf 891800694129475616))) (node (node (lf 42334217805837) (lf 98531217785703672605851654) (lf 1859795) (lf 9372062994310682837068)) (node (lf 6862900449933387776138) (lf 13758963857) (lf 1116994971498381370) (lf 82472499068936)) (node (lf 11812520100) (lf 136354006204616) (lf 8265042150715703230492) (lf 909808495569223700)) (node (lf 12685107357) (lf 1108016365720846534) (lf 9150485886046581620800) (lf 13288407110))) (node (node (lf 1433735) (lf 48933166948361) (lf 66528373178456) (lf 1117012562409111638)) (node (lf 846763051944411276) (lf 6107603027) (lf 1008922873824018516) (lf 7305793433487435923464)) (node (lf 103915460059301) (lf 69825498701911) (lf 9150666010240467468316) (lf 8191237156723686408214)) (node (lf 17114325179) (lf 16040960203) (lf 8043699260418551283784) (lf 17114325179)))) (node (node (node (lf 1335443) (lf 13356277955) (lf 69826572574823) (lf 8412697192288196706376)) (node (lf 14161240211) (lf 1679437) (lf 1148553160883421374) (lf 9150666044325327929434)) (node (lf 864779649745649808) (lf 1777753) (lf 1117015862219309152) (lf 87970325725196)) (node (lf 8855301943827497320592) (lf 15101321377) (lf 9150449853951027707962) (lf 792721502327144480))) (node (node (lf 1122439) (lf 117111747289283) (lf 7584202800) (lf 9372026963314640552008)) (node (lf 5972959255) (lf 14966972619) (lf 3187075) (lf 9372063008604333998182)) (node (lf 1876133) (lf 8120901717) (lf 1144050653854679160) (lf 6125039689778361270292)) (node (lf 34638576050203) (lf 57181383442500) (lf 9150611983537613340730) (lf 765702103586127908))) (node (node (lf 7527046286980976582794) (lf 8486430125394151096454) (lf 8121147495) (lf 1035944469373567060)) (node (lf 8043618172539877081226) (lf 16175079625) (lf 1035933476740448320) (lf 87970057289736)) (node (lf 1400875) (lf 52232909840411) (lf 9150485866255372320796) (lf 7305631311597431685142)) (node (lf 1548445) (lf 1108016365720617126) (lf 1080969471202082880) (lf 15972810856))) (node (node (lf 1695919) (lf 14564270277) (lf 16712122584) (lf 1080987063388209238)) (node (lf 10805829787) (lf 14295916691) (lf 1117009264881107028) (lf 7969885227341442498568)) (node (lf 11879702699) (lf 140202833862863) (lf 7822320301741961707564) (lf 8191246163922941165590)) (node (lf 1581121) (lf 16040681643) (lf 8855355999663247949896) (lf 1581121))))))
set_option maxRecDepth 524288 in
private def p14626 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d1246cc45d0911235e14a840086530d041948508919f099c467438985f60e22467c81706b1230e133881706a1104e00b8007082a104c126403986260d6a002c46f11850006002800100711b76020803f119d13ae2758505068613a2275c32d066213aa18dc045008200fc38286dd06361c0246ac463083e1222469c6ef017e1b5a467c8cb119e1b2c020803f11a302dc36b48cf8082232c01f86de919b004c00381df0161232e46580bd01861cc2465c74101721d72464c0bd0f4d231e03a8067024a076c09048c580f2019c177841505d10786221815a80b3078402c472f808a010c02080bd01861cbc39983d10e6d230e022804308560f7a460c1d3090922fe0ef84848f470114020803f0ed61bb405e87a28753010c02081b88287011402183a907b9000e0018142917b07540e548bb820e02d245cc2c504bd22de1d88408916b088414e48b388e212621b3c36701bd19d611784588b77117c230845b0d1616ec33a837b116916ee22f84610d16112c22488b303c607dc2dd88b706e212541d881c106c2057c1448408916f116c45ac431092d22ce230845b08be1a2c458c431093112fe02084be81db015c07648af88d211fa456c42b115711bc24b48a988be11da148c291050d229e23881f309350c1e22e847681e7113418383c280bb120c07a80f3005a0172452c2950555228e1d383be8503002c140482980aa014c414439986e20e6240ec46f103922860ec81a2913f0154028836c913301540298823009e0074004840f11311c5e2058716913b104c242489b880e1024205843891330aac169824e912f0d2418a489383b6013c0288892912b0154028837b06d9224e08e80f491230cdc429482d86721cea390c05500a21c823c5c2f5064e0c2a3a1c04f00a203d2390c2fb06dd1c5e02a805310591c3e38b870f0e86039c39047178e2e1e2a39dc2f706151c5e39d80e90e2d1c3e07180e50e1d223e0988458911b024c176410382060202047c08f020a02020bac2c504c504ae0bf81750256059a014c0290091222e1f883ed0c6d18c61f383eb07c618c2444c2f706c5221e0c78204910b00d40124883876611cc22c4253857a094a440c1df03490a8e02b82a280b3016407c487f8302086243ec3a7078121ee17a8321061521e609c81a290ef025c06b487585f60c52439c40b0909094e113825e84930924007825290e30774242486f85f60c5a436c2fb063121ae0cd844490d30cdc23d4867848a0f22432c3ed08f1218e0eb80d1039521860ef811d0429217e22e885d868a11ea42dc0d106d5216622e847a90af066c10c4855830e07f2429c30b089211ea428c11b0735129622383be885f0bec1b4442d885e10b4252484f88c211ea426c29506d1212e0f1820690930764242484788b611ea252c2e5010100e612b84a5007121161d884009087041c04d80d69083025c07f80ef01ad208e2068822907f035c06d809f06d120f608680b489570edc255483b85720e3a115c471092d08a6115822908b1084615382109073077c0d142118422121241bc42d092d20d61cf81249067103c20348318866125a417c40b105b1094202482b8886067a258c415090906060c081110961201e088880690530ec42034825884e0202260c2c70981201e0c5880685870b0c13148238756101a404c3b107b9201620584068983125425ec18b087112ee053813700490a4615b81e6844b103c2424223810e016a0a2c22504461162031c095016900f60a2882504ad00ee01d8062800700f40014047855e208a01cc039008d095e01e8256809b01341484259807a09620a2c03b02890a3e026828e897312e425d42f180a60bc20bbc05302ed0a7602a829c80c3013c030405d809e01720b3c05302cd04b6029812c84bf011412f4049807e012202dc04f00b5017e027805e816b010405a40d980a2036206bc05101ad037602880dc84c301141304263808a098a257c227101112ae1da802484cb0e7c40241e7808a09920a0c80f071d03f60bd803b01fa079c0a084ab097a12ba140c02104a100ae0158280828700ec0a144b181260ae4040419383260202252c4b1094912de26084b680c7018c0a141e7837e079a413c10d03692086020810f016912b60c081fc89530bdc19f830a8947053c0da44a190421642001c4a9095a128425184a5096a000c0234825895a12e425a4823843a0c7412c44bf8102006405a40038006095a258c4bf0961036e02880da894f11942454063895a018c25184a6828304a40a0482186f2163a40fc4630915037e02880de903b10ac24c481b84820c52097c12f08b1120623484809033032c075481788da120240ac119040d204e23484989023024410c42f1830e059a173c2e700da0bc2327c2f50611192e0058021049505de095817702cd0f2e11383ca8c93192432583e107da1942325c65507c6193a324c64d0c960f9c324480f80da01f4090425d808a0972406c1d30345202e03980790049202602282bd04b9201e1638080860b02641824805857204141c44127812a02c2091c12700d2048a401c08f033d20060c184388797015415e829c871704fc1e54387871601f41c34281807e0234140804885c30784242412d825a059a167c2cf05c202023ffc4610ffb0ccc23d47fb85fa0bfc0124441831e11023fcc37305f20d823fbc18f02e1) (q (ReplayFast.packedGroup 6 0x157219ac335066e18ca1e3c03709850e26234849a86cf0cd419b83210c350d6e09e84ba86a302540d2412987c6037a05fc0bf02510ca61f1888a8203040405a431b813622ea0c2c3e110f9027e085809e808f061c023412d830a04b2000c3d300010bbe232848885d307cc45942a983c622ca043c3ab081a0f1a02fc1d30395000e043805e80030004001429f88ce118423286be851f0fbc1f483f30d6909e631d82370ca509de335823b0ca109d61f083ef07da18e2139c6330c6218ba04fc09f06cd09c6013812684db0bec1b54259821621da117c33708ed087611581fc838b103c1da8293080104be02a8041036204bc22c822f004905de193832d0666199a06fc45f08f1013617b8308808f07140bb4037806e00fc0268047017202ec3774047809a011c020803f0dae09c43b6404d806e028c36e82670099011e06f8037008e02e4022804104e9037e133804d01bd050e0c7820a809b01341d0874e81bf00dc06f80a30ebe011a06fc047018600da023c045007e00dc02086d9008e099c46d803f008a037c1d086fe81bf00fc022804101761b62023c0b70dc100e622b8318806f00e401b8045007e0c6c3764039808e09e401c827701be0e8420940df81be011c13c8039008a050c3a787b68287011c13c803906a1037e0238279007209dc133804500821e043c6804d87422312023c045006e00e4020877504ce011c46280bd0e9e1eba023c045006e00e413b80410eea0e8405e87ae807309dc02383a104e609b401b87d50071011e139826d006e099c0208047017a1de2023c8c50e9e1eca01cc0410ef100de13b803904ce01e40338041002e001c177803704960c4c02682730e6e011c174404d807e099c00b800704960c4c126804300821b0c36486d5063a0f442838473028500de13b826706b600e4177827701be096401b8273008f0e8405e8748806f0a7c1588043007e00dc36486d5054a0f443678047043a013212cc03f0082096206fc03f05de00e402080df063a096636182730e6d037e01c82ef04ce037c13980df053e0ac41ef82a50eae087402684eb04b1013625984b70099037e01f829f056201d40218041006e004c36186c907be0a9415486cf043a1b541e88047096612dc147835d06be1b1406f80d90e9e03e2177c27704ce0ca41ad8045007e0e8402086cd05de1cca06fc0750026037c0eb80d8865309dc133835b07be01140208733007e1b3424288c705df02f43a2427b82320e6a13ac77d04f61e02137c26f04ea1bda13bc0450e46011401f86ed0dde09bc379412982521f8c13d87e4825309dc1c440bf84da09cc13887e8807704a401d403980720bbc05f832904e213dc13980410f7202f43c244f7873e1f62194c03905de02fc194804500820e7c27b877d017a1ed227bc0bf04f600e41778329073e104e02283510f6d0f7e03c8067054e104c17543518082011405e8780865301143f7827b0fe502fe01c82ef0652010401f839f0dae1bbc05f86de84d31c0c13486fc84d71bfc37c826b0e0d0ca6022803f0e0a1c04137870885df00e41778267008a00fc00b800706520e74380870904d60d4437d435b86262244189835a865300e4194826d04f201141ce87f2865300e419482ee86b7005c003824f0832092a1a8c313049e092c20c88908653099c00b8013000e0ca4189824f049602c420c88be865301041ce83a10eee02f43d84039919e00e218dc6f304d61baa01cc32900720c6c13983510fea146218dc039102e147401f831b0a320fac1ef87068637099c03c807500ce14141ad831a86a3095428243298072205c28e8045007e0ca41a884f70676230c37f87e3071309e43f84351919e0ca403c8075008a0f7c3f7838906290ca601c88170a3a099c19484f706760d4413388170a3a01143f8852907d61462194c03905de205c28e8329008a0c4c122851507e21fc41efc039102e0f7c28e432984ce01e403382e885df0ca401c82ee87bf0cbc28242ef807e0114366875304ce01e403a80670eaa09ec3a8839d102e147417783eb09f61462194c03904ce01e4033832904e609c43ac875b073a0bbc46283df0a3213ae3978484865300fc36982670652205c27583590da10ca601f80410d860e7c36380bf073a1b4201cc393102e0ca440b803904ce00fc1ac86ee91bf04d446ec043007e0562448c013000e22fc05847f584ce01e403382710fea0f7c17747d5817a1eca294c07900ea019c02287ef06b713ec177403986b6099c02285290faa09ec13c88910072236c3da4039902e011401c87af11b723143a7489184f2099c40b80450082224401c80bd0ee9224613d8045008202f43be47d584ce011446280410f021d3c3c6c0bd0f6d14a6133881704da09cc138852906b21fa2294c27104e60d6c13388170072231429487b90e9f231c242452984e2205c133835b04e6010413680bd0f0a00e43bc435b84ce01e4033835b04e609c43ad82ef118a0f7c40b84850a521cbe39788c70e9114a623e853287bf01e403a84fa86b7099c40b807900ea019c02287530eaa0bbc174827b04f21d443a7835b07be13ee002838e86b7099c1f283eb0a5209141ad43df8a660fc42908245112213ea1edc3df08a60f6a391c72304f609c43eb47238faa09cc3ed47198e321e3407387228e3303a407187188ebf0114020875f0172) (ReplayFast.packedGroup 6 0x205c36188090a6a139446381d90a560f8429e86fb03c607cc2a0886b083a207a361c80911d201c4037805500a607fc40b85350d8607f4411852b07c220bc29e46c3902e1b0c41188090a6a14ac1f083e50a7a0b7c27946c383fe205c28f88e909ae01cc03780650032049408d850b016a06dc2388541071e1b0a38ec05500a622da38cc7a1017a1da2101c1150405039e073871c8e231c64388480988e62022475c4bf0371226e039807100aa014c44d4809829a20220e6c05300a207440e648e980a601440e981ce87af11bc1d883d68073091401c87b081af0dbc06b83689047014c02a882291cf062c20148e5811200a2469c11d07451e2600e81e68cb70d1432d476d83f602d23a2c14d07b310c41d883d88e7f06d40dc810d112202d21ecc46f07b109661b7825906d11cf620e843a87af10c41eb4061805a0182163c43105d1023e163808e8b6b042c2da471584a20d24126416382c60722368c3b10da103a6074876d0e291ce604b809906d51c4e211884481d303a438a40e381d2038c389468d8d1a0c9c33542b788aa06d2000c2b30001098e15b82628e3f02441d147118e721c42385c71f0e151ce63a280e50e791c7e39c80e50e7d1c5638f80e30e291db60738788818f234c06380bd0ed9223e00e824c8bcf223c0b341c78212071c41f456f911e0bc22b5c00b0ad5035e08580d68ad7008412645498ad6046c2a442bd857a089c0f3454d8ade179c08b854c8adf046c08a856e914b103445248e3852a0dba470c37b06d521ae205886a91b702b444048d1857e0a723c6c5890f19233e18f84ea91970ec41ec48c98ff60c52213c4270805231e0ec88c5827e068a3ebc29b06d100d601a8336879f0f4c1e787d68263059c0988400914b0eac201476f884a111237cc42508051bc60f186f889c7205c271451d8ede232437845058a3a141213fc27f0631147640b851d0666118440b847b0a3921e623983a890cf011402183da8da3102c368483d83b2215a3d8c41910cd1d8620788a48e9b074c0d24101812a0402325c0330c9602c21d9c3db07b20ecc12e4735804e01220eec1dd10f11c2617b86ef814a0c2a047c183011d02e63a686ef01721db2371c04f00aa0aaa34bc05100aa0dba135c0bf04d51a3e22981b688c70e441d1429f88ba118a088c11103f903e614f868e81eb077c07c80f5014e1a5a36dc8cb0dbe234436546d18846100a34bc05100490cde02a83368b6b04440e542c588aa0b12067c0cf0f610d061c7836c82ff05fc0c18402867705fc0b343378442009215ac2b50539030e06185a9067616d2061c337068102de05b87470da202f439a40b7816e1b6c0618760816f02dc05c86e2845b08b414e4677837220f40da43778e1219dc1bb869680db01a40364463853e118a461c1e5040d22ee0f285b28e9f0d143a743418682168a454c5db03ca16da448c1b91117027422c484180d601a40fe47f5880e10a40b347f3814e00923d9c04300ee1eca3eac44906111f463e887cf8f9e08043d2424b8066051412547b7813211623dac1e507d11ece020807503fa06ca3d8c30306d51a3e22f868e8f5b001c00b803f008a0944143433d8f5a0cf4193861a8f5f19b419386908b130cfc19985888cb3196419d83250c21196632c832f0c091eb633183310c1d1e362c583270b1d118e231868c843f087c130478582b600a40ab46bd87ca1af23c0c3dd034517de22e84610d2511ae11d85f6869f11ac1a7406d80da0e422fbc2390c0110b611d82390bed0b6e216849685970b6c165808088ff0ccc33d446588ca11fa1eec137027a009212dc473029a0ecc12d83dc8efb10ac456818108891de60fb881c8eef08ec11c85fe8bf308ec11c85f88eeb078c363432186421b4a1c4c37307111d7e0f1888687130cb41cb42d787120e5a164c2c905ad0e261b8884b07111d4e3a9836e8eb70c8c1ca475986e2078c1c4435386a622ba21ec18f08791d5e0a882868df30dc424d44f186e222b21b3c03709d2213c278432386460d9c1a281770cc50c8e3ab86f906451d5e32d8667065e181a191c62d06461a023aac0b503651d4e15f838e8ea30cb42c7474380ca01bc09287428e9f0ccc1a3861281ef014402780f68e930ff422c42ef86ee0bba162c3dd07b20b1412e473783ee072a399c1f7039110fe0c7843e8e5f0c7c23e472388c211e2384c37906ea1a02383c3e308ed1b263648097039d1c1622e84610cf1082e08c820a8e070bec18a886f044200cc1264701863e0c5225cc46d08b112d617b82f50ced114625c84b487770eec22846d9829a1b62364c6c9039d1bfe14482a08dfb115424d46fb8336084a37cc3250676184a23fc1e30919064e0ce8192869f0d3c23f402f805e018233ac22d0ce91bde11d82a08dc307440f481ca8db311cc0da417380ae05ca36ac3e31151035618180d506d5141e28386a48da70bd4367c23b06111b361bb83968d93072408480d88d8f11941bc848c8d8b045c1cd46c386ee07943d6465390820e8a31dc03709e114a608481fc8a33044c1cd4515867e11ea16bc2d70101141e1908686893b07dc24e42a9883a0aa2083c337067618aa04dc1b7020e026c06c44fb86e60e5a27bc33709d70fb423e44c3874e0f841df44bb83aa121225bc32b109d12ce0f285be88270c9442743e9883e207a1efc55f07da))) (q (ReplayFast.packedGroup 6 0xfc06387a30692141408d875d078e142418e851d03660ea4249838e878f010401f80c7063e211c1d441e1902e04ec08983db11b60f1c08a81e087b7010401f8357018d07860218041109606ca089c041008606cc0f18113040e04ea0cbc471075104ee0cb84e110f2137403b8067008600fc46e815b026a067c09d818509b1065e0cb84dd008601140f083da879f105c43841978d7e138c021803f079e0f8c0ac815b09b204d40c681970d96132a1e7c6bf008a010c1e746cb82e2057c45246c383c606ca35fc04303c300fc0f046bd83a612c21adc021002622041ad81a286cb0be427442bf86ca0afc11642b180de23a40fe40e58f3e1cac0728792855f1fec18c42ad855a1dec157877e855b0ac415687828d671164181c30306020092081c49b02060e8a33cc5d50aba0464315408386060282000c08300010f3e3ef83cf0f8919ce2cc859b07d2165a338c3b50536102232dc33309d5190e35f86c107c21aea14cc07305320db41b7880708ae1022196c74f065a18b2047c8a703e6023a320c74f0c360d0c3404539886222aa298c3390e1114b6218884480130024447452784e61f6a291c71f023e0e8a28fc5470236155a268c3770d4107561d884d082070244081416383aa058a082c10510690b1622b82c4800b001440e41838126060a28dc40b0df10a7e243829e81f311d407c4285850a091206cc0ef01b1145e206838a8967102c389445d88161fd2162c30105890016002877c81f3117407c433d89660cf2106c20d090900f60be803c8a2311540dc450d864a193a285c44f038513f61c18836828304140a044f983b621fc430409b88e21cdc0fb809a89d3032c1b144df85ea1bba081c2bb0205136e05280ec89ab1c7c17544d38e321ba2159c7ab0ee602f437a403d85660f4c01e449d870a0db41b4810908aa127a219c081070610cc1b6849d107d134621888450812104409644c788e206d43b681b8898b0d5416f8356805b0a5412c8303016200cc0168760897f101c2008189087112ce1a38333067e180a253c79d0eca02f4373448f883e123a0bbc1f302ed0e6620e8399093d128e255880487df0fbc1f6864089331ddc30682370c85124619984e8886f21cc260437f88de0dfc21b8496811f0854109808f09310976114825c803f003400f80b089171f5423d42e9884a0ba207fc46f0935036604b80ff01b10ee61148260851f0ddc358427384e60a3c1dc83f107d61aca1dcc28f07721ae221fc40f11ad0ee61dc828f0d790716011816703120712214c295105d0ca62148824840307644508031034905a60b484610ce105a6230870502d2116c22f8673092e0e040a681b9016a0ec4448416988c211740b4867882f31f4c3e581bf0f2905de0ec88a10946084a0b5c38103f6126a0b4c46108be10c433940bb82ee02ec19f865a818b05ac395872702d21ca2060c483042502ee0bb868102ee0ce433140b9817202ec39880c50dad02ee06080bb0d9500ee0bc803a818f031c100427f864a1b4a13ac27f062d05be14a883282db114c0da41038316040a0b5c16b0f9205b43e0416b82de05ac3df4183830620aa139c273065209d431e42c188720b04203442389221d2212bc49708a610020cec3d304ad012e0a288848077012c01d408d833a02340ae441b88e207dc20cc42509310e360d181a5006202c21aec4b30bd108063d286df01821d72074c70f040203a43a04201840203a43a5427784ee1ad21a7c10901410d0621188ca848b023439a40f780aa014c40240119046004200dc41901ed004600d807300e201bc032801108e6053447540118022091429383e70a4509161a780108037006c41188e900220154029882f08161b442028245083a117441e848b00220d041f184d103ca136a1a0c4d303ca137a122c0110a720f8c29640f7848a1b8a07ac349062d006e037806501ea047c0ef835d113a006c037806501ea047c0ef812501ee02b41ae80a300220d041f8838d05be139a1c6c0f500de019408f81df01ee028c008833f10a50d7600d80f500de019408f81df01ee028c056801110460d041f68511095213f21a0c50d095213e207ac849081607640d2806f00ca03d409080ad118e028c00d801106820fb4288851b105a13f21a7c3e307da14c21a0c50d0a2e20b427c40f583b2069405188e91092231c07a42c7829e1d5207ac11d0036044c205801101ea0fb428684d11032131207ac4d50a22206426340f183b2069200dc89f073e014402a836f08aa01bc00c80b500ca049400d8340802301bc02a801900a20b1c40b834f0a260d74008834106de02d422a801b83e606da008c51f0e42140419c806f00220194027801d0032002400d84e5024a046c07880f5016103c6027805101e21d1c05284c886bb1c841aa434f902e0d3c26482c70a3e077c0d280a3015a20b4280434f86ba205c163851f00e601bc032805101c2045c090834f0a820e341ba878f019623a426b434f902e208c38b852b0a7a0f8429a84310e390d06039806f00aa01441a042c78d8601cc00e82c704ba0d3c0f342c7858e1b0c039801d05be0972163c7690d8601cc038806f00ca0b1c0f1871d07aa12fc0d942c788361da416387690a821c7420e84a70a15106e21f876885c3106c170443f89ca14f4414871d0822107421f84cc8ed31b0c03987888d87) (q (ReplayFast.packedGroup 6 0xc8c0e3861f0c4a173430e82570aa9071e10d81c70c4d0a2e00180ef082a22fa133c3350c4d095e08c839706e21b5445686208437105445f821b0bae157c116c27b0c59086e20a88bf0436151c065888904570dc445686d50ba5086e17b8415117e1b5410d84e904f60dc445686288437155c2ad84f10729071e2ac80cb038e2222108c4250455005e00180ef082a16ac2d8859d041a030c00b85a8841b000c16c80ee83ff0cfc37741d5882a005e45f854502320e5c1b886d5002d071e1b9861481df205c077416f89e605ba0e0c3250c3105de238817681df03bc0cbc60d0c12183c1f6847908c2180a0cac633032e03ee4278614802b00542d540ef800603bc07d86230c4a0fb40ca84f702d1065632c847681f703ec0bdc74504e503f62ea83ed0bad03ee00180ef002a103c07e817b0c7210c407d417b82f606540df810708f906fe19184ea832b000444c88b303f205f60fd82ca82f710c4209861681fb103c00a81290c7a1cf407dc47105ee125c45f837109d2157a00ac5af0b62005427540ef8c3e03bc317840f0a5a0a2417b80fb06c103be319863101dd027e0c3813101fa15ba001c817000500f6417803d0a35000e001809f0be505be0ec808e813f05f40ca86008007000c30f816f0c09000e0bd809f000606fc30781290c1622b4259881d0da20dc414481e302be0d8422781c0837f05ec11d80030dfe00042058425006e1c5c12b84010302114c20c417b82f6000a0cbc33f0c6505ee21284ed018f00dc00084711166060424b409f8b5616c42d385a304760054026408f800211c404740038902000c04f80c682df189413f8610813f10c41d8846f092e027c22c40fb86e214e2063c273018e18042f985fd08be05ea063c27302de09cc06380fb0476071a07dc23b0986188431c82f701f60c22001c481000605f61eb83d907960752001c273032e09cc001816e81fb115411682bf1061000e001827305e603f411d81c709860c2431c80fb864a185a001c81700060f2c07d86010bfe17cc2fd83ed02f6117c1eb85fc82f705ec23b40fb80060f2c1eb800304e605bc14486f701f9000e2408003037e09cc0cb81bf049203ec0be41bf876210c420440fb84e603f40b7823b0f9a03ec3cb819d037e1f8424a8409074a0efa0cec23b0b6214342d241978c02037c2fe40c784e618cc06f862e8007031c00184690e92204a001c0c7032e000c30085f3032b17ec2fe845f0e0e05ee19285f48007031c0ee819702fa065c139824902f603f407081950b4615fc065805700061c6a0cac23b0f2e032c0ca419788de22c20bdc24904e603f40b7812d090e08ec3f087e701f61f1c145828d02f6071c0cb848507f21fb416187e507a606742288420838f228c31b41978986077c2ad4195914616b207ec0fd0c1105f630f86050c46188421684c282df183c06f860a827708ec26140fd84e618cc31780ef88be03ba063c187018e104423885e681f71fac3f3835f0f2d03be30a8633064a11da063c18710e2108c0984085881e0a540b784050762130203cc29502de071c1b640778c1e11ac319407580020c0c3eb802480cf0dec22b845306d20fec021405b800212aa022c00106f62254081804386f6125a020c0010f0100fe000813707ba0ed4359403d876a234201dc32d0c8100de205876e802f22b42d640158b4a0c942d14013800202ac3f94007911602d2000c817006e004c00081db042a00540038067002e00ec128801305660a9c106403785660004033803b0026016c08e80368077010c01f8074806f0d54108401580b601140218041007e237c00a8287006e1dac3b2877107a200f4433804500821dac02187650ee20f4401f86d700ce00040098355023a21241ce875d07f20fdc28e82ad010a1d9c07d803a807b0acc0638532806f011402d803f0566004c133819b00f201dc02180370dd61bb4373821b007a065c43c84390de900de46f8015017a0acc0098043008206cc0cb887903c6083c01b80c70f510056009800103b60acc0ca81ff00ee010c020803f002a06a440687630f761b940b380bd0f7a1e6c10780ef0f8603f43c840678026000405680f080b70d9c09d863a8003004c159819b00f201dc0218041036622840cb887903c610e401b80c700021f7a01bc2b30026066c29d853f07d214ca000c013008601040d982b31142083c43c80c7000e019c1598013032a016c01f817d006e1e8c39680010de505f60218041007e129a000c17d000108460098045007e0a1c10887ac818f04fc009819b071e0c74063838f87c60fb4297431d8026066c09f85248567010c01f815a83c3103c424413b868e1242092c13f010d044e193864e818f0f9c29040b987760c2203ac13f02b1004e020803f00ea044c063831f0172004c0cb88590a05004e020804303660494089803f0082004c28e849307510496089803f0082004c28e80b900ea1b7446680c7063e1e8c02184a7024a134c42c88790a6e0f4c21b82b2824b010c02086c28027010401f8113018e01d440b835503c20b7c0cb83710172004c03a800702261b7405880a30f460104021803f094e01e40d9851110f21ecc25e885b09520acc1e9850e8173205c03a84ff02261b74051878b0a1101d60f0807500ce010401f813b024a047c1a480ad017104ee0f08817027601e403a80430082) (ReplayFast.packedGroup 6 0xf3c00b80c383a621ca04fc115040e078c3ff8129103a185a00bc00308e2005a01ec3590f49005e212840b002e0b6420c8497002b027c01e4005800a03fa001c817000618f43ff8618800700540b78002802b000c05c83ed08f2111c1e081351141000e00a88af01fa00544578015000a030c07780030c7a18ac1a2820c81df03bc09183df0a3e071c3dc40c381f6000e002800303a6121405c80ff03b6104406140ff8abe1ffc2a94003802a22bc00180fd8ba2175c07e87230b95000e00a88af000a005400180ff0c7a18b42af820b031e07742c240ff81fe0054002800302c603241f6847908b611843098119102a078c1cc843a82c7155c25b855281ff0054002800301df18cc313834502c5000e002800301de03fc27785af0c7a16ec2ae8619039a188a07fc00301de00140ff822f072603fc2d884f30c36189417c84e906e211c4081c103092d03fe1f6812908f21124225846102d2169430b80cb09d2070c1b881e301fd07fe00180ef000a16ac27685590c66185430f8461039b0be4274847906e209cc455846f0205071e2af83450aad05ee31983450c4d058e2ac827b0c4d03ee0e6863c81df0bec43788e106f6194a061c3ed08f211841028580802b0014001831f002a17442a380c306961b142e740c38baa233c2eb40158006005407d834b000a0c7c061817b01de045410381e30286058c2c140c3800603ec1a58005018503ee12b80fb063e071c0ff820d8c5618f440a847d03c61b6413941ff89d608b20e3c31f038e095c07d8015063e13ac0edc1150286161420884ba81f700142ac80fb00060d2c3138115063e07fa07dc633063e03ea00ac481002905ee33c81ff0c5503be08c82d681870c7c2ab851f05ad005618f821b0186001418f80ef002a05ec3168119072e205423886f082f7030c077872f07da0322061c31f018608340bd81da838f071c31e4257800a0c7c061822f8abe157432d8552840b063c21e82a90409086e2e8820d8baa13ac2eb41db800a076c106847108fa186c2af8115040e078c24d837106f60d94312420d8b5e13ac2d840e5831e03920edc47d0c65023e0ed808e83db18cc199861483a302b43a641cd8b761ff430c40c98c5612dc30c408b82b2055c0458048817318cc3ff8614800b236c001c003000a07b40e681d1011d00562af84eb0ab90016064831f115e02e430480150c1e139c094860b081600120ffc3970eb22052064c8170006005405c86090c1e1b543bc860a817302e41a980c88003000415741f780020c0a081c001020507ce000829883af000427c41938002064a0eac001094507060008328809700040254035800200d20dfc001119106f60008336832f0004165419580020b220c0c00107b905f6000818081030004040410780020b3a012c001004903ae00087fa8193032400a86bd0005032606480b906460054001810701d6186a083c2f50d9e03ac30040c981de02e640b8015019217442eb82d9017103ae20986d50ef2185a064c0150006074c2588043032a041c03b855f014a045418680eb05e60bdc06488e10c49041e19f848b08f608ec22481ff0a9d005600a85c9020e15443068115028607742bf410782fa000c0eb8107090905f60cb8015902e0052083c1f70e660fe44094015802a0c8c0de817d002a041c19182f5082607020dec0150646030a0bec17d0c35041e00a8107033b103c45f4107820e06520bec4eb0c310056001801502c3074c112405986f6213200ac19500b217d411d861b0c320fb400a88a30c2d01660ca833d05ea1b3c4278600802b11bc1bf825d07ad000e40b8003002a01640ce8001084a1c5c14a842902fa12740b082dd086506760018059002a0b840bec415084a0a54214843f0262114c0c3841880b30054001805902fa181c30784b70c0505f6273837b02f9030e07d8632817302e42e340598186067419180590612112423d81d4833b18cc13380fa8187030c001417d800211c424d81fb05b502e613f85ca80b301dc11d85f9096e17d2021c1df10e5005e21284710085005640b80150006005c0df819d00b2229c1b8837b0eb618b202cc63d0bae05f4316805906e21d6a02cc60f0c5a0c8c23880590b0a186c05c84670c7210c43af849e817311c4443864f05ea078c24f841d087a02e41de81bd0fed016630d860f05ea21ec051805903831bbc2af40598a3201620bec00106f613cc23880430936062c0be419d833a070423086188383067430681c110d218aa0e0c1c1038f16ec23d419d833a0c8c0e3419d8006067400b41c789d6005a0dfc017000606fc306860f07da071c191847c838f18340ce860e837f005c0e38107837e18f424c8107091506fe0df81d58c0218b4190861a838f005c0e385ff0c7a09fc30c41c78006005c0ce80030c0201dc261863908de011418f86d30c35067623888cf008903be3138633096e1852061c47106ae011200bc1950c11005640b85a30b56000c2d88015002e030c16c85a903e620742d683e308be08ba061c5ab0b4206742d140178b62167400b85a105b216a406181d4802f168c23884fd002e16a407783e30b5a10ac0a683b281df08ec252822e802f10940214003902e05dc00180ef082a005c30285a30c12183c45f8551038e04a430541c7819622b440e837103c6142c1b1401781de000c00b820d0516)))) (q (q (ReplayFast.packedGroup 6 0x4060808214818f2284086813f03b205d40f181f103fe02d413381b9070e054406380bd002a190c0bd8298818f203c063417582ea04040db41eb802a066c0f5864284df1ab433386470d4a04ec354426b8506056a133c75306d5085e0cc87d882d305a42cd4141842e013c0a08074809f013c10b42298cd60ce435441eb87d207862b9866b0e121a6a0b9c65102e615ca0b4c57902d203b432b417b87d205ea0d4c23b0cd9033606681a8835b1a6c39d866a82f71a6c0bd86a8817b1bcc3d480bd0ee106a60f5805e833715dc336869f0a621ab20ccc377051e13441b986948323103c146417b86ea14720bac1b5029e085a0b7c2b905d502fe2af86010c1e02942c2408984d602fc1378266802f22d425f4009902e005c00488db06ad005e004819d0012005c17381d910e5013e06c805e8013066c0ec80090352066404482188013076443988a1009e04fc0b781e1001105be0ec819b009e04dc0bd816f02b6095c01081d902ea012a0bdc0550442095a0b7c191029e04dc09f81d9009e08a40cd80f102ee05ec15780a902560a2c207800900b6102415d8438809f22840cd81d9027a04dc0b7815b01e2013c054805500b6083422c8175835a084a027c15b02ea013c032807305520baa0bac0f101520764106825700b608c422c827b035a0304200416f82de07640cd813700aa095c14b829303320baa0b7c14f026e066c0ec80f102ee05ec05482af025605d4080816f016905d60dc851108a6226c0ba823104ad0abe37081e9055b0c6c0d942a9881e0aaa0bac4af02e90a9e213829c8533097428e425b8d320de4343422b8942166a01dc03b0e9e096a0cdc8a1033607640a988e50431066e0ec88730336057440b822b027e0a62115c3b10455066e450814f027e066c40b817b05330d5c19e852682eb05d4204428d8582100a0c4c18902cd0a2e13f880105820ed4405427f8806101402a805a84f70f540ba420181e2080401e86e084d3008400780b082f7076423981b503e211cc0bd422b83b208aa133c0bf04d10976348869f06f21b020d4c029009202bc0d4425b86860cc4340404183b2083418a8317047e02a4020425781f60692115c0f1071a11cc3db41698d62045c2bc41278d02045c2b34031834606940188126828b0ccc267410590de08ac43640398a9a1ee200dc7b1003605a401c409181220412070c0e10d1900ce0a2803304a1090e19e83570fb508be17f82fd0302069a116c20b112d08ae1208358823b01c4158410d88e605340da81b9021a076408e4229827a00cc0d4421b81760d543ed420d83b20bfc17e80408417090c11e80fb01d603d2104c01508f90816199833f0cc1039e1a2847e81c71c2c07180e70f0d07fe08488770349004e41c813703be004c0d240a580ae029438641db83ee034c1b741c780420a42049c093033d05ae3db80b082d30eb41d780fa80bb06cc3aa831b020201a402e40c7911a2044176409d81f20cf423d4087822a152200ac015027e021c00a408185ba0b340404015802a031c16f809c817311c40b5409d8172000c1f8809d07d605a205cc1db018e005404e82df038e11d40ff83eb017107fe3178683065e21620edc3f107c6031c04e801501f20b7c3fe861683af0ccc19f865c81c30cfc199865e818f00540708011084a031a07fc7ff0cf903860eb80e101fe075c04e86a303b60cac34141db83ae027442c86b683af02741f181d70d560d1407c847a83af0f8c04e885f10b20ccc33e41cd872e1bc410441c78c6a0fac35b4131826210120e1c2fb04b105ee08e81b882df07c410a40c985a2032208ec351016903ee057811c81930b8c040409d802a023e239814d0681005600a83e307da023c3ff868a811f11cc00a83ed011e03241f8814d01f6186404e85150cc102760da81b9021a02d404a809d01e9001e0da81b9021a0ec400340dd812e037207dc333002a0fb4047847b019316ec2fb408f802a0f8c1f6808f0d1612dc353408f802a0fb41f880c9002a0fb404787ff0cfd023e12d814d002a023c239801102de03ec1f68117029a11cc2ef884b036905be00a83ed0376213a047c08f002a0fb40dd8858811f005404783ed0ffe1592047c01507da00440bd808f02dd05ee00a83ed037605ec42785de82f700541f6817b03770d14199867e82f700541f68851109e19fa0b7c6af096e1a4a08cc4ad02b5005600a8118828708a4143411d8152009200ac3e702d21d1423983f30022047400a8615029a050a04fc3a306fa041a00ac11d08e60fcc23a8011029a027c00a80fb02f605bc30f417b858a220a0a1c25b01f50476239811d0ffe158c2ee8689029a045446185b90286163442581bb063622f20b7c37908ca06d208ec11d02320f9c0b4c7ff0d05058e1d18381020d04a60f781f1020d047623981df00220d6c0a6867682331ffc34240ff88be217207ec471007e026a07dc0f101de02540dc409f8022027a077c181114103863ff867a813f228407884730762096c3db8180807b025c0584017823a224c0eb88d2802b000c31a83ef0c7d000e40b8002800315ac0004005884a102c00a84188007000c1748005002e00f431685d7022a000c01d839706e2084201ec03d000a005c001809f0b9e045c1a2822b072d027e001803d013e001201ec00501c2005c09185d102f6045401e40178006) (q (ReplayFast.packedGroup 6 0x11d40048039056a13142028183018a16243ed4039834e20e4058809501320064406801f00ce018401b80170816005400487390072100c229868f0372052c031403988ea13140488371083a060c04680c5038216241be88d90071007600e86e305aa093a056c05b038a0092037c18302b9019e09682f1067605540d940638a5204441b54055832603da01bc01708e2109438b8419092e05f401b40538e2e019a028c005056a050a00bc00700aa082400a8009002e014402988e9028a04740bc4017802e04f409b81350412075c18f801501d60c5c380823303e20f1423a834703d900ae037811d113602d434740178346120c0eb81a7015202bc406805504120c7c004804b1136027c015806302921cfc0998455062a005c03e88550ea9018e05780a90096226c0df81f1032900ae0eb880d034e02bc05480550346120c025889b013e082400488db063e0bec43a80d7015a018c0788233028e052413f8165005606ec07384c301ff0d1407f4055841200240eb88db08e20c7c00a8055026e04f40fc801900ca01bc33b811f016a08160a880bc83f301e407580a9062d018e390886f015a03ea02ac2090012075c46d8471063e00540d381a3015e02a4241807900a601540378405080e018c22b83a5036e0c5426082330a460efc07341d7800e075a0b3c1b50012069c40684ad02cd062e23881f9029606d2068c8e901a2004a0abc17f02ad01ee09b81f700f606020c3c18b030e100a0ebc20908ea075c10280e108be2192022c471063e011405d4167837205561388154829b016c01286750802101c21a8166800f11cc0a68006842311dc183845f0aea170c34e85ed041f045440c409f834e00240e280fb029204cc0b2809302ad00ae17d88970e2a00ac04f880302a904160d380a9015e068c23888db020a03ec0a484c6820b120c11f867504460aaa02cc8db05f6016414a8259020901e6238805b08b21cfc0a480ea807f20e40ef800900f21d0c01f4085805a0a540d381370272115c22988e3109a210c042868e81fb20340e988e901f9070e0fb81c28327115c34b40858ade0212067c31304c608c203cc37b112a033c0098023001e01d2033c211070a0e0c0c94005884a001424b405986f6019c02c80790df903561bd80d500e9064e0c980368237046c08a856c841b094c161842e822f045c2a5404d80fe013434c420b8a9617942f081170d99080611481e082431a543378327024107fe08a854283e308f407d405d8af2166c2f8811500b907be33486990e1215c20a0c1410d7503be12980ef004606220f5c6e303b107a609f81a680530b940144071806a012c03841db834e0c6409b813d01f1012e1db804a837f02bc0df414787fe0b040a3813283b308bc18c41c3852a21340ed883a835b03e418c4195849a15ac0de83b500e1012e02d804b00a609fa068c0d106020a6c1b740f380aa089c009407f861e03cc1844071897e01fc020404b80b60ff41fa8071009506461e2817483130ed4066417b853608c20bbc3c50d7104c609481310cd105d62df86b90bd21aec3da86b48287114c0664141878a21f413c4139881e20cc0c48400826308d411c864c825308dc11c864482431a5433784df0af1045e08b81150bc90436075822c81f3115c44d80ea81e31c0c0e140ef84be22e4129807f02610336205845d08010086010807b8536035a034c07b00d2067a004c1770011030625a830a815b0a6c0e1404f81821662020c16705190026004804105be03c40208009009e2184449812880e719b42bb87090d3d013e02088a103b2002405680cd008207644508817026e02a402780730426078c08680ef0a7a15041f4853481df03e4008847880e71c84039806f029e1d541078462819b2284020800903b20d24056c38d0062006409480ac8183195433684db0aed02b6109814f0365025e07081ac80bb195c33784db0af1013e004820b041a225a020c0f103b2002440b804110ae1bec0f881ef05c60484056835501761f6c00880c88083228402080a700ba07a443180cd058e013a02ec041015a029c40b88a1027a04e409b810d0182004400a80ef00ba0bc404b810181760d54063c387042d017608680a7027204dc02e807b02961d5202ec16700b903060208817015a086a04bc671098201d202ec17508a60a340c8805d029e0302025c3b504fe202c21c4041914201040ec8031071a025c04c804b03e2078c40b80bb06aa043409f826703d61f6a025c10d0402228409c868f02f5010602081e911d202a4450813d026e0abc0a78140808304344508009018e012c120881b0082115422b82fd00e61cfc0f387568097002406380a9021a228409e8137009611542298315047a226c012404b914205d40f880b503720544025806500e60bb2025c137001203bc0258142818f04344508139026e0764004831f069a0c44063819508a604020e2c1c5052620ca080c10103de0bc40c84195821a22840ec800902ea07c40f781ff04ce08540088194842b0e1c0d781990fb906be07c8476818f00241a68311063e02a408688a1027e04e409b81d9018e114c22d821503c607c417881ff035e099c10c80150c860664246421983c609ec10c880f097a102414484770332123435086950ff21ac213dc153041e02f210ac453020304040bdc1b3029e04b40a580c10519) (ReplayFast.packedGroup 6 0x1340d1848303ba002400f82690162019c04a80610d1e210406f804900dd018615380cc809b000402080dd03ba01840518023024a002c0048273028e005e1ab801701d10106011800103ba0494004800b034a069c09b813d102e0104073804d0906044402e8445053e107402e805785be0664244404d801607740d38817004604940178135067a02fc0f78131078a01340724041804607740928009034e205c01781350016028201ac273032209dc43e8174804700040ee8009001600d404c80a300c202a4057802b00b602f422d846d00460b7c0204023801600040ee8099015e02a4004802b00b602f4236845b00c2028c01a8023026e0434020c199070e048c0b480db02361c9408a848d02aa079402b85b2804702a40ee80090346120c081802302ae0102011c0230266059405a843900fa07f43aa4099806a00040d38137027a03e413a4069823205b201ac00101f601a42058035013102f639f8459029203e204cc00103ba01a407d80af001202a4015805b01e20264062408b86ba1aea034c00101f602bc00480a90056016c092808b026e03e422c82e7000211b413981dd01520024122801700d206c41d080bc80d3056c03484ad0ea901ae081804100d605fc3c2408b83ba068c241808b020705240a5804081f7077409281a5034e120c09b813d03b603ec0ca40e98336050c100812f07c21102072c3e50cd5038e0d48654810f09dc32483e1035101e61e1844d074e0c3433540538a0214d427a852b027614f2022c5e90bb217842f283210bb50086462848304960e2a000c4810042000409280530012002c07681dd009e0574238818b008a042c0c7807904de046c0e6407981722254083402180021c8401080a9015e01e2010c12500020bec01081a710da04f413a824c80a3049c08b8255010d00060ee80010146038c00f826900a20494240818b08e20774004800b000a0044076804f012e130c094800301ca0c7c05d813904ca040a072c16701821994107856081c70004051800b001202a405780790902001626484d709ca083c28940018012077400581a7026a04fc0178471000a000424080a1814a013c008818500cb03840f040118d0e07bc1938668800312040d2847100da0774002818b0906069c017813d027e04dc00580090002048c05080650022132427284cd0a7a067c07240a1801207740d38137027e04f401781a50906062c0008471026a002c0ec814d014207e4119856b023e03a42f780e30aed03a6119815301c617a426185ea81c7048c071814f035603a2071c12304fa1c4418f826b01c606341e886a9010e073208fc3c50c9a16541518570800311c400580090172000403284c9099a14f40cf811f00220394272400180020532050c1a50906069c09e813703ba08bc050814c82871a6433481430e75059e2e085b30b6e16fc09d85c482c717843c585da82bb0d5c139800304920cf409887e882ab046c2b3856d071215a208ac58f0b22164c3a884fa800303ac116800081db03b42f7404f8aee045402741538ae60f842b840a58afa152c2ec80a50bb5051e2be854b0bb2178c2cf80cb00ae1c6a0a2c6690d0e0c9c334873b0d31050e283866882730c7c0b140db81b615f2085c5870216165a097c5870217162c09d85948213221c0ff820681db17a42f585d90276176a06dc54b0bb2045c076406d81b60424085849a801707740054017802e01b40b7400b824a002a047c01f054a04e200bc4d500fa148a005c017011e002a095c841036902761178316806f13141434015823a07dc031400b802e005435e8015001604f409b8037002e11d4004809d01f20b5404880a9062e03fe16c8358812300ac0564015802e102c460801480730ab40e54015801604dc01b813d013a005c205801501f606b401ac1a10909005604e8009001604dc01b813d01f200d400a803902b603fc054802b03e2024207fc0f9035a0a0c18b4039802e027401b800b027a04dc2058009025600e4054818304fd00e607c801500720c5a04ec0ff006e11d404e40ff802e005423a80fe822304ac0a9840b030613140e3827e806b005c20588c1001600dc0888015002e04b40a8813d026e04bc43981a1035a09342b58034825f03e416f82750012236c09180f9015200ac0ea812f0179044600b801508ea090c07fc2df043503ce16f835505220a1c0c480f304d103ee126856b037a062207bc1f702f5039e1408251006b00d40c4400b801620340d38037002e002407380af01520b5401580ad01e3052404540e7801620e440681a7006e005c0048015005a028c23a82d5067a084206fc40b056a101206bc8390372209c0b340c58e7e115406681bd062a0a140ac40998816052409680f9019a06f413f8315050a01ba012c1a7015202bc02d8839101a002417d802101f6052409981650131002e0d3800b015202bc00480370056016c00b8015004a008c0a4873f08aa00e418a824d05be06bc06f80fe816b1004468829d00fa08743aa409980c61d540d9810f108609b2012c1a7001602a40578009006e00ac02d8017101a005407c8025019a0884048c31500730c7c0d7400b907220340d38037002e102c004801f04d2019c01c800b004e05640a5806f0806101415a808d88ae018c347884310420daa01cc1a7101a20e400f806704d2018400b840b002a))) (q (ReplayFast.packedGroup 6 0x3400081dd0a2e0eac047400d8002103c0ee8009015202bc015804b012204dc04f400583ba00040028085000a002c0d3813f026a0032002c003034e04dc000840f027a077400b80710032090407c831700120d640358453002600c40a5819701660d3c0db40038002000c0c58471083207ec38b808080070774000800b000a04d409f8003010a0036008801b002a21f403240038002016400280010012002c09f8003003e090410f82730019000e0058005027e04d4238800105a601b400182730772003c1e28233003f005c0d08224802f069424181ea801f16fc2b886b50d321a1c06582550f3100160c580090002002c0d381a30906003c002808504d2028c238830508b20e9400d8093003e048c1aa80bb0182005c3e785da803f004400a83bf04661b8c05c819680371ebc03940178182176c2b0858b031e080a002c00b034e028c0008009020a1c84002400f88e2003c000400d8246000c1ac803b001a01443f840158022054c1f0866b0d360384384400f827e006c28b83ab048e05ac0d3400d86b200ec3dc4001902e003c000800d03a2203409f800b03ba1d34051813503be0024068804301da00543c687af01c2063c0b8815f039206140f186bb0d321b1c3434015818219ac33481850cd9004e0a8812b0091003600081df001600240068015001e077446288810346028c0538135026e00ac0098017102e062405d8355057a0a6c1c3819901821fbc33586690cce198c337887d079a0bba007c00103be21cc092800d0002077c00584711102068c05180ab014e04d4240803f001d0056006800103be002c0048873002a231444081a3002f028c09a8817003d005600081df10e600340058485081a062c05c848102ba014c083400f801e09dc0a2808710f9003e03c8144801b236c000c00d01860002006c00f001a0004406813d027e04d40ee874d03a6002c0048817007a073c0e5815f03c60052007c00103a621cc0078001101a04f4474813703a61d3405480750b6a003441d8001001e203409b813d0e9a02a447481d304ae005c00581dd027e016c09a810d041a09cc07b8233023d0036240800108360004007880d027a04dc47480d5001a00240058001101a04fc02280bb04de046c1cd400f902e003a00bc8e9015203ac02d84b8802b03b433987f7009d003e000880d03ba1d340e98873001e04f409f800b001200f407681cb009e078c084400f801e002c00081dd101a00240e9874d026e028c09e88e9021a048c04d83870332036c08d87a6801f00040e9874d0d92057c40681dd014604fc09a800b00120054439800f04e603b403c81770fee165200ac00b001a0004406813d11d204dc07581dd0e9a074c054805b04ae1b2409f813510e609cc00a880d0e9a074c02f803906360364102401590e609cc0a0815f03c607d4339801504660c5406783ff052e0e443ee87df04ba107c0b94015878a05dc35a86bb04b6123a006c001101a04f43a680a901f9000640b801701460004005800d001204940128029002e00040ee8125001a009401180330042002c00481a301ae120c0a58015036e009c22b802e804f02540468458802b0774096814b0292068c24180091082018c294801508ae0c040f980270206079c01b4023800204940068017004a002c0518009004600a609a81a110e6007a011c0170002003401281dd08a6008400580090346120c0118029005f04b4081840305be01bc221828500ba048c05d87d10415008e2298455030e018a00bc001001a00840d3813d026e005c011814b005e115c44d81f6805f00bc42181a7027a1a5c1b5807b021e041c01a40238002003400b802f1086069c01080410016077409e81370012008c0da836b03c60dc402e829f091900be0d3813d026e00240dc81b70296005200bc001034e04fc00680210082002c0ee802f027a04dc0d2800908aa114c22d869700f6011c026884306d6029402e8371091a022c0f288a9002e16f411d8112809b120c04180d30366052c0648102808f120c00a804711cd01060d3800905f61c8404e831901ea0a0c11e812303021b6c01ac8430166099a018c453037202cc0344021902e0082014c15904e206ca011c1f7023a0ada010c00b00460cf41ab80210492003c01480a304d209843f1830f0cc619ac12a860e80530024011800100160084007833d001a069c09a8035006204f409b8357067a01540fb807b05420a241b783691086034c41d839f005202da018c64d00fe1912010c023027e23140d384830c960082011c00d0002008c012c0a9015e1c8403d80248047000407d40218792114c010401791761762007c13100ed003640b800d0012002c00081dd024a008c02080a3002e04d400f813d026e039c0d08269006203cc0a8800e803f05d403c8277030a038a00bc0170002008c00581dd001a0104004801f04d20174033829f01be107402b40178002002400581dd024a008c02080a302ea03b402e804f012e1ed420f83e1087a15ea006c8170082003409a8023000207740928009001600d420580ef0816002c0ee81a1026e0924004826900620d5c02e800f025a054403080890d1e186c3ba8624801f102c0dc81b308a60bc4030400d8002077402080a3004604940058009009a0034007802700ce205c00b806f01bd005e00b80ec809b205c00080230082) (q (ReplayFast.packedGroup 2 0x1420a800303ba002c0d381e9026e04f416a801d015a0b640e18357067a031a004c00303ba001400082d50012003405480af012204dc078400d8006069c09b813d01f20c5c000800505aa03fa002c0010012000c0ee800b000a003400780a3005a006c00a8121012e235420f822b087a058a007c003000a) (ReplayFast.packedGroup 1 0x1c40b800302c20002001c001033a00240028003001a0004005802d05b20402006c0090002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14626 : (runProg 6 (evenMask 217) (s14626,get4 s14626 0) p14626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h76 h84 h90 h91 h104 h107 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u90 (R u84 Z1422 84) 90) 91)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s14626 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1614,(R (R u117 Z2766 117) u125 125),Z5661⟩,⟨(R u71 Z333 71),(R u104 Z1857 104),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z5800 u107 107)⟩,⟨(R u71 Z736 71),(R u121 Z2126 121),Z4584,Z6866⟩,⟨(R u71 Z1163 71),Z2437,(R Z5249 u107 107),(R Z7276 u116 116)⟩⟩,⟨⟨(R u65 Z32 65),(R u65 Z1692 65),(R Z2851 u53 53),Z5682⟩,⟨(R Z436 u89 89),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3318,Z5837⟩,⟨(R Z806 u76 76),Z2243,Z4674,Z6937⟩,⟨(R u90 Z1331 90),(R u104 Z2498 104),Z5521,(R (R Z7444 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1749,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z5707⟩,⟨(R u12 Z555 12),(R u71 Z2019 71),Z3868,Z5872⟩,⟨(R (R Z938 u20 20) u27 27),Z2259,Z4732,(R (R Z7072 u28 28) u92 92)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z2582 u54 54) u58 58) u178 178),Z5579,(R Z7520 u116 116)⟩⟩,⟨⟨Z298,(R Z1815 u107 107),(R u57 Z3021 57),(R Z5758 u107 107)⟩,⟨Z652,(R u104 Z2074 104),Z4458,Z6786⟩,⟨(R u117 Z1053 117),(R (R (R Z2316 u46 46) u61 61) u173 173),Z5019,Z7198⟩,⟨(R u126 Z1546 126),Z2667,(R Z5623 u107 107),(R Z7774 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R u117 Z2771 117) u125 125),Z5666⟩,⟨(R u71 Z365 71),Z1871,(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z5806 u107 107)⟩,⟨(R u71 Z745 71),(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4614 u107 107),(R Z6881 u116 116)⟩,⟨(R u71 Z1171 71),(R Z2449 u107 107),(R Z5268 u107 107),(R (R Z7297 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z64 65),(R u65 Z1700 65),(R u117 Z2855 117),Z5688⟩,⟨(R u90 Z476 90),(R u104 Z1963 104),Z3498,Z5845⟩,⟨(R u1 Z823 1),Z2247,Z4686,(R Z6980 u116 116)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R u121 Z2535 121),Z5525,(R (R (R Z7451 u28 28) u92 92) u116 116)⟩⟩,⟨⟨(R Z189 u76 76),Z1759,(R u57 Z2940 57),Z5738⟩,⟨Z599,(R u104 Z2057 104),Z4116,Z6735⟩,⟨(R u91 (R u84 Z945 84) 91),Z2279,Z4986,(R Z7080 u116 116)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z2611 u122 122),Z5588,(R Z7641 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z1820,(R u121 Z3045 121),Z5777⟩,⟨Z663,(R u104 Z2078 104),(R Z4478 u107 107),(R (R Z6839 u28 28) u92 92)⟩,⟨Z1077,(R (R Z2342 u110 110) u125 125),Z5034,(R (R Z7248 u28 28) u92 92)⟩,⟨(R u91 Z1580 91),Z2672,Z5641,(R Z7813 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1646,(R u126 (R u117 Z2807 117) 126),(R Z5672 u107 107)⟩,⟨(R u104 (R u71 Z369 71) 104),(R Z1894 u53 53),Z3255,(R Z5814 u107 107)⟩,⟨(R u71 Z751 71),Z2166,Z4640,Z6894⟩,⟨(R u84 Z1213 84),(R Z2453 u107 107),Z5290,(R (R Z7310 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z69 65),Z1706,(R u117 Z2862 117),Z5695⟩,⟨(R Z488 u76 76),(R u7 Z1995 7),Z3642,Z5852⟩,⟨(R u65 Z856 65),(R u12 Z2251 12),Z4700,(R (R Z7043 u28 28) u92 92)⟩,⟨(R u91 Z1387 91),(R u121 (R u117 Z2544 117) 121),Z5530,Z7465⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1763,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5745⟩,⟨Z635,(R u104 Z2062 104),Z4400,Z6744⟩,⟨(R u84 Z999 84),(R Z2289 u107 107),Z4992,Z7154⟩,⟨(R u126 Z1530 126),Z2623,Z5592,(R (R Z7737 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z325 71),Z1827,(R u121 (R u91 Z3057 91) 121),(R Z5789 u107 107)⟩,⟨(R Z700 u110 110),(R u104 Z2082 104),Z4506,(R (R Z6845 u28 28) u92 92)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z2401,Z5045,(R (R (R Z7255 u28 28) u92 92) u116 116)⟩,⟨(R u91 Z1585 91),Z2680,Z5652,(R Z7828 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1658 u92 92) u128 128),(R u126 Z2815 126),(R Z5677 u107 107)⟩,⟨(R u65 Z422 65),(R u117 Z1911 117),(R (R Z3259 u125 125) u128 128),Z5826⟩,⟨Z774,(R (R Z2187 u110 110) u122 122),Z4654,Z6925⟩,⟨(R u84 Z1225 84),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z5310,(R Z7381 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1726,Z2876,Z5700⟩,⟨(R u12 Z548 12),(R u104 (R u71 Z2012 71) 104),Z3756,Z5860⟩,⟨(R u90 (R u84 Z901 84) 90),(R u12 Z2255 12),Z4708,Z7055⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),Z2560,(R Z5553 u107 107),(R Z7484 u116 116)⟩⟩,⟨⟨Z293,Z1791,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z5753 u107 107)⟩,⟨Z647,(R u104 Z2070 104),Z4446,Z6757⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z2293 u76 76) u107 107),Z4996,(R Z7168 u116 116)⟩,⟨(R u126 (R u90 Z1539 90) 126),(R Z2661 u116 116),Z5606,(R (R Z7763 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z329 71),Z1834,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5795 u107 107)⟩,⟨(R Z704 u110 110),(R u57 Z2095 57),Z4568,Z6859⟩,⟨(R u7 Z1141 7),Z2413,Z5056,(R Z7270 u116 116)⟩,⟨(R u91 Z1597 91),(R u117 Z2749 117),Z5656,(R u91 Z1597 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R u117 Z2767 117) u125 125),(R Z5663 u107 107)⟩,⟨(R u7 Z335 7),Z1859,(R u126 Z3208 126),(R Z5802 u107 107)⟩,⟨(R u71 Z739 71),(R u121 Z2128 121),Z4586,(R Z6867 u116 116)⟩,⟨(R u71 Z1165 71),Z2441,Z5251,Z7280⟩⟩,⟨⟨(R u65 Z33 65),(R u65 Z1694 65),(R u117 Z2852 117),Z5684⟩,⟨Z440,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z3326,Z5838⟩,⟨(R Z807 u76 76),Z2244,Z4676,Z6939⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R (R Z2503 u110 110) u128 128),Z5522,(R (R Z7446 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1753,(R u104 Z2914 104),Z5714⟩,⟨(R u12 Z557 12),(R u71 Z2021 71),Z4074,Z6731⟩,⟨(R Z940 u20 20),(R u12 Z2260 12),Z4935,Z7073⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z2585 u54 54) u58 58) u178 178),Z5580,(R (R Z7522 u28 28) u92 92)⟩⟩,⟨⟨(R u7 Z317 7),(R Z1816 u107 107),(R u57 Z3029 57),(R Z5759 u107 107)⟩,⟨Z653,(R u104 Z2075 104),Z4462,Z6789⟩,⟨(R u117 Z1058 117),(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z5023 u107 107),(R (R Z7205 u28 28) u92 92)⟩,⟨Z1553,Z2668,Z5630,Z7799⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u126 (R u117 Z2800 117) 126),Z5667⟩,⟨(R u71 Z366 71),Z1873,(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5808 u107 107)⟩,⟨(R u71 Z746 71),(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z4616 u107 107),Z6888⟩,⟨(R u71 Z1175 71),(R Z2450 u107 107),Z5275,Z7298⟩⟩,⟨⟨(R u65 Z65 65),(R u65 Z1701 65),Z2856,Z5690⟩,⟨(R u90 Z483 90),(R Z1975 u110 110),Z3501,Z5846⟩,⟨(R u65 Z843 65),Z2248,Z4688,(R Z6990 u116 116)⟩,⟨(R u91 Z1384 91),(R u121 (R u117 Z2538 117) 121),Z5526,(R (R Z7452 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1760,(R u57 Z2941 57),Z5740⟩,⟨Z609,(R u104 Z2058 104),Z4202,(R (R Z6738 u28 28) u92 92)⟩,⟨(R u91 (R u84 Z948 84) 91),Z2280,Z4989,(R (R Z7118 u28 28) u92 92)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z2612 u116 116) u122 122),(R Z5589 u107 107),(R (R (R Z7650 u28 28) u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z1821,(R u121 Z3046 121),Z5781⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u104 Z2079 104),Z4486,(R (R Z6840 u28 28) u92 92)⟩,⟨Z1079,(R (R Z2344 u110 110) u125 125),Z5037,(R (R Z7250 u28 28) u92 92)⟩,⟨Z1582,Z2674,Z5645,(R Z7815 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1654 u92 92) u128 128),(R u126 Z2809 126),(R Z5673 u107 107)⟩,⟨(R u104 (R u71 Z370 71) 104),(R u117 Z1903 117),Z3256,(R Z5815 u107 107)⟩,⟨Z758,Z2177,Z4644,Z6919⟩,⟨(R u84 Z1215 84),Z2454,Z5296,(R Z7351 u116 116)⟩⟩,⟨⟨(R u65 Z70 65),Z1712,(R u117 Z2865 117),Z5696⟩,⟨(R u91 Z531 91),(R u7 Z1996 7),Z3644,Z5854⟩,⟨(R Z859 u89 89),(R u12 Z2252 12),Z4702,Z7046⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u121 Z2547 121),Z5540,(R Z7466 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1764,(R u121 Z2955 121),Z5746⟩,⟨Z638,(R u104 Z2067 104),Z4404,Z6745⟩,⟨(R u84 Z1008 84),(R (R Z2290 u76 76) u107 107),(R Z4993 u107 107),Z7155⟩,⟨(R u126 (R u90 Z1533 90) 126),Z2632,Z5593,(R (R (R Z7739 u28 28) u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z1828,(R u121 (R u91 Z3059 91) 121),(R Z5791 u107 107)⟩,⟨(R Z701 u110 110),Z2083,Z4508,(R (R (R Z6846 u28 28) u92 92) u116 116)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z2402,Z5049,(R (R Z7256 u28 28) u92 92)⟩,⟨(R u91 Z1586 91),Z2683,Z5653,(R Z7830 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u1 Z1663 1),(R u126 Z2818 126),(R Z5678 u107 107)⟩,⟨(R u65 Z424 65),(R u117 Z1914 117),(R (R Z3260 u125 125) u128 128),Z5830⟩,⟨(R u12 Z777 12),Z2198,Z4664,(R Z6930 u116 116)⟩,⟨(R u84 Z1226 84),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z5312,(R (R Z7401 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1729,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z5701⟩,⟨(R u12 Z550 12),(R u104 (R u71 Z2013 71) 104),Z3824,Z5862⟩,⟨(R u84 Z903 84),Z2256,Z4722,Z7059⟩,⟨(R u91 (R Z1393 u89 89) 91),Z2563,(R Z5556 u107 107),(R (R Z7491 u28 28) u92 92)⟩⟩,⟨⟨Z294,Z1794,Z3018,(R Z5754 u107 107)⟩,⟨Z649,(R u104 Z2071 104),Z4448,Z6760⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z2294 u76 76),Z4997,(R Z7170 u116 116)⟩,⟨(R u126 Z1542 126),(R Z2662 u116 116),Z5615,(R (R (R Z7764 u28 28) u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z1838,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5796 u107 107)⟩,⟨(R u7 Z714 7),(R u121 Z2115 121),Z4570,Z6860⟩,⟨(R u7 Z1146 7),Z2430,Z5233,Z7272⟩,⟨(R u91 Z1598 91),(R u117 Z2757 117),Z5657,(R u91 Z1598 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R u117 Z2769 117) u125 125),Z5664⟩,⟨(R u7 Z339 7),(R u104 Z1862 104),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R Z5804 u107 107)⟩,⟨(R u71 Z740 71),(R Z2131 u107 107),(R Z4594 u107 107),Z6878⟩,⟨(R u71 Z1167 71),Z2443,Z5256,(R Z7288 u116 116)⟩⟩,⟨⟨(R u65 Z34 65),(R u65 Z1695 65),(R u117 Z2853 117),Z5685⟩,⟨(R u12 Z453 12),(R u104 Z1951 104),Z3351,Z5841⟩,⟨(R Z809 u76 76),Z2245,Z4682,Z6943⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2507,(R Z5523 u107 107),(R (R Z7449 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1755,(R (R Z2926 u116 116) u128 128),Z5715⟩,⟨(R u12 Z561 12),(R u71 Z2022 71),Z4100,Z6732⟩,⟨(R (R Z942 u20 20) u27 27),(R u12 Z2261 12),Z4967,Z7075⟩,⟨Z1475,(R (R (R Z2586 u54 54) u58 58) u178 178),Z5584,(R (R (R Z7595 u28 28) u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z1817 u107 107),(R u57 Z3030 57),Z5766⟩,⟨Z654,(R u104 Z2076 104),Z4464,(R (R Z6796 u28 28) u92 92)⟩,⟨(R u117 Z1062 117),Z2332,(R Z5026 u107 107),(R (R Z7217 u28 28) u92 92)⟩,⟨Z1557,Z2669,Z5636,(R Z7801 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1634,(R u126 (R u117 Z2803 117) 126),Z5669⟩,⟨(R u104 (R u71 Z367 71) 104),Z1876,(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z5809 u107 107)⟩,⟨(R u71 Z748 71),(R (R (R Z2161 u46 46) u58 58) u170 170),Z4628,(R (R Z6891 u28 28) u92 92)⟩,⟨Z1182,Z2451,(R Z5279 u107 107),Z7300⟩⟩,⟨⟨(R u65 Z66 65),(R u65 Z1703 65),Z2859,Z5691⟩,⟨(R u90 Z485 90),(R u7 Z1990 7),Z3505,Z5850⟩,⟨(R u65 Z849 65),(R u12 Z2249 12),Z4692,(R (R (R Z6999 u28 28) u92 92) u116 116)⟩,⟨(R u91 Z1385 91),(R u121 Z2541 121),Z5527,Z7458⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1761,(R u57 Z2945 57),Z5741⟩,⟨Z628,(R u104 Z2059 104),Z4248,Z6741⟩,⟨(R u91 (R u84 Z952 84) 91),Z2282,Z4990,(R (R Z7133 u28 28) u92 92)⟩,⟨(R Z1497 u125 125),Z2619,Z5590,(R Z7665 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z1822,(R u121 (R u91 Z3048 91) 121),Z5786⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R u104 Z2080 104),Z4492,(R (R Z6841 u28 28) u92 92)⟩,⟨Z1082,(R (R Z2345 u110 110) u125 125),Z5040,(R (R Z7253 u28 28) u92 92)⟩,⟨Z1583,Z2677,Z5646,(R Z7817 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1655 u92 92) u128 128),(R u126 Z2812 126),(R Z5674 u107 107)⟩,⟨(R u65 Z415 65),(R u117 Z1905 117),Z3257,(R Z5816 u107 107)⟩,⟨(R u12 Z770 12),(R (R Z2183 u110 110) u122 122),Z4650,(R (R Z6922 u28 28) u92 92)⟩,⟨(R u84 Z1219 84),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z5301,(R (R (R Z7360 u28 28) u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z71 65),Z1723,(R u117 Z2866 117),Z5697⟩,⟨(R (R Z541 u76 76) u107 107),(R u104 (R u71 Z2007 71) 104),Z3649,Z5855⟩,⟨Z864,Z2253,Z4704,Z7049⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u92 92),(R u121 (R u117 Z2550 117) 121),Z5544,Z7470⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1773,(R u121 Z2956 121),Z5750⟩,⟨Z644,(R u104 Z2068 104),Z4412,(R Z6746 u116 116)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z2291 u76 76) u107 107),Z4994,(R Z7156 u116 116)⟩,⟨(R u126 Z1535 126),Z2658,Z5595,(R (R Z7750 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z327 71),Z1832,Z3071,(R Z5793 u107 107)⟩,⟨(R Z702 u110 110),(R u57 Z2086 57),Z4548,(R (R Z6847 u28 28) u92 92)⟩,⟨Z1103,Z2404,Z5050,Z7265⟩,⟨(R u91 Z1591 91),(R u117 Z2746 117),(R Z5654 u107 107),(R Z7849 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u1 Z1672 1),Z2825,Z5680⟩,⟨(R u65 Z428 65),Z1919,(R (R Z3261 u125 125) u128 128),Z5831⟩,⟨Z800,Z2207,Z4666,Z6933⟩,⟨(R u84 Z1227 84),(R u104 Z2485 104),Z5509,(R (R Z7413 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1740,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5705⟩,⟨(R u12 Z551 12),(R u71 Z2016 71),Z3854,Z5866⟩,⟨(R u90 (R u84 Z904 84) 90),(R u12 Z2257 12),Z4724,Z7061⟩,⟨Z1458,Z2576,(R Z5557 u107 107),(R (R Z7502 u28 28) u92 92)⟩⟩,⟨⟨Z296,(R Z1813 u107 107),(R u57 Z3019 57),(R Z5755 u107 107)⟩,⟨Z650,(R u104 Z2072 104),Z4450,Z6761⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z2295,Z4999,(R (R Z7192 u28 28) u92 92)⟩,⟨(R u126 (R u90 Z1544 90) 126),(R Z2663 u116 116),(R Z5619 u107 107),(R (R (R Z7766 u28 28) u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z1846,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z5797 u107 107)⟩,⟨(R u7 Z719 7),(R u121 Z2117 121),Z4580,(R Z6861 u116 116)⟩,⟨(R u7 Z1148 7),Z2431,Z5245,Z7274⟩,⟨Z1603,(R u117 Z2758 117),Z5658,Z1603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R u117 Z2770 117) u125 125),Z5665⟩,⟨(R u104 (R u71 Z364 71) 104),(R Z1868 u116 116),Z3211,(R Z5805 u107 107)⟩,⟨(R u71 Z742 71),Z2145,(R Z4602 u107 107),(R Z6879 u116 116)⟩,⟨(R u71 Z1169 71),(R Z2448 u107 107),Z5266,Z7294⟩⟩,⟨⟨(R u65 Z63 65),(R u65 Z1698 65),(R u117 Z2854 117),Z5687⟩,⟨(R u90 Z472 90),(R u104 Z1962 104),Z3388,Z5844⟩,⟨(R Z810 u76 76),(R u12 Z2246 12),Z4684,(R Z6957 u116 116)⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u57 Z2509 57),Z5524,(R (R Z7450 u28 28) u92 92)⟩⟩,⟨⟨(R Z164 u20 20),Z1757,(R u57 Z2939 57),Z5736⟩,⟨(R u12 Z564 12),(R u71 Z2023 71),Z4112,Z6733⟩,⟨(R u84 Z944 84),(R u12 Z2262 12),Z4979,Z7078⟩,⟨Z1487,(R (R Z2608 u116 116) u122 122),Z5587,(R Z7610 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z1818,(R u57 Z3032 57),Z5772⟩,⟨Z657,(R u104 Z2077 104),Z4476,(R (R Z6808 u28 28) u92 92)⟩,⟨Z1070,Z2334,(R Z5027 u107 107),(R (R Z7228 u28 28) u92 92)⟩,⟨(R Z1574 u27 27),Z2671,Z5637,(R Z7806 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1640,(R u126 (R u117 Z2806 117) 126),Z5670⟩,⟨(R u71 Z368 71),Z1893,(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z5810 u107 107)⟩,⟨(R u71 Z749 71),(R (R (R Z2162 u46 46) u58 58) u170 170),Z4630,Z6892⟩,⟨Z1197,(R Z2452 u107 107),(R Z5283 u107 107),Z7304⟩⟩,⟨⟨(R u65 Z67 65),(R u65 Z1704 65),Z2860,Z5693⟩,⟨(R u90 Z486 90),(R u7 Z1992 7),Z3609,Z5851⟩,⟨(R u65 Z853 65),Z2250,Z4698,Z7040⟩,⟨(R u91 Z1386 91),(R u121 Z2542 121),Z5529,Z7461⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1762,(R u57 Z2947 57),Z5744⟩,⟨Z632,(R u104 Z2061 104),(R Z4388 u107 107),Z6742⟩,⟨(R u84 Z997 84),Z2285,Z4991,Z7145⟩,⟨(R (R Z1498 u89 89) u125 125),Z2620,Z5591,(R (R Z7693 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z324 71),Z1826,(R u121 Z3055 121),Z5788⟩,⟨Z679,(R u104 Z2081 104),Z4504,(R (R Z6844 u28 28) u92 92)⟩,⟨Z1088,(R (R Z2346 u110 110) u125 125),Z5041,(R (R Z7254 u28 28) u92 92)⟩,⟨(R u91 Z1584 91),Z2678,Z5650,Z7827⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1657 u92 92) u128 128),(R u126 Z2813 126),(R Z5675 u107 107)⟩,⟨(R u65 Z418 65),(R u117 Z1909 117),(R (R Z3258 u125 125) u128 128),Z5821⟩,⟨(R u12 Z771 12),(R (R Z2185 u110 110) u122 122),Z4652,Z6923⟩,⟨(R u84 Z1221 84),(R (R (R Z2477 u46 46) u64 64) u176 176),Z5305,(R Z7375 u116 116)⟩⟩,⟨⟨Z88,Z1724,Z2868,Z5699⟩,⟨(R u12 Z547 12),(R u104 (R u71 Z2010 71) 104),Z3663,Z5856⟩,⟨(R u90 (R u84 Z892 84) 90),Z2254,Z4706,(R Z7051 u116 116)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),(R u121 (R u117 Z2551 117) 121),Z5549,(R Z7472 u116 116)⟩⟩,⟨⟨Z267,Z1788,(R u121 Z2961 121),Z5752⟩,⟨Z646,(R u104 Z2069 104),Z4416,(R (R Z6754 u28 28) u92 92)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z2292 u76 76) u107 107),Z4995,(R Z7161 u116 116)⟩,⟨(R u126 Z1536 126),(R Z2660 u116 116),Z5596,(R (R (R Z7752 u28 28) u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z1833,(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z5794 u107 107)⟩,⟨(R Z703 u110 110),(R u57 Z2089 57),Z4562,Z6856⟩,⟨Z1107,Z2407,Z5054,Z7269⟩,⟨(R u91 Z1592 91),(R u117 Z2748 117),Z5655,(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u65 Z1689 65),Z2830,Z5681⟩,⟨(R u65 Z431 65),Z1924,(R Z3263 u125 125),Z5835⟩,⟨(R Z805 u76 76),Z2242,Z4668,(R (R Z6936 u28 28) u92 92)⟩,⟨Z1232,(R u104 Z2489 104),Z5519,(R Z7442 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1743,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z5706⟩,⟨(R u12 Z553 12),(R u71 Z2018 71),Z3866,Z5868⟩,⟨(R u90 (R u84 Z905 84) 90),(R u12 Z2258 12),Z4730,Z7069⟩,⟨Z1461,(R (R (R Z2581 u54 54) u58 58) u178 178),Z5575,(R Z7510 u116 116)⟩⟩,⟨⟨Z297,Z1814,(R u57 Z3020 57),(R Z5756 u107 107)⟩,⟨Z651,(R u104 Z2073 104),Z4452,(R (R Z6783 u28 28) u92 92)⟩,⟨Z1023,Z2310,Z5000,Z7195⟩,⟨(R u126 (R u90 Z1545 90) 126),(R Z2664 u116 116),(R Z5622 u107 107),(R (R (R Z7768 u28 28) u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R u104 Z1855 104),(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z5799 u107 107)⟩,⟨(R u71 Z733 71),(R u121 Z2119 121),Z4582,Z6865⟩,⟨(R u71 Z1158 71),Z2435,Z5248,Z7275⟩,⟨Z1606,(R u117 Z2761 117),Z5660,Z1606⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14626 ok14626)
