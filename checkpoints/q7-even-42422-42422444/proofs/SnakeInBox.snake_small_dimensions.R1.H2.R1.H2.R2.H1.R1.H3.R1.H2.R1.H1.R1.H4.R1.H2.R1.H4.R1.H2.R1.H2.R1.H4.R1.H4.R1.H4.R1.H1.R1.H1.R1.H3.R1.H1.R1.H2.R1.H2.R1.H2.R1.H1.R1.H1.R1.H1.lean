import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s22401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116553870213148) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 5682227753418909384712) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 122056797306916) (lf 1679437) (lf 1679437)) (lf 3162383)) (node (node (lf 1663115) (lf 1117024660526858284) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 6125012663782550487052) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 130855843250256) (lf 14295916739) (lf 14295916739)) (lf 1035911486239457304)) (node (node (lf 7748434236364146507923) (lf 1117009268034928694) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 6494001592850987663380) (lf 135801968320663) (lf 135801968320663)) (lf 15772475619) (lf 981901273039798283)) (node (node (lf 981886983952621706) (lf 123158724870216) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 13624729795) (lf 7305631313796454940698) (lf 13624729795) (lf 13624729795)) (lf 62129789599792) (lf 900803493190172696))) (node (node (node (lf 1335435) (lf 136353669611548) (lf 1335435) (lf 1335435)) (node (lf 12282355879) (lf 828744803935240200) (lf 12282355879) (lf 12282355879)) (node (lf 5436465223) (lf 12349423658) (lf 5436465223) (lf 5436465223)) (lf 3227941)) (node (node (lf 1187975) (lf 1144013269854847028) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 8191075021639542636556) (lf 16040452263) (lf 16040452263)) (lf 6375923735) (lf 810742499986800684)) (node (node (lf 954846693886673028) (lf 12482773050) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711622809) (lf 1071957876316946452) (lf 16711622809) (lf 16711622809)) (lf 1892553) (lf 2031755)) (node (node (lf 2080595991) (lf 8855419056655101018196) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 108861986488346) (lf 117111747289221) (lf 117111747289221)) (lf 135255098540210) (lf 116558433779736))) (node (node (node (lf 11074084997) (lf 1144046255204073500) (lf 11074084997) (lf 11074084997)) (node (lf 828759099600830600) (lf 6494019600652427411464) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040845519) (lf 111062486171696) (lf 16040845519) (lf 16040845519)) (lf 3195205)) (node (node (lf 2214731789) (lf 8634058110177997701172) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 107761535320076) (lf 3691421747) (lf 3691421747)) (lf 120410617757850) (lf 1035926877187244043)) (node (node (lf 819742003734659206) (lf 1117024661466382394) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1532085) (lf 828750302432985110) (lf 1532085) (lf 1532085)) (lf 130857656139946) (lf 1080947480969052184)) (node (node (lf 1318945) (lf 126458467762266) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 96767761055776) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712122552) (lf 16644243480))) (node (node (node (lf 1368199) (lf 9371765739143089799212) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 6124985642184786214924) (lf 1417261) (lf 1417261)) (node (lf 132506252353741) (lf 107764890763326) (lf 132506252353741) (lf 132506252353741)) (lf 83571943604235)) (node (node (lf 11879587985) (lf 7379535399074901999670) (lf 11879587985) (lf 11879587985)) (node (lf 3557179412) (lf 7010456383720266088468) (lf 3557179412) (lf 3557179412)) (lf 1144037465621381278) (lf 136351925198906)) (node (node (lf 6789122479188201341064) (lf 1053965465221333056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1144019321196298414) (lf 7305766419586253045782) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 140203907735759) (lf 8633886957998994522136)) (node (node (lf 123156108132504) (lf 1117024664016519264) (lf 123156108132504) (lf 123156108132504)) (node (lf 58829979623499) (lf 111061412429856) (lf 58829979623499) (lf 58829979623499)) (lf 3162371) (lf 1035926877187244060)))) (node (node (node (node (lf 286739) (lf 16643522588) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 6493884492663606050824) (lf 11611185285) (lf 11611185285)) (node (lf 43985633099844) (lf 936849888703545382) (lf 43985633099844) (lf 43985633099844)) (lf 3293455)) (node (node (lf 81000833945388945089052676) (lf 7822239241346715402292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 7231817308207136849932) (lf 7449485359) (lf 7449485359)) (lf 981901281160872082) (lf 98965106622492)) (node (node (lf 46731190542357) (lf 8486511180285328752694) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 91269397528596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15772442787) (lf 1008926169741606923)) (node (node (lf 18143888236557) (lf 131954818023496) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 7305658335394219212826) (lf 15235375299) (lf 15235375299)) (lf 16174948529) (lf 1008889885857677336))) (node (node (node (lf 1597603) (lf 1080983764853276700) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 7305604282303086018568) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 7674737340853250474026) (lf 7449731147) (lf 7449731147)) (lf 3227943)) (node (node (lf 1302667) (lf 8633977045384704884788) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 7305676342096147333132) (lf 62126769446957) (lf 62126769446957)) (lf 1794139) (lf 819749699509993516)) (node (node (lf 954862087250813060) (lf 1117002671233499194) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34088820293674) (lf 8781532965983954173972) (lf 34088820293674) (lf 34088820293674)) (lf 2040009) (lf 136355146457194)) (node (node (lf 6375596055) (lf 126458065109076) (lf 6375596055) (lf 6375596055)) (node (lf 954873085387358340) (lf 7305649331493499338784) (lf 954873085387358340) (lf 954873085387358340)) (lf 8523800631) (lf 9371900836136794882072))) (node (node (node (lf 13221601413) (lf 7527082324569524437036) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 891813890416492552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418185) (lf 891817192172601406) (lf 62127843418185) (lf 62127843418185)) (lf 3342663)) (node (node (lf 3288473609) (lf 126455917625396) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 122055186694156) (lf 3959873587) (lf 3959873587)) (lf 6376087631) (lf 100064618348598)) (node (node (lf 18143619768329) (lf 1080973869248479296) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 87970996813846) (lf 1564735) (lf 1564735)) (lf 1957999) (lf 774702703086764056)) (node (node (lf 53328528777241) (lf 1117019166055645274) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453641) (lf 936849888300892192) (lf 44535120453641) (lf 44535120453641)) (lf 69826908110910) (lf 1117024659184680984))) (node (node (node (lf 13490004101) (lf 7822320301741961707564) (lf 13490004101) (lf 13490004101)) (node (lf 26941055082509) (lf 7231790286609372577804) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 122058542137406) (lf 132506252353681) (lf 132506252353681)) (lf 83571943637016)) (node (node (lf 1543675923) (lf 900819985864589366) (lf 1543675923) (lf 1543675923)) (node (lf 12148170901) (lf 6125039689778361270292) (lf 12148170901) (lf 12148170901)) (lf 6510329936) (lf 116553870213131)) (node (node (lf 828750302635278472) (lf 2031680) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738356162593) (lf 108861718052886) (lf 35738356162593) (lf 35738356162593)) (lf 140203773485231) (lf 6863008534118911098904)) (node (node (lf 2617548835) (lf 16644882534) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 91270471270436) (lf 120410416455883) (lf 120410416455883)) (lf 3318163) (lf 837769590141796380)))) (node (node (node (node (lf 1138821) (lf 13422362652) (lf 1138821) (lf 1138821)) (node (lf 30239724199971) (lf 5682263782215928414216) (lf 30239724199971) (lf 30239724199971)) (node (lf 112713566560397) (lf 7453376409769309945894) (lf 112713566560397) (lf 112713566560397)) (lf 3277079)) (node (node (lf 112711552835717) (lf 7379535397975390371892) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 6272613637970259607564) (lf 7449468967) (lf 7449468967)) (lf 46734747664404) (lf 116557292929052)) (node (node (lf 99516071190675) (lf 16644489270) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 93468420816916) (lf 101717107974297) (lf 101717107974297)) (lf 16040911075) (lf 1035951068658057312)) (node (node (lf 17594132414484) (lf 9372026963314640552008) (lf 17594132414484) (lf 17594132414484)) (node (lf 46734412161093) (lf 96767358402586) (lf 46734412161093) (lf 46734412161093)) (lf 679987) (lf 7822320290746845429784))) (node (node (node (lf 1409359877) (lf 136354475016220) (lf 1409359877) (lf 1409359877)) (node (lf 1515687) (lf 828750301493461000) (lf 1515687) (lf 1515687)) (node (lf 14027448519) (lf 891813893100847152) (lf 14027448519) (lf 14027448519)) (lf 3162411)) (node (node (lf 1433735) (lf 8855355988668131672116) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333678096) (lf 7305703363693911605260) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 50033282596890) (lf 1080958476085461003)) (node (node (lf 84022336846697872777953286) (lf 119859250413626) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819325107) (lf 114359142055956) (lf 12819325107) (lf 12819325107)) (lf 60480320979018) (lf 139654620864638)) (node (node (lf 14966595743) (lf 139652204838996) (lf 14966595743) (lf 14966595743)) (node (lf 5302198343) (lf 7305658338692754096160) (lf 5302198343) (lf 5302198343)) (lf 17114800375) (lf 1117012564556595224))) (node (node (node (lf 7231862348606289805445) (lf 819749694476828716) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129204361715875) (lf 107761266884616) (lf 129204361715875) (lf 129204361715875)) (node (lf 101553901350691461298487312) (lf 13154844740) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3342673)) (node (node (lf 5436219409) (lf 139650057355316) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 6493929535256949604372) (lf 12550856883) (lf 12550856883)) (lf 123710025195679) (lf 136351656763446)) (node (node (lf 84122774184073) (lf 14227767360) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705591) (lf 90170020102166) (lf 69823216705591) (lf 69823216705591)) (lf 69826438324327) (lf 94568200896536)) (node (node (lf 87045020344130017658339344) (lf 1144050659424714842) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14027399367) (lf 7305793446681575456800) (lf 14027399367) (lf 14027399367)) (lf 140204310388927) (lf 94562295316508))) (node (node (node (lf 7379382255801213173892) (lf 1117009267363840044) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686315) (lf 8781316788803793485836) (lf 11879686315) (lf 11879686315)) (node (lf 8855446076609906966672) (lf 130855037943876) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 819738704125280280)) (node (node (lf 10403094675) (lf 1035927976698970166) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 7010483405318030360596) (lf 1499191) (lf 1499191)) (lf 6510215200) (lf 126450682822667)) (node (node (lf 85231410240267290920763402) (lf 136355548889152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362469408) (lf 130851950936086) (lf 4362469408) (lf 4362469408)) (lf 9372026984762366017710) (lf 8855256894083166552088)) (node (node (lf 12013838499) (lf 17047683198) (lf 12013838499) (lf 12013838499)) (node (lf 129207314784459) (lf 96768029491236) (lf 129207314784459) (lf 129207314784459)) (lf 3227913) (lf 12214255644)))) (node (node (node (node (lf 1204359) (lf 14227767324) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109417990) (lf 7453151213295266594824) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114362968260748) (lf 114360350015526) (lf 114362968260748) (lf 114362968260748)) (lf 3178785)) (node (node (lf 918828891648401546) (lf 12080119860) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11745452199) (lf 7231844329804901122060) (lf 11745452199) (lf 11745452199)) (lf 14295908500) (lf 123151744991243)) (node (node (lf 117108257235077) (lf 1117021362663014454) (lf 117108257235077) (lf 117108257235077)) (node (lf 136901614297241) (lf 8781442893991406600212) (lf 136901614297241) (lf 136901614297241)) (lf 16712081639) (lf 16107233392)) (node (node (lf 2214846491) (lf 16644669516) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 7305793443383040573466) (lf 117111747289283) (lf 117111747289283)) (lf 2023603) (lf 8855337958876459368472))) (node (node (node (lf 2483200005) (lf 17046683676) (lf 2483200005) (lf 2483200005)) (node (lf 1351817) (lf 6272631650169745866760) (lf 1351817) (lf 1351817)) (node (lf 14966972619) (lf 7305793455477668479024) (lf 14966972619) (lf 14966972619)) (lf 3244337)) (node (node (lf 1695919) (lf 8634031088580233429044) (lf 1695919) (lf 1695919)) (node (lf 132503030833297) (lf 12349177868) (lf 132503030833297) (lf 132503030833297)) (lf 122610245001371) (lf 837768490630152203)) (node (node (lf 6715326495144419672198) (lf 16644522042) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550758555) (lf 7010456384819777716246) (lf 12550758555) (lf 12550758555)) (lf 131407411962027) (lf 900803493189877784)) (node (node (lf 12819095703) (lf 1144050659022061652) (lf 12819095703) (lf 12819095703)) (node (lf 927851487757353094) (lf 7305676353091263610912) (lf 927851487757353094) (lf 927851487757353094)) (lf 17114783927) (lf 9371954879332323426328))) (node (node (node (lf 319495) (lf 100067101294636) (lf 319495) (lf 319495)) (node (lf 8633859947400709554314) (lf 122054918258696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573321) (lf 13557497930) (lf 123709085573321) (lf 123709085573321)) (lf 3342703)) (node (node (lf 14026940557) (lf 8855491096656953032756) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 8781325800401094754324) (lf 12550824083) (lf 12550824083)) (lf 140202699612319) (lf 981886979388424203)) (node (node (lf 88520954912905) (lf 1080983764853276736) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551866527) (lf 96767089967126) (lf 140200551866527) (lf 140200551866527)) (lf 140203907735787) (lf 810731500105793560)) (node (node (lf 123705863954585) (lf 1117019166458298464) (lf 123705863954585) (lf 123705863954585)) (node (lf 936859236700815496) (lf 7453376406470775062560) (lf 936859236700815496) (lf 936859236700815496)) (lf 140204243271870) (lf 136350984929308))) (node (node (node (lf 614411) (lf 126455380754476) (lf 614411) (lf 614411)) (node (lf 11879686309) (lf 6272568601973985820684) (lf 11879686309) (lf 11879686309)) (node (lf 696403) (lf 130855172161606) (lf 696403) (lf 696403)) (lf 900803497418096664)) (node (node (lf 12013723795) (lf 1117002670965063734) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 87970862596116) (lf 105015777091735) (lf 105015777091735)) (lf 123709957996704) (lf 1008916276754251848)) (node (node (lf 120409073901723) (lf 8855392028460266979400) (lf 120409073901723) (lf 120409073901723)) (node (lf 13356277955) (lf 6493974574551758274586) (lf 13356277955) (lf 13356277955)) (lf 1974385) (lf 7379535382582227583000)) (node (node (lf 15235113123) (lf 1117024664687607914) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 104464611000356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3178765) (lf 900822184887795740))))) (node (node (node (node (node (lf 286725) (lf 119852807749660) (lf 286725) (lf 286725)) (node (lf 1315075282931302404) (lf 5903588682303826657288) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535388921925) (lf 7305703377987562766374) (lf 44535388921925) (lf 44535388921925)) (lf 3211535)) (node (node (lf 1155085) (lf 9372026947921477763116) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 6272586616372495335436) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 130856782774366) (lf 14295916691) (lf 14295916691)) (lf 1080947482513244184)) (node (node (lf 1220629) (lf 8265123229802647207990) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 828753600833699860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15504007363) (lf 136353670029396)) (node (node (lf 981886983751221386) (lf 8855446071655795523656) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 87971265249306) (lf 14161600707) (lf 14161600707)) (lf 7583957040) (lf 918817891968090136))) (node (node (node (lf 1597579) (lf 1144030862041055260) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 7305586267904576503816) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 104465013653546) (lf 6376005711) (lf 6376005711)) (lf 3309861)) (node (node (lf 1302673) (lf 7527172400960118521908) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 90169349013516) (lf 16040583343) (lf 16040583343)) (lf 64877494943814) (lf 810742494416699403)) (node (node (lf 954862087250813074) (lf 1035930175722225722) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1116994424628740248) (lf 104463537258516) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 16712081609) (lf 1080990361923141643)) (node (node (lf 4228112411) (lf 1117012568583127124) (lf 4228112411) (lf 4228112411)) (node (lf 954875284611965122) (lf 7674755346455666966554) (lf 954875284611965122) (lf 954875284611965122)) (lf 2023543) (lf 8486457120597125791768))) (node (node (node (lf 13221568645) (lf 139654620758044) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 93467615510536) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 114361021104176) (lf 1712209) (lf 1712209)) (lf 3342661)) (node (node (lf 3288473613) (lf 1117012566435643444) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 108861046964236) (lf 3959857203) (lf 3959857203)) (lf 1826911) (lf 136351522545716)) (node (node (lf 1253401) (lf 1144050657277231162) (lf 1253401) (lf 1253401)) (node (lf 1532077) (lf 7010483406417541988374) (lf 1532077) (lf 1532077)) (lf 130857655943338) (lf 136349642620952)) (node (node (lf 35736342749213) (lf 16644784218) (lf 35736342749213) (lf 35736342749213)) (node (lf 1646665) (lf 8781442900588476366880) (lf 1646665) (lf 1646665)) (lf 2089087) (lf 139648178307096))) (node (node (node (lf 1630343) (lf 1116994973712465964) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 6272559594774731063308) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556881) (lf 7674737351848366751806) (lf 123709085556881) (lf 123709085556881)) (lf 94567060045835)) (node (node (lf 14027071633) (lf 102266795671606) (lf 14027071633) (lf 14027071633)) (node (lf 3557064724) (lf 7231817312605183361044) (lf 3557064724) (lf 3557064724)) (lf 1144036915530023070) (lf 136351925231674)) (node (node (lf 720660063086346376) (lf 136354475016256) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1144019321196298398) (lf 104463671476246) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 140203907735727) (lf 8855247886883911794712)) (node (node (lf 123156108132496) (lf 9372026976508780085344) (lf 123156108132496) (lf 123156108132496)) (node (lf 99739700883462732043010058) (lf 114359947362336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3187075) (lf 1053941275965161500)))) (node (node (node (node (lf 548899) (lf 139646432968732) (lf 548899) (lf 548899)) (node (lf 12148056197) (lf 7305541231908302716936) (lf 12148056197) (lf 12148056197)) (node (lf 43985633050636) (lf 12349390886) (lf 43985633050636) (lf 43985633050636)) (lf 3326223)) (node (node (lf 81000834017446539126980612) (lf 100067638165556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 7305604284502109274124) (lf 3154468903) (lf 3154468903)) (lf 1744981) (lf 98959536390155)) (node (node (lf 46732801155093) (lf 8634085132875273601078) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 8781397857995132813332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1053968771877191842) (lf 136354072313867)) (node (node (lf 15944730714125) (lf 16644636744) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 91269800181786) (lf 1613893) (lf 1613893)) (lf 132507124760752) (lf 10201071640))) (node (node (node (lf 7158066364012550996100) (lf 136354072313884) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368229) (lf 7453178234893030866952) (lf 1368229) (lf 1368229)) (node (lf 7449731143) (lf 108863060230186) (lf 7449731143) (lf 7449731143)) (lf 3260711)) (node (node (lf 1433739) (lf 8855337974269622157364) (lf 1433739) (lf 1433739)) (node (lf 62126769446929) (lf 7453250294686092181516) (lf 62126769446929) (lf 62126769446929)) (lf 52232909840411) (lf 1035922479140667403)) (node (node (lf 30238650343447) (lf 9371846811632964010042) (lf 30238650343447) (lf 30238650343447)) (node (lf 34088820293658) (lf 108861583835156) (lf 34088820293658) (lf 34088820293658)) (lf 136355549855944) (lf 136355549077616)) (node (node (lf 10805829787) (lf 128657088397396) (lf 10805829787) (lf 10805829787)) (node (lf 954875284410613892) (lf 7453223284083444187168) (lf 954875284410613892) (lf 954875284410613892)) (lf 974951) (lf 8265123213309972791320))) (node (node (node (lf 11074183301) (lf 7822230229749414133804) (lf 11074183301) (lf 11074183301)) (node (lf 129204361732267) (lf 936849886690279432) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192781) (lf 12752191550) (lf 62128917192781) (lf 62128917192781)) (lf 3195211)) (node (node (lf 5435957257) (lf 128654940913716) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 5682272796012252938260) (lf 12282405043) (lf 12282405043)) (lf 8523604059) (lf 900819990092513334)) (node (node (lf 18143619751945) (lf 136352864206912) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244535) (lf 6272631657866327261206) (lf 35738356244535) (lf 35738356244535)) (lf 62129856929895) (lf 7527046284777389129752)) (node (node (lf 35736342732817) (lf 1117021365078933594) (lf 35736342732817) (lf 35736342732817)) (node (lf 44535120437257) (lf 12349341728) (lf 44535120437257) (lf 44535120437257)) (lf 69826907979838) (lf 1144050654995529752))) (node (node (node (lf 10268844169) (lf 109962706092076) (lf 10268844169) (lf 10268844169)) (node (lf 26391299309580) (lf 7305577262904345001996) (lf 26391299309580) (lf 26391299309580)) (node (lf 8855446076609906966728) (lf 108864805060676) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 83572212072472)) (node (node (lf 1812111379) (lf 981884780365217846) (lf 1812111379) (lf 1812111379)) (node (lf 12416622741) (lf 6272613642368306118676) (lf 12416622741) (lf 12416622741)) (lf 6510329888) (lf 119852807749643)) (node (node (lf 828750302635262088) (lf 17046683712) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362584112) (lf 111060741341206) (lf 4362584112) (lf 4362584112)) (lf 140203773452495) (lf 819738699360550936)) (node (node (lf 2885984291) (lf 16644915306) (lf 2885984291) (lf 2885984291)) (node (lf 129206509478091) (lf 7305676355290286866468) (lf 129206509478091) (lf 129206509478091)) (lf 3326211) (lf 100059853537308)))) (node (node (node (node (lf 1204357) (lf 136352864206876) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 5903624711100845686792) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724033677) (lf 7674737338654227218470) (lf 114912724033677) (lf 114912724033677)) (lf 3293463)) (node (node (lf 774698310208405636) (lf 1116994974249336884) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702699) (lf 6493974566855176880140) (lf 11879702699) (lf 11879702699)) (lf 5704810516) (lf 116553869918219)) (node (node (lf 117108257235091) (lf 139650191573046) (lf 117108257235091) (lf 117108257235091)) (node (lf 136901614297269) (lf 7231916391796985692180) (lf 136901614297269) (lf 136901614297269)) (lf 16577847527) (lf 136354475335776)) (node (node (lf 17594132414476) (lf 1144050658216755272) (lf 17594132414476) (lf 17594132414476)) (node (lf 46734412128261) (lf 891813891624452122) (lf 46734412128261) (lf 46734412128261)) (lf 64877763379250) (lf 8043681219631762702360))) (node (node (node (lf 2483101701) (lf 15435874332) (lf 2483101701) (lf 2483101701)) (node (lf 1368201) (lf 7453205256490795139080) (lf 1368201) (lf 1368201)) (node (lf 14966989007) (lf 936849889374634032) (lf 14966989007) (lf 14966989007)) (lf 3244331)) (node (node (lf 1695879) (lf 1117004869854134324) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 96766418878476) (lf 132503030849709) (lf 132503030849709)) (lf 423388398255423514) (lf 136350985707564)) (node (node (lf 100615582834835) (lf 8855419042361449857082) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325099) (lf 122055723565076) (lf 12819325099) (lf 12819325099)) (lf 60480320978986) (lf 774702701744455704)) (node (node (lf 10671579287) (lf 1117019165652992084) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 91270202834976) (lf 56630151028807) (lf 56630151028807)) (lf 16712130791) (lf 9371927857734559154200))) (node (node (node (lf 1105927) (lf 7527091331768779194412) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 108860778528776) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912858317001) (lf 936857586492899398) (lf 114912858317001) (lf 114912858317001)) (lf 3318163)) (node (node (lf 9731940489) (lf 8634112153373526245428) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 828744804740546580) (lf 12282388643) (lf 12282388643)) (lf 140202833862863) (lf 136351656796214)) (node (node (lf 101715094462613) (lf 136353669611584) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911309471) (lf 91269531746326) (lf 105015911309471) (lf 105015911309471)) (lf 110620845065368920025317422) (lf 8855211858086892765208)) (node (node (lf 87046200935750735069642768) (lf 131956428636256) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14027399365) (lf 7674728328156437577760) (lf 14027399365) (lf 14027399365)) (lf 140204310257855) (lf 954857684640038940))) (node (node (node (lf 106507) (lf 119858310889516) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 5682272791614206427148) (lf 97318390292621) (lf 97318390292621)) (node (lf 8855446076609906933904) (lf 111063962566726) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 819738704393715736)) (node (node (lf 12013707411) (lf 136351656181814) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 7231844334202947633172) (lf 34638307581975) (lf 34638307581975)) (lf 123710025113761) (lf 16644104256)) (node (node (lf 85232590831888008332066826) (lf 139654620758080) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 6051252716781923729434) (lf 4765294659) (lf 4765294659)) (lf 8855513644349823500462) (lf 1116992773347000344)) (node (node (lf 15235063971) (lf 1117021365884239974) (lf 15235063971) (lf 15235063971)) (node (lf 129207314800843) (lf 891813892295540772) (lf 129207314800843) (lf 129207314800843)) (lf 3260681) (lf 136351656099868)))) (node (node (node (node (lf 1335431) (lf 1035944469373550620) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 81372987424776) (lf 11745419427) (lf 11745419427)) (node (lf 112713499443340) (lf 122056931524646) (lf 112713499443340) (lf 112713499443340)) (lf 3244321)) (node (node (lf 918828891447050372) (lf 1035926877187342388) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819226795) (lf 7305631306099873546252) (lf 12819226795) (lf 12819226795)) (lf 117112082825364) (lf 229387)) (node (node (lf 117110136316053) (lf 1117024661197946934) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 891813891221798932) (lf 12416622745) (lf 12416622745)) (lf 1974503) (lf 16107044875)) (node (node (lf 2214846487) (lf 1117019165116121164) (lf 2214846487) (lf 2214846487)) (node (lf 117111747322053) (lf 107762474844186) (lf 117111747322053) (lf 117111747322053)) (lf 1859795) (lf 1117002668951797784))) (node (node (node (lf 4630814725) (lf 136354877718556) (lf 4630814725) (lf 4630814725)) (node (lf 1515697) (lf 6493992579054663139336) (lf 1515697) (lf 1515697)) (node (lf 16040714443) (lf 107763951239216) (lf 16040714443) (lf 16040714443)) (lf 3260721)) (node (node (lf 7600842271574581133446) (lf 8855392017465150701620) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174686353) (lf 999900281742016524) (lf 16174686353) (lf 16174686353)) (lf 122060489244874) (lf 98960341893131)) (node (node (lf 711652314142883974) (lf 139650460008506) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911276699) (lf 7305604289999667413014) (lf 105015911276699) (lf 105015911276699)) (lf 131407411765419) (lf 10200776728)) (node (node (lf 14966579351) (lf 123159932829786) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 93469226123296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16577781943) (lf 126454038577176))) (node (node (node (lf 581639) (lf 8486322023603420708908) (lf 581639) (lf 581639)) (node (lf 8633913991695816810634) (lf 130851011411976) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709085556937) (lf 13960151120) (lf 123709085556937) (lf 123709085556937)) (lf 3252619)) (node (node (lf 10805715081) (lf 1117021362528796724) (lf 10805715081) (lf 10805715081)) (node (lf 6863008549520194945170) (lf 6125012668180596998164) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1144037465621479630) (lf 1035930177937129530)) (node (node (lf 101715631349909) (lf 136354072313920) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200551833775) (lf 891813891356016662) (lf 140200551833775) (lf 140200551833775)) (lf 132507192090831) (lf 7379508360984463310872)) (node (node (lf 123705863905425) (lf 9371981940512506298464) (lf 123705863905425) (lf 123705863905425)) (node (lf 1663051) (lf 7674737335355692335136) (lf 1663051) (lf 1663051)) (lf 140204243140798) (lf 1144008871808172060))) (node (node (node (lf 1155211) (lf 16644407340) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 6493929530858903093260) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 114362765934666) (lf 6107603027) (lf 6107603027)) (lf 954846692946640920)) (node (node (lf 14161207443) (lf 9371846809433940754486) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 8781370836397368541204) (lf 105015642841239) (lf 105015642841239)) (lf 123709957996704) (lf 13422878792)) (node (node (lf 120409073868947) (lf 1117009269242888264) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 828750302701420570) (lf 13624713411) (lf 13624713411)) (lf 62129856716849) (lf 102264782405656)) (node (node (lf 8338730055520019054755) (lf 1144050660498456682) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478226456714) (lf 107763145932836) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3195149) (lf 136351924568092))))) (node (node (node (node (node (lf 548869) (lf 123151745286172) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 6051162634893771505672) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 96768163708966) (lf 44535388921869) (lf 44535388921869)) (lf 3244303)) (node (node (lf 42334217805837) (lf 1144050656337707052) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 828747003226963980) (lf 3288719399) (lf 3288719399)) (lf 14698569923) (lf 136349643497496)) (node (node (lf 29139004465171) (lf 119858981978166) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 7231871355800711905300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15504007331) (lf 136353669611531)) (node (node (lf 8043618172539877081226) (lf 1117015866312753224) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235342531) (lf 7305649328194964455450) (lf 15235342531) (lf 15235342531)) (lf 16175194321) (lf 954846689523925016))) (node (node (node (lf 1335443) (lf 14630469660) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 82472499068936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 7305793452179133595690) (lf 7449747535) (lf 7449747535)) (lf 3162407)) (node (node (lf 1433745) (lf 8265042163909842763828) (lf 1433745) (lf 1433745)) (node (lf 8781505959783715651750) (lf 7305658327697637818380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 64877494943766) (lf 819749699241558060)) (node (node (lf 7822230218758660702340) (lf 136351924617274) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1531963) (lf 7453367392674450538516) (lf 1531963) (lf 1531963)) (lf 2040049) (lf 136354877718539)) (node (node (lf 6375596059) (lf 123159530176596) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 122056126218266) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8523800679) (lf 8634031073187070640152))) (node (node (node (lf 10000375941) (lf 6715425585324827770924) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 96766150443016) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750412361) (lf 122057602613296) (lf 53331750412361) (lf 53331750412361)) (lf 3162439)) (node (node (lf 5435957261) (lf 123157382692916) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 111060070252556) (lf 3557187619) (lf 3557187619)) (lf 6510338139) (lf 136351521865739)) (node (node (lf 18143619768341) (lf 954873077803057216) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482925) (lf 7231844335302459260950) (lf 1482925) (lf 1482925)) (lf 129207784521898) (lf 1143997876691763224)) (node (node (lf 53330676293663) (lf 139652607492186) (lf 53330676293663) (lf 53330676293663)) (node (lf 44535120453701) (lf 882806692772347936) (lf 44535120453701) (lf 44535120453701)) (lf 69826438225983) (lf 1117019161626460184))) (node (node (node (lf 9739988966106397196292) (lf 1008900880973955116) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 6493920523659648335884) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178579089) (lf 108864402407486) (lf 132505178579089) (lf 132505178579089)) (lf 112159246352395)) (node (node (lf 14027202705) (lf 8486340043499488362550) (lf 14027202705) (lf 14027202705)) (node (lf 12416622771) (lf 7305604288900155785236) (lf 12416622771) (lf 12416622771)) (lf 1843297) (lf 1144016568389681163)) (node (node (lf 828750302635278484) (lf 15435874368) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1144019321196232862) (lf 107762206408726) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 140203773485287) (lf 1116991673835356184)) (node (node (lf 1008894837821472912) (lf 1144050659827368032) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99740291179273090748661770) (lf 122056528871456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3195139) (lf 1080962874132037660)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954873077803057180) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 7453115184498247565320) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082885) (lf 104464745218086) (lf 114912724082885) (lf 114912724082885)) (lf 3195157)) (node (node (lf 112709673787525) (lf 8486322028001467220020) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243499) (lf 7453178237092054122508) (lf 4228243499) (lf 4228243499)) (lf 5704925252) (lf 102258473926667)) (node (node (lf 46732801187861) (lf 126456051843126) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 6494019607249497178132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892455) (lf 136354072715354)) (node (node (lf 18143888187405) (lf 139651399532616) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734143692867) (lf 6494019610548032061466) (lf 46734143692867) (lf 46734143692867)) (lf 974899) (lf 136349642915864))) (node (node (node (lf 1089541) (lf 15033171996) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 84671522357256) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 122057199960106) (lf 7449862223) (lf 7449862223)) (lf 3309863)) (node (node (lf 1695883) (lf 1117002670830846004) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 93467883945996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 51683154083914) (lf 1035922481624170540)) (node (node (lf 3691192343) (lf 1117004870256787514) (lf 3691192343) (lf 3691192343)) (node (lf 34088820228122) (lf 111060607123476) (lf 34088820228122) (lf 34088820228122)) (lf 1925227) (lf 136355549110384)) (node (node (lf 10805829783) (lf 131955623329876) (lf 10805829783) (lf 10805829783)) (node (lf 954875284611965060) (lf 90170691190816) (lf 954875284611965060) (lf 954875284611965060)) (lf 7986798647) (lf 119856968712216))) (node (node (node (lf 13221666949) (lf 98967589650476) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498147) (lf 12349145096) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192777) (lf 891820490707484740) (lf 62128917192777) (lf 62128917192777)) (lf 3293515)) (node (node (lf 3288604689) (lf 131953475846196) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 6124994653782087483412) (lf 12148170915) (lf 12148170915)) (lf 123710025195727) (lf 1008906381149601846)) (node (node (lf 17593863946260) (lf 1144024264971190336) (lf 17593863946260) (lf 17593863946260)) (node (lf 69823350956091) (lf 6493992586751244533782) (lf 69823350956091) (lf 69823350956091)) (lf 69826572574827) (lf 7822194189957278826520)) (node (node (lf 53330676293661) (lf 1117024663613866074) (lf 53330676293661) (lf 53330676293661)) (node (lf 43985364631620) (lf 7305766425083811184672) (lf 43985364631620) (lf 43985364631620)) (lf 69826371108926) (lf 810742494416699420))) (node (node (node (lf 13490069641) (lf 1117002670293975084) (lf 13490069641) (lf 13490069641)) (node (lf 26391299260428) (lf 7453151215494289850380) (lf 26391299260428) (lf 26391299260428)) (node (lf 8265082710607389065360) (lf 114362363281476) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 774702701744422923)) (node (node (lf 1812127763) (lf 1008906378532094006) (lf 1812127763) (lf 1812127763)) (node (lf 12148056213) (lf 6493974571253223391252) (lf 12148056213) (lf 12148056213)) (lf 53332622835744) (lf 524299)) (node (node (lf 1269787) (lf 1144040757645852736) (lf 1269787) (lf 1269787)) (node (lf 4362584096) (lf 114359276273686) (lf 4362584096) (lf 4362584096)) (lf 140203773452463) (lf 7379517368183718068248)) (node (node (lf 2886000675) (lf 16644964464) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 93469494558756) (lf 120410282221763) (lf 120410282221763)) (lf 3178761) (lf 900819985864507420)))) (node (node (node (node (lf 1335429) (lf 136353132675100) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 6493920521460625080328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114362968260804) (lf 108862791794726) (lf 114362968260804) (lf 114362968260804)) (lf 3162395)) (node (node (lf 918813498284261508) (lf 900818886352961588) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819243183) (lf 828750301761896460) (lf 12819243183) (lf 12819243183)) (lf 117112149942421) (lf 119852807454731)) (node (node (lf 117110136283283) (lf 1117019163639726134) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639129) (lf 7453277320681902964756) (lf 12416639129) (lf 12416639129)) (lf 16040911015) (lf 136354475016203)) (node (node (lf 15944663597068) (lf 1117012568046256204) (lf 15944663597068) (lf 15944663597068)) (node (lf 97926090784102505085681668) (lf 12349292570) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2023651) (lf 109961363914776))) (node (node (node (lf 4630585349) (lf 15704342556) (lf 4630585349) (lf 4630585349)) (node (lf 1450149) (lf 87970057289736) (lf 1450149) (lf 1450149)) (node (lf 16040730831) (lf 12349472816) (lf 16040730831) (lf 16040730831)) (lf 3178801)) (node (node (lf 1433759) (lf 116560312827956) (lf 1433759) (lf 1433759)) (node (lf 16174686383) (lf 891813890684928012) (lf 16174686383) (lf 16174686383)) (lf 122610245066955) (lf 1144008871808172043)) (node (node (lf 100615985504407) (lf 1117012566838296634) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325083) (lf 130851816718356) (lf 12819325083) (lf 12819325083)) (lf 58830449360938) (lf 819738698689249304)) (node (node (lf 12819095707) (lf 1117021364676280404) (lf 12819095707) (lf 12819095707)) (node (lf 6912811079) (lf 8191102054232423186464) (lf 6912811079) (lf 6912811079)) (lf 16712130743) (lf 123155503644696))) (node (node (node (lf 73735) (lf 8043600165833586163756) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 111059801817096) (lf 129205167022243) (lf 129205167022243)) (node (lf 123709085573325) (lf 13289062470) (lf 123709085573325) (lf 123709085573325)) (lf 3285391)) (node (node (lf 10805715085) (lf 8855473082258443518004) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 7453160227091591118868) (lf 12282388627) (lf 12282388627)) (lf 140202833862815) (lf 102258876825611)) (node (node (lf 88520954929289) (lf 14630469696) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551866551) (lf 6494019608349008805910) (lf 140200551866551) (lf 140200551866551)) (lf 110621361578709332299202606) (lf 1116987275788779544)) (node (node (lf 87046201075363972919820304) (lf 16644833376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912455598217) (lf 107762877497376) (lf 114912455598217) (lf 114912455598217)) (lf 140203773386943) (lf 981879282806915100))) (node (node (node (lf 221195) (lf 1117012565898772524) (lf 221195) (lf 221195)) (node (lf 11611234469) (lf 5903633720499123699724) (lf 11611234469) (lf 11611234469)) (node (lf 8855446076609772716176) (lf 114362497499206) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 837753102634795032)) (node (node (lf 14161191059) (lf 109963377180726) (lf 14161191059) (lf 14161191059)) (node (lf 531458844581576742) (lf 7305631310497920057364) (lf 531458844581576742) (lf 531458844581576742)) (lf 15101313232) (lf 16643522571)) (node (node (lf 85232590957989897410068490) (lf 1117004871196311624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 6125039693076896153626) (lf 5033730115) (lf 5033730115)) (lf 9372026984762097385646) (lf 9371765728147973521432)) (node (node (lf 11476983971) (lf 1117024664419172454) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 12349374500) (lf 129207314768067) (lf 129207314768067)) (lf 3293449) (lf 1144014369366392860)))) (node (node (node (node (lf 1597575) (lf 1053958868151468060) (lf 1597575) (lf 1597575)) (node (lf 12282290339) (lf 5903633718300100444168) (lf 12282290339) (lf 12282290339)) (node (lf 114362968211596) (lf 96768432144426) (lf 114362968211596) (lf 114362968211596)) (lf 3277089)) (node (node (lf 81605370723245044590002182) (lf 1053941275965259828) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 7453205258689818394636) (lf 16040452267) (lf 16040452267)) (lf 117112082825364) (lf 16643227659)) (node (node (lf 117110136283269) (lf 1144050657008795702) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 936849887495585812) (lf 16711622837) (lf 16711622837)) (lf 16711999689) (lf 2031623)) (node (node (lf 4228128799) (lf 1117021364139409484) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342661) (lf 7453376403172240179226) (lf 112713432342661) (lf 112713432342661)) (lf 1859763) (lf 9371846792941266337816))) (node (node (node (lf 9463472261) (lf 136355146186780) (lf 9463472261) (lf 9463472261)) (node (lf 1450121) (lf 90169080578056) (lf 1450121) (lf 1450121)) (node (lf 14966972615) (lf 7453376415266868084784) (lf 14966972615) (lf 14966972615)) (lf 3309873)) (node (node (lf 1187857) (lf 9371900851529957670964) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 7305766414088694906892) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 122060489244826) (lf 954862086109429812)) (node (node (lf 819738705199775878) (lf 9371981919621785370682) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911211163) (lf 84672461881366) (lf 105015911211163) (lf 105015911211163)) (lf 129207851638955) (lf 1035911484024258584)) (node (node (lf 14966841503) (lf 8855446081551400173658) (lf 14966841503) (lf 14966841503)) (node (lf 1035937878814244998) (lf 7305703374689027883040) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1144050661371723958) (lf 128653061865496))) (node (node (node (lf 1122439) (lf 8855256905078282829868) (lf 1122439) (lf 1122439)) (node (lf 8633913990596238000266) (lf 5534689831825006821388) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178579145) (lf 14899675230) (lf 132505178579145) (lf 132505178579145)) (lf 3187075)) (node (node (lf 11879456905) (lf 9371999930721760002100) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 6272586620770541846548) (lf 1482805) (lf 1482805)) (lf 1008928926708908190) (lf 1035930175722176523)) (node (node (lf 101715094446217) (lf 15033172032) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551833759) (lf 936849887629803542) (lf 140200551833759) (lf 140200551833759)) (lf 132507192090799) (lf 98966247473176)) (node (node (lf 88521290481808) (lf 8855491120846208843872) (lf 88521290481808) (lf 88521290481808)) (node (lf 50033081294923) (lf 108862389141536) (lf 50033081294923) (lf 50033081294923)) (lf 140203706269886) (lf 98960341893148))) (node (node (node (lf 1269899) (lf 8855473077860397006892) (lf 1269899) (lf 1269899)) (node (lf 11879686285) (lf 7305586270103599759372) (lf 11879686285) (lf 11879686285)) (node (lf 745555) (lf 122059347443786) (lf 745555) (lf 745555)) (lf 954846689523597323)) (node (node (lf 12013756563) (lf 1117004869988352054) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 7231862348601457147924) (lf 105015642742935) (lf 105015642742935)) (lf 15101198496) (lf 136352864755784)) (node (node (lf 837756402512576650) (lf 119860189937736) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161584323) (lf 7010483408616565243930) (lf 14161584323) (lf 14161584323)) (lf 7584202832) (lf 1116994972370288664)) (node (node (lf 1351717) (lf 1144050660901109872) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 108862657576996) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3244301) (lf 1144016568389681180))))) (node (node (node (node (node (lf 548875) (lf 524316) (lf 548875) (lf 548875)) (node (lf 12148056227) (lf 6272523563778688778248) (lf 12148056227) (lf 12148056227)) (node (lf 42336231399437) (lf 891813892429758502) (lf 42336231399437) (lf 42336231399437)) (lf 3260687)) (node (node (lf 80999653353768227677749252) (lf 7379517383576880857140) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 7010456379322219577356) (lf 4228259887) (lf 4228259887)) (lf 14698569875) (lf 136349643530264)) (node (node (lf 29139004497941) (lf 8855419040162426601526) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 7453232284685629177876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15772442819) (lf 136353670062164)) (node (node (lf 18143888236565) (lf 126457259802696) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 90170288537626) (lf 14161633475) (lf 14161633475)) (lf 16175194289) (lf 981868287690801176))) (node (node (node (lf 1597587) (lf 1035947767908483100) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 5903651732698609958920) (lf 12416508069) (lf 12416508069)) (node (lf 5302214727) (lf 107763548586026) (lf 5302214727) (lf 5302214727)) (lf 3211559)) (node (node (lf 1695889) (lf 109963242962996) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 91268860657676) (lf 1450033) (lf 1450033)) (lf 64876689539094) (lf 819749693805658123)) (node (node (lf 954862087049461892) (lf 109963645616186) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638576050203) (lf 107762072190996) (lf 34638576050203) (lf 34638576050203)) (lf 1974473) (lf 136354878021734)) (node (node (lf 4228112407) (lf 1117015867118059604) (lf 4228112407) (lf 4228112407)) (node (lf 918844288368394372) (lf 130852219371546) (lf 918844288368394372) (lf 918844288368394372)) (lf 1040503) (lf 8855392002071987912728))) (node (node (node (lf 11074117765) (lf 810742495222071340) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 882806691161735176) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750395977) (lf 130853695766576) (lf 53331750395977) (lf 53331750395977)) (lf 3293511)) (node (node (lf 2214731785) (lf 8634085131775761973300) (lf 2214731785) (lf 2214731785)) (node (lf 3557187603) (lf 114358605185036) (lf 3557187603) (lf 3557187603)) (lf 8523620447) (lf 1144013269854748683)) (node (node (lf 13745439023113) (lf 13422362688) (lf 13745439023113) (lf 13745439023113)) (node (lf 12483723436) (lf 7305631311597431685142) (lf 12483723436) (lf 12483723436)) (lf 1071985919098699946) (lf 6641602569237720039448)) (node (node (lf 35736342732825) (lf 8855473103149164445786) (lf 35736342732825) (lf 35736342732825)) (node (lf 40136939708425) (lf 891813892027105312) (lf 40136939708425) (lf 40136939708425)) (lf 69826908110942) (lf 1117021360649748504))) (node (node (node (lf 9740205138888510980100) (lf 136350985093164) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 7010429357724455305228) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085524113) (lf 114361960628286) (lf 123709085524113) (lf 123709085524113)) (lf 123154362793995)) (node (node (lf 7674638256168252833928) (lf 1116994974383554614) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170917) (lf 84672327663636) (lf 12148170917) (lf 12148170917)) (lf 53332689952801) (lf 109960223064128)) (node (node (lf 828746454143238280) (lf 16107044928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1144019320927797406) (lf 7674737329858134196246) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 140203773485263) (lf 9371756720948718764056)) (node (node (lf 123156108083344) (lf 131956831289446) (lf 123156108083344) (lf 123156108083344)) (node (lf 113813212455107) (lf 130852622024736) (lf 113813212455107) (lf 113813212455107)) (lf 3219847) (lf 1144013269854748700)))) (node (node (node (node (lf 1106053) (lf 1008916274136809500) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 76974940848136) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 107763280150566) (lf 114912724082829) (lf 114912724082829)) (lf 3162391)) (node (node (lf 112711552868493) (lf 8855256909476329340980) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 84671790792716) (lf 4228243495) (lf 4228243495)) (lf 5704925204) (lf 4295196683)) (node (node (lf 83418980732527781374738436) (lf 131953610063926) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416639157) (lf 7231889370199221420052) (lf 12416639157) (lf 12416639157)) (lf 61029808136231) (lf 1144034160575987723)) (node (node (lf 144131132739452940) (lf 1117024662405906504) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 46734412128323) (lf 7305676349792728727578) (lf 46734412128323) (lf 46734412128323)) (lf 811059) (lf 1143997876692058136))) (node (node (node (lf 872488965) (lf 1035951066443415580) (lf 872488965) (lf 872488965)) (node (lf 1450151) (lf 6493974564656153624584) (lf 1450151) (lf 1450151)) (node (lf 14027448523) (lf 882806693846089776) (lf 14027448523) (lf 14027448523)) (lf 3326247)) (node (node (lf 1302663) (lf 8486421107193269551156) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 828759097855049740) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 51683154083866) (lf 1053936879865249836)) (node (node (lf 3691241495) (lf 1117009268303364154) (lf 3691241495) (lf 3691241495)) (node (lf 32438948806682) (lf 8781559987581718446100) (lf 32438948806682) (lf 32438948806682)) (lf 61030076604459) (lf 139654620831870)) (node (node (lf 12819112095) (lf 16644735060) (lf 12819112095) (lf 12819112095)) (node (lf 4899528771) (lf 8191093047033168429088) (lf 4899528771) (lf 4899528771)) (lf 974903) (lf 8855419023669752184856))) (node (node (node (lf 13221798021) (lf 9371756731943835041836) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 104462731952136) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750363153) (lf 936856486981271620) (lf 53331750363153) (lf 53331750363153)) (lf 3342667)) (node (node (lf 5436088337) (lf 16644472884) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 6272568606372032331796) (lf 12148170899) (lf 12148170899)) (lf 140202833862875) (lf 1035927978913873974)) (node (node (lf 88520954929301) (lf 136353132675136) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823350956087) (lf 7305649325995941199894) (lf 69823350956087) (lf 69823350956087)) (lf 69826572574823) (lf 8264916047727113371672)) (node (node (lf 53330676293657) (lf 9372026973210245202010) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912455614661) (lf 104464342564896) (lf 114912455614661) (lf 114912455614661)) (lf 140204310388959) (lf 819749693805658140))) (node (node (node (lf 13490135177) (lf 1117004869317263404) (lf 13490135177) (lf 13490135177)) (node (lf 97318390292645) (lf 81373255860236) (lf 97318390292645) (lf 97318390292645)) (node (lf 8855378520966094717072) (lf 122058944790596) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 810731504870522904)) (node (node (lf 10134659219) (lf 12214337590) (lf 10134659219) (lf 10134659219)) (node (lf 828761849185206420) (lf 828750302298767380) (lf 828761849185206420) (lf 828761849185206420)) (lf 53332622835744) (lf 126452897726528)) (node (node (lf 50031738724379) (lf 136355146186816) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738289045536) (lf 122055857782806) (lf 35738289045536) (lf 35738289045536)) (lf 9372026984762366017742) (lf 100065759117336)) (node (node (lf 11476967587) (lf 139654083887216) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 7305703376888051138596) (lf 129206375243971) (lf 129206375243971)) (lf 3211529) (lf 981884780365135900)))) (node (node (node (node (lf 1597573) (lf 1008922871206674460) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 828743704423596040) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 936861435992506508) (lf 8781541983078813581350) (lf 936861435992506508) (lf 936861435992506508)) (lf 3195163)) (node (node (lf 7527046280383705464964) (lf 981883680853590068) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 7010483400919983849484) (lf 16040468655) (lf 16040468655)) (lf 14295908548) (lf 123154362794012)) (node (node (lf 99516071190661) (lf 9371981917422762115126) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622839) (lf 96766955749396) (lf 16711622839) (lf 16711622839)) (lf 9076870067985174806694) (lf 136354475368544)) (node (node (lf 17594132365324) (lf 1117015866581188684) (lf 17594132365324) (lf 17594132365324)) (node (lf 117111478853827) (lf 104463939911706) (lf 117111478853827) (lf 117111478853827)) (lf 2023635) (lf 8486403077401597247512))) (node (node (node (lf 2483134469) (lf 2031644) (lf 2483134469) (lf 2483134469)) (node (lf 1515685) (lf 8191075019440519381000) (lf 1515685) (lf 1515685)) (node (lf 13893198023) (lf 104465416306736) (lf 13893198023) (lf 13893198023)) (lf 3211569)) (node (node (lf 1695903) (lf 8486457135990288580660) (lf 1695903) (lf 1695903)) (node (lf 16174686381) (lf 936849886958714892) (lf 16174686381) (lf 16174686381)) (lf 122610245066907) (lf 819754091852234763)) (node (node (lf 100615985488019) (lf 123157785346106) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824107) (lf 5903651740395191353366) (lf 12550824107) (lf 12550824107)) (lf 131407411962059) (lf 83567178907672)) (node (node (lf 14966579355) (lf 1117024663211212884) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 6494019613846566944800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17114783975) (lf 1117015863091527704))) (node (node (node (lf 188423) (lf 8264961094718503436332) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 114358336749576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132505178595533) (lf 999907981276201030) (lf 132505178595533) (lf 132505178595533)) (lf 3309935)) (node (node (lf 11879456909) (lf 9371981916323250487348) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 82473304375316) (lf 12550824099) (lf 12550824099)) (lf 140202699612367) (lf 954865381221548043)) (node (node (lf 101715631349911) (lf 1035947767908483136) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200551866543) (lf 7305703369191469744150) (lf 140200551866543) (lf 140200551866543)) (lf 132507192090855) (lf 6715425574329711493144)) (node (node (lf 87046201075363972919787536) (lf 139653010145376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490495625) (lf 8191237162221244547104) (lf 13490495625) (lf 13490495625)) (lf 140204243271902) (lf 1008900880973791260))) (node (node (node (lf 352267) (lf 1117015864433705004) (lf 352267) (lf 352267)) (node (lf 11611234445) (lf 6051207673089068548108) (lf 11611234445) (lf 11611234445)) (node (lf 1728595) (lf 122059079008326) (lf 1728595) (lf 1728595)) (lf 837753102903230488)) (node (node (lf 10403111059) (lf 8855337975369133785142) (lf 10403111059) (lf 10403111059)) (node (lf 531458844581576726) (lf 7453205263087864905748) (lf 531458844581576726) (lf 531458844581576726)) (lf 15101313184) (lf 16644137024)) (node (node (lf 120407194820755) (lf 116561655005256) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033746499) (lf 6272613645666841002010) (lf 5033746499) (lf 5033746499)) (lf 9372022478413690945710) (lf 837753097870065688)) (node (node (lf 12013887651) (lf 1144050660230021222) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 7305766427282834440228) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3326217) (lf 102258876825628)))) (node (node (node (node (lf 1204363) (lf 1080980466318344220) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 6493929528659879837704) (lf 15503515811) (lf 15503515811)) (node (lf 5436465227) (lf 891813892698193962) (lf 5436465227) (lf 5436465227)) (lf 3195173)) (node (node (lf 1187979) (lf 1080962874132135988) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 87970325725196) (lf 12819226791) (lf 12819226791)) (lf 14295793812) (lf 16644136988)) (node (node (lf 810731505810817156) (lf 900822184887844922) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136901614280857) (lf 12349243412) (lf 136901614280857) (lf 136901614280857)) (lf 2040039) (lf 2031751)) (node (node (lf 6375612447) (lf 1117024662674341964) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 7674737332057157451802) (lf 117111478853765) (lf 117111478853765)) (lf 1728691) (lf 1117004867975086104))) (node (node (node (lf 10000343173) (lf 136355548889116) (lf 10000343173) (lf 10000343173)) (node (lf 1515657) (lf 91268592222216) (lf 1515657) (lf 1515657)) (node (lf 16040714439) (lf 108863462883376) (lf 16040714439) (lf 16040714439)) (lf 3350935)) (node (node (lf 1140957193) (lf 119858847760436) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 104463000387596) (lf 1466419) (lf 1466419)) (lf 122060489179290) (lf 981883680853491723)) (node (node (lf 819742003801809030) (lf 1117021362931449914) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 855786745484361882) (lf 6493974572352735019030) (lf 855786745484361882) (lf 855786745484361882)) (lf 130857656139978) (lf 1053925882802176024)) (node (node (lf 8191210140627843104918) (lf 1117015867520712794) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035941177416278150) (lf 7453277327278972731424) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16712130745) (lf 131951596797976))) (node (node (node (lf 1237127) (lf 1116992774689177644) (lf 1237127) (lf 1237127)) (node (lf 8633913991695749628042) (lf 5903624713299868942348) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724066449) (lf 15973417070) (lf 114912724066449) (lf 114912724066449)) (lf 3219847)) (node (node (lf 14026940553) (lf 9372026952319524274228) (lf 14026940553) (lf 14026940553)) (node (lf 3557179428) (lf 6493947549655459119124) (lf 3557179428) (lf 3557179428)) (lf 1144037465621479582) (lf 1053944576715079738)) (node (node (lf 101715631349897) (lf 1035951066443415616) (lf 101715631349897) (lf 101715631349897)) (node (lf 860289795624386718) (lf 12349259798) (lf 860289795624386718) (lf 860289795624386718)) (lf 140203907735783) (lf 8486313005409049673752)) (node (node (lf 1008894837821472912) (lf 1117021365481586784) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 50032947060803) (lf 8191246169420499304480) (lf 50032947060803) (lf 50032947060803)) (lf 1148553160883421374) (lf 12080021532))) (node (node (node (lf 1400971) (lf 1117021361991925804) (lf 1400971) (lf 1400971)) (node (lf 11611185293) (lf 82472767504396) (lf 11611185293) (lf 11611185293)) (node (lf 14698586323) (lf 122059750096976) (lf 14698586323) (lf 14698586323)) (lf 1008889888475185176)) (node (node (lf 14161240211) (lf 116560447045686) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 6272640663966070390804) (lf 135802505322647) (lf 135802505322647)) (lf 7181492323) (lf 136353133191244)) (node (node (lf 981871590588432522) (lf 1117012567777820744) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 7231844337501482516506) (lf 15235326147) (lf 15235326147)) (lf 7584202800) (lf 9371783742546483036184)) (node (node (lf 29140078338053) (lf 5460866824533992112136) (lf 29140078338053) (lf 29140078338053)) (node (lf 8634058124478159274122) (lf 114360215797796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3293453) (lf 109955995140124))))))
set_option maxRecDepth 524288 in
private def p22401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa8c2eb4d4986e60eda6a3c0b906bd351602380d51a5f09fc0494d1f8baa0a8c1b34d1b8be20192319c2490c66019267ec37f06fa1682674c06519d2191232fc285018600dc134865e99f3038c236430b81de04ea181c3030b320c2a678c2610802025a677ccfd076d05ce0d281728cbf01cc67c464780e6191a316c0590c5919760608cf08bc7016c2f1465b833633ba004c287001119660cd8d2e8c27066c30946578842346a32ac0731a3d019e02a806680cb0154032417180ea05c2109c0590425022e039808a849301dc124417580ea05d21dbc05b076d021e039808687cb01e41f2421780b2085a10cc059043104c602b813087c701e41f1408980e60222329c44b0811188632d86208c03197430045e18cba178231fc63f0cb1194631f86508c8718fc32146418ca6195a311c6530c45187632a861c8bcb197c2f2461f8cbe19022f5c65f0c3d00362f5800c8bcb179400645e18bc200320e8c0c700aa0742670c05919c1191607680570c8903ae0cc80ea997f01fc65f4cbb80fe32ea65ec07f197932e603f8cb8994b038c65243f781020fda04dc07b0135025e03d809687f302041fc43fd81020ff2112c0610449097e03f825e84af01fc12b425980fe096212dc07f04b5324e03f8c9284bb01fc12e43bb80c60eea09cc05f0271050602f814080e30174038409580f60252049c07b0125026603d80988277017c09d4c8f80fa323a0bfc07d02fd05f603e817c830701f40c143bd80c60ef21dfc063077d32c61c08cb0991301846444d09854634220a9c1531a8107460e88064943328640c58a0c81d701d4075818702e1350e283802a9a8303bc09ec05f027934fe2b482a49a0303246804d3d81aa077269dc1ad027f017c09f4d39850e03341b482ac903b068c02c82f310390f0603183c09a6f06c42714d358ab21772699c0e308dd193e31f864e8c2b197430a4d3180e6030c1348037010d34be0748145026134b601383aa9a5703c40154d29835a02ea693c1330201325603f8c9487ab010c1ea4607853a15da10ac05904290276303809c9a4b11f464b47f7886602ea323c64701151fa63f4834f0fed348e15a80ba8c2f185c2f64d21862a0c12670c28b19c1192e32f864a87f702041fd42b9857202ea1ffc08107fd0006179800099cb33941ff4d1f805e022a68ec22f0b1518ce2f886329a33107c02a83771a31346e02a8d1987920eda672c01d0175182e305809c8c03180404e462d99ca08522ffc5ff0c5933ae02a803300c9184e0a480c7050a0002004c3690561000602a80010ca618b41098009000633aa000c0550bea184c00045e7801a02742f385e49a2f06e41824cff81de22e602f81bb0275192631f86488c8f191c04e46038c0602720e8cd0303a1207607681308f4b11f426284ae8ec30a541b2424780ee091a2ffc6530bfd09ee03d80d704f633fa39fc73f0ec222e408487e28e7f1cfc083810b10391cfe3d2810d0e7d1826304809c9a2b0b0c1704d138b4e344626385ca9a1f035466d4d0d85860caa685c4cb10e9342621a80ba8bd3034c2f44d0781b60772682c2c305bd18c632e86308c53196c3144d038c3617c632d85f09a0301646804cb5807e32d2680c03100c917ee32f85fa8c6b18d41574cff808e024a67dc05919f533c60cc8189013a0224323c6010cba17e2312c0c304d20aba2f4c07b007a024a2f1c6250c5a178c2f485ed0c8e33c2302c605013933c6678806685f306e402f82f9027d33f631686530c8d33ee0f6821480030194000813099f3021c1568cf78bf6197c31b4cf5810233ce21780ba996702743038cb3026118f62f4863c99e300141db4cdb80f6336a307c65d0c1d05ce02b817299df015c01980c7029233b60328cdd813a33742f64ce799ce1892322c1a1026118ae32e86248c3310e427146178cba19122f3c65f0c05060603e818082e703b404e86010c06178c2f386190c2e074c26281728c23184432a862a99d704c40328ce98c1e339e32e85ec8c1b197c3064ce380fe338a657c081195d3396316809d0bd21822671c29b04b5061603e818499c307b4109418581ee061266fc2ad0c6b027431a8cdd8cba180266dc045012533662d285c886c701f40c2436186c602d41b04cd78abe176266ac39b092d334e22684e899a305bc0c84ccf88f2123a666c5ab076a128a665c5a90b9533260e7836c998f07341b64cc5825a0bda661c5b10bb1330601280270a1532fe0fc829d04b112962d7812d094932f614d825699770a6412c447587e21052235c46b014e11d217ac5a9069e0bd2560cac104d230ea65cc1ef04ea095a64cc381193132de05180a709b90ee603183b8996b017406d815900e132ce32a861083e702b4059802a83e307c40f985a09963018c21b83b8995f10e41ff4cad81b606b40aa81dc995703d42444ca9836213720f3c0a1015e078a0f0c1e701460782653c5b10b8132962798ca3886611ca650c0b503c5327e07082bc993b16c42db852a99370a5c2ba4c99810210dc1fb44df81020dec64c44db89be02dc26d43d580ba037c1ea80709933103421783f6992f0f842564c95853a096a649c1f504ad32461f084b088b3116423380ba86330c642e04c8f81fe05fa646c481090600aa645c2a90b050ca6164834b065132260fa82990449321e262847d09593216224844d132d) (q (ReplayFast.packedGroup 6 0xbcc36746799c9e1a0433c868915de0c5c341468980c6017452c83c918ed1a0e05780a103ca017c02e85250d061a245128a35025a1b22344c06300be0f245b4814917b91a0e33f844d0d0519e62948e4f015e028402f867916820c5c0f286890d9639460968b489c9f0c845a0468196820c843404e4d80c6017452d850f14a53206057806300be2db463a82f30a1e319c68f8c808d032d0405980af0142018c030805f00ba0794294823b046e147c292847314ae2db460c8c7517fe2f8c62181490d120a1433086810766196a725c0b3015e1382724cb51147a05245d64e4780c2017c02e8a3f16a605245d94e4580ba2962665c5a50a9e171a577c0b3015e2bba5a0c0b3015e3174577c5c10b621382569caef0292052c5694aef95de051c5a046f9815e02840ef46cd869e332a364c6cd039e1b22344c6f90cf2073c373466f8d1219ba721c06100be0d54168830c8ce30bcc3384e418d020ed433c4e3f88f23332565c0b301422b2a71ec10b199d38ee142862c8bc7178c10a4e398b36167c0fd4e3784be38d61a182589c6707a4718c291042938be24b81249c5b00f406980709c57323424d4e29887e0eea713c37b07ed19362dc85d88c0b0a240618604896f12dc1b1464187ca154c320864c916b03540494819871216823efc0a1013e0dec026802a829f053c09d475d81f6050235ec43b0a6e0e241fc46919b56106233dc67b0d221cec08588188d23041c08687a08cf71d743ef8109116919be334867b021a19ba344c6bd0d12042c34846bd8212041c35e44af82de12ba712c085032d388e2af8e218b6e175a70fc5b5062e170270ec47f09e612f46cd8dd29c3706bc6f24e1987e2106a205c0850815385e27f85309c2b0c6c03781669a5b004c6964e138092026a6b8c08100fe35c2708c4c309d9335e040807b083116b60848cce8b2716b427f859295c316dc66b4acb8b0a11ca548c5970b812a1e5488ae1064e2b2a304c2c10aa9179e16082e08aab041c17043df8aaa190430443dd87ba0f7c2f34a8194e62a041798a86959701ec03e8acb15c1383e040807b08c2106256ec08100fa133c25f4a9180fe2b74548818903162baa548cadd00f601fc531818715213826040807d1c1133162d78cc49c1b04341704e0988fe1302565ce0905e62b2c59b818d14e5382e28885a09c1301ec03e8b7515b606345404b77888615f256ec07b00fe01f45418b77031a2b72578c08100fe35da570c07b00fa299e5338ae0952f2c8c0c58abe94cf299c578818b152d2b865708b7c9c0f11cc20c4e0586960db2701c01f01520502700c47b091d2b86570818d150d299e0c3818914cd37fe0c58a9e9bfb154466c41f783ee07e42d04dfb89c2028c23845e180b207a42f04df9818603345014df783d208026fac1b5067a05f26f9c0e11be306bc05d4def81c206c405d4de7887e0efa137c29304de31260f7825698632f1c6188c49035e379a6f6c04100e137ae154836a966b2c442978b349bd30a141448b0a82e30f2c5b240ed834203b40b84de7852a0d7a6f2c07f053602ea123c26503da091a6f1c04f005537860f58267048d377e28185bb0b4137761ba83731879092614181eb04c60922158c57b0561376e0d980f702811aae21b86aa9bb306d419e829b06bd375e19e8cbc862716d418985c0825303c40be41238252004c09147258736127a391c47f19a91bc623f84968d570e041dd43ad88f2124215cc3ad05721aaa1d6c72500e601dc13586f10a4a0aa439143a38746005c1d64dd581b2025a16fc2c105bd374e23f84988967132c2594dd188fe1272196c34d0659373e03980771b813736037816a9b970b2c1774dc987e212ea6d8c07500f236c26e3c29b06c937160e784f08d8311fc25d42b980ea01dc1a183450d810ace15982b89b87158c05d4dc1855209aa6dfc10d032936f622184f4896301d403c847d09611b761a4836c849f093c2a046c18dba1b04197c2c3065d36ee0f782589b7301d40398db7839a064a6dac43308d202ea6d9c43b0ae536c623d84b0885301e421486009b5f01ec06a80ba9b5b012404a4dab87f60ffc1bd841c9aeb038c6ba4617876e185c0334da98362038c3fb4da78a0214fa54ecc3f14670f1c61d4a0d941a28cc05f8a9c941b031c0608a0c9b4b01f426984cf0176368e00c817e9b4306cc07b817c9b3f12dc64741d186d206740e84131834e0bcc098463381920a2c0f686329b3b12641d54d9b81e236660d5817c9b2f05f40c080ff097536560dc813a9a8714246a14d93895213726c8c43309c1363e28585a09b1b2cb40a38b6a9b170a5415e4d898b72175a6c3c1af03b90e161c283830b411846179881d0c22084a670c2f301d2338430881309b0b33f41d24d838ac2175a6c0c47b095935fe0f48ceb19ce084a6bec05f037202ea6bdc4f303c935e62b385d69aef15642a14d2980be34a26bac4f303c535ce0de835e9ae314042a24d6f8ab602ea6b6c0ef028134260dc805f1a1135ae67e83a89ac311046b042fb85fe0bec2d04d69887a0f026b3c43d077d340e68181d29acb0de46b1c43d077135862ea8d589abf10c46ae432b85920caa6aec3790771356e01483a69ab30a8c2ba4d57804a08326aac1bd09b9352e6a5835e9aa70de41e0463384ca00bc3194d51837204fa6a7c1f1041935361bc83ba9a97) (ReplayFast.packedGroup 6 0x17cc318861d03a6192c1a1812917220e9c0c484131565192e0308c0514c20d1c559832503122e4419c8c1d05163782095c4a30e2200ec2f8863300c203240958c0b1766391c11b819b17d200cc03285f30c3a074c0eb8369181a192c1a1833514c22e2c0c48aa68c9702c4057806102520d7c5c582f119d117c6279855318b904ae01d83cd14c61004206864b082609842f8812b00f22b12325c03b079a298c388846114c2192c1e683b50e320aa4377851f0e55192e1e1801d001e198c1d385f1850a1004206812b15722a7c5628237084e196c551412b850a032402f8053005e022c2fe85f10c5201945088149046e2eb40f483b30256084a1e6c4a30e220f34031860318a90f3601d805f00c62da438884a30c9613cc5ee8149018e315431983cd18d600d4032805f00c62da42798bdd033605240638061182a02cc05880af0142014c00e85ed0be618740e981d7047630fc142861306d20bc463283671a3e133c6d28c79174210a40c48c731586103c1fb43cd88860e2c1e6472b8e560aa43794a65805e33a2325c06318ae18fe2a984f68c17317411d8c4480771c44251803b07c6180e27e855382b6006400782eb023d0f8e02e8a4c8077017452687111c8a00ec05083c3016611bc2bc84f3015e018c030805f00ba014c00e8a53144a28fc51a819b0d4a283c03980c114c629441b985890b0a29147268a5b050a10ac301860b07be192c31f85c30aa614b427183f90952295420383e294c70f0c00e800f074d1a96050800f012900ee38884a31c8a13cc05880af00c6018402f805d00a6006400784010d4a08dc5298a25147e28d451e8a51033600ec11d8a45050a033417583b3141e103c5308a55023e09841a18079084e0c5466f835f06d2293a1d9c28503d209a41d94a618142003c04943b38c8e022c1d985fd0c520852352c4a3046e104c02e8019001e08ec1758a610686047c53186a114d209a451e46a18d420c542f386a494c3128c3888e45081a0bac209846114c2128c11d8237078629941758019001e0c8408f4a65993a29942954a6980ba283a532c2eb016202bc00c800f0036047c1a3831505020d7c12f85650bb1298e02e8a4494c302bc09480b314c2125426084e294c30064007812694bf16e47214a5d97a20f245e94a27815e02840ad81de8b1b16341704a1380c6018460a44a380c6128c5954a0d88260252388c6330cf21c4a251c6af078e18cc1e184a30ce202cc050806108e62b2c3028b211606143c28d87108ce30f2459844a387861abc1e383c916662cc405980af00c6018402f805d09e62c9c5848ad715f2058c0a48e410946374c24c84e30b2e166c2cf85170baa2c8c18686708d5f017450d463389ca18ca32ec3b304291956030805f180a30ec6238b5917e210342158291188201e432d4641851e000231bc23b188518d610a82f1190118ce19384e88c0b02cc050846d080211cc2c48579159601843028b0516522c4c21586330c6e2c942078a6900e6079c31a8269046e2bf231bc061160a143c148842b01660284236840108e615e4058801b06ee1904296852f1c6a2c3a319c061160a2ca42878291085610042bc80b1003618cc59283770c8214b4297825f161d18ce0308b050b122c4c0648b29052210042bc80b10036103c53480730c6e095c587826519f617fc32a4605880216242bc840d082628343578b2d141a02c400d8079084e18dc12b86050df2050c58b8a6f166a18cc5884637815e0284029801904c205f40f1863515da299458c8adf005e0a4432e463580be014c06482850c6a0abc31b85fb0caa297c0cd8a5c8d5f02bc050806100be014c00c8b01159a2c1c53080c91bd2109c01786af04c2191c0be81e30342066c5ba46af80c22c2c58380b10036095c2a18aff04ca14bc3574a0d815e0284030805f00a60d0c0f1860515d22c045668b0714c2031c0cd8de900f2109c01786470cba099456d833915fd181602f80530c0a2b6458c8afb165e29c406482850292066c03c8427005e33b2302c05f00ba014c2158a13141a2bdc56a8b1514da05240cd8073005e1812509c50f052210ac058805f00a6006c03c83770c8214b42978259159e298c5868aeb005e02fc0a4819b0c0b01942f8860494232d7c0a48bca94030f1c62744a3803a003c1d4432780c60c9c2518c548d130d0c0be44a3894628043444a0394062e040c58a9a940706340c38a8a9403017c02e81e702c51a262518689064e19e4031805f16d22cac0a3868489470c9c33c82eb02061b0c17085910b1a128a36dc06300be2d1c0a38af48d9f0fc429f4689864e1a0602e806314a50c9e2268679064e1caa2afc1e91c750c9e1e283c900ba0c9c528444f815e368a193c01d001e0f0c19383a8888b02c40578366864f0f24222844f089a110c05980b1015e017c02e801b0d1228945268e4b0b8613746e986810d9e390c0948a2d00ea06841ef85590abe175412f8a4f14860c9c1da86da87bf018402e8a3f00a6296c726829107bd1b3e030805d147e017c51286cf149e17544ffc23b0b151b3e1a482f315c20ed4367468180c2017451f805f144a16e42e785b70ba639343408a4e8d971b2c50989ff03122842365c6cb1406062c51346cb831a061c50046178d062922001c00b0006185a2c9c2c10b251b262d385ca8d070f241e58c4c8d03))) (q (ReplayFast.packedGroup 6 0x109c1bb80628117017401d810300be058433085ed0c1e17bc00083c9006201840298bc916ba302432c819b01d20ebc1d880638bca0844300401b80020f1c628400180c63154031823b187e0f0c075800100761a0403180c9034a051c00d8a13050a34042f685f50c5618f411b8bfd03d2085428680af0142003c0498261055e15e40ee83210a55022600e800f081a137c6e983a4803706940a380c900620f0c0318a131a0217b42f7860f0bf608dc561801d001e006c20083a68037018c00d80890116062c211826104ca043c5c28dd717d50696031805f16d104c6050800f1419021e13481e9050a021c2fe86210c5237dc10982dd05e20c8a043c269010d043e031805f169e2fdc074813081d71a04031803b0002043c075417585520dc2087c23b00c602c4057806100be014c54e80c916d230540a380e91a020a142f6860f0c2a04c463281e709e6180c63b8ba1034a01d4322860105e213241af832502e903ae63583cb18e900060318001178e03ac11d8bbc81db069c32040eb8076018c02f8001168e03a40308bb1178e040c34086db015e006468082850bda18c43078131179a03ac0768a9b140637d40be8bb9064a091a076c03b0d020004031805f168e03a408186db00c22ec468085ed0c1e04c42fa863d050a0324050800f012609841b682ac81d7018c02f8b4701d2040c36d8061176234042f685ef0c1a17ec06480310786043c24580eb17b603b45e88391071a022454d82371752178403c8665081e2f62076c063003a003c1d284010826022454d40eb80c60f0c00e800f08860f2c1d48a5c8183139419340099a020a1466e4001801213f4004827f00021a0401d814b018e00c405880af00c6018402f805300ca17b430786150182304c5b38b9f0cb2061c076881d05e20c941af8c6281831a0401d814b064e19fc190871280031a0401d814b018e018c03080eb0182066c0f68aa504762ac430982f105160a140008abc851702c4057833506bd09fe00486810076052c081806300be01746298161064e19fa0f6c03b031a03ac060819b0d02052c0638031015e018c030801903da0c9c609817d06720cd46148c63051600020f6c19b018e154a060c03b00c6017c5b38a7d064e0302075c0af014200640078689012503060c68696801302bc031805f003200240cd8199033a2cec2f98b6080130f0c05980a103da11b420084730d0200ec13f85890af2052c0638031016202bc031805f00a601942f685ef0bea183c30a85fb0c7a030453e8ab10cb200241788abd06be0cd419280eb151509fe05980a1078607b4239846d0d0200ec0a580c70062003c209840f00ca17b42fa863d1a5e16242bc80c70062018c03080530b0a09fc3028c11182e0a242144605818e02840078285055e0984049427f80c630f403c806300c2017c6018b5718722fbc0748ddd0bc107b6340803b0296031c01881ed1a36186a0f6c4e50d0200ec0a580c7015e018c030805f0032074c0c681ed154a280c53e817d066a0ce455e8ce1155107b6050800f012a104c20780a1001e024c0c3814b018e00c4057806300c2017c029801904ee09fc1a1817d173a2e145c78b9917122cec1ba8ceb01d207b42f7432789ce0c9a060c18d018107b603b81ed0bc9030606080888c0702bc00c85f3866a05f22f8c2f30c25154e0a48d0300c9108e134808a876707a41094279848a0ca20d4c54f069e33620b9ca1716360f2458e403b8076017c02e827902e617c40d485f30d0106a61e681a900c6284c261805f18ea30fc5b48423050a08dc5fe84f5144e2f7427386670cb506a602f83c909422db20b9c2790076130c02f86030c2205cc0d4863f15ad06a601d84a10c0600ec13c861102e6130c031863f165505ce1e180b1015e018c030805f15960ecc5958c3f16d2305463c80c9050a06a4216855317ba0524309800105e231941af834306660cd45308c2b17422b0c03b818902e50ece1e18acb0166028423683c70c0a154c31983b300c2017c2508b52876703241e3840100be014c2508b4916ca067c11b841316a229fc01983b28c670f1c5e082370ca91846031803b00be128c62a46038076018c02f805d14a617ce2508a2484f309e411d8b1e8be3018c35783e38ce22caa13cc03b04f208ec1e64279854e130c1e180b3016202bc050806300c2017c1f1823b0b1211cc27b81c1193e0774138834304f209f40a18d9b0be22d6c6038bf3183e2ad45c9803303d20a2c05f8ce90c220bc461845f180be128e2508b5e87c708ec031805f00ba29242508a20879b018c1f18c5502570f2462d403b89461c4401d83cd079204ac2f8823b18b517c605880a100be01742f8823b02d2162415e8019001e0d1408f444584763142095c03b079a0f2425187110256180c62d412b89461c4401d83cd078e02c4057806100be17c427b812b17aa2d946078a33018e05240cd8613050a00041788c61088a0d7c2ea8335066631c45cd8c270856143c03a81ed0c5904ae251871100760f342f8806100be0064007812b16922d7c5ac8b5305d608dc1428b510be6298453f82690d42047a2f9c05f00c22d4c0f480c7015e014c00c800f068604a408f8b3d028601d40cc8ceb0bda18ac32e86008257128c388803b0be218cc1e180af003a003c0958c3517820bac11b80c70292066c5f88ceb0bda) (q (ReplayFast.packedGroup 6 0x2a2e2dd8308944f02d40ee46218c42149441b46218c42289a2c7c46109f114d608682e305c2163c29a824304ce098c6df836b02da0d2419f4a27944e29c629288da94db0aec6914a2787b623445198a27119129a61118d2094c716c42eb4a618a4a27aa52ec5e710b1232e4658a5587b6388c46488cf09fe16c42eb85490a612926023809a90330e1c40c4a3389fe15442984a2d887602ea513c519119d28862dd827c942f0e242854637885e18da509c42f07f128461aa8a0d8b72176a2b7c56f0921207622384f08e57131c27547198546162a389c40d085e125c240847f07fd1c460e681c70f691be621784f48ddf169c26585ca8dcf0ffc217841c8c0b181440346db816e0d9a357c081092e12641bd8d2a8d4b03c408f46a19b3613da34bc0010dcd1a260da83648d03117c05d40b3803a02ca33fc1c106d919e623084f48b9316a41a785c8816702cc1ff467587120ffa32ac4610ca919c6159858a8cdf043468a466788760a7433346698b6e145a333c25f00520ffa332c591091d198e07184728cc31314275465d839a065a32dc10d02161d1232cc54d0aa2235232ac2b70b15192e65585a08c8b16c46c14641821a042c39b463f839a13aa31ecc8712a915c60b081a50f0a1cdc2b887888c6f10ec2c54635842205a2319c34d127118860868cce8c37149c1d4461588b61072309c45f073a1072308c10d091d183e2a78cd88c1b06ac05d460b82c606943db460583921e2a301c3030b7918060e685ff889a13c22fec1cd032115c60868570853307d414c825e8be70294051825f004a05f22f1c5b10bb517860d581e28ae32be459884e7166515be2c882e08aa7073427844ef809e3672158c0d1056113262198dfa884700dc21144b7806637da259c2951be5113e23e84b2829f06b40a74445819237e2214c1b11ae903fe0db80fe80a70a6c02943df836e367a1e6c539197d0ebe14c8c92874b011c106438d8a36149c1dd432f87f60fe423f837b0939000e2878002864f01d403b832e8517110413fc29d017509f61688304848f169c2e342198b3e0c22108c13f1ada05aa0f6c0d90131079e21d829d0a7615ca001c0030bc5074e025812683a32a5c5cb4089811237fc5c141a595a629320a8c5ab0b4e27da098c8a712ee043440840ff81fe12da087c1e9051e084a075c03f01de054409040c788fe12f2060c1b702510276282802a810f07d465d406586ca36241af40638a0e0fbc29f403b8ade02e42b840318092024a00dc04307ae01c2004c50f1c61000605980a100c2017c1e1803b0002006c004806500620f1c1e48b5316ca2db4098823b14fe2d6405f806308da2b2c2008b710a1e08dc5a884230bfe38ca031c05f00c20024000803b003601945a9805d07922db41e38b6504762d640988a7f017e00c4081806316de13cc0b18b49046e06340a581d116a202745b18087062e0a2a031c4c309ee02bc05081dd00be01840328b53046e2d440f4823b16b20a140a18d0100c617b2032c05f00ba2892031c62b076a0852029c3331971002600080630792002401d801b094231fc31b80611832051c0648d01050a17b4315823717fe35fc0f48634801300ec031814700020174081805f00ca058c33083c700c2014c1d880c1181e11145ea8a33018e066c00440c180020ec41da803b00c6051c02e810300be01940b1866100360184029813101822a7c5d980bf04762f0468082850bda18ac300812f0431030602e810300be058c0a3809d089e374c0608675068219ba060c0af00320c940be409d80ba040c02f81630cd202260c68187151d019603283c30002018c01d814701d2040c279808900ca13cc0318001078e12846374089811204c42508001007600c400d806118362b2463e860b00e60ddc68085ed0bc208dc600406580021284000806500c600ec0a383c90206017c02e86790d0a058c0e084ee80cb1c4c250867880c700041d8806500ba00ec081805f00c6058c3308a3500c228fc00d8001078603ac17882f3149e027402e803b0206017c0b18a3514ae030427e867e813b066c030805d147e02cc05780a100a608ec5228285019a027430e84a11c8a043c2398acb09c215e42e183de821f02c405780a100ba13940e9818706ce369451640eb8cc2066c02e80e900a6069465980cd01d5018e032801b000200ec02e806314ae0f142108a51034a079c0878211034e07b4527421181d201740298cb300e601e45078a5508221a920f6c05d0342180c51641e780ba00040318a5703ce10840308a3f016202bc05082f105e6293c1b385c309ea347c6d28a2d00ea08440d081ed1489084611d801a83db017452d80d10af60f7a0d2c06100ba28fc14280ea821f017406880eb84762912031c001015e02840f1805d00c5022e2cb859f0619019602e803b0286051451a80af01420772031c4f30942296200dc03b00ba006c03181471499018e02f8b5e80370174526801b019202fc00083c9078e018c6198c2f02622aba031c01b017e00041e383c301660284031858908de2ae42098c5080c7006c05f8001079202840078ab704fa024a00dc03b006201941e6801b00c6017c5af805d000200ec081805f02ce1be427984a118b9018e2f6860f0bde00ec018800102060f0c030805f00ba014c0b0866101162f2c5af8c0b011219640cd80e918b2) (ReplayFast.packedGroup 6 0x67459c43cf879e357a659c0a3016e11ba567c42f159d2f260be8437802610da568c1b702f928560dd813e828b2b440a28a14886f009c1d342db8052009c16d8cfc850701dc141826319bd09ee2948e2c84e709ec13981fa81ef03dc5e44381886e0e041e04aef86f62bba649c3f10981320626784bc8df3133437c84ba98f3013c10643898b3612f4260838915dd31c621c83f698c7323424b46378c6e156c29f4c57809e2ab2627c1ab00fa038c6794c4d835605f400c8dae8fef037c02e81bd0fed07e612d825703f214fa623c0d9085e103c04a801707ed2b460a5814915a131062ac8540987b302c1798c4a95d70d245754c399a2a1b82127c501049d299605f8a649863179c3684667885607a461842b182de1e92144c2890561108e29d86668187030c211414f81de053a18cc5b506310f7603c83dc9867015c6594c318a1e33bc00446218c420dc2617c5b10bae0a8c2f14c29807e01c2611c5490af9307e5ee8a5302922da22b6c5b70ada176260ec3b518a9305e07184f48aab0b0c2aa4c138ac2370a608c3e90975303623d8109091d302626784f8980f2c7c526814716bd300e2a083af0a2d197e61a8bf51572197c6054bf980f6020420d4bf780fa02042604227860e089c1864bf382660c225f8c307143f0884344409781a6025a0a2c14b028a287a5f7c59d0b2a0c1a5f6c21d03f51da61a6876897d706f41b24125809a049248ec91d12e52fa65ba858a97b70b2c6ef4bd9848a0cb25e9c3e114652ee62638962955b02045dc4aa395463074559826717e12a8e551826304d22ab2551caa304ca2fb25e8c4e1097d0a4e14982970a812f3614982569607028c5814bc9836604ea5dec1ef04b92ee61bd802a97630dec31b83f695af2ec457c8a1b02922b5a5d8cbb1144a052c5a44bb1828a051c51a4bad870e0fda5d4c3091b2a0c125cfc4cb098e26fa58cc0a31631250e1518576923b250c1a5891c97370d341b64b35989631742e28c5e96472cd45914b5d8b762d9c2d048e791ce2d725ccc34d11c12e5e61b8bf904c6308a5c9c953069a24ba5c7c309171303ec2d04b85814a028c1b24b818a8a157412b4b6785a62d9a5bac0a5014e15da5b3c2d500552d86219846c96bb24941a888f296a70c245a9830496af0d342e54b53853606e41b24b5182660c0a5a7c59f06092cd659a8b629683312c61a836917951dfe1a5877e966b051c52747ab898e132c3d547b3898a1eca473c34f069a239a079c0f301ea1682598c1af06c92cb61a6860e888f111c5964b2f9162111c4554b2d872231b2594c48507f10f9e20c8dab07ce32ba592c597092d2c8615e8240963b0294051836696370de41de4b0f88762c3a560cac117f52c6605384e2962f0d5c2b185d88a07118c22a80ba813b140c04e4a5594aa00aa58ac4c30bb92c4e1cc849c9623081c105802a9613178c58484dc961f02046724b0d8986172a585c44b09e1199633282e08b1b16342e5457f855237ac1a4857f19852c2666184410bc51a0621c84dc88a7114c3404b078216179a582c38507812b6e56d84c0960702dc2364b0181f604f257fc5b70bb111c605b847095fb0aa42c044a588fa1314252448d8716123257dc4c30bc52bde05384e095df10e41fc4aeb8986176a574c9b9136a37f44d94adf80f6020404f80ad1c0d228e09d83028a67112c22688a289ff13fc2a5853295b710e42704ad9979e319c2738c6885b30b5c16c802a8dcf1b9c20d4ad585260962569c0b909b92b3e1bd83f894d316ec53442478996091a566c54d0af92b2e2a7857c8aff15242bf4ac585521aba55ec2a90afd1abe0e683708c4309a417143fd86f60ff22d2c5a50a9e188231ec2b504810076292801d0c7a1aba557c4c51a49298627f89e894ab16ec28285a09357011406b80928d5f00741ed89c3190e275231ec34314c213e437c8abc8bfb11fc24b8dd30b270dec2b8c04d074d02ce0e78742803b02cc1a1847f097a21ec00e867912d220dc23f84bd02da15c44ea401d92d220dc0b6801d133227540428db6843f087c28281fa803b1be41fc8029003a005c357457187f617f229ac1031ba50fee081849886d711fc027804b09390d661a7836a816714944d7852513d614d456289ab1422388c1ed80b30b62175c2a48a550b26043429885e709fe2432059c8cf0a6a26ac1fd85711422388c1ed80b30a922abc2c940b387fe0dec05980810bba0d5c1ac80bb08ca162c06b841c8ae3284405380b708ae10ec31b85dd054e0d2411d823d03c608440b4812306d615c21fdc53513560fec21d85dd07fa009c1bd8387002e0f6c31b82a7142202dc0a083490c8a08ec11e863d038205a47178169034a1f0231ec36f0c7a2572562c4f514c310bc5304abd87fe36ac00b88b4956f013c1d44ab18aa216942e34a2184462882530c46107f526ae53083db0a4a146c4f88a3313d120d608487668c43131c2e345358c4214d44d58ab10a92388c1ed883494bb05e41ac84bd1233165c2ed48359c2e26a229ac6210a6a20d4558854907b6388c2c948cb83821b722c9ce17106514d6310834311960f6c29a8a110a4a04342f389188a6b28447118aaf0bc60cc419a84bd08ee14d44b2859311dd14d6508810d0a6a2972558c5dd0bae165c19a84bc955f0434552c5e7122118862928621135d2a5e2d4834f1a21)))) (q (q (ReplayFast.packedGroup 6 0x1406588a88caf143c719862f0c92195c454c23d149917d621785f48fa712e465742198b2e08622f5c7d30bd631aa30bc61718a51f8e3f188da913b0d2c16447e38a4a1f8c4fe88a9118e227430088d89197135c6c148c1994610cc05184e0915334c445488cb098629c446e84cf118211f46b68ccd11a536f61908ca69adb147c46d4a7191b6147c46584c314e2236466588d29a6314a446d42c985923312614c13b063205023aec75d1ada1262611c34d0ddd27f629488a89197236c28f8dbd1196234c53888d9159623724fbc6f108a21b024f9c1b50301232e44e84f5088629c446589f293eb10d43ba48cb919613da4f9c8d9184617722c7c58f08c207640ed8c130bae17742c585b9052a0d7c2c78461068600745a78419009222d2047c08f07cd17ee0848e248bd730a463a454b95ca11bc27a4201840227d42a889f8840315342a789f280b327dc4fe854b13f5002e0f4805904d200dc0398627001617ec2f585e51a620414100426d810a09b267dc5b9060a33ec1844dfd8a02141412f4dfb87e203042438121009a011470c4a798a8a14fc132c29d0ae9020e041826514f10536096814c9bf309540fd4df7853e08926fac34b199137ce0e38cd09be32edc2cd8c9295230c845484ded9a86151232fcb410cbd20060a48a0e8217041c085880099d7207c2858cc1002a047a5aac0e103b915ae2db84d30ad6175a5a5c43919d5020e0418265169609a45aa4de9870a0ee26f1c015004a0482513c0a5144d1f860268d6a8f471f843d18109021a1d7a3d1c7a3020e22da6f0c0d5013137760248d6a9baf16dc2ed4d4b9a96176a64ccc9919da0f624a6c34b06a22532676c42f07ed015602a828519d9375604f80a903c52f6e12284fe94d70c6c08d84990b3e12042418a6a94ab0b2c5ed8a54812b011404a414d820e05326e1c385077936965cf89e49b4700a412b825d053a018a6cfc3f11aed35be2848bb69a9315642ec4d398aba35ba688c3a109390c461658311022e0bba679c1c706d90106025804102cd33c6140834308461062675c37b07fd207e0138017023d1f9640f810902161f9240fc81f020e22ea516c08100c20a8451649cf937a131c4e74ce7804e0fda340c1b70d0130ce2cb859f060d30a63e983cb14a50dfe1bf853e97a32e6468880ba978733cc5e54bbf8a9615f25dbc3f10a892e260e382a9177e2f0c2978bb6969b106c567c0d901251dde5cf85c68eeb0a8c6f8417f81e205fa3b4c7690eea0d3c1a8877694f700ec2ba843b0a890abe13082ae8c470f4c2fac40d08dd032e1e480ca842f188c2fa4067842e00cc0334a7788420f146a4496b85e6084a49ec4bd07fd24ee2eb85950a7d248600b8070923b1034581491787061272478c1b902810f960708d2886eb107c1ba83e481f303e45c4406799ce019a473ccfd1bc5032e065806691cb10e4675484b826a0c1a228c40d159d075669c8369033a0752212c0d1084a15ec2288cf1055d144e2898e0a8fa71f4c52883c918d91f4e1e283c714ad18ce31989688f9b23c449e834b122d1ea6489896b069624ea3c7c78f11de0d44490478f869e0d34471477f91e20d3c1a688e48eeb1da43bf878e8ed31da43ba426791ce2472132c26504ce098c53d426594ee09945a6474d8cb61ea23a3c7470e9a1f4c08587cc8e9b041c084884a8e8f1d34399810d0e8d281e03b8a069733134c6c14b79808a049a573c04d024d2aae0da8100906b0dec1d4481b83b213da3f0c73d1036042c3f047698ed21daa32dc65b106a1f9a07ec0fd02f92a4e06f8c2895070d3c5cc4a6b96220bba51dc01500520ea22b7c10d0add06460e381908dbf0914040807b00fe01f40428aab15060f840b786de8113022457347178d0e1c5c70487070152027c00f80110dee07940e7812115f2042434f4a09815a02a4040807d17a1281e1468c328317071c5768a9303162de2501ca0314d528165038a3b140a098c5044a3b84ca099c51d4d9d815602a41af4a41856e0a0251cc08100fe1512503ca07147209a45204d95804e1214568c4c115a212ea082c2c7020a0b826c4c521196135fe15185409aeb1edc225879e9ab7036c6f6421783d2085a697c40f01b210bc2374215850a0852695c4131b59348e11282409a3f06f427b4d1b82c608fc0b24d1188d21eca233c4670f67076c27e47ab8f561ecc3dc4d038b760c32680c5010a8133ee1ae813a99d70e1c25a83fe971f03cc0154a85860a0c240dc8b8f0275030626080c10975288e00a8d5a92db03246754097808a026a02bc05500ae016c511403d807a025a31dc04d092d080e4b6863b1509002e134800b000a189c2f5820296ff103c0228dd496f703c407a84bc969f118420a45578aae369a4b6c18d1509248e2cb8b4e91e325b4491835111e1000e215800295eb02fc0334af3807615cc22085da8b230a7412f44a788620efa17bc2f70b22129a572c4f501c613da54ccae50316061c54c4ae5951206345bf4a6b95ca29aa573ca6f15ce062457c4ae395c606245794ae595ea06245724a85952a061c542463b83162dea0eac1d50c3b187431d4cf3949a05245af4cef948a05245ac4ce9804a047a672c023074d3386079811e99bf07dc12b433d836a0cf46cb4cdd8872389a66cc1bb0932120c09d4cbf895205fa1bfc37f074d32ee0fb8cbc9673) (q (ReplayFast.packedGroup 6 0x25ec1598dbd0f210ace4bc880d038e05d41a18868826304c44c58dbd0f0216b43ff4131931606440988341115638f46de87988263262c40882b3114e04c42f388f5063238f43ca42b3863e1e540e3817505650c7e18f8ca692fb25f42a24ca382ea0d0c4364c8f899e3722594c4cf19022ca425f419183223166292898a98a715641f88d9f0d9e07e42ca829b1a91262665885169303156469a85d70b2e16542dc84bd1bb231024bbc559099e1b743978d350b2e16e46208dd9190106460c889768e3f147c4c341919312262c6538927131606443ff866f063a22520c8c1911302204438f8ac510d51c7e4938345114e04c468a419193161c7c0c84c3d9b2e12fa61cc4cf09e9152e26786fb0a96165c37c4c318b6e1bea609c5b90df50ace1a2886a811f0004707846109aa0acc2c58559011e304a601c5990b3a0b346a48cbd1881164612f8591053617625dbc4610cf213f41f380d5116a22f400b8cae973f14046014b99898612b25cac317194d2e3e26184ae8ce300045cc8db50ce12de614d81f9156232ea342cd770d0a31025a3c3db095925f655885a0832325dc4c5892712fa06444a34ab18b2e2eb45588d78832336f4408879502de04240c84b43863a329a38cc7190a550236046841894bf0fc45db85430a02358219ec3f1176e0cf425f472f899e166c2ca84bb0a6e1b7238fc5b10df51c0e0008d428df700042678add13a21b72370c1db1811093e2b2824e8dbb133c2eb46d18666150a361c001040e2c442838a5c8d2f0d5c2b485d88d0b141c638461d8aca3882287c4cf09ed0e560d581dc86e7000403d8b790056323407cc399092d02be07c813a8143047c24c406186e60e5202fc3d3093d017662a8c0b0a1e317a00cc5730bad003e2cf849c80031a5c000861d0d0a003c0e38836801f000430e868500c202bc050805f0032003c0ee805d023e0c3c72886d080bb017c02e8ad68cff152455e461d80c20c8438f40b189422d62030c0010df61a14030800100be01743818b4302d2040c08d81c10d8602c4618811b0d86040c52f8c388163000434b872f01621b7436840618df6000434b805f00ba1874361868500c219fc0b4406180c2017c1a483030da20d2c1a086e08c3b000437d82dd0916017c30e868481631a5c05880af05e20d3c1b38c4a8df7017c02e86fb1785287661e8b5e8df702bc050814303b91b7602f80610dba0c0a000c0010a521bea379ca1d078e2d1a34bc6970a521bca53bca7716c52df623f8c8e9687017402f81669673167c24c4b378a7e151414e8cde95eb28546a885e28c1b01f43064a8d80e601e45464ab1896a10e45d641a781520d041b240e981d2069a53bcc6909423192538c181020129762d08a07890e121401549fd923625c41a5894093eb176427141a7834e281a4f2c4fd036213d24ecc495195527462ed84f706f213d24b5c5b50b8124ae05b83f688d311a42c541a380ca17720d0c3b51405066e284824d0a8106660cc81a10336069c5be4199925606640d18b4292572ce459b47fd875e338c182433b890e0402145c07f051503f60da833b01f918b605180b708e50d36316834d0ff9245e2838509076d237600e86c091b7017401f8b8e85fb0bf46fb48d980de14aa469c7e50e8204343b148c78b96210a100c1ad0281001662f8bf518b631540028c0a80b3080402c48bd883200c420a48a999ba137c27a4823849a14245f6480b8b72133c2ed47f580d609022b6c35b0ad91fbe6f485168fd3120c08f47a9849a14240fd478f862e1fba3bcc16f065518960618cf70c491d36541892a8e3315946d3468180223392333c7ff020e1e02202c1cf19922bac27540c5818a101232fc7f9020e1de232dc1af1a95195e03d8280852b0d9414a87188ca3196c3a68823020e22f2324c1031a29191e00f811e8c73009c00b81268c3b003c00c805d0c3918be27b8157035a18aa316c34d0fd118760938166855b0814104802a83af0334156861d03ad0d361a6880b06a21faa20fc1a303422d8a202c405083e191a315cae503ba13da059c0b310610cae1a5832a869b0d341a587f48c5327644ef8ab113c9189e0da8d4a8c47097c1404613845e0a6414045f3886e2b422f6cb951572062432f45e58be60a022bdc1e906ef002c1bb442b8e721ffc0e7880e884b061c5cd44118f1e1ea2201c34d1a190f5e5cf89d0876f044c08c802a86f3038c4fa4377851e25aa1bac42f0c450abe1f68d94851306c46bd41b388060dd2017c02f15e905462e18150830b06cc0c2427f81b234aa107c4d914b90716046861282bb0de448b40cb9962357c20c403d8a7e151421f827e807312e43404037823e048c02686f0800f0574549400583d2002431585ed0c5e1924287842b14ee314401b8ab9000e0f0c1db800501960f5c526403783d2002431585ed006e032c526800b047a30d2003c1e9001218bc324850f14ee31443148639052207f4107800718b210444548c35048203442bd82af0079001e0f480090c5e19242878a7718a2012400386290c72194431382910856016c1bb8d190cae293461a80d31c5a03441448425007218b40e28bca800f07a4004862f0c92143c0398079000e0ae455c8c590cce146c1e18d2f18b629dc628804906f610441d34039996a055458f8b5f007203a42f248a98a1e38cc31585ed0cae) (ReplayFast.packedGroup 6 0xf1c60a41df814a02d40ef4d218b763482525c38503e637a2500c43309ed1a0e4e184cb13e1185e30b86831402292a4e7cc35042b07a40058214908f211c4e74d519ace379c5314b4f9aa2291e50a85da93c72d3c62849cf93c6132c4e74847898a273a341c683078a291a02cc059108d2d3e52683c718a9186633c8461169e279430c4b5d929a11845ae8d3d93ca34f26efccdf0b72377c26786dd187a10ec1fc8b291c43009c0be4ddf86aa202a370c5b90db915b666f856b0ada140c37080ba96bb11841f38678884b377c04e8b5c8807100c2128d149c37343c0498d2b88c613f2150c2a10bb1317e4a68d0f13b12c4e6ec85dc92bb0e041ec48d3839221923c2c64102161e123f2cd2b02411e9e46987e50f4d211e01d8c5e900f38dc19f47118c12211a302c8070e2218144ae4a8d877a0e0c24b40fd8b3203f2092c49502492766230841c931b0df44ec482d82b60782144c0e305110bde098898c852301d454640c989022c4a02ac0c900a907562d782f6819b03340ea40038522000a403c8070e76073c4164e178892322a705c4e30c55381e00b8091009a1b9a682ccaf07f202dc0948d0481fb167c07e8c80979302dc5e44dff8b3e120c240894505dd37f66fe8496834f02ac0d3462788fe133c64086270bb530262678c090cb7196c2ed4dfd873e0e5c53886fc9b9b0c6c6e64df5827a350424184989bdf1bc4391847f0df236bc1cb83f891e3009c1fc416982d223c40b580ef02d137b63e1876f069e1e2a6f2c39b083937762cd859d0b2a04040dd81b90bb536d60bc84c08f9b007425f477f8efe1f326d4c0851b5136be6578dd281fb133c07e44f9963213e207ec0fd0bb536a60848a6e9b3f281c0bb84c09b2b02945b04ad3816a2b4a5e8cd6d0b72337c5e8484b86ba212a6c1c56707ed35ee07981209af3197c2698caa861b06ec1864d6d86b6158c3264d5f940e12ea092c0f50249299667284f88f572f0c3d58ac914b22dbc5328ba49a872b245d2818917c934e61c0841682cb05940b3806b0bc134c623284570175078e05380b703c534ae66080f299bf16e41ae8cde95d72bdc45e436f89d62bac1b74d05818e10e46574ceb99d6338267ac1f90a852f266e88bc9018d32be23f80c095ef028c57b4ca388fe1682648c16f1921328631d802a98b300fc24e4bf385662d725e7c29b1bf92de61ad80ba96c7121424383f91b3212fa538c11d14e10ede5b18499092e0e641db4b6389020acc1db83a1093d2d0e27081b709812c5e20a8ddd083118ee31d8498961b35f40b4498588fe2612579c4311bd12b860de80ba950703c40c14a71822a00aa32fc79508b2197a52ac5bb04460c544c4831114a9262616a8bf2930b0dac6a748f9813a2972188c20b0621102e221840a86a332840988993129624a447c835112ff16a447dc36d038223ea4a6c46109f9247e1fa853e91f72c3427b48e98236374a470c23902c11d363a688e90e9a253448f474d8e9a0d2c54188fa912b2d8c5278149179d22464c48da6910f073471247ff886e0002342ce2319ea2b82098cc59026119c626e8d4a811f16c42ac8d4914c606f4047855915e23524342829b0ce11fb624c85970fd91fe668289288fdb1e5458b8bd08f2b135440d408f89a6023a3c9c13314e11ce631081968d5f25dc26788dc8ccf35242eb8b790d0918260e4814c88572bcc2ec41318262262c65387ff0856225419083170f0218244744131826236f44c5465f8f6602ea098c131194e20443ca831d062e229c30488f48263263c098881319461e6a215c341026304c46de842a826304c448f865f112a199c68a465f968610ae4a581318d5e329c19086af194e0c5c3c987390d5e16c4098851f0856197c23f8dd30de200dc07980f1086e324c675442b8ff210ac3f6479396861aba39cc6af168604c43508ca70e720c5c32fc65f110e0d2c195836d02de071c3c948878eda1554443465f9122238432f85e68e73329c3fc83170e7222743f646fd85661262357c1310dfa24a44c7898510261abc154886d068a22b416182e10206374c158897e8dfb04c4350881312521bf44bf816f08fa12bc19584c3195e23e2350c47f1ba6320426786a09a3305bc23e8c9099ef2dec01b4ca3838e328a452c5b915d510ae452834b05860db4170842b030e343267ac1bd15a60d7a650c94b130a204c663892912960d2c47c4515814a3282288c5150a222a12677c5dd035e0192672c0a7016e07722a3c7030a8d337e26a85da999b131427648a5914a221c6fa875a999333bc5e049d18b62274453147ef8b36167c3f74caf8b7232ae4e885d68263262c292813080030004715428b80020a2a306c0010c1929760008a5c940f000450349d18002274248bc001122d0ab600082ac876f00041db403d800200f21bcc00106f1163e000858e94db00045364c8d800237b2535c00114d50276000809c94ab000452a4bd180022f42631c0011a71315e0008cf491cf00044734c4f8002315a3bac0010ee92d760008b5c96cf00046314b118002313a556c0011559140e000850292f300045b344538002114a4a2c00116210b6600082d89157000470d4869800237ba406c0011bc912ce00084b28f3300046d74791800236a205dc0010175116600084588057000401542b3800232320c8c2350b1504c609889450322))) (q (ReplayFast.packedGroup 6 0x134c32f852a96430b2c0888e9d05dd0d6e2dc835b04420c1246cc221052623641204a61840e281c530894488cf01bc2338b2096a7297410e8b5303f53a7609989890452059a74bc3091cff03ac1204e798e0600ac40c853f0a8a15a412b43998732142c01585a1092a2fe258ccb191ce137266e5811b05960fbc538821d150a14ac2cb8cd4839f073c74e40019bfe00042d08cc11cfd328e7048ca31ba233044734db39b96046c08a811d0b720b2c1cc8a71043a33ea1ccc39910322d2a6d3c47f07e203046e94d9b8b720acc00088e70266349c183835d030130f62dc8bed8e061684542821d05651116704844490370b2c6fd83f105de081c14e859b0b2a324c6e48da110362fba575c54f15791cbe397880a8fdf14843f74a5f940e2baa405c80b19be133c370835b1b6630f24aec59b17ed1b0e1f88207053a0c4416586c3140e04cc5f78dc9103732ec52f472f8b720b2c66f84cf0dc22b743978c3d14ba079c1038bec8a97257420a433d8592133c19e850f0df62b942a58a2719ca165c3068c808a970b2426786fb0a96206c2cb8c811bb604a470a4d898b2e366c6404bb186563a5c1944b0380de39e231bc39b0a5511b618782c90ab225dc29389ff06820bac33385970b2a1274620853f14462f345d841a38ab2199c2ca85270476162c31b8b0308da137405281a2991f0bac6e94b9f8b6e15945cf8da68ccf156433349ff88c227fa19ec4cf0e5e323c19e8918973f36245cf49e38746278a74ec1c70fad14e60e781c710610b2629c8e9f1d3a2d1418e82c919e61fca164ce9f1d3a2d141a0831d059233cc3fd4e9f968a0c6c18e87c09d3b2d1418e89689d37218c44e87549d331f04488889d12713a5e121816d1be13a562fe8dae9ca3394474981cf10612f4e4f5899913d227c45e989c297832dd42344bb395ae1f02222c7031945000e51a8bc117ce2ecc5ee8bd5088a0f1c0014e938f1a39444044e918f1a20244b18e510e553a3e3aa8dc510ed3a363c6880110cd26e602680450c291f2e4dc87ca9d171f044d785ad106d3a260e387d89d0f04244384e858ff61df467989249c9725cc377895a872f0e5c53844f988a222f420c80d509f122462808890990b1f044d789c3181a20da4cac9950f912d5e3e5877d0f1a32145ab4801900239241348cc899eb1f1c3e4854d0f95303e6078ac116ca0bcc42f4c6d9c961d0a223c447072231b22f9c32f0be521b64368a0e906b118420e883511791aae3558cf500523972741ce0f14d53a067018dd502c139965fc8e649cff239c1774e7d824237a273dc04300e139e608d816b02ce39de0d6875c9ceb01b41ea8e709ce7380c70b4e7193ca077427e4e6f823a393a736c00f093a081c1058e4c9cd714241fe4b67823a2d9a64fcc9f048138f671e8c609cbf35ac72f83a29cd32ab420c4c1d983a1dfa5a5cb4d082911461bd8451169629941ff4e6796720bba721c11b196a390a007c00f05dd39966ff849c9cc7021443d4e179bfe12625ecc99913da21ec70b8968908720f43fd88090fb22f644214e619272091443d4e5f875216541f74d9f9c9a1262575c3f11b92367c6c88aea97930e9c21b8aad0a0e397a5a2c34106c210446254b058bd22a4c0388b050832028c0538af707321254094893c960b17a4549841c81cb26ac15e80e508392bbe1a6874d03421dfa29cc34108210ff6381853900fe38c2197c3fd15de2f2419741f58172029c53d82bd03ea09020f9c38503e62c12379c6f3168938ce479878d1c66219a721ca9309f912de25b86168db702e436d4da39786390a1f7cda307dd397e53c80b9186d2b6e05280a70ae914e601d87030a7202ac56d4e5d8a0e2e0272dc297057933e62368cf900d605aa72ccc051c520d426dbc16f1b6d0e461c889ae9caf24e44f6896913e22cb44f44e558b2a2e02729ca0715a10a762a2829d0a7d0e461c88998936f26dc2d6883e937326e42d688429ca307240e389629a4702d40518d229c9f0acc6fe4e4d8b3628e41594e4b8f6e07343c64995825a246a40ac9951029099e1338c4a9c8f319c52783c918c939162fe8cae932b24b44ca8df3129d38a611c85ea99eb0eec71486ab017233d24f1ca9313c52e065c0853e86ff2ab45c0837e9c872d0450e876a9c83009c5304e3d949e0f1c6324d23857a348a539c08502de29ca71dc3f5195d36961e083d88bf722042fd87c89a170abc504802a986f095c53d4a6187ea2b422fdc99f136e17ec41f453194c214c241dc4db1075301611c83d895b7141c71881f30ae90fbe1f7854493932b6c25e483b87ae31723e2c83b0f8a26cc60689c8958f272470089b293c320fc4db89cd181a1f221ebcda5098a0f5a4bac83f1282278415889cc90db342c56340ed986e2d646028cc901d9204e409897512f61e6c6d4886c9c6b389c53c4a25804e0ea20b8cb6d02e22892641ca4518860f2461f480194fe200454f4c2d84b607ea297cc7d190614bc6164e33825a020a685c3c9158522166858884990b1ec426587ca8a8f21d4431887705621f6225bc46f086a315c0568546888f32144cf89b7088e2782095cc550256293210bc217096d29ee53d8540853b0a7412b4e318a82150c04087029af701346bd4e2b947a2ffc1e48bfc9bd301341d44a3f9bd228fa711ca3f182a0f2460c4121804e005c0904de9981e) (q (ReplayFast.packedGroup 6 0x1c320d1c809129e3a4c712409990ce218c3aa87d91be621d2041cd750a7205d2028c23106360c74187834105d6014404f80a91c06367434f86e30da60774543405185d60d0411f8231047608dc18782c906360c740418013034604f402885590a4e162c4bb8c8f130204c41d1844303da2652028c46d0106004c187831b06820b2418e8237047608c411f82eb034604f402886dd0ba10146236808300260c3c18d834105920c7411b823b046208fc17581a3027a0054172856904ae1af42cd8545096a352c051809900a20dd460485d08d7b168435e8ad088db020c11b82eb047e0d042ca830f063a0c6c164823b0462004c0d1846d0a82165c3be84cf127704f42e8446d8b2e15642e78329097a0264051817c8347005c00a8d5508da068c2eb85d918e232f42a141a388da15a40d1859b05f2005412b8013030624ec6b08cab0ba124ee4958e13093a3212236c0170b2a39740d1893b0a8211b42ee41a3802e00542b4856704ae0fdc2a2408386820b9411f823b046e0c3c164831b063a026c04181a30ab2199c293858b0262175c36e82f9191e3614221899588520e445608e8f1d19068e04181a3061e0c6c164834105f20bac11f831d067a17420d1c08306820c3c16481a30bae17640de835f01720a6c2a085430a0e0fda0d1c30f0592020c18d81a305f30be452341a3861e0b242b385690682020c0c0809b05d60b9411f8231047608dc18d831d034624ac1af89950b422eb42a249959bba1c0a495ce33140a29ca0c0c181036a06dc2ed41a3861e0b242b48549063a0d0417582310636095c012818315020d241af81af0346219c3b9c75519e61f620d1c969157a20fc4cf89950f9202140e38a748107026c1758341047e08c411d8237061e0b2418d831d0b2e16540d1852701060ca42a0877d142a1dca3becb1309791dce26785d183c22eca194c5970b9e12f425d816d1bb62aca041c5950106150429f846d0bba2854194446d997a0a6c1af802912550ca62ca8541048614fc2cb85dd19ba397424e8029004e095c0c18a2713fa0ca43aa87d910ea30344384329945e0aa40a2877d06521dca041c5950ace174455f854507ee009c09e8183156638cc539808310c61f640b7887483470c3c164859501360d0411f8231047608dc18d831d15da1564620858b0d5604c429f81a3191e26041fa83ab0722174c50a8c0e83470c3c1648131047e08c411d823706360c740d18ced09be11b40148027072232f409e8c0f981e38f2576c30f193a0b22559c1e71c662bb4502cab3010728140418995029237ac59fc77d06961dca576caed10c60cac42f4aed810605d44ca4abf8a9215a42e88257004a04f40c18a8194e607044fe8a8110ce2ace744875495032af451749fd907e27f45334a2f945e253a539ca7310ce218c42f87d90ef221d2539ca73133e05d44a74a73945e05d441f89cd132a29cc4a04a2f901223cc492895b010a2a020a2c14515da28bc0a38b3e8ceb1b9c0228acf012610540538674954f130c2e34a7f953e2acc5078aa714fe17c455f4a8182de2a0272ec5cf18e214fa72ac02b128a08747294c2d9c1e29ac72a463d8c7a30b272ac2cb0b7234d410e83990456372a1ccc11d022a0e62470c11b1b96081c064831105960acc4a281331a4e395423288e09cab06445ba88e18bc22382729c589048138d615d8bc09b2b024c06b8bc09adb35b42cb8ad10266059a6b6c2cb060a26240d38e529a6b16e467d8cc11509345e0d38a070d11192e285864a8c332d9c5e6447588c211d430c49f3843204044f9830299770e9c21b8aad1cb92d46105820712ba281c3448b5114c1313e69683ab189e3972646c2410bd210623d5c4db0f55228e16583091a2e3a7a30dcdcb022a047438182cb068211fc7208a71043a07ec128868911460c0c0dd8da1018d108e64684230c361052646c58b1356149c72f841c97d7008c040809f17f222f422e83a8979b1c0c1f7802a875f0ebc65e8bcd1cfe0c0a5a9c95d0e062d4c2cb80c107ea0fcc015821d03f60944344830301d604d453682408d131a245f584bc92bb257451c491f80560fd464647f59c6201fc381891f005507e66e585b91a922bc42ac8d6d06820b2c188811b022238c473c83af197607e401487f5091109be15a82070592199c6aa8595004e310409e83af189209bc65e8239014a02d40ee8da2856b0bb415a4b618ab206446248cbd014a34d42938b60856b0b246298977180615640c8820b15e226045308a15067612e46bb81f90a4e3652032c3af0ab2149c54982b5179a00a40324a938b162a4c1204d558ab238d4333858b0b2a2f3462049e382422bc42ac8c531302136426b8d6914da162c29389e306a133e616485590322081c67c84dd0cce16546208c49197a02d469a8239085218d226ec55908c2115c26e8c410b2a35246aa85d689bb312465e80b509ba34d267cc20718a633e41fa8e5c99f325dc2ac819115e22514088898109ae10a46e68cf89c6b199c6768e5480cb31c41fb85dd016e01923facaf113020fcc26c8a6d0fea02ea5b3c0a9034e28e409d8bee872f0e5c10e8a8503f6165c24b8e35016e371c4514397823a04547358a3916ce0e5c5e44ea384562ea2750c2cb187a0acc08a84989c7738246e98e3b14e13a7e16583051b960d043b08e96980b11646024e9d9956) (ReplayFast.packedGroup 6 0x377c0f080510eaa34d43f28013007e096c17e8bc28133341440c8cae80cb000c01c82cb00a203f201cc051194e060a007c051194e019400785b900060b2c01c80979bc602b201cc003001e0d140348065012e040c2dc805105961ff401c81e1022a047467d821d03e629c440c8cfd0f82026412d82fd0a4e068c5e18867045208b4551425b8b720c1c45c85da834714e40988bd517c22f7454f8779080e0f142a9899681331f044b485390ef21dcc0cb8085133e266c4968bdb133901a6394869f0dc61acc37f86df0e190196028800f059601a2007c00f0072000c0288ca702061edc1a2825b0d820262007c039000601440078ca709361edc17285ad0ff5003e02880390006068c29285290b623544098846b00ca003c10382390c2e10dc34082e711cd003e2d88525068a0bbc16682a1001e006c1208d231b162c220d1c051068a078424d87430f820b9429c84b5010a399c5248a94807300e4080c051194d02b6090864a80d3000c07e4039990a00e40818051194e02b201cc0690a4e01440018039059603f66e5822b1a6900e601c8051194e127c02882390f8210dc09e8c0680d30d140288ca700d2329c08180ad85d61f02034c00300a202b41658dcb0b72337c103820b177a00040408068815b1f0402880ad093e39cc73a8c06815b2f640984069813e0774056403980a2399a001c00305d2000c16782cb027a0b342cf8051068a300c01c80fd15a202041fa802b194e14ac03485d0807301440808003059a38ec01c40b39b16330a032c0a3014e19c201cc00305d2000c166859d0b32167c02883450bbe0b9c59b8541001e159c713400380a2329c00182ed03460194028800300722bc46f18345012e26044f184d709b20ebc5368aa310f500e64b4834504de060c2dc87c110f60aa401c89d50a720dba01cc67f0dc1000e0288ca700ca068c02882ef034a0d145248207057a0be431389810ab22bc415a822b16c235dc0f084d700721364326819106b60e040448a6d0fee02cc00142f980a20d141778a4903460af4105806505f21cbc0f087c10a722f2a17cc051068a0bbc52481a300ca0cf40f0862f0f8106961058d2d0756008c53041a380ca01441a28e09034a040c08a811d088a30f42d886a103461d0c17c82e50d7a12d20d2c06508fe390402882ef09de3742032c05100ca04066538c8480cb04040818051068a045408e80650b720d6c61e8cfb0cce008403f809f015207cc1ba8529046604c434084b680cb0144653810105da040408a811d02060dd43818051068a06942ac8c4100ca14fa0d2c10102060dd41a28099034a045408e8703068a0cbc73c85a100522634558846d195614fc12884d51ad20a2c295845900da0f62236ce311b061512197c597022a0474381852b1cde125c01483d31cba13d20d2c1a30d820be2080c101034a0c4c642426f865e1f220d2c05102020bbc1058207045633ec00f8ea0820301441a282ef0202329c524805104de0af44f087c105ca071c236410180a20bbc11582390416081c1a2880903c2060c2d88af5030206940808d9d0ce619ac543867682030bbc1058207068a37fc0808e789013202412e8667194e14aa404c49f07a6393c04f8e708653270c70089ae857b0ca43c640ad813e02ac15e80ac8fff2a645718a6e8ff7240444e892e8fe7333c4a947b78f3e1ec43db8aaf0f8d043e005810e854308946fb82a08ef314e4418866110551dce43a866110ed1d5617c878c8e873a6c42f46c1902a0b9435ec5391c491a1e1598dfd0ffd18be19484b505ca14e454f8af9010a3a1a313c9770a1e133c6728b63165212ec2fdc8f11b3112d6496889d11f9126e404894f124a256c68c896e865f20fc0e385fa8653219c404894f1b52254a17cc7550f3e1d0c44387b685d720dc4b489c31be624e2172c7f3113a1fea028c2eb00a1096e4b7894f12c62abc4ad408389aa0d7a028c345061e0b240418527026208fc18d831d00a20e441d18b2714a21f040a5814717aa34ec5b240518106149c11f831b063a0c3c02881e10f822b5c09e80fb086e126a028c0830a4e0d04028830f0592096c2678dd1065e1b0212dc2370682014418e831b0f820c3c164823f0476097417c8ad71bc2289c12d81451c6509762cb8498828b270c41b89390ef22442041c345010502b605580ad0d3e1a1c37b86b30e521cb42b98b8881070d04028823f061e0b2418d831d05ca051404185d11276376c50a80fb0979020e041897483073a644b44145847e08c411d8237028a060c26786fb09ee3784513832919dd060e11f823b046e278435e80250026097404d8183142a18ba0c1c4b51c6505160a286271bde32720a2c52b0932127c2cd848109060e7c709813d030605140fd802b1b3a24aa0a2c183027a384c64a825b19c6177451389fd098605145178866828b218c0a28b3f0ee5218e154886f10fe349443a4051868a01420d1c1a310cd1dce6f587728107020c3c688f312b612944b1408381061d5442f8875094a21da041c08319151f664a087c912e2227448d45df84ae32f405a80b90ad2177a369cdeb0da611b23bec257197a0f3405a80b90bbf27d42ef46d38a722cfa35ec13d13c225a425ac46d0d7a07041b484b48d7b37ac7428755113a217a25ac145167d11b61b6817510c60d2c42f43758d3e1a1c37186f71be6))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c184400182c20a4c16585b9000602b46e582070416051400041a18ab22bc46988190828b314c1578ca30a162fac52e4001852605846e5820b040e02b42dc82cb000606040a280010a4e35ac0988dc31c522b3c3738819083500062dc82cb0a4e04c46e182bd000201ec34f87271baa06820a2c55902890af66e5800308c230b42ac8190852702b4001801918a600e20a2c4dd032102b61a280ad028a0a4a15acccf0e0d0a4e0568293056a000c15785b902c20af41668bf70e0e2fe423b848c859b372c10382cb0622000c52e89450d86330215ecdcb040e16e416580031b4e328a15ac16105260b2c1ad85b9015a24e415a883713860ac44ea42b58e423a72149c003003225a449c8911176200e2137c121045a095e6678820845b333c0c1c9a30562269a090cccf125d02b60c185b90596058400180ad040e082c0908c8510360abc405850b0e2e2972090c0ad02c2060c16585b9000618dc73281151d4502b60b0818305960d6c2dc80031b96040c1168de30242095c642881b015a142c3f284771af6011424780e5154621c2116c18302c2372c08180031b6638241ba41a5907a272c4da8c0d0f8d058618d830f030503f62a386d31d26258c330895a81832e4c574400f985e15ca001c341001e14a400140ad8182285c2d040038006069400740539b4204dc4e44051968a11fc704811b1c8204544a2861a801f01440018b451c3e000c0b08051168a0d1400783110136014c0888293015a081c5de822d15a208ac13740ad8526003c029810301fa01440018b4502c207cc1a28311059602b410e82211a2e0ad41838da1071229742d0870708ee124215ac0870136165c11680c0815b01440018b4502c2003c07e82930a56014c1a283110136228c2cb80c117ee0e0405683031b4203ac09a84bd048210e453640ad8d120a6c0564293801e014c088805100062d141a2816106220a4c1038e570fea15746248721123d0a4e0078053022201440018b4502c203f418882cb16a614aa13cc0eb0605014e0288003168a0d140b0800f0622026c6e582071cae014c5de822b045a08e46b6426f940e069c491422d870202b2029cb451b96081c18882cb12ba29845038d270266014c2ca8bef143e2622029cb4512ba372c1888a61026608ac5a28b5106061574029854081fb23a40b0400f801e0e8c0f980fd020604841de8c6b092626cc1da897a81fb003c0288003168a0d140f983a302c2372c5248e571026266407e820b040e25743558a0714c238a4221840907b6130425d8da102ee364427982391765003e0b08e45001d02b64cc883710f627a4056898b010a0ed4554400f82c211fc001800f0be61272000c2cb1b96081c105800084532c6427a416180a2000c5a2831302c107ce1c8898a82c3000c0b08bd2834b149c72b416180a2000c5a281a5020605841898328834b08a4293800300a22d141658dcb041607cc0b0822d190a06942cd85950e0604cc4c48bf11a4d08b639886e30dee308c38641a5845201440018b451b96081c16583451702069440c83f719da156c0c841a580a2000c5a283451b96081c11481610596082c0f98c4f190a08e40b382ff0d56262c0d28e3c845301440018b450596372c1058e5703e716d41158309060a014c0dc836501720a8c7188ce70a8505860b0852700a2000c5a281f30236047408a8b670e06058411482071c9d08a608d811500a22d141a282cb072d07ce0288003168a068e6e582070416367a0b0c05100062d14165800f022a046c08e8b670e06058454285a1043a39320b0c05100062d141a28161001e047408d811516ce1c0c2cb81a306fe125a0d2c63313e1068e511849682c3000c007811d00a22d1408d811516ce1c0c5a282cb068a040454285b50a55040610e8221186d003e0288b45068a372c103820b1cda32ec5e440038202000c00781458236040c032cccf135d00f64e6883f133e22044a0808502de2a2200cc14512d1003e0018051068a003c01e82cb0b721ff4188801911d2329c2dc80650a4e27ac4f689e9015a13fa032c1311b8635ac032401982c2149c001803d0b720144165835b02c2003c1a2852900d235e46e681e3195200620b0c003001e00f416585b9062201446e5820702c20d143fe8dc31ad6329c0988065872201920b0c051068a0c7c0348000807b0144653803c81fb2ef461380ad9cc227aa032c9eb127221ec4f48245076a309201ec00f068a00e64b4891113d624e413c887a801f01441a2800f0b72000c6e5820706220b2c18c8b210e4239e2007c051194e00f400780510006019404c806f1d0200e4056820b1b9a38540d28a610a2a078c0138d290782038c72c40ad868a0bbc2cf85990b3a0b3416782a1166e348c12083f30282352c149886902c100e601e8345007225a204cc3a3026211ac223403d80a2000c032833d00a2000c0078ca700ca0d14295806f1b9a38540ed81d91c0605040128027059e34b41778c99007a16543be8cab0a86134c2b4865e807b00f429f8569180901961a28c0319f20bba007cdd300a2000c5818345001e300c001831f0a5500e64cc8939106e27544e1887b010a36da007c34505de081c105800f0bbe25f42cd8507074e1272007c5970b2a127421b8aad0a8a14fc2b48c488007014465380650006003c01c82cb0b7202646f183450206) (q (ReplayFast.packedGroup 6 0x15a42b380ba807b16bc2d589148073143c6c486fa8033275441b81cd12d100061a080010a3e00040b0803d003200e416482cb0b76088c54583050372069c1b280b9054601443f78a5480a30b2c54585bb060a06e409d80f7090e272201cc0010a3600e41658051007a006403481610002088c2db89890622014c0818083040e0ad447c408385960004111835b068a16dc74b852101321f8407240538002088c2db898900a6372a034c00108fe382452a405182c200e4165800104462a2c2db8305037200641858dd31d1500e61a28083007100660b0800100a2006416482cb0b76088c5458d21026a069c1b28a5501720a8c3f74019807a0004034851b0032040c1374019803205846e58001044601442db898900d200f4029c0530a42081c18882cb068a00042db81311ad6292c56f8e2914aa00ac5678387083501a6028801906220b2c1a2803d02c2000408d85211b96146c1038d9b1ae22b7c0344083973e0002028c03d02c2000402882c909b60f5c16585bb04462a2c1828ba9030a06e40d3802701de03ec05783651b8e140405c82a3127a385c29781a480a33214000816100a20b2c1118cfb003e045470b4051807a00043428051007b05840008083059616ec1118305012e00f404d83111312027445181a7040e281c212409d95ba1b842b685651bbd026e01e80970002020c2dd82cb02c2088c1828a8b03720d241a28a85175203dc185859b0a02004c64084bd170a1d84261809303ba146c3e5809b015a25ba04dc5cd19ea15344db403d812e000404185bb059605841118305151606e40608311131200f445181a706ca251404e82a3070a145a01ec00112d2146c0418161068a00042dd82cb04462a2c18280970182262407587fd0ad60d6c1888185007a026c04f869f0d661b8c394870d0e5a362c0b7824505522e3204dc1b91afa140c3d9403d844616ec034809b084a0274244837d0706148428b81f30a9200f455e887a81d714042b282fb0cd20e0c24440c1990a025e0b08083059600041118a8b0b760c140dc8da1012e23a4063830b19b102b643f89f90f8e20f4154818a812f025c3908a6a812f020c00085bb059605841118305151606e41a48345150a2ea4185859b0a0a14045e7801f002612743438451015a2e143b0836509f207741518461012e392a056c5bb04460c1454581b906b615ac28d8d7d0006035c45a851112d2025e43d89ed106e27ac5c487c0810700041648345173e00e202cc5651a02187457f824b0105014e290809880a30d1407e87d88003014470f800080a3000418e8ca70591000e281841880030d0402982ed00a6040c04b805100b20004164834505960c3c00180eb0242095c0568111022e08b4685821d114616540fd80c10c7903ae1a280030a4e040408b80ea80a7025c028800300b20004164834505960c3c6e5820704162fac075811d0266342c503805302ca0cea099c3d70c5213a4221819116ea024c45e843b0d2104760758beb045607843e58e91023a342c503805306760c0c0b6817710860a5411c84430aa6182a08ec151034a1f142a8877681d738d46ca85271069025e04b82ed012e0144001805900020b241a282cb061e0474088811716a62fac5418bcd0e0600a410e81fb1146094421185a308ba11845678e551a62136c1eb80eb196a06fc6a18349118d0476028805900020b2404b8345061e000c6fd883b0a4e040673e8c5e812f0144001805900020b24165830f068a372c103820b0a4e397c5f58bcd08ea297c41d4051812e0bb402880590006040474180010592000c02c830f0e422382080c0010592025c028830f0456000c10380c90a160b2c12e8a84812f014400082c9068a0164001852705960c3c1788dcb022a047408d81a10b2a025c080813304420c0409b82af1c1229c209bca83026e34742308acf03c21eaa09bcb750aee161445e80b7161d04ce1208e53057626ac45e8aad0839040610e863c812f046c08e8e431609014600082c9068a0164001852705960c3c04b8115023a046c0288b670c321c0c5f68207043a07ec2d18b5702022a4c2c4822903c2136c1eb8e5117c904062c2853b0b0e323204bc00105920c3c0d1405980020b2404b830f00b103066718278815b1f2c66780c0812f000c00082c9068a0c3c04b8103015a04cc08881171cd628e408083ef128a2f3446c852b08ce01bc12081f5193603941c586cf0242095c1d681828267040c6fd89e10f962b1c665854f110a2af43f940ad80060b2418783450236045408e8b671cd618641038dc8812f0004164830f068a000c6e58207015a025c40d83f1053a166c2ca8bf70d85025e056800105920c3c6e5820b040e0b2c64281330b3616541fe80970f2504ce164830f1b96000c1658345147204041f78945026627ca056c00105920c3c00186371cc9025e09b8aab044d00061a2800102c20a4c165835b0b72000c05681450342025c15788cb05da07e40888117057a2fac536802b043a3a5a0fcc5b90fca004c026804504b6107420d835d08ca315a04bc161015a0a4c2dc8001000605140d082cb0ffa025c088811705da07e215ec5b9109507e62dc82cb17d6149c6b581f9005620645a68b1683f300a410e867503f506861658003023604545d4821d07310516165835b0b7215645788d4906ba068469881f91a3a) (ReplayFast.packedGroup 6 0x2a6c2508a7480a70ed41374047812e1f1a01ec0ed1489005e4c9894b173624a2009c03d06820d0c00983f1011a0aec023801706d60482009c03d06820d0c00b817901260fa43e988e50a36149c11a822b046e08e41c68087041e133c0df80af00a60bec2e982bb1b76004c025851502820c7a057c1310b320b5c19885d918f202ba043c343007a0d040bc85250a36130c04382d701ae0e9463c89d8810f0d0c01e8341002e05e404987d3046a1494293851b11ca0fa402982fb0666021a06bc343068200f416b83a518f21074221821e812705e41a180d7007a0d0400b851b0a4e08d4115812108fe0dac4c28db509820aec19a80930b0a0a9469840938126173c0c8412182422adc20a4179807a0d0c1a08017003a23743e684bb0b2e0cd42ed81210a36024a090c45d156e080420d403d865200f4046c3f112ba37c46b7854305f205e42ae8c631a62023206bc0111c122faa049c41901ae22f201ec51b007a0d0c0bd8419082a0124090809301af035c5f44121807a05ec20c84150092335c1a185250a4e146c194820f02622c6c10d83a904fa00a42428121034a22d42f48a6d0b1625a443d82e7190617541b48b96843714941a088dd0d5e130c4b488370c7e27520bdc5250a4e00f419485890b0a0b2410782591c1211fc69884c106ae05ec152821b01f2328212cc4610886008c6988357162a0962164c4610b0a162423284430a4a146c504821f098612fc0bc85e11a620b2419a8b4104620a9210fc4e90c5100f6194834101020fa41f6801d09720bec01e801505ae087c15e8313037a29b42c584611a620d5c6c842fb803a02042cc833f037a174c536851b0626162c2308d90807b146c50b8341003a23941f683e901020f6c2d082d1071a149401e84c305f6118426784d114da162c2a485310b8e27ea17dc52504b2110c17d883d12de18fc4ef42fb8a4a14c42a482fb0b150ca619483f107da0cec47283370a360cbc2d081f70a150cbe1a1832907e20fa419c833b11ca0ccc19e83410a4a149c28d84c3010e32042e7858b0886096627489d4810f0fa41f886070b161184214840d081e110c47284c3010e36442de80b503760c0c12c8315002a00943898e2f01120cba19ec5250a36021c03f8ad514da08ec0fb84d90376180a19dc34100390cbe19784e9102e38fc417432f89d2203a194c3330672130423f84850652106420d846108ba115c1d48015065d0ca61a1833906660ca404988bd002a118422b832f8b0a13042cd8597097e1b3c2ec8e37016a1382194c339098211fc2cb833708ca149c58b431f82c6368a18ec001111d068e39181a286370114352420d8a4a1d8a00bc029002e0832189c4410baa250a188cb4309b50c3e25483fe861712a426f4309807e0564000811e860f17bc30f806081eb048c08f80f5092d0c1632185f7005d0c062d88a631ae61762059ce5b0165079615781e485ff0f9c53286908517203414589f485fb0f8c50d42fb847608bc00242f982f6247a177c40d09be17d451183a3086e1f7c6e942ed8e9a2c8a175c43315c109be1788143025a05c45b4823f1a76054c5298bdd02962caa0b8c3c304de2c6c1de84a7004e04f40b84217846e08ec118823f17fa30fc5298c1512da0aa410b42e9802a33a2173cbdd146a0f245f142e58952136a16ac123166a194458f42cf931e04c44c882cf05aa344c4c142d592920b5470f88f685ab04c44c885a911f60b3e09889911c3e23dc1a78948859b0c5c51042cb8ff222b2164cbb912e50af616c833e808f117415d839d008e107215dc1ef0002083215ac0a501460d7a157c1af0362178a14eca4318560f1c613429597aa2f741e38a348527359c1df84a714c909f60098a2484f30a24655426f877e0ef4053892084bb02ec69481af1865096e0ae83bc840b0a14102425783c218145e542539ace379c2eb42518a7a0a02127c4350ae9081600583b28277165c10240fb827603ec0a78498849701c400d8c58801f003c531420b855a0a020d1c45b09ea068c4f2820b09c505fe5be817f09310916185849e845b118434840a18b3e0b5431d80a082bb207c0ae4227903e03220fcc2d303f1082e05383eb08aa22f2103c7251372069a102c59b0b3e2a12100c047159d032e65880cb083506fe2dc81be83f3081441141f5830e1e920f8c0a708be36920f6c6590fc5075e048839d0c29008e008802307522fe20dfc35504f906e603f8656834f33543f48724834b135c608406380c6150412a802a8347116c1cd84f5092e127c27e88e51a1e105a0d0c04b1aae047a0bbc2d702ed046e2cd811a8317337c2dc80510bae19342698b78830b16e42b282230a42224202cc24f00b1060e24c863b092e10dc08f41778a1237e207cc48101f105ae2f68bca82cb383c2c741618002353a0a8c04506e505161158612826f33dc6e941359c42284a099c3e10fc504865568d5e823b280427e411b956214fa08bcdaf1ba61bc41bd8d04822b0f4c27a4111876a2ad2080c28706d2075a07ec74d076a1dfa07bc1d903b6318a077c16b0402059a075c269158500260f4800b0011039605184708183270c4f58d25133102be2c285ea815b114c20e409d925a0f8449a409b8a06000c3cc84fc813337840f684fc812f1ec41f0879e810726644e183e113d501a61ab82531a7d014e0f88d8e80a3))) (q (ReplayFast.packedGroup 6 0x5c513822909be14fc28f8585049d007e0ae83b88037005c0f0801b003e155c01c80371c1e11840c884f4806f0d0c01c801b03c200dc00d801f0b0a005c1a2853f0b36060a01cc017003e07842ac86550071007e00b801b0e32007a01cc1e1003a005c1a2811b0305007e00d81e10686007c01bcdaf0451007e51383431662006c67281e1068a13cc70e8d331c16089c05481ad003e0e8429581330446027200fc1d30122106a00dc1e1144e005c01b853b04e2093400f80810686006c11880390446016459882668073289c67281e1068a14ac11284690caa09740c1401b83c2339400b853b04ee006c1388241041a011c29589ff0bfa00e2023c5bb112100e600b853b19ca07841a289ff175a060a00dc0db049608cc00d859708fe2eb444889d90a5500de00f80371c5a08f41404037806e007c04080390502035473881e08073289c672834307ca12cc11d822f060604ac1a84037803e02045138ce503c20d0c27980e31c3a311c26f862b1a520a0424b81af056e08bc0458132803f07841a183451ab6082411b801f1c3a137c0e9401f83fa04ac1654017806e078400b84990902120c00f8e71013e0ab200fc1e109e618ac05482ac802f005c01b8d4519ca07841a2814f0096074c01c84f3079e18ac0d780470c560d14025811f003e074c1a18437045a020c4e88cdf0265020e1a180830a3e387c11b8144810708dc11583030265011e1a2804b022a074a01cc345006e012c0e98ce5002e040c6a281fd038200e41a183450a5220dc17188c319a2224a01cc345103e0ffc20c8570802f00dc6a28a2703c20d0c0e08def1c3a356c1a181171bde11fc00e8689046e032c1a1801712d6147c0a2401781960d0c0958016806f289c67281e106860d140ab80391c12031c26888690f320a046e9825f004a00da01cc0470072025451381e106860d1473881d301c2005431140478072025451381e106860d1427981d3093e125c31580150022053c7038597035e097c6558281008e32cc041808b0a5208ec13340478686097c5204039812a0d0c6728a2702ae078402384f30c5606b40d78115010600e45ae82b71446188a01cc343022a18ac05483cf07aa0d1465982270742027409989d10a3e069411d85bf0502097c0fb8125043600e43b4877f076a2da45298147165500e659181d10071069631580a913a2147c1a18145989630743a641338a5608346eb8266813b0c0c4bc8d03062e14aa041c3430289011e04a834319ca289c0ab81e1068a070417f8dab043e011c1cf84f51ce20384140829904be009445c811f093214a441b8241041a022c1a4813301060272099c36d0f1902766c68a191455011e10f809506863394513815703c236ac17f81c11aba011c1148e710b6203841408a230b21011e1a18345106e069404e8047118615543d8409d927e02744968c73076a27a463d851b08922502023c16f19a20a8c0238107026622ca151ca2b17460f245ce41a5834a22b42aa8928852f329c114421f843e078204ac29701aa02546d6849e852f289c672879903620784048829704fe13d214bc34503a5055e3068c4d01c2179207dc1ad02ae03ea12cc1db1a55095e00088c4846b2d640a38a44843f036c73841cf839e1ccc3a481cd0e9d073e0e788d30fa1086e1b082ed0349085e54e8a44841f009400f83b704f907d60fa8660841b0004191420198e612845b541d381ea127a0dfc2371c5506960df81a5059d06fe3cd8781037e04c43ce851f03521e5a0dfce1f0ed90696292879a833f207c2b8417b869e0d641b682ab02f506465138ce508c206c427188691ce2026c1f88bc0811f00740474179808a386a056cbf9015905ce4c58525128e262c38f817305ee23d40d482ce82e7000445382f702e6249c201881082e705e41a482f7059e183c0b9898682f70b042e486cd05be0bd4216819f0abd05e64c5894705ee0b3c1a1886b157a153c166898682e7147c4c541659212276c1a7895e82430d0c49b408d862e095a01cc73d0e8a183c3a0401d9862143c00e8039003a00042678b7b06122b7410786fb0b2e12ec640803709ea2b940ad8b1106ae17740908051145a27dc0e98240803b304c267808d12ee00742d886450bc60abc6a58013066a2ca200ec08d12ee133c0008173035e05e436e85970976320400e82b506be02e40b281dc82f305cc0bc808c82cb00740b285fa82f306bc0008977099e0a8c1af83350f9905ce000808d12ee133c2ed85dd0b2e15842b184bb19021834588801d0702076c06d80d51b320c8c01383f9083a045441b813102e6233c08387c0811b2b7426781790bb617742cb84bb190206ac0bd80511872178c0d585dd07b61524295845b011a0d0c29889f910fe2af44b7417b899e305a0bcc4cf15ca2b74267817906f213d20bcc1af0dba165c6408dd902f202e41ab86dd0b2e320426784bb0b2a298c6cc802709ea15041fc845b0a5505e636e859715ba1be405d412181c2133c2ed85dd0b2e0a5c25d843b024104d63c287dc82432b74267860d0eea246464040ed85b615c2057c0d70eca02bc10640d78eca035c28f8e1f0eae1d7c3b1876703521d6206bc5250ec902be3b285290eb2035c057875e81af1d943ad850d076a354410b8ca6815f147c3b240979c3211fc6e8831b1925024e279865a811b04d46cb40879542) (q (ReplayFast.packedGroup 6 0xe6c5fc852905e20f0c28685010b7606141118bf311b603cc26d83d70096011404e81e1146e2ed45d78aa1017e019a016c39b093e00040bd806d073614a424584010786125c0d3803f027600b402289b9044602740f08083178a2f1c54a8a31060a0182036c39b17f201bc18a8725122e04641db849701f201b410e81f91246086466d8b4b1bca0fac68480c90a8105ee1cd8bf902f601bc18a86f10e4a046408983b7092e03e403686e712f208742cd8cdb04e60ab4120417b8736127c00087230736089c373815d808a074a056c47f09020004056839b034e0114373406d873601b429081f0815b166c2cb8001015a071467040ad8b360e6c1228001034e011405680b90442022c4068d7e821332e453d4037806e270a07dc44902e502ee18a85b919be09641db8cab05a6134c1ad80ba806f00dc18c8905006e04240ae82c101f620a470689a10bce040c548849881f7255407d8073021103ee07d803682bb14944e140f780c60eda01bc0370f59018e1a18bb7129a03dc03140f38346075c0d34037938605c44e1803701e60f0c0a1851f0526209c1da8c5504de1e3a01bc1090a3e387c0838905006e2702084c001117d03ce4e1852502ba26ec07989cd1266256441481cd17360422079c95502ba26ec412817b0c0203ca0bdc1cd173624c20aec9bb104a05740bd8001031e062444b418f831225642f381070f0e147c6de89570b4a27120c4c1cd198e0d241a789c501e604242f1844d1c210576412815d11d6240c0c4890682f720944e6817b12b50626562834310a905ee4df81cd068605d443a415d82ba27140bd81891056200c0c783430faa0b345758826831f0d240c4880302f60d0c6f587d4831305ec0c4834310e506264aa8ac5137505ee4ac89bd105207340ae884709d505c6294817282bb170c0ae8109139905764dd89550b8603cc2268355068605740e6882b0faa330c15485490b0105762e180f3089a05d42768afb10e9018e2848025002a066c031834682af149c0b94147837a0d9a08bc117118901ce0d48072826326bc6de851f135e14a470f88ff02621e844d4814704a62d3c1da812d00a62d6a0a3c14702ae16c423c8611106d055e2d889ae828f16c40a2c001119d04de2ed84410bb104ce5148189141504ae53e8189167504962dc835d061a176a039c07302f501560398054824301cc2af400d80e6003208dc3a10565045e2998b2e822b134c145410f836a06dc2f14109938a329c07980fb0f5e0c5c28f890700a6271a07dcdbd138903ce4e289c30a5204c2064c29b00fe22ac58640c58562270a03cc529041901de0ef879080eb167c15f82e10206032468882d880e71bb403b807900e60004351407380f201dc03981250d6101ce03c869b00ee01d403980c50cda071c083818e818b01e403b80c506321a9c6de851f0d6a06a415c4079818a373c07d407780f2042403b80f30d2a321c34c40f380ee042425887091b721baa03bc00100ee03141a1810900ea01cc08780f3064e0cac34586b703260c640e380ae81e701d4039868d032606540e0811480ef0004084807500e603cc03b86950d7e36fc38040f380ea01cc34786bb1b7e1ba203bc00100ea01cc03b8117032603cc0e3867c822f36c4349407780ee36f4062407780ee0424258870e822b040c08b4077821201d403b81150dd60d0c19686d8822b01d403c844e8213045408d810906861b9208dc109003a048408d8109068636e436a411b82120d0c346410982120004193868a82130454084811b064e0d14363411b8002007419388c4821336e40008108822b04541a1811a822b0d0c08a868d068a1ae403a80731b7e1b5c29a8194824b1494062411b8daa0c9c1a286ba818b046c34e807500e606540818dd30189046e34e86f500ea01cc38581931b721c540e08195020636c408b8704818b1c146df80c4822f13f424f849904fe137c27b83df0521045603a80770659043e36a8109864e1aea07dc5250e3503ce03a80731b7e0654065c109015d031600086c480230044323409d9ca231b201fc49f007e074a040c0811ac502561ef863b0d4a1262047cd3b142a13da041c3d11a71020628e8d6880b3182458389a480af02bc68a877a808f31dc2538c7e806f050c09683b502e22da46a08b2a803f083c21b401b911604343f84003802e00dc65a81e1068a339400f801b144e011c15785e303ba1e64279809f0006067c2f54047868a339400f801b0686005c6d78037029e34dc1a2801f0686387c01cc41114ed005e01b8cb5068a053c0f08ce5003e006c1a18017035e06c44f282af026e311c26f849703a6165c02585c10476147c18b823114ee1d343bf8769076a28fc1378bfd1586043c61f4017806e07841a28ce5003e006c00b8a27068607743cc80e301c200e4023829680730d0c01c8229008f369c74a4039868a207c00e85b107ee1074026811f01e608dc128403783c20d14672801f0036005c24c8dd3093e165c2cf85c1006e0abc0ee809f007222a41d082b3046e08c43d44039868a339400f801b03c212645138037055e1e6428f81dd01c6027c2cb85c1002e023c11d862b1a0e03ec1a184831b3212042cd82610a7e15146b0824d005604c470f802d037e0a8471181e91c8e0a3c02b8c8310da0ddc5b58b3d16da107c062403783c212642cd849f1ba6) (ReplayFast.packedGroup 6 0xc541688067013226640428abb00d20d241a9836d0b1a05fc0e0820280d30c5453489e90a4e05cc6b3811080cb00344f8883700a6014443d80630f82004c4f680731bd624441a482d100c9019e00689f1106e014c028887b00c61f0400982dd0e4201d407b89ed00e637ac488834900cb29a43418ccb13d1018e0e381070e7101461a1801380de003600687c10002233c41b810700ce00343e08001119e20dc0838969038e01ea006c00d12d2018c49c805106920d2c00985b91221014641b89d5198e25a2009c83700ca00344ea80010026018c49c8069119e35240284063801a00644ea80131332018c4f6881d02ad018e0098999001a27542258019106e01944b48ccd006e374c08183431cc61972006c013106e018c0068001119e26bc00ec56f0a4e07ca006c001119e25a400e803700f224e44d7847b021a266438e89ed1c1a15bc2f382c7058a0e4c1c78911001a28441aa864d0c9e130c2a48c9700da06cc1a18afd10f5018e009806310f6007401b847d106e266400088cf12d21c8438e808313da2f4448883470bce040c3f64083820a02141548deb1b8205d4136828d03d607040e581c303fe13dc1ee8b9880c7007401b847d106e25a43908343127205bc03189eb095e130c1958ae503162442031c837003a00dc23e801319222662009c013003a00dc23e8001119e20dc0318611135d018e009801d006e11f40318939106e007401b816f12d2020c0e0832b06da24441a48b8f1419020e00e8037171e13da031c013003a1e540bf8721076e20dc00088cf12d20d0c16b806310f627b41548deb01760d24488833f0bce0dc4121818d04d5004e4ea8083003201940168173002617fc4f6401392d2004c49c8e0509d60db4452891080cb20dc00088cf135e043403240898c421972041c061006d01e600088cf0cde26ba029c9f1106e01bc04181c1038e1f0400088cf00a601e433289ae80f30d0c43d807901121bc41c588370026266420584fc8113000446780530e420b8415f847f0c76374c08985e7122210944f4834310f62bac4f64083828a01bc41b805300f7065c310834310f501e64ea80190e5501be4f88939106e000420188ce80db36044d7406993da266419280c500d20f6c6d740698002233c329838b0c923742033cd15127101864ea80190cc1014e41b8103021a374c4d74051927234540818dd30182131401b403d892a37a2005c0511b7a01e40338ca70016018429481730a4a147c18b823b00de013c029808301b200f2029c87d10ba014c3a9406180f2022c037800b0af2018423180b308b605cc6de8ca70b622e5428f8b4f007a01b403486a900a61ab2034c0791b7a002c00e85b1000209e44e884d50a062b5c0bc881f00d101b60058750807b01e410b80670b62020c044807b007a2742030c5791b7a01e40338ca7001602442a48a6309a614a428f8317047601bc0368173009e036404180610ea102465bb80790117013c037c52900dd0226044829d04c62fea044c089078e0a741318bfc811328f41318a428107085c0418a3d04d2283a041cac1078e03ac5fe4079847e329a034c001068e1a5c373400b8016019e11b8ca6809f17ac1ec817280470e8c027827d1cd1002e005823b194d002e2d881b900460a040058cab007b007426a81148017329c11f8dbd062e002c29481730a3e06e401189d11ace17ac0718231147e28542d880bd01460294130801d006e13941a1818106be38f40cc80790ef6019c034803c80f33924664808900f2020c1d881208113033414a4083876a01e614a8133029204aa037c51f1aa101b665385b10a52147c11f817308de094c2f54051994e0c5c190800a804736f40dc89d109a6135400e85b1000209ec028844304f209fc62380d9051605c41e183430a4a11bc04881d301ea147c6538023062e04fa011c3c30a4a000456b80af0ef6008c16182e10f4e1cfc5df87a280d3067408040678de62e0c179816f0e69014669e84fc8017329c00e85b100f208ec11b817300a20abc00580931a96134c513830106be1e640338cf100060e8a033c00b00020d1a030c87900a62162005c051055e329c03c81730002147c58d823f046208dc11d85b1144e33940ee879901c6388c715800b0206067c026834319d6338420c853d15462134641886d0bce0812005c0510b62329c03c851f16360abc0ee80e3169e08dc11f81731c5608c47118ce5144e1e6411d806103d20bf411a886d050a0854005805304250186292834300ce1d42028cca700f2000428f823f046208dc11d85b1003a13f4030841308c6115427b84d5142a0a2c140834700d22b5c55187508047150c2a280510b36126401140698002013401f806919d501866538079000213f411f852509ee047423780d900c1019e3c5857f0f7d018621b813d0746067c04a804b95ae0116044873a807f00440cf850309f900d66868936805b14a4000802d0e4a040c55288ce805f2ebc5b984ab175500b60bd8001073601b410380970a5200040bd839b00da00d40168725008a02740f0802f07ae125c05080ad0462049201ac0450e4a00b40bd806d07362fe45698cff196e00d424b854b04620bac045403580da00041cd803e805f00041cd803f0736122c1e18a3702ba2f5c01a840108362a841c0802f060e2f7a022c00102f601b439282e9044e)))) (q (q (ReplayFast.packedGroup 6 0x27617480c880a7000406d80e300c604f458e80a30eba2b6c06a81e101d6059c0a28c5b020616542a0841907b604bc04e8967121e312c1a780af1082014c441412f93ae312c0b28a3313ba242c0d48960824b028c09d80e301b603840538c8903de090408980eb03ee007404b84f503c1015607180db014e00a451d83b9009d00ce2be8c5b0476018409a80eb14ae306463d8c4316da2ffc63a84270066049402a812f0ee1049662d80eb16da05240924179887a05d61e08d53022100366de800c821f043c00640818102003203cc079001905ce180800c801f003c0064171855e00320b7c96b001905766a8800c82af30a4006414d994e0032098c5e300190486661800c822716fc00641018b66003207dc5b1001903ae190800c817f007408080c8815f002c3f3409b816e029c05c843301d501b66b28120802f2c6c546400b802e018c04d80af01f6071c005813b11ae041c04c806d11ae026446f8ce5077e315411d8c3f0552000c427400b801a026c07d80630016078428f8107001a02bc0e38d51022602fc46a4113801a002c462809d1b8903ee006809b015e005c450800b118a07840e4813b1136041c062c00d1aa202fe04c8bdc813700346de801711a101b612d8bdc802f0034292801680d3003423089e50cf2253428c8e7101362d5403640179132003428f8e1f002e0c742e480bf03d9005e07d800d00d2041c70f82470226007405780c5012a071c09b803702ea172427e80171089044e00683210b82165c24b85a7154e13d417780bc81f715343f180bf81f602fc26184cb022502fe00686cd017e153c28f8e1f111902fe0068e1f111d01a608388c500c602fc2638069113d045e67281b1012d03ee09d81070b86045c07d814d00c632cc31584290261053614984f509fa2794738809519ca036c04b804f019200742c9803681f7003408b813b020e0c6429283210b82165c24b84990b26053422184f50986055c07d8ccb116103ee07d88cc82af22bc07d88d4829b04ec2d3814d02ae226c1a785cb0dde130c05e4157959623320a6c88f1596223208bc00d020e0534292832108d6045c62d414d80c6231405781c903c211ac08b8be2828b170400640c589ea031427b407380ea04f447f800d0a4a26b4006813d0002149428f807312a2222445d81a9116d01ce0398950827b387c006409b836200346728a270016077404b809f0122026a09ac3170019048e3ff8a0301661b2a085c5230019041e294800c81d7315c05e40cb899613143dc408d98c231940598a4e80b31f0c3df8acd0f790146006800100a2073c15480cb00b21e24462808d020e179c4764059801a032c02c8001039202bc046876b05820b8408181f501910166000895108f201640e48611015d016600680010f12231402c808d11d9032e006880500021f7439b808d0fd61294075810b0bcd0146006800103c2032c0918bcb062e014415481350fd604b45a481531602126209ac00d00022f2c18b813511da05344624135801a13c4294809c80a300340f0800117960c5c02887d110a21c444324051801a07845e5831700a21f5c3e78a97025a1f6c57a8b4880a300340008bcb062e0144462814d10ad0146006800117960c5c585805110a61824424412383c2000406581230e661d3c3a48b0b0e960146016805082470aa43c48b0b09e21e0c016809c8197048c57c87470552254409a8641019504366a5810d1a8e364a09dc51f001904ce006800b06860d1400184fd09ee0254099894d026e022c04281bb027a127c24b81030b2e170402b88950a3e0c5c09d413d801a002c00184f709fa0d1404a8133129a04dc042834304fe04f401e80f30a3e04fe0068e1f15de299c39d413d801a12641a281030016000c27e84f7012a253409b808b037602141a1851f1c3e015c44a813b81fa307a09bc01d006e0bbc24b4133801a0d14005800300c604c6095801d0305000e1a18003144e2cc2095c00d001613f4659808a824b07845f14121996202f208cc5a70b96130c2658012822b293462880b318a9044e04880bc8223120424b40859a3e022a041c09918a900ae0428037010600aa075c0eb0bcd04366c9813705c904160488036820315c424b40f7835632fa045c08b09ed022604484f48117047404b4085810a022c01b40f581e232fa079c49f09fa13dc1ea8cd915ad03ae00e83fa819b2c7436d84728193007424c40c797ce2dc40a48a5a818b13cc0718395002503062198d92817f131c31f40bd803a006205dc3c502e502ce1e38172815b0f240b940a1879605ca04ec44d02e502661da8172812f12a4271409389520d8a01bc4c1006d02461f8803681170fd401b4089899a00da042c485006d020e24380368007000c0b9407b80c610aa03bc4f300ed01e600581e4801f018c007403d86fa00f203ac131136101be0bc809880db01845e0406999a605ca033c12303c2181433d8af880cb2b5c39d40638a4a003201ac03511890186005800c80a7073404440518c0205ca00ec47f006d006625d80368027031c01b400d92d2051400981c1003200344d7883700ca253400e4013906e00344d7810d00f6004a00cc837001a26bc086805110f6275400c8088801b0034029803700c200344f8806312220d3c4bf4063801a014c3418051001a014c00989f100ca20dc43d80630f82) (q (ReplayFast.packedGroup 6 0xa457b80411cf5016e09d8497003a078c172817514ed00d627e825709fa0d8416e805b006a04644eb403589fa05b401a405b89861b244eb403595b200d2023c13d008e153c031890e80b30264529404780020164023854f00c6227a02cc0470002170c00d80d7020e0d3c096809903a9014e03188cc808f153c023806312cd011e160854f00c6006c1a78cc50f7d001e08380390051001600380048087054c002404182be001201cc23f000900de0898004804b08dc0024003809a0004001800502b61a92001c0050276044c0128001092a01340ad8003006e02446754003800a000c0ad882d00c200e201dc4f500a500e60f0811709e9000e0028025092a01340a7815b0276110c0718413081a0a2403c8395006e044c001882d144e361c6728069047605842ba8231001100960028001092a056c0c14009804a009c00484ab007500265c58ba717222e1c0048a8e804f30045b78c4518d22b242bd8c1a804b00e4639402384760012010c2310009007e61f80b11889006e0758004803304bc5f1401586862162007c5130ae90016083813d000a04ec00a8964800b001462d800f00c6053400d80cd09ee06f400f82110031007e0028c5b029a006c58e86db0472003c03180cd09ee007c6978361068604ec6ac8147053e362c2538c0b00ba2fd44e78ab8803f018c0a6801b000a316c06681450b2e0d840078085003d0066007814d003600141b08343003205a45e18c8b0ea1007e19a80368037003c5a082a7000a160c00cc0630276279c00ac00518b604ec2538082800b041c007813b002a2c6c5e580cf027a110c031814d18aa016c2108025047a010c11c8233186a2fd40028adb00e2007c00c8d5904ca312c5a08c21033a0a0a00cc0b7088205042518c5c802b04f4221800f027605346288bcb017631541df8d67087e1b6c62e84fb166a139c4eb400f827a003c0f1800f19ca053400786db002a000400c802102ce08cc58f8a1d003601ca010c015001e02dc083813b02aa050401380228033000408380150082053c65a81450b32165c0a6800f0db602dc09d8063004e013c0468ca5085e104400c80f50041010613e8ae6802b04f400a4025815a293200ac041001e041c09d814d0db6005462580fd03c60514592800f1cee02dc08381450b32339400f8021004a32fc04d4021829a003c36d80b90276018c19f83431912008464f4015820e32d400a4041820e04ec00b8c548073011c2558ba0804309d4020400f801e041c09d80630042198c1df81d9020e018c6528c5d18aa128c65681570047007c08a4021801e050c083813b18b600840aa8159047a08e41198c35163e03441df8b5f18b604ec031814d000a31546ac82650842312c50e80e91841008652680a1015a31446a68c54801f078401c89e50276041c1df800f007205340b78021144e08940ee879901c2036c1208023009d003e01c813b020e0efc031814d0002078451384f502de27947388097001e038406d80c9026608940d0824080a702bc0924039820e04ec031814d0002038c0a285970b32165401c8053092e1264177839514f20d1c5138d8705d2201a029c0e31b0e04ec0838063029a014c652800105a9014e513824e8073041c031866301c605bc0478ca502760efc1a18d87029a00e2020c041057500ee1008c7c804f05bc0008293077a009c31c80ee804328ec010402998ce293c0568c648043013c11c8233005205dc1b080208053013c11f823300c600ec002402581ee0222010c41118ca319c05d8c60801f0034000800f00b20322007c00d047e003c00ac4990b2e0512007c00f092a053400a8021004a029c014800d01be288c0698419061e1c0c052805305b2095403d851314f5014e007800d01be053400a8021004a029c0148a2301a61064187870300a6028c06e80a501262e140a28101021208cc0b5405980d60ba2007c00d092e165c11f8144801b018c09a800f04aa005401080250e06019401482d90002029c09d80a3014a29ec07d80610b4200746c98a110019015661d8165148900360a68025002a003411b8231023e0152007c063001e04ec05380a50ae60484014801500ca00041dd80530146009409e81390282047c0e980c915ae288c04b8d2b0196035402c400f80ca000409d8053014e028c09e8b1d027201840078d93013901ee0128021002a1c0c12a854080cb01ec053802902760eec51d804f01b204d400080530146009400a8335027a049c09181411a36019203dc07b046e05340bd407b826a04ec052807b02f700a400a813b1476029c1dd808d0002014c0518025027a049c0a08d1b15ae37b203dc0fb029a01ec1188176826b04f409a4165816630fa09ac0a7005204ec1dd8053002a018c09a8165074e02fc027812b08d505960518053026a04e40128141000202941af80a7005204ec1dd8d2b05d2032456b8d9302621da453b413981d618d209aca3b014e00a409d83bb009e036405180a506be02340008053004a00540be812702460d340a680eb02722b5c3bd873506961cda097ca35015a2f72092cc7f01ab29640568c76815f131426589d680ab018407d80a70146032424c810d1b2638e4199813080a7014c030800d03c1014e07180db0052029c02a83b9009e005409d83a70002038406a80a3004a008409e81250416014c27a81db012e) (ReplayFast.packedGroup 5 0xe09d8017001a00a4030810300c604f4000801b000a00f4001804d09fa047427b846f098610041a180f908260b6404a81370116021405a800f00621d446f6878b1bd61efa018c01b027a37d40128021004604ec01c80011c92332444a80c7050e00c40058a7f1002179c312885b19962182018c833008e20e2014c0610002006c05280a3014e2b9404b801d092e000c01f400d8072032424f84990052028c053800d0dfa046c0188061012e2b92018c49f0092006c0118063007211ac0f080e6805b132c0134029893e032409d8017003604f46fa80250042008c03180390002004c03081331ce200c422185f5005200b46c38077144e093c004402d800200a400d80f3008900a624c84830192006c04a80f709ed004e24c8483019204ec00b801b027a37d403180390002078456b8013012a32fc316810f01960492009c01b027a37d401c81e115ae127c002834300620112002c13b0026041c0028063004a008409e806101f600a4016862d0252043409b402d820e00140108025002600a401c801b02ba000407d804f074200f467586a5020a001407d810700c6008401280130052000400d803902ba013c1d08ce119d601840f0813d169e043405a81730a9214dc0198605025d00a6002813d00c6018407d80c9093e126408683a10b36167c05480b5014602dc31682b303f605cc2b981e7049a22f2009c005027a03ec083801b169e00e40ae80610002004c07682db074e0324024810d02e2043c0254013800a04f4031806101f6125c027801d01ca0432002c13d0036001400984e503c1004e083800509ca0d8402c802d00260b9401a8ad8802700142728361003a032403680390052010400980bd123a04a2016c059005a032403680430072015a016c039000a131427282e517ca00b45998a5902961da40b18ddb174a061c1a6402d808600e45b78a59029200b202cc037000a139424b859f003a00e417284c514b231bc05080b318fe2bcc63b4057803604ec01180210ed21dfc07e8cc900b22f745b485f1182900162088004805b006c3b440078276005c001805a800b0d84003800500ae00b4021805e805b00b41e8810b099229da02bc035000d01062198d91123a0c4201ac361006e00d424b849f0b3e2bcc02d4035800a0d841e7801b1bea018c4608a76800b0d8401a805d000a13dc24c80ff01920f4c020801b0276018c079812b082604fa002c3d300020d840818043000a225400d805680bb0d8401a84f70082127c083805b800a0232020c3cf0222020201ac13b09e639dc53b843102e9001e1b08035027613d40bc8006806b00d41b0813b1cee016c083801714ee))) (q (ReplayFast.packedGroup 4 0x134316804e8017067c235804e8013001c00d800303c204ec00b80390012002c18586050031002e0028343000e003400d80030276005c09e8df5004a008401180630072013c02a8b7f00160ccc06681e1154601440e780c510f9002e027862d018204c405780268013003400d800105d20024241803d02a2106a004c0050686001c000800d0036207c001813b002e018c01c80370c763384675800b001e0ccc098803b006e018c09d80030002003400d881f000e00141a1863b19c233ac24b800b002e003c1e68333027a37d401280210046110c13f8008801f00dc031813b00060004006801b103e001c00283430c7633846758497001614b420081e1002e04f46fa8025004600e40078019005e09fc0f0801f010e030c2fc863104922eea007c00300361812005c00505ca002c6b086d08017001415e83cd0bb1001e000800d0036207c174813b006e007405f863b19d61a94048802a8007000c24b801d007204ec00b804f001a00a403081030036018c099806f001e07046c38ce5022e34cc003841b07b600e409d8017009e110c24b801d08ee008c02a8061003604f46fa80250042002c01688388017000400582e3027a018c018857d0bce243a018c061027a12b42e285e7032e09a4430400f892e007423b806309ee04ac2618b470835) (q (ReplayFast.packedGroup 3 0x18c002890f00120014031803712ce002c4f78061080a274a005c0470b910026002806300361efa002c13d003600243b78009000a006c0d4878a8013001c002804700122af409e8b2d0b9200544714009800604f44a88b0711dd00160018075027a001c00284e500c200245838912800b000c002400980361ed403087c2800f04ec09e80071132222c02981a91191001e00388c500c22342003c00309ca001600d80668007041c000813d000600140308006800b02ac054807f00fa006c0028367067e004459c40078006027c000801b0022004a001c13b002e018c01c80010036003400180070016002407886a5197e) (ReplayFast.packedGroup 1 0x10276001c0028002800f04f400d8007000a1eec583890c8007000c4d44005827a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22401 : (runProg 6 (evenMask 217) (s22401,get4 s22401 0) p22401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h46 h50 h54 h58 h61 h64 h78 h84 h94 h96 h107 h108 h114 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s22401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4981 u78 78) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),Z6715,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,(R (R Z7561 u44 44) u108 108),Z1924,Z1924⟩,Z3382⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5310 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),Z6919,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2117 121),(R (R Z7845 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z4030⟩,⟨⟨Z436,(R Z5471 u60 60),Z436,Z436⟩,⟨Z1387,Z7096,Z1387,Z1387⟩,(R u121 Z2544 121),Z4559⟩,⟨⟨(R Z649 u78 78),(R (R Z5687 u50 50) u114 114),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1698 65),Z7300,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4826 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5019 u60 60) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z948 84),(R Z6754 u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1984 7),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3491⟩,⟨⟨(R u71 Z319 71),(R Z5351 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z6943,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u43 Z2207 43),Z4190⟩,⟨⟨(R Z488 u78 78),(R (R (R Z5515 u50 50) u96 96) u114 114),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u84 Z1440 84),(R Z7136 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u116 (R u84 Z2702 84) 116),(R (R (R Z4688 u50 50) u60 60) u114 114)⟩,⟨⟨(R u7 Z716 7),Z5765,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,(R (R Z7379 u44 44) u108 108),Z1756,Z1756⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4862 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5055 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1017 84),Z6818,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2023 71),(R (R Z7719 u44 44) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3633⟩,⟨⟨(R u7 Z336 7),Z5393,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R (R Z7012 u44 44) u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2346 u110 110) u125 125),Z4295⟩,⟨⟨(R Z545 u107 107),(R Z5584 u60 60),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z7192 u28 28),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R Z2767 u118 118) u125 125),(R Z4748 u78 78)⟩,⟨⟨Z758,(R (R Z5823 u50 50) u114 114),Z758,Z758⟩,⟨(R Z1817 u107 107),(R (R Z7440 u44 44) u108 108),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z4892 u50 50) u60 60) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5221,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z6888,Z1076,Z1076⟩,⟨Z2070,(R (R Z7772 u44 44) u108 108),Z2070,Z2070⟩,Z3895⟩,⟨⟨(R u71 Z368 71),Z5419,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7059,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2452 u107 107),(R Z4414 u60 60)⟩,⟨⟨Z593,(R Z5634 u96 96),Z593,Z593⟩,⟨(R Z1601 u96 96),Z7258,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2859,Z4795⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5850 u60 60),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1879,(R (R Z7475 u44 44) u108 108),Z1879,Z1879⟩,Z3317,(R Z4947 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4989 u60 60) u78 78) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),Z6720,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7592 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3388⟩,⟨⟨Z269,Z5317,Z269,Z269⟩,⟨(R u7 Z1139 7),Z6924,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2131 u107 107),(R Z4058 u78 78)⟩,⟨⟨Z453,Z5489,Z453,Z453⟩,⟨Z1391,(R (R Z7103 u44 44) u108 108),Z1391,Z1391⟩,(R u121 Z2551 121),Z4623⟩,⟨⟨Z654,(R (R Z5695 u50 50) u114 114),Z654,Z654⟩,⟨(R u65 Z1704 65),Z7325,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2923 116),(R Z4831 u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5033 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),Z6772,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),Z7668,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3501⟩,⟨⟨(R u71 Z324 71),Z5359,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,Z6975,Z1197,Z1197⟩,Z2295,Z4196⟩,⟨⟨(R Z492 u78 78),(R Z5530 u60 60),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7151,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u116 (R u84 Z2712 84) 116),(R Z4716 u60 60)⟩,⟨⟨(R u7 Z723 7),(R (R Z5774 u50 50) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u114 114),Z7404,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u57 Z3031 57),Z4867⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5197,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R Z6841 u28 28),Z1046,Z1046⟩,⟨Z2042,(R Z7734 u28 28),Z2042,Z2042⟩,Z3651⟩,⟨⟨(R u7 Z340 7),(R (R Z5403 u50 50) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R Z7031 u44 44) u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u43 Z2412 43),(R Z4318 u96 96)⟩,⟨⟨Z551,(R Z5595 u96 96),Z551,Z551⟩,⟨Z1553,(R (R Z7198 u44 44) u108 108),Z1553,Z1553⟩,Z2825,(R Z4771 u96 96)⟩,⟨⟨Z771,(R Z5830 u60 60),Z771,Z771⟩,⟨Z1825,(R Z7448 u28 28),Z1825,Z1825⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z4901 u60 60)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5248,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1088,Z6893,Z1088,Z1088⟩,⟨Z2076,(R (R Z7791 u44 44) u108 108),Z2076,Z2076⟩,(R Z3974 u78 78)⟩,⟨⟨(R u1 Z389 1),(R Z5431 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1320 94),Z7069,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z4431 u96 96)⟩,⟨⟨(R Z597 u108 108),(R (R (R (R Z5641 u50 50) u60 60) u96 96) u114 114),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1614,(R (R Z7274 u44 44) u108 108),Z1614,Z1614⟩,Z2866,Z4799⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5855 u50 50) u60 60) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,(R (R Z7497 u44 44) u108 108),Z1899,Z1899⟩,Z3326,(R Z4952 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4996 u50 50) u78 78) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z928,Z6732,Z928,Z928⟩,⟨Z1957,Z7612,Z1957,Z1957⟩,Z3427⟩,⟨⟨Z292,Z5328,Z292,Z292⟩,⟨(R u7 Z1148 7),Z6934,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4082 u78 78)⟩,⟨⟨Z469,(R (R (R Z5497 u50 50) u60 60) u114 114),Z469,Z469⟩,⟨Z1423,(R (R Z7114 u44 44) u108 108),Z1423,Z1423⟩,(R u116 Z2640 116),Z4654⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5706,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1723,(R (R Z7349 u44 44) u108 108),Z1723,Z1723⟩,(R u57 Z2947 57),Z4839⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5040 u60 60) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z6783 u28 28),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u71 Z2010 71),(R Z7690 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3517⟩,⟨⟨(R u71 Z328 71),Z5370,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u20 20),Z6985,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4243⟩,⟨⟨Z514,(R (R Z5560 u50 50) u114 114),Z514,Z514⟩,⟨(R u94 Z1474 94),(R (R Z7163 u44 44) u108 108),(R u94 Z1474 94),(R u94 Z1474 94)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4732 u60 60)⟩,⟨⟨(R u71 Z740 71),(R (R Z5778 u50 50) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u43 Z1770 43),Z7416,(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u121 Z3045 121),(R Z4881 u60 60)⟩⟩,⟨⟨⟨Z87,(R Z5209 u96 96),Z87,Z87⟩,⟨Z1062,(R (R Z6859 u44 44) u108 108),Z1062,Z1062⟩,⟨Z2054,(R (R (R Z7744 u28 28) u44 44) u108 108),Z2054,Z2054⟩,Z3696⟩,⟨⟨(R u7 Z344 7),(R (R Z5407 u50 50) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),Z7042,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2431,(R Z4362 u60 60)⟩,⟨⟨Z574,(R (R (R Z5611 u50 50) u96 96) u114 114),Z574,Z574⟩,⟨Z1566,(R (R Z7211 u44 44) u108 108),Z1566,Z1566⟩,Z2836,(R (R Z4778 u50 50) u114 114)⟩,⟨⟨Z779,(R Z5837 u60 60),Z779,Z779⟩,⟨(R u116 Z1850 116),Z7461,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z3255,(R (R Z4924 u78 78) u96 96)⟩⟩,⟨⟨⟨Z189,(R Z5275 u60 60),Z189,Z189⟩,⟨(R u94 Z1104 94),Z6900,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2080,(R (R Z7814 u44 44) u108 108),Z2080,Z2080⟩,Z3990⟩,⟨⟨(R u65 Z418 65),(R Z5438 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z7073,Z1341,Z1341⟩,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z4451 u96 96)⟩,⟨⟨Z620,(R (R Z5650 u60 60) u96 96),Z620,Z620⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z7289 u44 44) u108 108),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2873,Z4810⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5862 u50 50) u60 60) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1905,(R (R Z7518 u44 44) u108 108),Z1905,Z1905⟩,Z3353,(R (R (R Z4960 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5015 u50 50) u78 78) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u20 20),Z6742,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7623 u44 44) u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3469⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5346 u50 50) u96 96) u114 114),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1167 71),Z6938,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z4095 u78 78)⟩,⟨⟨Z481,(R Z5504 u60 60),Z481,Z481⟩,⟨Z1430,Z7127,Z1430,Z1430⟩,(R u116 Z2697 116),(R (R Z4682 u50 50) u114 114)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5741 u50 50) u60 60) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,Z7370,Z1743,Z1743⟩,(R u121 Z2957 121),Z4846⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5046 u50 50) u78 78) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6794,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2018 71),Z7705,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3547⟩,⟨⟨(R u71 Z332 71),Z5378,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1224,(R (R (R Z6997 u28 28) u44 44) u108 108),Z1224,Z1224⟩,Z2336,Z4259⟩,⟨⟨Z540,(R (R (R Z5575 u50 50) u60 60) u114 114),Z540,Z540⟩,⟨(R u94 Z1481 94),Z7179,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2758,(R Z4739 u78 78)⟩,⟨⟨(R u71 Z748 71),(R Z5788 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1813 u107 107),Z7427,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z3057 121),Z4888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5216 u50 50) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R (R Z6878 u44 44) u108 108),Z1072,Z1072⟩,⟨Z2061,(R (R (R Z7755 u28 28) u44 44) u108 108),Z2061,Z2061⟩,Z3825⟩,⟨⟨(R u71 Z364 71),Z5412,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),Z7052,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2443,Z4391⟩,⟨⟨Z583,(R Z5629 u96 96),Z583,Z583⟩,⟨Z1595,(R (R Z7244 u44 44) u108 108),Z1595,Z1595⟩,Z2853,(R Z4786 u96 96)⟩,⟨⟨Z791,(R Z5845 u60 60),Z791,Z791⟩,⟨(R Z1866 u108 108),Z7468,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4935 u60 60) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5298 u50 50) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 Z1113 94),Z6905,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z7829 u44 44) u108 108),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z4002⟩,⟨⟨(R u65 Z427 65),(R Z5452 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R (R Z7078 u44 44) u108 108),Z1373,Z1373⟩,(R (R Z2504 u110 110) u128 128),Z4486⟩,⟨⟨Z641,Z5669,Z641,Z641⟩,⟨(R u65 Z1689 65),Z7296,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2878,Z4814⟩,⟨⟨(R u65 Z856 65),(R Z5869 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,(R (R Z7535 u44 44) u108 108),Z1920,Z1920⟩,Z3372,(R Z4967 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4983 u78 78) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z6716,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1925,Z7581,Z1925,Z1925⟩,Z3384⟩,⟨⟨Z247,Z5311,Z247,Z247⟩,⟨(R u7 Z1132 7),Z6920,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R (R Z7850 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z4038⟩,⟨⟨Z440,Z5481,Z440,Z440⟩,⟨Z1388,(R Z7097 u28 28),Z1388,Z1388⟩,(R u121 Z2547 121),(R Z4582 u60 60)⟩,⟨⟨(R Z650 u78 78),Z5690,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1700 65),(R (R Z7303 u44 44) u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z4827 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5020 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),Z6757,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1986 7),(R (R Z7656 u44 44) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3495⟩,⟨⟨(R u71 Z320 71),Z5352,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R (R Z6955 u44 44) u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R u43 Z2210 43) u44 44) u171 171),Z4191⟩,⟨⟨(R Z489 u78 78),(R Z5516 u96 96),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R Z1443 u96 96),(R (R Z7141 u44 44) u108 108),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u116 Z2709 116),Z4699⟩,⟨⟨(R u7 Z719 7),(R Z5766 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u114 114),Z7383,(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z3018,Z4863⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5056 u60 60) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z6825 u44 44) u108 108),Z1023,Z1023⟩,⟨Z2030,(R (R Z7723 u44 44) u108 108),Z2030,Z2030⟩,Z3641⟩,⟨⟨(R u7 Z337 7),(R Z5395 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z7018 u44 44) u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2401,(R Z4306 u60 60)⟩,⟨⟨Z546,(R Z5586 u60 60),Z546,Z546⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7193,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4749 u60 60) u78 78)⟩,⟨⟨Z761,(R (R (R Z5826 u50 50) u60 60) u114 114),Z761,Z761⟩,⟨Z1818,Z7443,Z1818,Z1818⟩,Z3211,(R (R Z4893 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5233 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z6889,Z1077,Z1077⟩,⟨Z2071,Z7777,Z2071,Z2071⟩,Z3907⟩,⟨⟨(R u71 Z369 71),(R (R Z5425 u50 50) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7060,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2453 u107 107),(R Z4416 u60 60)⟩,⟨⟨(R Z594 u108 108),(R (R Z5636 u60 60) u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1602 u96 96),(R (R Z7261 u44 44) u108 108),(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2860,Z4796⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5851,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1893,(R (R Z7479 u44 44) u108 108),Z1893,Z1893⟩,Z3318,(R Z4948 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4990 u78 78) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),Z6724,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z7593 u28 28) u44 44) u108 108),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3390⟩,⟨⟨Z270,(R (R Z5321 u50 50) u114 114),Z270,Z270⟩,⟨(R u7 Z1141 7),Z6925,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2136,(R Z4059 u78 78)⟩,⟨⟨Z456,Z5490,Z456,Z456⟩,⟨Z1392,Z7106,Z1392,Z1392⟩,(R Z2556 u114 114),(R Z4643 u60 60)⟩,⟨⟨Z657,(R (R (R Z5696 u50 50) u60 60) u114 114),Z657,Z657⟩,⟨Z1712,(R (R Z7328 u44 44) u108 108),Z1712,Z1712⟩,(R (R Z2928 u118 118) u128 128),(R (R (R Z4832 u50 50) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5034 u60 60) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6773,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1996 7),(R (R Z7669 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3503⟩,⟨⟨(R u71 Z325 71),Z5360,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1202,Z6976,Z1202,Z1202⟩,Z2310,Z4235⟩,⟨⟨Z499,Z5531,Z499,Z499⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z7154 u44 44) u108 108),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u116 (R Z2713 u114 114) 116),(R Z4722 u60 60)⟩,⟨⟨(R u71 Z733 71),(R (R Z5775 u50 50) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1763 u114 114),Z7405,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u57 (R u43 Z3032 43) 57),Z4876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5198,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1053,(R Z6843 u28 28),Z1053,Z1053⟩,⟨Z2044,(R (R (R Z7737 u28 28) u44 44) u108 108),Z2044,Z2044⟩,Z3663⟩,⟨⟨(R u7 Z341 7),(R (R Z5404 u50 50) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),Z7037,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u43 Z2413 43),Z4322⟩,⟨⟨Z557,(R (R Z5596 u60 60) u96 96),Z557,Z557⟩,⟨Z1554,Z7203,Z1554,Z1554⟩,Z2826,Z4773⟩,⟨⟨Z772,(R Z5833 u60 60),Z772,Z772⟩,⟨Z1831,(R (R (R Z7449 u28 28) u44 44) u108 108),Z1831,Z1831⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z4903 u60 60)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5252 u50 50) u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6894,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2077,(R (R Z7799 u44 44) u108 108),Z2077,Z2077⟩,(R Z3976 u78 78)⟩,⟨⟨(R u1 Z392 1),(R Z5435 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1326 94),Z7070,(R u94 Z1326 94),(R u94 Z1326 94)⟩,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z4439 u96 96)⟩,⟨⟨(R Z598 u108 108),(R (R (R Z5642 u50 50) u96 96) u114 114),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z7279 u44 44) u108 108),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2868,(R Z4800 u96 96)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5858 u50 50) u60 60) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1900,Z7505,Z1900,Z1900⟩,Z3327,(R (R Z4953 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5000 u60 60) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),Z6733,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1963,Z7613,Z1963,Z1963⟩,Z3428⟩,⟨⟨(R Z294 u78 78),(R Z5338 u60 60),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1158 71),Z6935,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z4083 u78 78)⟩,⟨⟨Z470,(R (R Z5498 u50 50) u114 114),Z470,Z470⟩,⟨Z1424,Z7120,Z1424,Z1424⟩,(R u116 Z2644 116),(R Z4666 u60 60)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5707 u60 60),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1730,(R Z7355 u28 28),Z1730,Z1730⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4841⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5042 u50 50) u78 78) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6787,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2012 71),(R Z7692 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3521⟩,⟨⟨(R u71 Z329 71),(R Z5371 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,(R (R Z6988 u44 44) u108 108),Z1212,Z1212⟩,(R (R Z2321 u61 61) u173 173),(R Z4248 u60 60)⟩,⟨⟨Z522,Z5563,Z522,Z522⟩,⟨(R u94 Z1475 94),(R (R Z7167 u44 44) u108 108),(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4734 u78 78)⟩,⟨⟨(R u71 Z742 71),(R Z5781 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,(R (R Z7419 u44 44) u108 108),Z1771,Z1771⟩,(R u121 Z3046 121),Z4882⟩⟩,⟨⟨⟨Z88,Z5211,Z88,Z88⟩,⟨Z1064,(R (R Z6865 u44 44) u108 108),Z1064,Z1064⟩,⟨Z2057,(R Z7749 u28 28),Z2057,Z2057⟩,Z3756⟩,⟨⟨(R u71 Z361 71),Z5408,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R Z7043 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2435,(R Z4364 u60 60)⟩,⟨⟨Z575,(R (R Z5615 u60 60) u96 96),Z575,Z575⟩,⟨Z1591,(R (R Z7223 u44 44) u108 108),Z1591,Z1591⟩,Z2848,Z4781⟩,⟨⟨Z780,(R (R Z5840 u50 50) u114 114),Z780,Z780⟩,⟨(R u116 Z1856 116),Z7463,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z3256,(R Z4927 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5286 u50 50) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z6901,Z1105,Z1105⟩,⟨Z2081,(R (R Z7819 u44 44) u108 108),Z2081,Z2081⟩,Z3992⟩,⟨⟨(R u65 Z421 65),(R (R Z5441 u60 60) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z7074,Z1358,Z1358⟩,Z2489,(R (R Z4462 u60 60) u96 96)⟩,⟨⟨Z621,(R (R Z5652 u60 60) u96 96),Z621,Z621⟩,⟨(R u1 Z1663 1),Z7293,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2874,(R Z4811 u60 60)⟩,⟨⟨(R u65 Z847 65),(R Z5864 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1911,(R Z7524 u28 28),Z1911,Z1911⟩,Z3355,(R (R Z4964 u60 60) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5016 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z944 84),(R (R Z6744 u44 44) u108 108),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z7627 u44 44) u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3471⟩,⟨⟨(R Z298 u78 78),(R Z5347 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1169 71),Z6939,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2186 u108 108) u122 122),(R (R (R Z4099 u50 50) u78 78) u114 114)⟩,⟨⟨Z482,(R Z5506 u60 60),Z482,Z482⟩,⟨(R u84 Z1434 84),(R Z7130 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u116 (R u84 Z2699 84) 116),(R (R Z4683 u50 50) u114 114)⟩,⟨⟨(R u7 Z710 7),(R Z5745 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1749,(R (R Z7373 u44 44) u108 108),Z1749,Z1749⟩,(R u121 Z2961 121),(R Z4847 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5049 u60 60) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6795,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2019 71),(R (R Z7708 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3548⟩,⟨⟨(R u71 Z333 71),Z5379,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1227 84),(R Z6998 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R Z2342 u110 110) u125 125),(R Z4263 u96 96)⟩,⟨⟨(R Z541 u107 107),(R (R Z5576 u50 50) u114 114),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1485,Z7181,Z1485,Z1485⟩,Z2761,(R (R (R Z4745 u50 50) u78 78) u114 114)⟩,⟨⟨(R u71 Z749 71),(R (R Z5817 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,(R (R Z7430 u44 44) u108 108),Z1814,Z1814⟩,(R u121 Z3059 121),(R (R Z4889 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5217,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,(R (R Z6880 u44 44) u108 108),Z1073,Z1073⟩,⟨Z2067,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2067,Z2067⟩,Z3854⟩,⟨⟨(R u71 Z365 71),(R Z5413 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1282,Z7055,Z1282,Z1282⟩,(R Z2448 u107 107),Z4402⟩,⟨⟨Z584,(R (R Z5630 u60 60) u96 96),Z584,Z584⟩,⟨Z1597,(R Z7250 u28 28),Z1597,Z1597⟩,Z2854,Z4787⟩,⟨⟨Z802,Z5846,Z802,Z802⟩,⟨Z1871,Z7469,Z1871,Z1871⟩,(R (R Z3260 u125 125) u128 128),(R Z4936 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5301 u50 50) u60 60) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z6906,Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R (R Z7833 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z4010⟩,⟨⟨(R u65 Z428 65),Z5453,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z7081,Z1379,Z1379⟩,(R (R Z2505 u108 108) u128 128),(R (R Z4490 u50 50) u114 114)⟩,⟨⟨Z644,(R Z5670 u60 60),Z644,Z644⟩,⟨(R u65 Z1692 65),(R Z7297 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2888,(R (R Z4820 u50 50) u114 114)⟩,⟨⟨Z859,(R Z5871 u60 60),Z859,Z859⟩,⟨Z1921,(R (R Z7542 u44 44) u108 108),Z1921,Z1921⟩,Z3373,(R (R Z4977 u60 60) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4984 u78 78) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),Z6717,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1928,(R (R Z7584 u44 44) u108 108),Z1928,Z1928⟩,Z3385⟩,⟨⟨Z267,(R Z5312 u60 60),Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z6922 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2126 121),(R Z4042 u60 60)⟩,⟨⟨Z446,(R (R Z5482 u50 50) u114 114),Z446,Z446⟩,⟨Z1389,Z7099,Z1389,Z1389⟩,(R u121 Z2548 121),(R Z4583 u60 60)⟩,⟨⟨Z651,(R Z5691 u60 60),Z651,Z651⟩,⟨(R u65 Z1701 65),Z7313,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2910 116),(R Z4828 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5030 u50 50) u78 78) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R (R Z6760 u44 44) u108 108),Z969,Z969⟩,⟨(R u7 Z1987 7),Z7660,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3498⟩,⟨⟨(R u71 Z321 71),Z5356,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1177,Z6964,Z1177,Z1177⟩,(R (R (R u43 Z2212 43) u44 44) u171 171),Z4194⟩,⟨⟨Z490,(R (R Z5519 u60 60) u96 96),Z490,Z490⟩,⟨Z1447,Z7146,Z1447,Z1447⟩,(R u116 (R u84 Z2710 84) 116),(R Z4703 u60 60)⟩,⟨⟨(R u7 Z720 7),(R (R Z5768 u50 50) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,(R (R Z7392 u44 44) u108 108),Z1760,Z1760⟩,(R u57 Z3029 57),Z4864⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5193,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R (R Z6835 u44 44) u108 108),Z1032,Z1032⟩,⟨Z2035,(R (R Z7727 u44 44) u108 108),Z2035,Z2035⟩,Z3642⟩,⟨⟨(R u7 Z338 7),(R (R Z5397 u50 50) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1244 57),(R (R Z7023 u44 44) u108 108),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u43 Z2402 43),(R Z4307 u60 60)⟩,⟨⟨Z547,(R Z5588 u96 96),Z547,Z547⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7194,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R (R Z2770 u118 118) u125 125),(R Z4750 u78 78)⟩,⟨⟨Z768,(R (R Z5827 u50 50) u114 114),Z768,Z768⟩,⟨Z1819,(R Z7445 u28 28),Z1819,Z1819⟩,Z3231,(R Z4896 u60 60)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5240 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1079,Z6890,Z1079,Z1079⟩,⟨Z2072,(R (R Z7778 u44 44) u108 108),Z2072,Z2072⟩,Z3931⟩,⟨⟨(R u71 Z370 71),Z5426,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1315 94),Z7061,(R u94 Z1315 94),(R u94 Z1315 94)⟩,Z2454,Z4419⟩,⟨⟨(R Z595 u108 108),(R (R (R Z5638 u50 50) u96 96) u114 114),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1603 u96 96),(R (R Z7268 u44 44) u108 108),(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2862,(R Z4797 u60 60)⟩,⟨⟨(R Z809 u96 96),(R Z5852 u60 60),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1894,(R (R Z7483 u44 44) u108 108),Z1894,Z1894⟩,Z3319,(R Z4949 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4992 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u114 114),Z6725,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1951,(R (R Z7601 u44 44) u108 108),Z1951,Z1951⟩,Z3413⟩,⟨⟨Z286,Z5322,Z286,Z286⟩,⟨(R u7 Z1143 7),Z6926,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z4067 u78 78)⟩,⟨⟨Z459,(R (R Z5494 u50 50) u114 114),Z459,Z459⟩,⟨Z1393,Z7107,Z1393,Z1393⟩,Z2613,(R Z4644 u60 60)⟩,⟨⟨Z663,(R (R Z5697 u50 50) u114 114),Z663,Z663⟩,⟨Z1714,Z7332,Z1714,Z1714⟩,(R u57 Z2941 57),(R (R Z4836 u60 60) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5036 u50 50) u78 78) u114 114),Z35,Z35⟩,⟨(R u84 Z1002 84),(R (R Z6775 u44 44) u108 108),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),(R (R Z7682 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3505⟩,⟨⟨(R u71 Z326 71),(R Z5361 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1203 u20 20),(R (R Z6978 u44 44) u108 108),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4236⟩,⟨⟨(R u43 Z503 43),(R Z5540 u60 60),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z7159 u44 44) u108 108),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2719,(R Z4724 u60 60)⟩,⟨⟨(R u71 Z736 71),(R (R Z5776 u50 50) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1764 u114 114),(R (R Z7407 u44 44) u108 108),(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u57 Z3033 57),(R (R Z4877 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5202 u50 50) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1056,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1056,Z1056⟩,⟨Z2047,(R Z7741 u28 28),Z2047,Z2047⟩,Z3668⟩,⟨⟨(R u7 Z342 7),(R (R Z5405 u50 50) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),Z7040,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2429,Z4342⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z5597 u96 96),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z1557,Z7204,Z1557,Z1557⟩,Z2827,Z4774⟩,⟨⟨Z774,(R Z5835 u60 60),Z774,Z774⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z7454,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z4921 u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5256 u60 60),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6895,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2078,(R (R Z7808 u44 44) u108 108),Z2078,Z2078⟩,Z3983⟩,⟨⟨(R u1 Z398 1),(R Z5436 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1331 94),Z7071,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z4447 u50 50) u96 96) u114 114)⟩,⟨⟨Z599,(R Z5646 u96 96),Z599,Z599⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z7283 u44 44) u108 108),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2869,Z4801⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5860 u50 50) u60 60) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,(R (R Z7508 u44 44) u108 108),Z1902,Z1902⟩,Z3351,(R Z4954 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5010 u60 60) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z6737,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z7614 u44 44) u108 108),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3441⟩,⟨⟨(R Z295 u78 78),(R Z5340 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1163 71),(R Z6936 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2171,(R Z4091 u78 78)⟩,⟨⟨Z476,(R Z5501 u60 60),Z476,Z476⟩,⟨(R u84 Z1428 84),Z7122,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u116 Z2646 116),(R Z4667 u60 60)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5730 u60 60),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1734,(R (R (R Z7358 u28 28) u44 44) u108 108),Z1734,Z1734⟩,(R u121 Z2955 121),(R (R Z4843 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5043 u50 50) u78 78) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z6789 u44 44) u108 108),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2013 71),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3545⟩,⟨⟨(R u71 Z330 71),(R (R Z5376 u50 50) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1215 84),(R Z6994 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2332,Z4251⟩,⟨⟨Z525,(R Z5564 u60 60),Z525,Z525⟩,⟨(R u94 Z1476 94),(R (R Z7169 u44 44) u108 108),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4736 u78 78)⟩,⟨⟨(R u71 Z745 71),(R Z5784 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u43 Z1773 43),Z7420,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u121 Z3048 121),(R (R Z4883 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5214,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,(R (R Z6870 u44 44) u108 108),Z1067,Z1067⟩,⟨Z2058,(R (R (R Z7750 u28 28) u44 44) u108 108),Z2058,Z2058⟩,Z3823⟩,⟨⟨(R u71 Z362 71),Z5409,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),Z7047,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2437,(R Z4371 u96 96)⟩,⟨⟨Z577,(R (R (R Z5626 u50 50) u96 96) u114 114),Z577,Z577⟩,⟨Z1592,Z7227,Z1592,Z1592⟩,Z2850,(R Z4782 u60 60)⟩,⟨⟨Z782,(R (R (R Z5841 u50 50) u60 60) u114 114),Z782,Z782⟩,⟨Z1857,(R (R Z7464 u44 44) u108 108),Z1857,Z1857⟩,Z3257,(R Z4929 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5290 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1107 94),Z6902,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2082,(R (R Z7823 u44 44) u108 108),Z2082,Z2082⟩,Z3994⟩,⟨⟨(R u65 Z422 65),(R (R Z5448 u50 50) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1363 u28 28) u155 155),Z7075,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R Z4463 u60 60) u96 96)⟩,⟨⟨Z625,(R Z5661 u60 60),Z625,Z625⟩,⟨(R u1 Z1666 1),Z7294,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2876,Z4812⟩,⟨⟨(R u65 Z849 65),(R Z5866 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,(R (R (R Z7527 u28 28) u44 44) u108 108),Z1914,Z1914⟩,Z3357,(R Z4965 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5017 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z945 84),Z6749,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z7639 u44 44) u108 108),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3472⟩,⟨⟨(R u7 Z317 7),(R Z5348 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z6940,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2187 u110 110) u122 122),(R (R Z4115 u60 60) u78 78)⟩,⟨⟨Z486,(R Z5508 u60 60),Z486,Z486⟩,⟨(R u84 Z1435 84),(R Z7132 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u116 Z2700 116),(R (R (R Z4685 u50 50) u60 60) u114 114)⟩,⟨⟨(R u7 Z713 7),(R Z5748 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1751,Z7377,Z1751,Z1751⟩,(R u121 Z2962 121),Z4848⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5052 u60 60) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z6802 u44 44) u108 108),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2021 71),Z7712,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3550⟩,⟨⟨Z334,Z5381,Z334,Z334⟩,⟨(R Z1232 u96 96),Z7002,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R Z2344 u110 110) u125 125),Z4274⟩,⟨⟨(R Z543 u107 107),Z5580,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1487,(R (R Z7184 u44 44) u108 108),Z1487,Z1487⟩,Z2764,(R Z4746 u78 78)⟩,⟨⟨(R u71 Z751 71),Z5820,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1815 u107 107),Z7437,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z3069 u107 107),(R (R Z4890 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5219,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1074,Z6884,Z1074,Z1074⟩,⟨Z2068,(R (R (R Z7763 u28 28) u44 44) u108 108),Z2068,Z2068⟩,Z3866⟩,⟨⟨(R u71 Z366 71),Z5414,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1288,Z7056,Z1288,Z1288⟩,(R Z2449 u107 107),Z4403⟩,⟨⟨Z586,(R (R (R Z5632 u50 50) u96 96) u114 114),Z586,Z586⟩,⟨Z1598,(R Z7252 u28 28),Z1598,Z1598⟩,Z2855,(R (R Z4793 u50 50) u114 114)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5847,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1873,(R (R Z7470 u44 44) u108 108),Z1873,Z1873⟩,(R (R Z3261 u125 125) u128 128),(R (R Z4939 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5304,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u94 Z1116 94),Z6910,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z7837 u44 44) u108 108),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z4011⟩,⟨⟨(R u65 Z430 65),(R Z5462 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z7087,Z1384,Z1384⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z4508 u60 60)⟩,⟨⟨(R Z646 u78 78),(R (R Z5681 u50 50) u114 114),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1694 65),Z7298,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z4824 u60 60)⟩,⟨⟨Z864,(R Z5872 u60 60),Z864,Z864⟩,⟨Z1922,(R (R Z7548 u44 44) u108 108),Z1922,Z1922⟩,Z3375,(R Z4978 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4985 u50 50) u78 78) u96 96) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z892 84),Z6719,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1931,(R Z7590 u28 28),Z1931,Z1931⟩,Z3386⟩,⟨⟨Z268,Z5315,Z268,Z268⟩,⟨(R u7 Z1137 7),Z6923,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2128 121),(R Z4044 u60 60)⟩,⟨⟨Z452,Z5485,Z452,Z452⟩,⟨Z1390,Z7101,Z1390,Z1390⟩,(R u121 Z2550 121),(R Z4584 u60 60)⟩,⟨⟨Z653,(R (R Z5693 u50 50) u114 114),Z653,Z653⟩,⟨(R u65 Z1703 65),(R (R Z7316 u44 44) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2911 116),(R Z4830 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5031 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),Z6764,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1990 7),(R (R Z7663 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3500⟩,⟨⟨(R u71 Z322 71),(R (R Z5357 u50 50) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R (R Z6967 u44 44) u108 108),Z1182,Z1182⟩,(R (R (R u43 Z2213 43) u44 44) u171 171),Z4195⟩,⟨⟨(R Z491 u78 78),(R (R Z5526 u50 50) u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1461,(R (R Z7148 u44 44) u108 108),Z1461,Z1461⟩,(R u116 (R u84 Z2711 84) 116),(R Z4704 u60 60)⟩,⟨⟨(R u7 Z722 7),(R Z5772 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u114 114),(R (R Z7394 u44 44) u108 108),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u57 (R u43 Z3030 43) 57),Z4865⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5195 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R Z6840 u28 28),Z1044,Z1044⟩,⟨Z2041,(R (R Z7729 u44 44) u108 108),Z2041,Z2041⟩,Z3649⟩,⟨⟨(R u7 Z339 7),Z5399,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1245 57),(R (R Z7027 u44 44) u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u43 Z2407 43),Z4311⟩,⟨⟨Z548,(R (R (R Z5592 u50 50) u96 96) u114 114),Z548,Z548⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),Z7195,(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,(R Z2771 u125 125),Z4768⟩,⟨⟨Z770,Z5829,Z770,Z770⟩,⟨Z1822,(R Z7446 u28 28),Z1822,Z1822⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z4899 u60 60)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5245 u60 60) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1082,Z6892,Z1082,Z1082⟩,⟨Z2074,(R (R Z7787 u44 44) u108 108),Z2074,Z2074⟩,Z3947⟩,⟨⟨Z386,(R Z5429 u60 60),Z386,Z386⟩,⟨(R u94 Z1319 94),(R (R Z7064 u44 44) u108 108),(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2463,(R Z4422 u96 96)⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5640 u50 50) u96 96) u114 114),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1604 u96 96),Z7273,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2865,Z4798⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5854 u50 50) u114 114),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1898,(R (R Z7485 u44 44) u108 108),Z1898,Z1898⟩,Z3320,(R Z4951 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4995 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R (R Z6727 u44 44) u108 108),Z917,Z917⟩,⟨Z1954,(R (R Z7608 u44 44) u108 108),Z1954,Z1954⟩,Z3422⟩,⟨⟨Z289,Z5324,Z289,Z289⟩,⟨(R u7 Z1146 7),(R (R Z6928 u44 44) u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R Z4071 u78 78) u96 96)⟩,⟨⟨Z462,(R (R Z5496 u50 50) u114 114),Z462,Z462⟩,⟨(R u84 Z1422 84),Z7110,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2632,Z4647⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5705 u60 60),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1717,Z7336,Z1717,Z1717⟩,(R u57 Z2946 57),(R Z4837 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5037 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6782,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2007 71),(R Z7689 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3506⟩,⟨⟨(R u71 Z327 71),Z5368,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),(R Z6982 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4238⟩,⟨⟨(R u43 Z512 43),(R Z5549 u60 60),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7162,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2735,(R Z4730 u60 60)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5777 u50 50) u60 60) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u43 Z1767 43),Z7408,(R u43 Z1767 43),(R u43 Z1767 43)⟩,(R u57 (R u43 Z3034 43) 57),Z4880⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5207,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1058,(R (R Z6852 u44 44) u108 108),Z1058,Z1058⟩,⟨Z2048,(R Z7743 u28 28),Z2048,Z2048⟩,Z3670⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5406 u50 50) u60 60) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),Z7041,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2430,Z4350⟩,⟨⟨Z573,(R (R Z5606 u60 60) u96 96),Z573,Z573⟩,⟨Z1560,Z7208,Z1560,Z1560⟩,Z2830,Z4777⟩,⟨⟨Z777,Z5836,Z777,Z777⟩,⟨Z1845,(R (R Z7457 u44 44) u108 108),Z1845,Z1845⟩,Z3254,(R Z4922 u78 78)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5266 u60 60),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1103,(R (R Z6897 u44 44) u108 108),Z1103,Z1103⟩,⟨Z2079,(R (R Z7812 u44 44) u108 108),Z2079,Z2079⟩,Z3986⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5437 u50 50) u96 96) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1338 u122 122),(R Z7072 u28 28),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R (R Z2479 u44 44) u64 64) u176 176),(R Z4450 u96 96)⟩,⟨⟨Z609,(R (R Z5648 u60 60) u96 96),Z609,Z609⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z7287 u44 44) u108 108),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2872,(R (R Z4807 u50 50) u114 114)⟩,⟨⟨(R u65 Z843 65),(R (R Z5861 u50 50) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,Z7515,Z1903,Z1903⟩,Z3352,(R Z4958 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5014 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R Z6738 u28 28),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1973 u118 118),Z7617,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3443⟩,⟨⟨Z296,(R Z5344 u96 96),Z296,Z296⟩,⟨(R u71 Z1165 71),Z6937,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z4094 u78 78)⟩,⟨⟨Z480,Z5502,Z480,Z480⟩,⟨(R u84 Z1429 84),(R (R Z7124 u44 44) u108 108),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2665,(R Z4668 u60 60)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5736 u60 60),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1740,(R (R Z7366 u44 44) u108 108),Z1740,Z1740⟩,(R u121 Z2956 121),Z4844⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5045 u50 50) u60 60) u78 78) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6790,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2016 71),(R (R Z7701 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3546⟩,⟨⟨(R u71 Z331 71),Z5377,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1221 84),(R Z6996 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2334,Z4255⟩,⟨⟨Z531,(R (R Z5566 u50 50) u114 114),Z531,Z531⟩,⟨(R u94 Z1478 94),Z7173,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2757,(R (R Z4738 u78 78) u96 96)⟩,⟨⟨(R u71 Z746 71),(R Z5786 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z7423,Z1788,Z1788⟩,(R u121 Z3055 121),(R Z4887 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5215,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R (R Z6874 u44 44) u108 108),Z1070,Z1070⟩,⟨Z2059,(R Z7751 u28 28),Z2059,Z2059⟩,Z3824⟩,⟨⟨(R u71 Z363 71),Z5411,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R (R Z7049 u44 44) u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2441,Z4383⟩,⟨⟨Z578,(R Z5627 u96 96),Z578,Z578⟩,⟨Z1594,Z7241,Z1594,Z1594⟩,Z2852,Z4784⟩,⟨⟨Z783,(R (R Z5842 u50 50) u114 114),Z783,Z783⟩,⟨(R u116 Z1860 116),Z7465,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R Z3258 u125 125) u128 128),(R Z4930 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5296 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1110 94),Z6903,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2083,(R (R Z7827 u44 44) u108 108),Z2083,Z2083⟩,Z3996⟩,⟨⟨(R u65 Z424 65),Z5451,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1364 u28 28) u155 155),Z7076,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R Z4464 u60 60) u96 96)⟩,⟨⟨Z638,(R (R Z5666 u50 50) u114 114),Z638,Z638⟩,⟨(R u1 Z1672 1),Z7295,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2877,(R Z4813 u96 96)⟩,⟨⟨(R u65 Z854 65),(R Z5868 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z7532,Z1919,Z1919⟩,Z3359,(R (R Z4966 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5018 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z947 84),Z6753,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1981 7),(R Z7645 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3489⟩,⟨⟨(R u71 Z318 71),(R Z5349 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R Z6942 u44 44) u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z4116 u60 60) u78 78)⟩,⟨⟨(R Z487 u78 78),(R Z5509 u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1436,(R (R (R Z7133 u28 28) u44 44) u108 108),Z1436,Z1436⟩,(R u116 (R u84 Z2701 84) 116),(R (R (R Z4686 u50 50) u60 60) u114 114)⟩,⟨⟨(R u7 Z714 7),(R Z5750 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,Z7378,Z1753,Z1753⟩,(R u121 Z2963 121),(R Z4857 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5054 u60 60) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z6814 u44 44) u108 108),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2022 71),(R (R Z7714 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3613⟩,⟨⟨(R u7 Z335 7),(R (R Z5391 u50 50) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z7005 u44 44) u108 108),Z1235,Z1235⟩,(R (R Z2345 u110 110) u125 125),Z4283⟩,⟨⟨(R Z544 u107 107),(R Z5582 u60 60),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1499 u125 125),Z7191,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2766 u118 118) u125 125),(R Z4747 u78 78)⟩,⟨⟨Z754,(R Z5821 u60 60),Z754,Z754⟩,⟨(R Z1816 u107 107),Z7438,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u116 Z3106 116),(R (R Z4891 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5220 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,Z6886,Z1075,Z1075⟩,⟨Z2069,(R (R (R Z7765 u28 28) u44 44) u108 108),Z2069,Z2069⟩,Z3868⟩,⟨⟨(R u71 Z367 71),Z5416,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7057,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2450 u107 107),Z4408⟩,⟨⟨Z589,(R Z5633 u96 96),Z589,Z589⟩,⟨(R Z1600 u96 96),(R (R (R Z7253 u28 28) u44 44) u108 108),(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2856,Z4794⟩,⟨⟨(R Z806 u78 78),(R Z5848 u60 60),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1876,Z7471,Z1876,Z1876⟩,(R Z3263 u125 125),(R (R (R Z4946 u50 50) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5308 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 Z1119 94),(R (R Z6913 u44 44) u108 108),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2115 121),(R (R Z7843 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z4022⟩,⟨⟨(R u65 Z431 65),(R (R Z5467 u50 50) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,Z7095,Z1386,Z1386⟩,(R u57 Z2518 57),(R Z4548 u60 60)⟩,⟨⟨(R Z647 u78 78),(R Z5685 u60 60),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1695 65),Z7299,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z4825⟩,⟨⟨Z881,Z6713,Z881,Z881⟩,⟨Z1923,(R (R Z7557 u44 44) u108 108),Z1923,Z1923⟩,Z3378,(R (R Z4979 u78 78) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22401 ok22401)
