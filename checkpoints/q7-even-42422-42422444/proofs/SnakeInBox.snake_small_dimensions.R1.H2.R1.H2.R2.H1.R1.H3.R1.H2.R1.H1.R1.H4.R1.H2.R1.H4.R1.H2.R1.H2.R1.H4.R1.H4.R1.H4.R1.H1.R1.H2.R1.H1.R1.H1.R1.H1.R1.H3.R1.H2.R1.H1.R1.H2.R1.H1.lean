import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s36041 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774704907143184412) (lf 7969903271426765963326) (lf 90117)) (node (lf 29140078370853) (lf 810742498040643628) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973270597) (lf 126456722931776) (lf 5973270597) (lf 5973270597)) (node (lf 16108036326) (lf 1130517866820010022) (lf 16108036326) (lf 16108036326))) (node (node (lf 81000833945388945089052676) (lf 963875882702389312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 864790088797077556) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 1008926170412744794) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1103512763743715396) (lf 2023603) (lf 2023603))) (node (node (lf 46731190509573) (lf 100066027552796) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187621) (lf 954863182198292534) (lf 3557187621) (lf 3557187621)) (node (lf 65427317907527) (lf 1130496974085505032) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293455) (lf 972852292208689160) (lf 3293455) (lf 3293455))) (node (node (lf 10478020867438799962132) (lf 98967321215016) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115691372703) (lf 116555346772026) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708973774) (lf 1130493676758532122) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178833) (lf 1071984264596013076) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 92368305733672) (lf 1044953873959813188) (lf 1597579)) (node (lf 810742502000967812) (lf 1080958476085575724) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979607107) (lf 123158993305676) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 1130517867088445482) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 119856096428122) (lf 647185) (lf 647185)) (node (lf 11068316686594672508940) (lf 8486367063997741006900) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 62128917192781) (lf 126458870415456) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 1103500669518282826) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626117) (lf 864776897073512476) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388647) (lf 8486421108292781178934) (lf 12282388647) (lf 12282388647)) (node (lf 66526426882133) (lf 1130525561388253192) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227943) (lf 7969903241739952013320) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 7527136365566029725736) (lf 6375596059) (lf 6375596059)) (node (lf 4362477601) (lf 1080990361923141690) (lf 4362477601) (lf 4362477601)) (node (lf 123710025113761) (lf 1130493677161185312) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408225) (lf 972867685371478052) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 864790088797028363) (lf 10000343173) (lf 10000343173)) (node (lf 819750800968704162) (lf 8265096202707324796972) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 44535388921869) (lf 117661971955796) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 138003205521456) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 756690506016423964) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 116560312827956) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 15435907174) (lf 1728595) (lf 1728595)) (node (lf 208915397509180) (lf 138004280311896) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 1777813) (lf 123155772080156) (lf 1777813) (lf 1777813)) (node (lf 1405158271735988264) (lf 981884782378696758) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 52232909840411) (lf 1130494775330652172) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 7453151215494289850380) (lf 3391797) (lf 3391797))) (node (node (lf 87046201075363972919820304) (lf 8265096200508301541416) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161633475) (lf 8265096213702441074752) (lf 14161633475) (lf 14161633475)) (node (lf 1603345245797105700) (lf 134705744969760) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3457387) (lf 8191291208715307974694) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740061023700435124228) (lf 954863185889493046) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92919941079177) (lf 94566053920812) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886822541) (lf 14228062292) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 1130525565012131902) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 810733698726395932) (lf 10805715081) (lf 10805715081)) (node (lf 91880723694654925561987088) (lf 1008905280631341108) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972254741) (lf 138002266234954) (lf 48933972254741) (lf 48933972254741)) (node (lf 3416479) (lf 7969687068957837836296) (lf 3416479) (lf 3416479))) (node (node (lf 85232590957989897477251082) (lf 8486276985408123666472) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362575925) (lf 954868679756480570) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1130534357749841932) (lf 15101305045) (lf 15101305045)) (node (lf 3162439) (lf 7231979437793722482700) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 11275108392) (lf 2617548835) (lf 2617548835)) (node (lf 116561454579844) (lf 981890278594658368) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407277777063) (lf 1130517866685792292) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424633) (lf 936853181466918960) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286731) (lf 864776899690758172) (lf 8781587032269226901566) (lf 286731)) (node (lf 55528357404677) (lf 819749694074175532) (lf 55528357404677) (lf 55528357404677)) (node (lf 5973270537) (lf 1080969471739166784) (lf 5973270537) (lf 5973270537)) (node (lf 16108036264) (lf 134705745018918) (lf 16108036264) (lf 16108036264))) (node (node (lf 112711552868493) (lf 1008911878976176192) (lf 112711552868493) (lf 112711552868493)) (node (lf 95669055742090) (lf 1008905279020417076) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966989007) (lf 1035947768177016922) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 1103496271203270726) (lf 1859795) (lf 1859795))) (node (node (lf 10182981059645553156100) (lf 963856087936090140) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93091568025196665124454420) (lf 7527136373262611120182) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881991) (lf 1130507969201946632) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162395) (lf 7305766411889671651336) (lf 3162395) (lf 3162395))) (node (node (lf 86322065875085) (lf 7896026211044618059816) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935485086) (lf 117655797940282) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926440472734) (lf 137999044444186) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473749) (lf 7969741122048971030554) (lf 3473749) (lf 3473749)))) (node (node (node (lf 873787397950750852) (lf 810742500255236140) (lf 8191291226307494019142) (lf 873787397950750852)) (node (lf 88859811084653856798556166) (lf 7822284272944942678060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 1035940072535146572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 1130534359763107882) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647199) (lf 15033524320) (lf 647199) (lf 647199)) (node (lf 129753983303844) (lf 105565196386356) (lf 129753983303844) (lf 129753983303844)) (node (lf 132505178595533) (lf 131956428636256) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986667575) (lf 138004280197194) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957683957892) (lf 105563585773596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16577388711) (lf 8043735279319965663286) (lf 16577388711) (lf 16577388711)) (node (lf 6510288981) (lf 1130534357481406472) (lf 6510288981) (lf 6510288981)) (node (lf 3162411) (lf 8191327221019652587528) (lf 3162411) (lf 3162411))) (node (node (lf 14966595743) (lf 864783494143279144) (lf 14966595743) (lf 14966595743)) (node (lf 12953567392) (lf 16107044922) (lf 12953567392) (lf 12953567392)) (node (lf 1013431976714764448) (lf 137999447097376) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375461) (lf 1044957170347261988) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074117765) (lf 963869285632622644) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652258) (lf 963864884968865836) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1495239061920055308) (lf 1008922872817385556) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 202317723713584) (lf 16846225456) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214731789) (lf 6641602571436743295004) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 8486466143189543338036) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 983146) (lf 14430150867) (lf 14430150867)) (node (lf 2007261) (lf 138004280361054) (lf 2007261) (lf 2007261))) (node (node (lf 10805747849) (lf 8855473069064303984668) (lf 10805747849) (lf 10805747849)) (node (lf 33539064422427) (lf 123157516910646) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765696388194831515674) (lf 1130507969470382092) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211577) (lf 1044916486805815308) (lf 3211577) (lf 3211577))) (node (node (lf 12953329823) (lf 116559507521576) (lf 12953329823) (lf 12953329823)) (node (lf 6778560579) (lf 8855392024062220468288) (lf 6778560579) (lf 6778560579)) (node (lf 61029808365639) (lf 1130494776941264932) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309935) (lf 127554757722154) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1138699) (lf 100064887128118) (lf 1138699) (lf 1138699)) (node (lf 92919873962120) (lf 819754092120686644) (lf 92919873962120) (lf 92919873962120)) (node (lf 8707854109071898132620) (lf 1008923971389489238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007667) (lf 1130534361105285182) (lf 1007667) (lf 1007667))) (node (node (lf 1204243) (lf 7896017197248293535772) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491159056) (lf 98964100382772) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12544308436063486509076) (lf 1130480481410842632) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3178761) (lf 7305658325498614562824) (lf 3178761) (lf 3178761))) (node (node (lf 711654513434574986) (lf 6715425583125804515368) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4094074909) (lf 105559827677242) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 137998641790996) (lf 14832803997) (lf 14832803997)) (node (lf 3342663) (lf 1071984264059142156) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 1080956277599633448) (lf 11208532131) (lf 11208532131)) (node (lf 6912860231) (lf 1008911876358930496) (lf 6912860231) (lf 6912860231)) (node (lf 131407143526599) (lf 1103512761596231716) (lf 131407143526599) (lf 131407143526599)) (node (lf 3187075) (lf 999913472794427440) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 85771235917852) (lf 1071984267414585406) (lf 548899)) (node (lf 99517413499043) (lf 100067101294636) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352457) (lf 8855392030659290234956) (lf 5973352457) (lf 5973352457)) (node (lf 58830516477995) (lf 138000118186026) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552966797) (lf 12885426187) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 98964100038708) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1080983764853407834) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 1130525565549002822) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 85769020981276) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 8265006136212335362102) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14430134471) (lf 1130512367248523272) (lf 14430134471) (lf 14430134471)) (node (lf 3490077) (lf 7674728314962298044424) (lf 3490077) (lf 3490077))) (node (node (lf 990879889489084556) (lf 819747499211669544) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592317) (lf 119853881704506) (lf 4362592317) (lf 4362592317)) (node (lf 53332690018337) (lf 1130512368456482842) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424599) (lf 7231979448788838760480) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 94567328989228) (lf 1071984268219891786) (lf 2483101701)) (node (lf 100616656707747) (lf 864785693166534700) (lf 100616656707747) (lf 100616656707747)) (node (lf 120410416439491) (lf 1080976068808933452) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503516619794991923246) (lf 138001863180336) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302673) (lf 9329115242) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 8855355988668131672116) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 15435874404) (lf 132505178579089) (lf 132505178579089)) (node (lf 135805122822326) (lf 1130525566220091472) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1761439) (lf 8486457122796149047324) (lf 1761439) (lf 1761439)) (node (lf 8120623157) (lf 954863184614424630) (lf 8120623157) (lf 8120623157)) (node (lf 123709622509781) (lf 1130484879725854732) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326251) (lf 5903624713299868942348) (lf 3326251) (lf 3326251))) (node (node (lf 1564831) (lf 105564391079976) (lf 1564831) (lf 1564831)) (node (lf 5033746499) (lf 8265060184905422045248) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 1103490771094913056) (lf 1859683) (lf 1859683)) (node (lf 3506533) (lf 127554489286694) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221798021) (lf 98964099989515) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 981879284820557868) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 14227898452) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192074449) (lf 1130511271360757822) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288473609) (lf 7527046286976412385308) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 981883681524891700) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 134700107522068) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 138004683096174) (lf 3195139) (lf 3195139))) (node (node (lf 118757994430600) (lf 10469851164) (lf 118757994430600) (lf 118757994430600)) (node (lf 94905178124558541550665770) (lf 12214632502) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675162) (lf 1130512367516958732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359035) (lf 7969687071156861091852) (lf 3359035) (lf 3359035))) (node (node (lf 15100813469) (lf 8486484150990983086120) (lf 15100813469) (lf 15100813469)) (node (lf 6778691653) (lf 8265105220901695832128) (lf 6778691653) (lf 6778691653)) (node (lf 61029808136231) (lf 1103486373316771876) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457393) (lf 1044939578563608618) (lf 3457393) (lf 3457393)))) (node (node (node (lf 614411) (lf 105557411708935) (lf 614411) (lf 614411)) (node (lf 127554691563656) (lf 7896026217641687826484) (lf 127554691563656) (lf 127554691563656)) (node (lf 5436465227) (lf 117655798054998) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 1103496271069052996) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 810733701947621404) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 1130488177992351752) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293449) (lf 1044926382142177288) (lf 3293449) (lf 3293449))) (node (node (lf 981871590588432522) (lf 7896017203845363302440) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356244527) (lf 105561169854522) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034775) (lf 1103496267847827476) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162443) (lf 8191048004439824875540) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 7084360466799689891884) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 1008911877701107776) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941351) (lf 137999849750566) (lf 135805726941351) (lf 135805726941351)) (node (lf 3416479) (lf 7453367415764194721854) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 810740301231980584) (lf 1044943978355015748) (lf 1335429)) (node (lf 99517413499013) (lf 981879282807029804) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 963882478497087564) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 1103490771766001706) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980976582794) (lf 14228217940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 7896071253637961613364) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 14630715482) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958517) (lf 1103512763877933126) (lf 958517) (lf 958517))) (node (node (lf 14295474325) (lf 7822284264148849655836) (lf 14295474325) (lf 14295474325)) (node (lf 34638307680295) (lf 864791192066850870) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571270) (lf 1130517864806744072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195173) (lf 7674737322161552801800) (lf 3195173) (lf 3195173))) (node (node (lf 2214846491) (lf 92365688094760) (lf 2214846491) (lf 2214846491)) (node (lf 4362592289) (lf 15033172026) (lf 4362592289) (lf 4362592289)) (node (lf 1585320401457315872) (lf 1130525562596212762) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490139) (lf 8191102056431446442020) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 11543863340) (lf 1044957173836922968) (lf 4630618117)) (node (lf 127005875314855) (lf 864785694508711980) (lf 127005875314855) (lf 127005875314855)) (node (lf 981896882577490058) (lf 963886875201421396) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131957436235950) (lf 138002265882672) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1433739) (lf 6715371533333206204444) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 8265096207105371308084) (lf 7449485359) (lf 7449485359)) (node (lf 1080978823360118928) (lf 16107044964) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1007723) (lf 1130534362313244752) (lf 1007723) (lf 1007723))) (node (node (lf 14429905055) (lf 963856090218020892) (lf 14429905055) (lf 14429905055)) (node (lf 4362510377) (lf 963870383869182006) (lf 4362510377) (lf 4362510377)) (node (lf 123159866687700) (lf 1130491476795719692) (lf 123159866687700) (lf 123159866687700)) (node (lf 3244337) (lf 666609713886167052) (lf 3244337) (lf 3244337))) (node (node (lf 53328528793629) (lf 8855355982071061905448) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235326147) (lf 918839885153534016) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 1130517866417356832) (lf 15504007363) (lf 15504007363)) (node (lf 3457383) (lf 7674728331454972461094) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 12080734260) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 94566053871660) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323589) (lf 116556286476372) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506990739664) (lf 1103496270666399806) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 5436219409) (lf 774704904928591900) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 119858847760436) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 137999850315814) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 7969624018563054534664) (lf 3285391) (lf 3285391))) (node (node (lf 50031738740763) (lf 6641602578033813061672) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575931) (lf 12214681654) (lf 4362575931) (lf 4362575931)) (node (lf 15101305051) (lf 1103500665357533196) (lf 15101305051) (lf 15101305051)) (node (lf 3277119) (lf 7969759128750899150860) (lf 3277119) (lf 3277119))) (node (node (lf 15100813457) (lf 8855446054063609479208) (lf 15100813457) (lf 15100813457)) (node (lf 117111747289221) (lf 8855401031261475225664) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777123) (lf 1130512369127571492) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506547) (lf 1044953872214982698) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1663115) (lf 9329115194) (lf 1663115) (lf 1663115)) (node (lf 58827831894059) (lf 8486322028001467220020) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 117655798104150) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 1103503967650562116) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 7084369465202851627036) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 1080962874669400116) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 1130493675550572552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162383) (lf 7674611221371986198536) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 8486313014205142695976) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893935505438) (lf 1035940071326974010) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913148743045081579550) (lf 138004279754772) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293515) (lf 1044943975133790228) (lf 3293515) (lf 3293515))) (node (node (lf 15235113123) (lf 8043591158634331406380) (lf 15235113123) (lf 15235113123)) (node (lf 126458200121538) (lf 105561170149440) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870068535266394278) (lf 1103490771497566246) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539325) (lf 8781532989073698357310) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155653) (lf 810733704162213916) (lf 1044946176975650878) (lf 155653)) (node (lf 55528357437477) (lf 8855247897879028072492) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294601) (lf 1080969471202246720) (lf 4765294601) (lf 4765294601)) (node (lf 131957033582760) (lf 1103500667102363686) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 81000834017446539126980612) (lf 981890281211904064) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 954862082686664756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 8855446081551400173658) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 1130534361507938372) (lf 2056419) (lf 2056419))) (node (node (lf 46732801187861) (lf 864776894657544220) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074917) (lf 100062269489206) (lf 4094074917) (lf 4094074917)) (node (lf 103367511432038939215151174) (lf 134699301601288) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326223) (lf 127552476020744) (lf 3326223) (lf 3326223))) (node (node (lf 10478020867438799962124) (lf 819747495050919976) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 864796144030826654) (lf 116556286296122) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8265145767599913156766) (lf 1130494776270176282) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211601) (lf 7010483408616565243930) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 92368305848360) (lf 8781623064364780814404) (lf 1335443)) (node (lf 810742502202318980) (lf 94566053527596) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99739700883462732043010058) (lf 112157300392012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 1130522265135022122) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253963) (lf 119856096542810) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 864790091615698996) (lf 95119232770189) (lf 95119232770189)) (node (lf 7584096337) (lf 123153356243040) (lf 7584096337) (lf 7584096337)) (node (lf 8121147447) (lf 1130522267282505802) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670533) (lf 8486367050803601473564) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819292327) (lf 918834387595395126) (lf 12819292327) (lf 12819292327)) (node (lf 6510288983) (lf 134705744773128) (lf 6510288983) (lf 6510288983)) (node (lf 3260711) (lf 7969930263337716285448) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 7822284270745919422504) (lf 6375858207) (lf 6375858207)) (node (lf 12953567392) (lf 15435874362) (lf 12953567392) (lf 12953567392)) (node (lf 123709890896033) (lf 1130494776672829472) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440993) (lf 127554355068964) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 864790093830291508) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583082487970) (lf 954857687056285740) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 42336231399437) (lf 981901275053113428) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 134705073340464) (lf 1974385) (lf 1974385))) (node (node (lf 927837191354318986) (lf 8486258964412544385052) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 7449468967) (lf 8043744285419708792884) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 131956831289446) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 1103512765085892696) (lf 2056429) (lf 2056429))) (node (node (lf 1319049) (lf 85769960849436) (lf 1319049) (lf 1319049)) (node (lf 1405189058061565992) (lf 119858981978166) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 50033349713947) (lf 1130496974353940492) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424565) (lf 7674512144379207122956) (lf 3424565) (lf 3424565))) (node (node (lf 10625756967207516225552) (lf 954855486690852904) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 954868680830386240) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 138004279853088) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244399) (lf 1044953871946547238) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11342520453) (lf 981884783653765174) (lf 11342520453) (lf 11342520453)) (node (lf 128104447402149) (lf 11543593004) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132676) (lf 981902374564741206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 134705745215550) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 7084360458003596869660) (lf 14026940553) (lf 14026940553)) (node (lf 91882494649641645491191848) (lf 123157382692916) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12544308436063486623812) (lf 138003608412254) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3482023) (lf 1044925282630533128) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957988797898440714) (lf 774711501998358568) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362575917) (lf 963875879145439290) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 1130488178797658132) (lf 15101305037) (lf 15101305037)) (node (lf 3227975) (lf 7674701295563557027852) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 126455112319016) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 981890278997311552) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805324288199) (lf 1103500666968145956) (lf 135805324288199) (lf 135805324288199)) (node (lf 3449251) (lf 936856480001851440) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548875) (lf 954848892238331932) (lf 8191327250706466537534) (lf 548875)) (node (lf 88253503491431971867082756) (lf 7084369473998944649260) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352517) (lf 131954281152576) (lf 5973352517) (lf 5973352517)) (node (lf 61030076801099) (lf 138004279902246) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95118293049477) (lf 105562445267008) (lf 95118293049477) (lf 95118293049477)) (node (lf 94569476931722) (lf 98962757861428) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040730831) (lf 8855473103149164445786) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 1130517868967493702) (lf 1859763) (lf 1859763))) (node (node (lf 10537312403) (lf 981870486714007580) (lf 10537312403) (lf 10537312403)) (node (lf 99517816152213) (lf 7822284278442500816950) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967054551) (lf 1103489669972656136) (lf 14967054551) (lf 14967054551)) (node (lf 3195163) (lf 7674701293364533772296) (lf 3195163) (lf 3195163))) (node (node (lf 88521223348365) (lf 8264961092519480180776) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144030826654) (lf 14362001466) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1004422578034032798) (lf 1130507970409906202) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490133) (lf 8191210137324945391642) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 94567328596012) (lf 1044949476047454278) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 7896071249239915102252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813212455107) (lf 126457528238156) (lf 113813212455107) (lf 113813212455107)) (node (lf 110620845065368920025317422) (lf 134702925594672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647215) (lf 1138788) (lf 647215) (lf 647215)) (node (lf 129753983303820) (lf 7822338320538517733428) (lf 129753983303820) (lf 129753983303820)) (node (lf 132506252353743) (lf 15033368672) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577781975) (lf 1130534361910591562) (lf 16577781975) (lf 16577781975))) (node (node (lf 1499283) (lf 8486421093999130017820) (lf 1499283) (lf 1499283)) (node (lf 1107989974220161190) (lf 8265096208204882935862) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 666609718516678668) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195179) (lf 1044953869933281288) (lf 3195179) (lf 3195179))) (node (node (lf 1302683) (lf 8486367057400671240232) (lf 1302683) (lf 1302683)) (node (lf 1581216) (lf 983098) (lf 1581216) (lf 1581216)) (node (lf 1013431976714698912) (lf 1130507970812559392) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391845) (lf 1071984265669754916) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 981883684142137396) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 117659287601196) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 123159530176596) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317723467824) (lf 134706147213360) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 3288473613) (lf 6715389547731715719196) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 8855401024664405458996) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 16107110512) (lf 14698586323) (lf 14698586323)) (node (lf 1941725) (lf 1130534363252768862) (lf 1941725) (lf 1941725))) (node (node (lf 14563942549) (lf 1035913684256079900) (lf 14563942549) (lf 14563942549)) (node (lf 34638576115739) (lf 1035927976699265078) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066907) (lf 1103489670241091596) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227961) (lf 8781316788803793485836) (lf 3227961) (lf 3227961))) (node (node (lf 15100813471) (lf 8265105207707556298792) (lf 15100813471) (lf 15100813471)) (node (lf 55531042021443) (lf 954868682172563520) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808365607) (lf 1130496975964553252) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342703) (lf 7231979454286396899370) (lf 3342703) (lf 3342703)))) (node (node (node (lf 106507) (lf 100064887242806) (lf 106507) (lf 106507)) (node (lf 127554691580068) (lf 7084369478396991160372) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854107422429315212) (lf 1008923972329013334) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 1103490773510832196) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 8264952078723155656732) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 12080414772) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 1103463281693196296) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211529) (lf 7453232278088559411208) (lf 3211529) (lf 3211529))) (node (node (lf 8043492070650799079562) (lf 7084360464600666636328) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094009373) (lf 1035933474257109050) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1103489670777962516) (lf 14832738461) (lf 14832738461)) (node (lf 3408201) (lf 5903651739295679725588) (lf 3408201) (lf 3408201))) (node (node (lf 11476967587) (lf 131952670539816) (lf 11476967587) (lf 11476967587)) (node (lf 6912925767) (lf 8486511185782886891584) (lf 6912925767) (lf 6912925767)) (node (lf 131407143526567) (lf 1130534359360454692) (lf 131407143526567) (lf 131407143526567)) (node (lf 3219847) (lf 127557845057584) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771236081692) (lf 7674737355146901635140) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 864785690750566444) (lf 99517413531813) (lf 99517413531813)) (node (lf 1477229061658427460) (lf 954875279242330188) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 13355992209000575549514) (lf 1130507971483648042) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 6346382602072256233604) (lf 12886040640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538393350187) (lf 12080070708) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972615) (lf 119854821359706) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 134705745281094) (lf 991349) (lf 991349))) (node (node (lf 117110136283283) (lf 85769960505372) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566636692) (lf 864791190724673590) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804653068487) (lf 1103492968507588616) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178785) (lf 7969876220142187741192) (lf 3178785) (lf 3178785))) (node (node (lf 990878240020267148) (lf 100066832859176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356260913) (lf 1080983764853276730) (lf 35738356260913) (lf 35738356260913)) (node (lf 53332689952801) (lf 1130514567479771162) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490135) (lf 7305766425083811184672) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 1080958477897957420) (lf 1044953874765119568) (lf 4630585349)) (node (lf 127004935774371) (lf 8486367059599694495788) (lf 127004935774371) (lf 127004935774371)) (node (lf 8043708269824413548682) (lf 13691191372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192058063) (lf 134703462531120) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433745) (lf 1138808) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 918833288083767348) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353681) (lf 8053932132) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147481) (lf 134705745363024) (lf 8121147481) (lf 8121147481))) (node (node (lf 1761463) (lf 954848890963263516) (lf 1761463) (lf 1761463)) (node (lf 4362526761) (lf 116560447045686) (lf 4362526761) (lf 4362526761)) (node (lf 14564384981) (lf 1103466580496564236) (lf 14564384981) (lf 14564384981)) (node (lf 3457325) (lf 6051198665889813790732) (lf 3457325) (lf 3457325))) (node (node (lf 1826975) (lf 7822338313941447966760) (lf 1826975) (lf 1826975)) (node (lf 13356277955) (lf 918839883811356736) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 1130512368859136032) (lf 6913040483) (lf 6913040483)) (node (lf 3539301) (lf 1071947978161651750) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7231862348606289805445) (lf 98965375615028) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288670247) (lf 119858310889516) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849485) (lf 1035944469642133588) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057856721) (lf 1103490773108179006) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957257) (lf 7822194192156302082076) (lf 5435957257) (lf 5435957257)) (node (lf 1071961176664260774) (lf 8486484157588052852788) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134467) (lf 137999045009434) (lf 14430134467) (lf 14430134467)) (node (lf 3219847) (lf 5460866824533992112136) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 1080949680529866780) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1035927977907241014) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 1130514566540247052) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391803) (lf 7010483400919983849484) (lf 3391803) (lf 3391803))) (node (node (lf 106113677893777) (lf 981877084857778216) (lf 106113677893777) (lf 106113677893777)) (node (lf 6778560517) (lf 963875880085143616) (lf 6778560517) (lf 6778560517)) (node (lf 13208400242012121219142) (lf 1130507971080994852) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3482023) (lf 8781505956480817807402) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155211) (lf 105562444922938) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 8043600170231632674868) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 14362116182) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 1130517868833275972) (lf 2056437) (lf 2056437))) (node (node (lf 1269907) (lf 810733702887145500) (lf 1269907) (lf 1269907)) (node (lf 3691405331) (lf 1080962874132480052) (lf 3691405331) (lf 3691405331)) (node (lf 9003002018649834406036) (lf 1103469878763061256) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 8781397851398063046664) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 8043591156435308150824) (lf 1286173) (lf 1286173)) (node (lf 35738356244511) (lf 12885426234) (lf 35738356244511) (lf 35738356244511)) (node (lf 105784551419033653416149022) (lf 1130517865612050452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195211) (lf 7010483405318030360596) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 7527082324569524437036) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 123158187999296) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 1130507971215212582) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441021) (lf 7674728344649111994430) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597573) (lf 864783496760524840) (lf 7969930296323065118788) (lf 1597573)) (node (lf 810742502202319010) (lf 94564711350316) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 58829174317131) (lf 117661435084876) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177901) (lf 1130512369530224682) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046286980775231620) (lf 14362435670) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33538393350181) (lf 8043645206227906461748) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 123153356193888) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 1130534361642156102) (lf 2007253) (lf 2007253))) (node (node (lf 12147925125) (lf 7896071240443822080028) (lf 12147925125) (lf 12147925125)) (node (lf 65425170161703) (lf 105565330604086) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 1103500665089097736) (lf 1777753) (lf 1777753)) (node (lf 3309861) (lf 7969885227341442498568) (lf 3309861) (lf 3309861))) (node (node (lf 4228128799) (lf 1035920280117526568) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 8053882938) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401054597152) (lf 138004279803930) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162463) (lf 1044926384021225508) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483200005) (lf 819754097556504628) (lf 1071984269159415896) (lf 2483200005)) (node (lf 127005338427555) (lf 105564659515436) (lf 127005338427555) (lf 127005338427555)) (node (lf 981897982089117834) (lf 8486466160781729382484) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1080995317645164718) (lf 134704133701680) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695883) (lf 756690503197851676) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 8486457135990288580660) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966672) (lf 983140) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1007707) (lf 1103503968992739416) (lf 1007707) (lf 1007707))) (node (node (lf 117659959279762) (lf 117658213859356) (lf 117659959279762) (lf 117659959279762)) (node (lf 8120705077) (lf 117659958689846) (lf 8120705077) (lf 8120705077)) (node (lf 1794139) (lf 1103472078054785036) (lf 1794139) (lf 1794139)) (node (lf 3260721) (lf 7010429357724455305228) (lf 3260721) (lf 3260721))) (node (node (lf 53328528777233) (lf 918826691014000680) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 112163071557696) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 1103500666699710496) (lf 15504007331) (lf 15504007331)) (node (lf 3359083) (lf 7969876236634862157862) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122313) (lf 100064886734902) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 11543543852) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724033677) (lf 14227947604) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 1130517868430622782) (lf 974965) (lf 974965))) (node (node (lf 9731940489) (lf 774704905868115996) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672337) (lf 1008905279289163828) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 16845283376) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 7969660047360073564168) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707987) (lf 774711498777133096) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094124085) (lf 1080963974181027894) (lf 4094124085) (lf 4094124085)) (node (lf 14832853205) (lf 1130525561656688652) (lf 14832853205) (lf 14832853205)) (node (lf 3309887) (lf 1044928581433901068) (lf 3309887) (lf 3309887))) (node (node (lf 15101075617) (lf 1008898683561574440) (lf 15101075617) (lf 15101075617)) (node (lf 116561924366530) (lf 963875881427320896) (lf 116561924366530) (lf 116561924366530)) (node (lf 128108608643271) (lf 1103492970386636836) (lf 128108608643271) (lf 128108608643271)) (node (lf 3252619) (lf 1071984266072408106) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 475147) (lf 1155085) (lf 1155085)) (node (lf 58827831861283) (lf 8855256909476329340980) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989323) (lf 14362165334) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 1130525565414785092) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 7822239228152575868956) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 131953475846196) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 1103473177297993736) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 882780298319101960) (lf 3211535) (lf 3211535))) (node (node (lf 33537051025429) (lf 810740299017388072) (lf 33537051025429) (lf 33537051025429)) (node (lf 11732417495893667069982) (lf 112158239719482) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195735) (lf 1130534358286712852) (lf 123710025195735) (lf 123710025195735)) (node (lf 3342667) (lf 8191291198819703324692) (lf 3342667) (lf 3342667))) (node (node (lf 8338730055520019054755) (lf 8264952087519248678956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200178887) (lf 12885721152) (lf 126458200178887) (lf 126458200178887)) (node (lf 9076843046387410583718) (lf 1130512369261789222) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3383707) (lf 7674737351848366751806) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 819740903416971292) (lf 7969930293024530235454) (lf 286725)) (node (lf 55528894308389) (lf 810742498980167724) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352519) (lf 105561170198592) (lf 5973352519) (lf 5973352519)) (node (lf 15638249640) (lf 1130522264866586662) (lf 15638249640) (lf 15638249640))) (node (node (lf 81000834017453136398098442) (lf 1008911876090232839) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 783720904639398026) (lf 963869282075623476) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 123159932829786) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 1103492972668338246) (lf 2056403) (lf 2056403))) (node (node (lf 46732801122309) (lf 918820090991296540) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094074901) (lf 100063611666486) (lf 4094074901) (lf 4094074901)) (node (lf 12618104422856315822162) (lf 137997836484616) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3227925) (lf 1071931485487235080) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397525) (lf 7084369471799921393704) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565935550638) (lf 14227767354) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926708973726) (lf 1130496975293464602) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3391829) (lf 7453205266386399789082) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 11274616843) (lf 1071984267817238596) (lf 1597587)) (node (lf 1368103) (lf 11543199788) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 13691027532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 1130525563669954602) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 253959) (lf 14630871130) (lf 253959) (lf 253959)) (node (lf 130303739076749) (lf 8855301945472603127860) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461298487312) (lf 15033253984) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798679) (lf 1130525565817438282) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136348821) (lf 864776897476165660) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322663) (lf 112162400469046) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769431) (lf 138004279656456) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309863) (lf 8191291192222633558024) (lf 3309863) (lf 3309863))) (node (node (lf 1319071) (lf 7896071247040891846696) (lf 1319071) (lf 1319071)) (node (lf 1581246) (lf 131948912394298) (lf 1581246) (lf 1581246)) (node (lf 123709622460577) (lf 1130496975696117792) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490145) (lf 1044949473765752868) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 918833289358835764) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981128999074) (lf 116559775957036) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535388872717) (lf 119860995244116) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 138003608223792) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 756690507358601244) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 8265105214304626065460) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 15436021862) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 1130534362850115672) (lf 2056413) (lf 2056413))) (node (node (lf 1777825) (lf 10469802012) (lf 1777825) (lf 1777825)) (node (lf 1405189058732671016) (lf 1008906378800791606) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 12765696389844703002698) (lf 134699570036748) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522869) (lf 7969660049559096819724) (lf 3522869) (lf 3522869))) (node (node (lf 10625756967207516209168) (lf 954855487093506088) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8338874188302428700867) (lf 8486457142587358347328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603345245796859940) (lf 1130534359092019232) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3260783) (lf 1071984265803972646) (lf 3260783) (lf 3260783)))) (node (node (node (lf 11342585993) (lf 1008906381418037302) (lf 11342585993) (lf 11342585993)) (node (lf 128104447402121) (lf 1080958476622889004) (lf 128104447402121) (lf 128104447402121)) (node (lf 8117504253868195217548) (lf 119861129461846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007715) (lf 138004280098878) (lf 1007715) (lf 1007715))) (node (node (lf 14027071633) (lf 7527082315773431414812) (lf 14027071633) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 1035926877187637300) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308436063486623764) (lf 16443572347) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3514795) (lf 6272640657369000624136) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 774711502937882664) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575901) (lf 981890277923356730) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 1103469879568367636) (lf 15101304989) (lf 15101304989)) (node (lf 3260743) (lf 8191210129628363997196) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 92367030665256) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366468) (lf 981890279936835648) (lf 116561924366468) (lf 116561924366468)) (node (lf 135805324288167) (lf 1130525563267301412) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473785) (lf 972885277557686320) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286739) (lf 981870490002604060) (lf 1044953873557159998) (lf 286739)) (node (lf 95119098552483) (lf 819749696892747820) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436383241) (lf 12885884992) (lf 5436383241) (lf 5436383241)) (node (lf 61030076801067) (lf 1103512761730449446) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112710479093893) (lf 105561169854475) (lf 112710479093893) (lf 112710479093893)) (node (lf 95668988559498) (lf 1035926877187293236) (lf 95668988559498) (lf 95668988559498)) (node (lf 13893198023) (lf 1035947769116541018) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 1103500669249847366) (lf 1728691) (lf 1728691))) (node (node (lf 12147925139) (lf 1008892084880883740) (lf 12147925139) (lf 12147925139)) (node (lf 134152566751396) (lf 7896071254737473241142) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804250415303) (lf 1130511267736879112) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277083) (lf 7969849198544423469064) (lf 3277083) (lf 3277083))) (node (node (lf 720662262378037388) (lf 819747497869492264) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015575691422) (lf 1008926169741606970) (lf 105015575691422) (lf 105015575691422)) (node (lf 1843297) (lf 1103489671180615706) (lf 1843297) (lf 1843297)) (node (lf 3359063) (lf 7969903251635556663322) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 864785695783780396) (lf 1044953874094030918) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 8043645201829859950636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416455883) (lf 112158239965260) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503521126143666798638) (lf 138001460478000) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 81605370723245044590002182) (lf 126450951569415) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 7896125296833490157620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 126450951569508) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577781943) (lf 1103500669920936016) (lf 16577781943) (lf 16577781943))) (node (node (lf 1761427) (lf 918820093944234012) (lf 1761427) (lf 1761427)) (node (lf 4362526773) (lf 954863183272247350) (lf 4362526773) (lf 4362526773)) (node (lf 8120901717) (lf 1103463281961631756) (lf 8120901717) (lf 8120901717)) (node (lf 3244331) (lf 1071984263790706696) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 864783494545932328) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 7822338327135587500096) (lf 1597507) (lf 1597507)) (node (lf 1013431976446263456) (lf 1103489671583268896) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424613) (lf 765703199339659302) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074183301) (lf 1008905281906409524) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 8486484153190006341676) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301387) (lf 116555346903124) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507192107241) (lf 138004682096688) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435957261) (lf 774704901707366428) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 963869284357554228) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 134699302215688) (lf 14295916739) (lf 14295916739)) (node (lf 137455329968348) (lf 130857453920366) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14563844233) (lf 126454307012636) (lf 14563844233) (lf 14563844233)) (node (lf 34638576050203) (lf 1080963973644058678) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 1130511268005314572) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277113) (lf 5903651734897633214476) (lf 3277113) (lf 3277113))) (node (node (lf 10805813393) (lf 963862687287787560) (lf 10805813393) (lf 10805813393)) (node (lf 5704884293) (lf 116561118134336) (lf 5704884293) (lf 5704884293)) (node (lf 65428391780423) (lf 134701180649508) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375473) (lf 7674701312056231444522) (lf 3375473) (lf 3375473)))) (node (node (node (lf 221195) (lf 12214255627) (lf 221195) (lf 221195)) (node (lf 1044928033423917192) (lf 7527091336166825705524) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898083468) (lf 123159664394326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 1130512371275055172) (lf 811059) (lf 811059))) (node (node (lf 1220755) (lf 810733701544968220) (lf 1220755) (lf 1220755)) (node (lf 3691421747) (lf 8855473082258443518004) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 1130484879457419272) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 7674593206973476683784) (lf 3227913) (lf 3227913))) (node (node (lf 981871590655615114) (lf 7527082322370501181480) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564735) (lf 105560230330426) (lf 1564735) (lf 1564735)) (node (lf 8265136760400524181660) (lf 1103490770289606676) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3457353) (lf 7010456383720266088468) (lf 3457353) (lf 3457353))) (node (node (lf 12013838499) (lf 11275272232) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 1008911876761583680) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 1130496976098770982) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375485) (lf 130857453862960) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 10470121500) (lf 7969885260326791331908) (lf 1138821)) (node (lf 95119098552453) (lf 918828887084318764) (lf 95119098552453) (lf 95119098552453)) (node (lf 1477229061658427400) (lf 116561923440716) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 13355992209000575549482) (lf 1103489672254357546) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 7526974222789667537028) (lf 112159515148364) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 7527136372163099492404) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 14630600794) (lf 16040714439) (lf 16040714439)) (node (lf 958565) (lf 127556637384774) (lf 958565) (lf 958565))) (node (node (lf 10537312389) (lf 10469457948) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 8486367065097252634678) (lf 1499191) (lf 1499191)) (node (lf 14967038151) (lf 1130514566271811592) (lf 14967038151) (lf 14967038151)) (node (lf 3244321) (lf 8191237149027105013768) (lf 3244321) (lf 3244321))) (node (node (lf 990879889489035404) (lf 864783491727310888) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738356260897) (lf 14630469690) (lf 35738356260897) (lf 35738356260897)) (node (lf 53332287299617) (lf 1130517866014703642) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359067) (lf 7969849211738563002400) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 94567329103916) (lf 1044957173300052048) (lf 1409392645)) (node (lf 100617059377319) (lf 864785693569187884) (lf 100617059377319) (lf 100617059377319)) (node (lf 927853687049044106) (lf 8043744303011894837332) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192058031) (lf 138001997414448) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695889) (lf 6346436651858344083484) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 112162266251316) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670284) (lf 868452) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1693419988264583256) (lf 138004280246352) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12282224787) (lf 8265105201110486532124) (lf 12282224787) (lf 12282224787)) (node (lf 8120705079) (lf 8265105215404137693238) (lf 8120705079) (lf 8120705079)) (node (lf 15101272279) (lf 1130488178260787212) (lf 15101272279) (lf 15101272279)) (node (lf 3178801) (lf 6124985642184786214924) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 8265060171711282511912) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 8486421113790339317824) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1130514567882424352) (lf 7181475939) (lf 7181475939)) (node (lf 3359079) (lf 7231979452087373643814) (lf 3359079) (lf 3359079)))) (node (node (node (lf 73735) (lf 12080021511) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 1008900882584829996) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 1035944470581657684) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507124990184) (lf 1130512370872401982) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3288604689) (lf 8043555121041219354652) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 981883681927544884) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 134700912828448) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 7231754255613330292744) (lf 3227907) (lf 3227907))) (node (node (lf 32437673631771) (lf 131951865233436) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550600218) (lf 126456051843126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224362949183415074970) (lf 1103496267310956556) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522875) (lf 7969732107153134878732) (lf 3522875) (lf 3522875))) (node (node (lf 123708011454621) (lf 8855419032465845207080) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042086981) (lf 8486466149786613104704) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012121219110) (lf 1103489671851704356) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359091) (lf 7969903260431649685546) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1269899) (lf 119856096297018) (lf 1269899) (lf 1269899)) (node (lf 58827831877675) (lf 8264961099116549947444) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 1035945570093285462) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1103500669115629636) (lf 2007267) (lf 2007267))) (node (node (lf 1466515) (lf 98966515908636) (lf 1466515) (lf 1466515)) (node (lf 12282405043) (lf 98964100431924) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 1130491476527284232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 765686706665242632) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 8264952085320225423400) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148511) (lf 954875276826345530) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393756454942) (lf 1103500665894404116) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244363) (lf 8191102047635353419796) (lf 3244363) (lf 3244363))) (node (node (lf 15235080355) (lf 7822230229749414133804) (lf 15235080355) (lf 15235080355)) (node (lf 117661570228418) (lf 1035933474257403968) (lf 117661570228418) (lf 117661570228418)) (node (lf 135805189808295) (lf 1103489671985922086) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473789) (lf 7969876249829001691198) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204363) (lf 981877087072370728) (lf 8191291225207982391364) (lf 1204363)) (node (lf 774711505958748292) (lf 1035922479140782124) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 58829979623499) (lf 981896877006602316) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 1130514568553513002) (lf 15906480301) (lf 15906480301))) (node (node (lf 139275) (lf 119856096378970) (lf 139275) (lf 139275)) (node (lf 26941055082509) (lf 8265006135112823734324) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 15033204832) (lf 6510223437) (lf 6510223437)) (node (lf 2007221) (lf 1103496271471706186) (lf 2007221) (lf 2007221))) (node (node (lf 14295408773) (lf 8043645193033766928412) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841255) (lf 7822338321638029361206) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348821) (lf 1130522262853320712) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162407) (lf 8191246156226359771144) (lf 3162407) (lf 3162407))) (node (node (lf 6375612447) (lf 92366090747944) (lf 6375612447) (lf 6375612447)) (node (lf 4362575921) (lf 819258) (lf 4362575921) (lf 4362575921)) (node (lf 123710025179345) (lf 1130534358689366042) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277151) (lf 7969759141945038684196) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630683653) (lf 98965375107124) (lf 1071984269562069086) (lf 4630683653)) (node (lf 127005875298467) (lf 918828890037256236) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 963886875604074580) (lf 1679437) (lf 1679437)) (node (lf 131957436039342) (lf 138002668585008) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433759) (lf 7084306414808068325404) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 8855392017465150701620) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670224) (lf 1080990361923174502) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1007675) (lf 134705745428568) (lf 1007675) (lf 1007675))) (node (node (lf 1319061) (lf 8486484144393913319452) (lf 1319061) (lf 1319061)) (node (lf 8120606761) (lf 981884781036519478) (lf 8120606761) (lf 8120606761)) (node (lf 52232909905995) (lf 1130493675819008012) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309873) (lf 7231790286609372577804) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293661) (lf 112161460944936) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 7896161332227578953792) (lf 14161600707) (lf 14161600707)) (node (lf 55531981545509) (lf 1130522264463933472) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391851) (lf 7674737338654227218470) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2751537157) (lf 864791193341919286) (lf 2751537157) (lf 2751537157)) (node (lf 2751766537) (lf 1035922480349102124) (lf 2751766537) (lf 2751766537)) (node (lf 121510062301325) (lf 1080980466855444564) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007735) (lf 1103500668712976446) (lf 1007735) (lf 1007735))) (node (node (lf 10805715085) (lf 94568469331996) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446953) (lf 8486511179185817124916) (lf 62126769446953) (lf 62126769446953)) (node (lf 48933972369477) (lf 138001460928574) (lf 48933972369477) (lf 48933972369477)) (node (lf 3318163) (lf 1044916486537379848) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 7084324435803647606824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124077) (lf 12214796342) (lf 4094124077) (lf 4094124077)) (node (lf 14832853197) (lf 134705744805900) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 972854491231944716) (lf 3350935) (lf 3350935))) (node (node (lf 8265006124671624773776) (lf 123156577386536) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 954875284410613892) (lf 117660629778496) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726957799) (lf 1130514568150859812) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375481) (lf 882809985133166640) (lf 3375481) (lf 3375481)))) (node (node (node (lf 42334217805837) (lf 918839886428602432) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 819754096281436212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 131955757547606) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 134705745264708) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 819740900799725596) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 12080578612) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 1130494775062216712) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244303) (lf 909801896485978120) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 8855247895680004816936) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 13690830906) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025162959) (lf 1103469879971020826) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391821) (lf 1044953870738587668) (lf 3391821) (lf 3391821))) (node (node (lf 1351717) (lf 810742497637990444) (lf 1351717) (lf 1351717)) (node (lf 1035945575865442498) (lf 1035933474525855808) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870067985174806694) (lf 1130514568285077542) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 100064886702087) (lf 7969885257028256448574) (lf 100064886702087) (lf 100064886702087)))))) (node (node (node (node (node (lf 548871) (lf 864776894657298439) (lf 8191291221909447508030) (lf 548871)) (node (lf 55528894341157) (lf 98967589650476) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436399625) (lf 12885770304) (lf 5436399625) (lf 5436399625)) (node (lf 131957033582760) (lf 1130525563401519142) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 112710479126669) (lf 1008911876090232843) (lf 112710479126669) (lf 112710479126669)) (node (lf 783720904639398026) (lf 981883680853540916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448519) (lf 14630551642) (lf 14027448519) (lf 14027448519)) (node (lf 2056371) (lf 1130514570432561222) (lf 2056371) (lf 2056371))) (node (node (lf 10182836931262867980292) (lf 954848888547131420) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557072917) (lf 12214288438) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748167) (lf 1103486371437723656) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293461) (lf 7231979435594699227144) (lf 3293461) (lf 3293461))) (node (node (lf 88521223397517) (lf 7822239234749645635624) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935550622) (lf 117654455763002) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708908190) (lf 134700509560858) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424597) (lf 8191075029336124031002) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 11275427880) (lf 7969930297422576746566) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 7527136367765052981292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385855918090) (lf 1035940071595622476) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929839) (lf 138004279935018) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 385055) (lf 123154631426144) (lf 385055) (lf 385055)) (node (lf 95119165653132) (lf 864790092555223092) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709085573325) (lf 1080987063925211232) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 134705745313866) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283269) (lf 864776898415689756) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577454263) (lf 7896161326730020814902) (lf 16577454263) (lf 16577454263)) (node (lf 8120901719) (lf 1103512759717183496) (lf 8120901719) (lf 8120901719)) (node (lf 3326247) (lf 1044949471886704648) (lf 3326247) (lf 3326247))) (node (node (lf 12819112095) (lf 8265006128515753967656) (lf 12819112095) (lf 12819112095)) (node (lf 12953567392) (lf 868410) (lf 12953567392) (lf 12953567392)) (node (lf 1013431976714764496) (lf 134700912214048) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3514795) (lf 1044953871812329508) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 954862086377865268) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531660455) (lf 8043744281021662281772) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1495239061920104516) (lf 1008922871877861460) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317723713616) (lf 16443572272) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1140957193) (lf 92369446043676) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 963869283015376948) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 16107044970) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 134705745477726) (lf 2007277) (lf 2007277))) (node (node (lf 1777801) (lf 1035913683316555804) (lf 1777801) (lf 1777801)) (node (lf 34638710399003) (lf 1008906380142968886) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844703002650) (lf 137998104920076) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178809) (lf 8191020978444014092300) (lf 3178809) (lf 3178809))) (node (node (lf 10805829789) (lf 954855488033030184) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 954868681233039424) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1103473179177041956) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 972870983906361386) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92368641532036) (lf 100064887078966) (lf 92368641532036) (lf 92368641532036)) (node (lf 128104447385737) (lf 11543707692) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707800064226900869260) (lf 1008923970986836054) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007699) (lf 1103512763341062206) (lf 1007699) (lf 1007699))) (node (node (lf 936836693155217544) (lf 7822230220953321111580) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 91882494649641645491191824) (lf 1080962874132430900) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308434414017740820) (lf 1103458883646619656) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3383707) (lf 7231871349203642138632) (lf 3383707) (lf 3383707))) (node (node (lf 120407194837147) (lf 94569274638376) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074925) (lf 1008911876090232890) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 1130491477332590612) (lf 14832804045) (lf 14832804045)) (node (lf 3293511) (lf 1044953870201716748) (lf 3293511) (lf 3293511))) (node (node (lf 6644097059) (lf 11275157544) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 119859653066816) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 134705745002532) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506553) (lf 972891874627551280) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548883) (lf 1008892087766876188) (lf 8781623061066245931070) (lf 548883)) (node (lf 99517145063587) (lf 819749698234925100) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973254153) (lf 954875278302806092) (lf 5973254153) (lf 5973254153)) (node (lf 61030076604459) (lf 1130534359494672422) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 105562445381696) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 98963160514612) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 126458467762266) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 1130522267014070342) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295408787) (lf 85768618328092) (lf 14295408787) (lf 14295408787)) (node (lf 134152566751380) (lf 8043645207327418089526) (lf 134152566751380) (lf 134152566751380)) (node (lf 14564384967) (lf 1103490769484300296) (lf 14564384967) (lf 14564384967)) (node (lf 3391773) (lf 7305793433487435923464) (lf 3391773) (lf 3391773))) (node (node (lf 990879889489084564) (lf 819747498272145448) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1581121) (lf 1035947767908483130) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 1130511268944838682) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408215) (lf 891800691847594016) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409359877) (lf 981879282806915079) (lf 1071984267951456326) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 8265006130714777223212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 13691076684) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503521126143398363182) (lf 134703328297008) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187979) (lf 131948912394247) (lf 1187979) (lf 1187979)) (node (lf 129753983254668) (lf 8486421107193269551156) (lf 129753983254668) (lf 129753983254668)) (node (lf 123709085556881) (lf 126451891093604) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577650871) (lf 1130522267685158992) (lf 16577650871) (lf 16577650871))) (node (node (lf 1499295) (lf 7896161312436369653788) (lf 1499295) (lf 1499295)) (node (lf 3691421737) (lf 8486457137089800208438) (lf 3691421737) (lf 3691421737)) (node (lf 8120967257) (lf 666609718919331852) (lf 8120967257) (lf 8120967257)) (node (lf 3260715) (lf 5682263784414951669772) (lf 3260715) (lf 3260715))) (node (node (lf 14966579355) (lf 864783495485456424) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 7896125303430559924288) (lf 5033730115) (lf 5033730115)) (node (lf 1013430876934635680) (lf 1130511269347491872) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3457381) (lf 909818389160394790) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 98965375500340) (lf 13221666949) (lf 13221666949)) (node (lf 2751782949) (lf 981879283881033772) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 116556286427220) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192107217) (lf 1103489673596534846) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2214731785) (lf 7084324429206577840156) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 137998105485324) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 134706148212846) (lf 3187075) (lf 3187075))) (node (node (lf 14563942537) (lf 85769960898588) (lf 14563942537) (lf 14563942537)) (node (lf 32439015923739) (lf 100063612010550) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 1103490769752735756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309881) (lf 7010456379322219577356) (lf 3309881) (lf 3309881))) (node (node (lf 12953329821) (lf 117659019165736) (lf 12953329821) (lf 12953329821)) (node (lf 6778626117) (lf 8043744292016778559552) (lf 6778626117) (lf 6778626117)) (node (lf 65428391780391) (lf 137999715532836) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408241) (lf 7969849217236121141290) (lf 3408241) (lf 3408241)))) (node (node (node (lf 352267) (lf 12214951990) (lf 352267) (lf 352267)) (node (lf 127554691580040) (lf 7822239241346715402292) (lf 127554691580040) (lf 127554691580040)) (node (lf 1695823) (lf 117654858530902) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 1130514570298343492) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 8486313007608072929308) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 1035926878395613236) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 1103466580228128776) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260681) (lf 7969741112153366380552) (lf 3260681) (lf 3260681))) (node (node (lf 981870491076804746) (lf 7822230227550390878248) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356244535) (lf 1080969471201902650) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 1130514567077117972) (lf 1826911) (lf 1826911)) (node (lf 3490121) (lf 7969687075554907602964) (lf 3490121) (lf 3490121))) (node (node (lf 15235063971) (lf 810742494819418156) (lf 15235063971) (lf 15235063971)) (node (lf 118211393151171) (lf 8855446067257749012544) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726941383) (lf 134701314867238) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391869) (lf 7305793463174249873470) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 774711504212951080) (lf 8191246189211708604484) (lf 1204357)) (node (lf 99517145063557) (lf 954857684640153644) (lf 99517145063557) (lf 99517145063557)) (node (lf 1477229061658411016) (lf 963882477154910284) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 13355992207350703931434) (lf 1130511270018580522) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 7527046280383705464964) (lf 116557561659476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538124898341) (lf 7822284277342989189172) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040845519) (lf 131956025983066) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 138004280164422) (lf 958549) (lf 958549))) (node (node (lf 12147990677) (lf 7527136358968959959068) (lf 12147990677) (lf 12147990677)) (node (lf 4228309031) (lf 8855301946572114755638) (lf 4228309031) (lf 4228309031)) (node (lf 16577650887) (lf 1103496267042521096) (lf 16577650887) (lf 16577650887)) (node (lf 3277089) (lf 1044942874816839688) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 981877083783774248) (lf 1302559) (lf 1302559)) (node (lf 4362592305) (lf 123153356161082) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457315920) (lf 1130522264061280282) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391835) (lf 1071984265401319456) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 11543085063) (lf 1071984268622544976) (lf 2483134469)) (node (lf 127005338443943) (lf 8855301941074556616748) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982156300426) (lf 8265105231896812109908) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131957436235982) (lf 134703730999344) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1302667) (lf 6641584557038233780252) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 7896161325630509187124) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 131949449314404) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056315) (lf 1103512764549021776) (lf 2056315) (lf 2056315))) (node (node (lf 14429905043) (lf 8486466129995403804700) (lf 14429905043) (lf 14429905043)) (node (lf 8120623145) (lf 8486466144289054965814) (lf 8120623145) (lf 8120623145)) (node (lf 15101272277) (lf 1103469879031496716) (lf 15101272277) (lf 15101272277)) (node (lf 3211569) (lf 6272559594774731063308) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 918826689671823400) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 8855355995265201438784) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 1103496268653133856) (lf 7181492323) (lf 7181492323)) (node (lf 3408231) (lf 7305793449980110340134) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 12080021515) (lf 319495) (lf 319495)) (node (lf 2751782921) (lf 123156845821996) (lf 2751782921) (lf 2751782921)) (node (lf 121510062301381) (lf 126458065109076) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507124990160) (lf 1130514569895690302) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5436088337) (lf 774704904525938716) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 981883682867068980) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 134701181263908) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7674476113383164837896) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 10469965852) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178115550791936065562) (lf 100063612059702) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956382669815962) (lf 1130517865075179532) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244351) (lf 1044925282898968588) (lf 3244351) (lf 3244351))) (node (node (lf 12953329809) (lf 119858042454056) (lf 12953329809) (lf 12953329809)) (node (lf 117111747289283) (lf 963875880487796800) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400238163494748198) (lf 1103490771363348516) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391859) (lf 8191291210914331230250) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1400971) (lf 123151745236999) (lf 1400971) (lf 1400971)) (node (lf 32438747488291) (lf 819754094939258932) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449747535) (lf 126458199326806) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 1130522266879852612) (lf 2007251) (lf 2007251))) (node (node (lf 1728659) (lf 819740897981153308) (lf 1728659) (lf 1728659)) (node (lf 12148170915) (lf 12080463924) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 1103472077786349576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 7231889363602151653384) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 810740298614734888) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 981896874993221690) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393488019486) (lf 134705744871444) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260747) (lf 8191210134026410508308) (lf 3260747) (lf 3260747))) (node (node (lf 12013887651) (lf 7896017206044386557996) (lf 12013887651) (lf 12013887651)) (node (lf 126457663250626) (lf 1080969471202197568) (lf 126457663250626) (lf 126457663250626)) (node (lf 9076870068535266394310) (lf 1130511269750145062) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506557) (lf 1044942878440718398) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335435) (lf 1035920280117379083) (lf 1044949475913236548) (lf 1335435)) (node (lf 810740302977712260) (lf 94565114003500) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 58829979639883) (lf 1008918474770874444) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957301805228) (lf 1103496269324222506) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 253969) (lf 119853881704455) (lf 253969) (lf 253969)) (node (lf 11068316686594672508964) (lf 864790091213045812) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 7583965261) (lf 1035951067651424352) (lf 7583965261) (lf 7583965261)) (node (lf 8121147495) (lf 1130517869235929162) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295670933) (lf 8265006121918684200988) (lf 14295670933) (lf 14295670933)) (node (lf 12819292339) (lf 918834386253217846) (lf 12819292339) (lf 12819292339)) (node (lf 5973401685) (lf 1103503963624030216) (lf 5973401685) (lf 5973401685)) (node (lf 3211559) (lf 1044943974328483848) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 11274764328) (lf 4228112411) (lf 4228112411)) (node (lf 4362575905) (lf 126450951569466) (lf 4362575905) (lf 4362575905)) (node (lf 123710025179297) (lf 1103472079396962336) (lf 123710025179297) (lf 123710025179297)) (node (lf 3318163) (lf 1044928583044513828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 864790088797028359) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 112161729380396) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 963886876543598676) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317645164718) (lf 134704670638128) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695903) (lf 7895963154052764991516) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 954862085102796852) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898653840) (lf 126451891126374) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056411) (lf 127557845344344) (lf 2056411) (lf 2056411))) (node (node (lf 1220745) (lf 1008892086491807772) (lf 1220745) (lf 1220745)) (node (lf 8120705065) (lf 981884781439172662) (lf 8120705065) (lf 8120705065)) (node (lf 52232909905947) (lf 1103473177566429196) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326257) (lf 7305577262904345001996) (lf 3326257) (lf 3326257))) (node (node (lf 10625612834976808796176) (lf 7896161319033439420456) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 8043735284817523802176) (lf 15235342531) (lf 15235342531)) (node (lf 1603345245797105732) (lf 1130525562998865952) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3441003) (lf 7969930279830390702118) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2751602697) (lf 918834388870463542) (lf 2751602697) (lf 2751602697)) (node (lf 3288670217) (lf 126455380754476) (lf 3288670217) (lf 3288670217)) (node (lf 121509793800333) (lf 131955623329876) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 1130522266477199422) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 6715425576528734748700) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446929) (lf 8855446060660679245876) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734814781461) (lf 138001997799494) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326211) (lf 5903651732698609958920) (lf 3326211) (lf 3326211))) (node (node (lf 85232590831888008332066826) (lf 8043555127638289121320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124061) (lf 918839882200645690) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 138004279689228) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 127552744456204) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 92367030616104) (lf 1335331) (lf 1335331)) (node (lf 112163408068740) (lf 8265123235300205346880) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407277777095) (lf 1103496268921569316) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408249) (lf 891817184522125360) (lf 3408249) (lf 3408249)))) (node (node (node (lf 80999653353768227677749252) (lf 954868683447631936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 100067638165556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 14362280022) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 138004280148036) (lf 2023635) (lf 2023635))) (node (node (lf 46731190509587) (lf 819740902141902876) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 864791188308705334) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 1103475376321282056) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260687) (lf 936823494652854280) (lf 3260687) (lf 3260687))) (node (node (lf 33537319477261) (lf 810740299956912168) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115691372719) (lf 1008922871206674490) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162911) (lf 1130491477735243802) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457357) (lf 1044957169273520148) (lf 3457357) (lf 3457357))) (node (node (lf 55528357404707) (lf 8486313016404165951532) (lf 55528357404707) (lf 55528357404707)) (node (lf 5436399685) (lf 1035933475465379904) (lf 5436399685) (lf 5436399685)) (node (lf 132506789404841) (lf 1103496269055787046) (lf 132506789404841) (lf 132506789404841)) (node (lf 756690508633669660) (lf 8781541996272953114686) (lf 756690508633669660) (lf 756690508633669660)))))))
set_option maxRecDepth 524288 in
private def p36041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb24870508b800e1b0c05780b321160aac876c2af21c307ac146508b816202cc052c38901ba0eaa003c2231c52029487a8e4d052a358406e82231c5243d472680a5052a358403982911bd6012404981871b3a05cc87680a5044638a487a8e4d052a358403982911bd601240498097034e1afc00387611d561504765905d1d72422c2858ec5080a145474d508b834e1afc2c58581018207541c447618d7e4254228844f1d363a0c1ff8eb882c71fa43b040079c9a0a546b0818b1af603ac159806f0d7e001c7559095089e3a6c75c805908e6058c76581a102be1b66056870b030b1fac37d41638d7e123c0c240079c9a0a546b0818b1af603ac21e82b300e601bc36186bf21f63ae432b8471000e4384765908b0eee1b64386816304ea32440e782d917c5422e03786bf08460ec474d81d12115001e0af870b0e1a1b4c36c86fb0eee02b40038422a1f710f435f905d08b63b2c74190cf034243ea876d0f521da393287ac1b121e943ee1d7815f08461c343e38776a1ef035487b50f59b8a43d40b98a47075636741c480b3106d235646a8700a1eb431c1118e29105e0c8c70782bb03ca0c546e290f121ea393487cc05704a60e8411381bf0e3a1fa438950f7837e02b486b8712a1eb371436280c9019e35846948073007e438c04990d3827e063a523c6bf107301d40b64837a1a605dc0398d60905f0eac1c2430d8d9e1ba4030427b835a42fa13cc7e90dd10296052824b14b61a1c3398279061a0c3c026821d03d2383c12b813f1a5109e6125821b140e08146f540a5814a088c714806f0d7e20e44178a4f143209ec13c81b1106e0e141c48a2d062a03041668e0f1c9a089c39086d70dfa0e846e290f50266291a87ac6bf105e13ec2c58ecb219e43b405648dd887a108a41cc83703620e141c48a3b018239341d08dc5107204cc5254839944a20e48718d9d02ae237435f84fb0b163b2c2b881d114ad43ce3fd87d4906f0e3c1118e29144a298c13c883700de029472690d51d721afc1d5905d1d96433c87990dc844701dc11150f39c9a0eac876c0d121d3050c694507d889e10da4f7c07920f900ee183803b0415235611388178dba1c923dec7f10f791c1639280ad0dba1c02111c2c9051106160e88586820f417476540a5814a029c0cb810711aa43cc1c68735062a0c8c3678e0f1c9a1c7411390ed21d2077c71488170509041e8788dc5020e367452d813d04961a1c3398185061e086e10d80190445061635f86870ce637ac188820513f205644f74107a1e237140cb80a3013e296c35f807502da05c40c28173030e005c01180e91af6358401a807f0dea1bdc36986d70e6e1c14879824b043a37ac1028106a1e7065c053809f11aa0e241c782e11c9943c60cb86bf0332367486fc07521bd43a60cb824b11aa0e241c7838d062a029c04f82e107561cd4367871d21d202ec1448e2921da43be1918e0ea1db029c05290eb83ca089a874c1970d7e43a46ce81a11d96162c82e850b0a2a3ae476284051d3543a60cb90e780ea438a872d0e10b0e3b2a46ac1970d7e02e406082cd059243847078e4d1c523b2c0f2858b0b0e2354099838491ab065c05380a3013e1afc1c790e305c2367439a81990d9e371439481d504fa05640aa88d4a1c71afc86f50e18d7e06846ce90df81e605c286ec2e121b702b486cc73521af1fa437c50d58d7e036417087350d9e1be4056847108e64332869c17302ea05dc6bd8d6121a3011c04950cf8d7e11fc23d90cd9d36425475550cb81624326059838c8fa30b340f482408dc71b8c3e850c7816643161d58388a187011482f50c181b6019a85fc6bf070f01d40b84385870e02f41c250bd83b60eaa85dc2d10c8202fc1c450b983e607d434740878ad6021a372c6e50fcd42de34d86cca0af1a7c35a47ef82ae0602370c6e10fde415a85ac6b50d2642ce85087de8e831fc43a050b1822e429e34e90a6a15f03940ee46e78dce42b63f686c0a157428c2cb50a98d4a0fac28150a785ea0c3a852c59921471e84850c6e10fde1b0284fc0c10b1142760e68119031d426e34d84c90a6615a408c84f28f0f1f8c3c3509981ca0eaa3cac30f009a08723c6c7fb0f291d0e3fd878c83a71f8c3a1408783a6021c0c8428585920a123d1c2c7050d12fe35a85970fc21f8c3d144b5896a02d425f50978d2e147c26184e2a12b01e424683bb0875424e34e830ca1230b94847c71d211b1fa439a508b892606cc28a8582a113101478f45e38bb6178c3475087817600a2842c6950b8a420e36087ad0fc61fca840c1ed03de1a3a83fc48d07e941f6247843aa0f7125c06150798ac611a2252c471094941de29d905d20c91e6e3f4879aa0eb158c23650738c3a1b32838c5a1091212f2837c0bd03b941b61338066a0d704341088028a0d3168c3665067891212f40588586a0cb34542a08d20886701e41da8432a0c7121c2c2c3b307ed16062c280bf0b01418624384bca0bf038c033505d8352168482dc4890b0d10ce22584850865416624383f4a0af1a4c36050558ad61b32829c7fb0fd941461658288a09f1f7c3d5c7f10f5541362b186cca0971aec20e8548a093133426780288c4f189431380aca08f0b64325504583e20b1c124503f8a46127481f50438a4e14bc5e84b358a4e14bc59a46b58d261ad2820c49f0946307a81fc3eb0825) (ReplayFast.packedGroup 6 0x1b0c88c8ded1b0a386c240915d01c6434c0aa89490caa099c1548dcb03c208a438e86cf0e6a2e846a18c8b81960a741724ba180e600fc04941558572092c36186bf1c4e099c1548dcb03c208a439086d70dfa2e8c4a6815502ae02b416d8a4c92931afc6458ba102ae2522869c6c50286434a8afc6c5007e01040c9515d9c36388420281471c4541f6242907ca2b711f42408e86a2b306c48738d8522320e340618315091208b471291578e4206848aac6d7228f1bf4056514380e60b2414482a304d145063ed8762a27f1c943cf8766997b32f45d0827505c944f602b80591bf5438e15182208dbb0794114409d849644240038df1227a438c04e80c50362451c70891430dba38f406b81431b511b7601f81e50362439c6c48073058644fc38f87250da61b748a087671c8a454e244914b00ae1afc83e8e3922a3162c89d84fb1c6a453e2e883b107d944fe161913f062a050c41751439be206c48a38e1103ca439c6c480c5013a01cc161805704961afc68280cf01a636a471e905d04d2391402491410da61c7c89f8229062a171c2e8838d1c6a030483183fb1c62143c2078e40a28301cc8a5872b0ee6450c83e8e390c1e150413f8427051e10f404b507d80e61afc83e50e3836244f403991091be2001c8a091471c22454406081e522960b0c02b824b0d7e439c6c490e30452171c2e88e35212a453c71c80ad0c1e1bec3698773227639142a08429075a0fda89dc6bf2299438e8738d8922960b0c02b86bf0e421b5c37e80ad21c606846d48e4520ba44ec71e5151a21237c4003913d228e38440f280732282452c161805704961afc341867b071a0c5405282270186439c3908d890dae1bf405681a11c8a124c24785fd1c6a38e42e8860f173e0564644514780e60b2414482a3071245161d5814304d14506036806f1b12384485f82c900460a3289fc057044e43ac0ef8e1105920a320c3c1871b5144f6003914b221237c41618057049643ec6a3822300d6384489f9145228e4504056838d017203048718da903ca0b0c02b86bf21ce453c6c48e3503421744722822920ba44f471e50e38332438c6c4514f8d7e439c6c481a11c8a453628a858aa28f079403582c300ae092c35f86f90df61bf436786d30dae1ba43958721045217447248e35212a38e4307827f0532373c1338d05005a01828a2cd470192031c8a28da8a27f44246f890fb044638440f28d47000e452c161805704960c5411387210dae1bf489f914180d6065c0d380ad019236a289fd13f1c7a37c487d82231c220794161824b00ae0c5411387210dae1bf46a3806b2296450405680c9228e36a28a5c6bf08fa12048a4ce39212a38d28a3cd4700d61afc82e8e45090602b40639145828634128a1c483090a121c71c8e350c1e0ec42a08428a2831afc8738d8903420664722905d1b5144fe6f890fb044638440f282c30496015c18a82270e421b5c37e8d4700d6033423b80ad032e439c6c481a1033239146d4913d80ae01ac23b82c30e421b5c37e80cd015a065c38f86d30ee644ec24784931c7238d430784410762109289dc6bf0b0e162c2cf85151c82101471a5139805a44de06390d6a26b425474851339b2242546c95131808641b288ec0d908ee4472173c2e7015944be03f82e1225b1bd439bc7eb0e6d44ae0d390e4a25301e424280c2a24f03541d090dca24b0e846d95123874236fa890c7db0df9447e12f8d24a23b02b432282e78e020b9c39ec6dd0e79446e1318d9aa23301b40378d84a1a303640688d18831701cc0c590d0a22f1dcc21250d780c202b486b86e88e1b1f1c3865115814a0eac889c1cf012544261919108a2230e24887c1cf0755029605880a4a21709d44cf5109859a43fe1c290c5871a069c1d540078d86001c87f8073218a09ec16682a921d307c4146427ba18a37ac707824f218a37ac70781e100ae001c14786c304f6027c05381971c9a0aa4164838d0712422e18a838f220509ee72690c51bd6383c0f090ff00e6001c14786c305520b24146802304f63674036908b220a035406890e91b89422e16490ff00e6422c23790cf018606d47655105856a015c05690dd0dfa0e3c36b83850e420c5411350c583624312878d0eb071e0c541c250c5a18a43be16690e586460e32862d0c51a52383c8728dc5220a20ba872d0ff000e39348628d2901a20a8c7148e0f03ca015c87782b300de01cc14786bf21e20e141c6838f03b603048728106a1e3383c02b8315044e442c13cc2790e39041e35f90d521ba3ae48678106a18b050c8628173148e36746e28175027e35ea877ce4d21de094c70750ef9c9a097c8788d28a18b39348848d2904be43fc8878315221234a402a80071c9a0a8c71482b3218a1b3c38e90eb21dd431672691091a5203448628dc50dd2442a0c3c187148d443e87f80071c9a442469480d1218a37141518e2905660a3c1c2838f04be0b8439c86d70dda442a886c02f00c1442e02a813d00c200bc6bd5109a18a050c6e250f1a1fe0124845826100cd431687f80071c9a0a8c71482b321e2035486282cd1c1e0794884831521f144260db882ea20b43fc0038e4d04aa0a8c71481e500ae0354159828f2209441e1d082e0a20b0e8418a910385c2423c11351018fd21c72862c1b7218943fe87d8006a1fb1fac38550fb8d860aac15790f580ee)) (q (ReplayFast.packedGroup 6 0x1c841c285cd862a43aa2e4c6bf1b06364c2e890951b210b7e16d81b121ce44640aa85c7013a442400386c30c1e17246c185d11b36364416f8291052a360469a8267009233c42e687c30cae331a3e1c48720c60fec6c7850f081e365a2e6c073051e190c32282d91b2a301c06f84870f8612f216fc1b121ce366c0f280570572092c13f87290e561b3c36987350e3e43ac18a8385071e0b840688a6305be33c22e4c00705b606c40aa910919be183c6608e0714be37ec2e685c919b2183c8ab854322c20d245d342818df21ca413f828103c605646e480ad04ce034467e4cdf800e0b6c30781b102aa02742e785cb0ba23ad488b829322ae150c66f91618d6e414c1a78ba699bf337c52f8ce2a0a719bc36090530fa9456637c8729015a056414151578d7e32528a1ce8b14be3ac2890cd5114be356a88bc5cb0b9e183c36186bf0d6e298c64a8ba70552084c2a1834f03fa2bdc65a869921e71704869c66f21e61ea275ac00705b6183c660c6bf0a82325265ed0830b811fce3f986c085b706c4873911902aa001c04e82b90496442435f8ded1b0a015c2e88e1b212a297c65e8e1d1c4a11f40d08541015a1be437d86fd0d9e1b4c36b87350e161dcc39082db1982089c18a8385071e0ba46b7c6231929330614786bf0ba2386c84a8e1d08fa1b0c006801103c2057c21484231b9605cc311807d192e22946a1865715ab037c024809285b7015c23e82b9015a1bec36987730df21b3c39a910505ca0044311842882ab06c48738007013a0ae412591090d7e055484a8a5f05b6251c6f68e251b0a38742418071197a015c0d88a5f1c4a068456a80ad21ba1bf41c786d7070a1c8418a822c997b03540688da5195b050c6804ad58362297c7128541034201c402b90e7051e2b5405680c501a2032c6808d43167f434c5d04ad5851e01c402b86fb0dfa1b4c36b870b0ee61c841168229062a003400890cb071a057c21180b902e610f403e80991a85251e03b82c905120a348a1820d04d60b7e0d886c304ce458415442db8362055452f90e7000e027415c824b22120b6c456860f128e360c16f8e06928f01bc02b81e50dba09fc38f889f8fd61caa16fc0072212092c04e815503620b6c456860f08fa09cc03782b90d861afc341867b0342150444f8c89149e17e42ff82a90426324c648826715aa0b7c19d90dc85bf1afc45081b1018a0b7c8688be3090e0cc4061837f167d22b603781b114be1afc84a90e71b2637f475281a103ca120c88280d501a236d4318c1431a290b6e0378a5f0d7e425487382b904960a3c1488295115a190c32282d905b618c46c98dfd1d4a068402b86dd09061c1249ed1210e4118c612586bf08fa183c4a3863100ae32b444f4631849611f430789470d7e24f403986310dae1c8436e8e011b06372406f84870a82012425e8be30f87024c0eac1d5075518c63e18630928f01bc6ad8de51c0e3ac4039804900ae037c04b86dd087a116c38f8e7b0da60ebc88b48ad94be439c15c824b128e11f4307862b0f861b5c39088ad1c0e22be02b86dc915b092c36186bf115e19542ff88ad197a3222457c6bf115e324465ec6dd195b15046c14947852a0a44147806f14be1afc84a90e70572354c6c98dfd1bba3a9402b86dd0092120c0d0871f0e421b4c36b870b0dfa1f0c056862b01b209d44a38e9e94bf124c89d494780e61afc84a90e71b260ae406f8487012644ec0b98ea509060684056815d01aa03ac6da818b1add055688486830cf617f40aa8947174609d46604949a0ba0eaa4a3c94902aa01bc884913d0cf61a0c2fe81b121ce001c04e82b904961b0c4a38d8303ca1b7438e871f0d9e1b4c39a872b04fe183c6c9907d0cae365406c86451979251e361815504e6297c154806f221219ec34185fd000e027412586bf128e195c6618645174638047458eb503ca120413390d1220a056464749478d8605541398a5f055207f44a4806f221244f433d86830bfa001c04e82b9049641f48ad89471bfa079436e871f0da61cac13e824b0d7e3aa4647826702b234540689104928f1afc35b860f173e3224656834902ae42144a383cf0122309a52fd1090cf61a0c2fe8a5e92930554884913d0cf61a0c2fe81b121ce001c04e82b9049643ec4a4915922ae01bc6a08d351a721b7406a81990e09456624091571aa1252604e80070d7e45644a4847709061204745905d1d21456606880cb028633a24a4d0fb02aa442433d86830bfa06c4873809d0496001c36191590cae297c14a8d511a6a355c32284071292434c6745159a27a06c487382b90d7e417449e9157852a297a49ec06f1a8234d46ad91570db90556884913d0cf61a0c2fe81b121ce001c04e82b90d7e05548a18e1b1a02120406891591a8600b42038409080638847118e17086638740a28d431b0a446436286bf032236940bb9165128e107449e5165833205dc056808122c71be43f486f2a2b345640aa91092286340470d8073080e100c7108e1701be116c0258096a2b302740aa91092286340406880071c3612046f6913d0362439c15c824b0d8a1b0c87d82a900e601242038409080638847118e1701be116c8ac83e5012a030427684b70b4a063a8a1c07705920a248a190fa82ab06c40aa916185920e248aec14307550556884913d0cf61a0c2fe81b121ce001c04e82b90496) (q (ReplayFast.packedGroup 6 0x178432051c5819e0b7c6d451c38906433a49ec93d0459470635f8b42a37f36d484a8db2a37b1f1c3ac51bb84aa38b28dcc2b51c5946de23d80aca36b298c5b650e19b9e384403b90e0a36736741a68e28a363087c8d7c1eb055546b63ae8768a2c7458c05651ab8df602b28d4ce11069a38b28d3c0772235469638a81bea3473ad437b51a1869a09f28cfc4c70ae2151a8cac06f04f943a687480aca30342fc077819482db439c0b647538fe21d4a0b6d1811ac605b409f8cf082db46540b6519d8b3a466e2038d94a3331a1c33d832aa32f101c6c851938bce0fea8c0c16d23020ce419e9193232e0eac6025197829e33c48cac25f1b11464e07e86c50ce61a142798c59180a040c4a781cf031d460607e86870ce60c3c57b512b83b616ba88dc1f1058e0a32888c1450a3143a63e386fea11b04f41d346e58dca1e2a3cbc7f10f2d1f863f187e0974b1c04056416d82da279a3c2c7f10f0905b6873816c90631b0c061863d0c82037c2ff865885b70a34709416d82da362c16d883114c70e3c8c08ba6906305b46c582db074a20c2394c729211a0b8216dc2db02da1a1c33d8779846a0caa1aac64517490b6e1aa877905b6360a3bcc77921d2298c361911b055120c68c08b6c85b705b411283a505b51de6361807700e60aac41842db9b1205b46c5911102da362c343867b065646020b6c355230a00e40b68d892256360c02b82b505b60e141c490bb062a02fc0d385c70c7a35fc116864301aa424216dc35502da36248958d83056a015c3bc90fb00e600e48c2838f014a0eac0d3838d01860c54248848b1b26365403880d905b60b846c28739051a1f6c0ef8721044d05b68c286bf00ea05b28c8c239065546065ac836f180d0d561aa8ba6a2230e5c5b647ed8d861d46256865682db06b4888816c86ab439c1aa87510ff61fb41ae8cd32301463e8738d8aa31b395c23e8e68a31706b41c6518983be0a2a1aac35521ce0db46c483a5072e301a69ac36d07490d561ae86b706aa439c6c591851a6a06c41c4511585223602873c1ab21cd34d68c2828f1b120a541488d351b0201240399114a30f073c0ca518585a200e20c5c0dd0315460e1a986e78dce1d428c0c6b70d8145fe168848b22fb194431e50c78ef2431c4b350ff9b0a183c6c950c7a2121de4129825904be372467e804300ce02c407090c6a0cb419467850d184a6381a3bcc03905a243fc111912b00720b4418a81b107120e3c1d58779092a19042ef8833828609ba3bcd0e7223245e4125913d1066031405080cb01b245f48bf80bb0922122c24b90d11c02355c6ca8eb11d3e3a2c875803f012e0ec42a08725087a1e7c3bc8422a2ff1a0c33d86410c7a17fc2fd517d9a863884039917b8916030a8bcc2b3056a37b2419d0e70286092c17087390fb61c8489e911904de20cc11690eb0b8e340470d86390ca245de2038e20906744f46c18dfb19fa20cc321863d08de125c86e81a11c0d20ce2038e0101ca19442458833018545ce24b8586a25700e4168917322560eaa8bac3b1002545ce1c28239217545c623f847b128d45be06d8ba09acf359c8b78d3102ea34d28b7c17d02ee358a6b3cd671afe05e469c516d8c721904321846f05cd436e16882b500ae0794882846f0c8218f42e3864321221b720c2c0ad030a1caa0aad0db02aa350a8b5c48108fa11dc23786291aa6430601f90c0a2d31afc70e90951c35459e0f291052216279a8b0c07705920a24146828f03be44128acc6bf086e18a421e802d0101455e02b90eb045a174470d5117815a444e49e90eaa21b1f6c39050f1849a095467c50db853a0a546e547158e2a3ad63ed86ec9a7b1afc68a90951a21337e02b8255221933663078dfc99831afc23e8481128f37f484a8dfa915b036405647c38ff61d42369c0d10196434483e8ce88d9f02fc1c646298d7e01e484a84371aa2113c74542df81aa034467a42db83ca015c13f87290e561b3c36987350e3e43c417042818e561cdc1724155852234f201cd109128e00e204ecdfd0ba23a1a01cc1550362439c003809d0572092c88486c30d7e446416d82df0b9218a46fe8079212a44f46fd84810f860a0431188ad0cae41f424284331a8210dc6fb8295007210f41728a53a25a020a527c7eb0de922b635f8c97175209d40ac86d7a1b60b92140d109013a1f0c0038e0b0dae0a023e1c0d90196380483e8d408503001c88486bf212a37ec240913d013a0ae412586c30f860b9439a86cf0502293c64890fb20fa195a3e1c6bf212a37ec14882951b923504133907d19fa101c70046d78c8a380483e90fb1a820a545314629800e44240d890e702aa0b7c2e482db2232027415c824b0d7e015c314909514be22b47548ea5051e0a4414a8483034237746a9826700e6012468a80d1015a1bf436b872121d60c541c290cb222620ba314c0070ba2079402b809d0572092c74387c30c5209fc394872b0d9e1b4c39a871f21d60c541c2838f05c60b8432280cb1d1641f46a84629800e174404e824b0d7e18a43118cd920fa43ec6a88a53144a032c6604cd9813a092c36186bf0cae3a2c64b8ba901b233060ac91048f87001c2e88e97013a0ae412586c305220a546ec8d5104ce41f432b8e8b21a211dc32287c304ea2ea23e1c1e500ae1afc6488ba522b2056436780ad0e6a1bf417486d7071e) (ReplayFast.packedGroup 6 0x179c8ad82e707361bb28add15b1d3611e475546ed83663982339c64300ba469c3768672a39305dc1cd89288ddb0154018825b00c21bb43ed873905ca472c1488e128ce701740d98de504c619ca8ddc6f90159433e02e91c700b6447c86791c9052a1b0c02e91c70cb202fc05e86410be6190c87391a72232065c02a8e972376357c23c907d1d51473e83e8e56a39301748e391a71c4d433e02e91c7234e389c361805d238e19648d391cf055641f405f80bd0c8217cc3ca864321ce44640cb80550566433c0da91c923f20e6c6c88d9308f20b9a867c05d017e02f432085f3238e439c8d39119032e01548678e911d4a11e436b51f985661b0c02e91c70cb2469c8e782ab20fa190c0db90e72232065c02a86bf075247241cd834d05ce2d945b6841f1d51473e0db90c7075247241cd8a3aa393473c02e50d987360d34509479580ba02fc05e91c90c86439c02e91a72232065c02a910923e2097c86c46738ce61a1c0f48795043547c68ed82b71c2547ae05686d70df21fa439a91cb1c260a446e951bba34e389c15990d9815a1be43f4873507420ba2867c05b223d01768738197017e02f405b80550d8a06cc0d881a500ba18f432190cf21b2360c6d18df31c0e45c403680cf075237c41cd82e7051e382c14486511bda16ac700834d0b262d9a86cc0bd00ba06940d980b700aa46ec86c8dbf019e47e4722839b23de077c0f2828d1c49436686780bf017a017432085c7034a439c0cb80b700aa1afc8fc90d91afe033c89991bf051a009c0ef843b0e0a01c46c951bfa23236140f28704a2671afc23d847f226543668fc90cf017e02f402e86410b8e06940cb80550d7e01b486c91eb23fa1c1423d847f237d47ae05e80b703be07948f5430d861a1be286cc0cf00da47e48dd90cf017e02f402e863d0c86065c02a920723e202b41cd90d905d1481e05f80bd0c8202dc23d847f23fe0e6c8f781df03ca0a348b451ff9c92177c71a51f984aa47c605f80bd00ba18f43208e490bbe194471a84071c7946ee86780bf017a017432085c7034a06c40d9819700aa463c6d582db1cc201b406791b923761c128dcc6bf08f611fc72b90951ca9433e0d890cf058246e2867c1b11be60adc6f8405d8362017441bc83705860b146f948379c1e0b04734405da3fe06940d881b321ce065c05e80b700aa01747078d9d1b8a39a476590cf00da02b437c87e90dd220dc714828d03d6479c6f54837a1ce3674036819700aa433c05686fb0fd61cac38580bf016202dc35f834d03ca09f4147883702c21504755909508763a6c1da91d988063a0a02ed1ff036206cc87386bf00ba381c7308d9923e238941a691d908fa120489ad1351d4947668f88e2503ca439c6cc806d032e02fc05b80550d7e02b437d87eb0e560a0c30791d8a3e3439c6cc806d032e02fc05e80b700aa1afc146802703be07ac21d8de51d4a094423e87050b8e17441fb8e9080bb47fc0d281b10d7e0ea402e920723f247c46d18df31bfa482c6f8520d87362f9a8f8c0bd241a47c412a825121c148360d881a5075202f405b86bf03be078416d828d21c2369470e920b873615045f351f18906065c02a806d015a1bfc3e3879d0dfa1f6c39081b1034a0ea438282270ba20c54906920b23e236d42a091c0a41b171c2418197017e02f405b8e571caa384c2a0828d004e0ff427d8578a41747c41cd9209238147c603684830d7e2f9c8f892098a8238e2903c1b1034a0ea424190e7032e02f405b8d831b1635fc6c48d8504aa0e6c146889103be47c202ec1b1034a0ea424190e7032e01bc02e8d831b1635fc6c481e504aa0e6c8f84501876a100c6c744ff8a0213fc82951fb8d7e38742a08c8ea3f302fc05e80b70d7e106421d8027076a0a341cace17080645a202ec48323fe065c02a806d015a1bfc3e387590dfa1f6c39086f90fd21bcc0d281b1017e02dc35f86830cf60e5484a8437087617f421e91f9076a126c83e91fb1a9a01746a8817722b135360368df71a8200cc0bb808080bb01b402a85d10dba017420191651a9947ee6d984031b5d47e635f81b1034a120c0cb805500da02b437f87c70eb20e5484a91f91b72101c6d951f98366069436285ab016e1afc05f81b10906065c02a806d015a1bfc3e38759072a425437c87e90de647e41a6837917462e640de859322b2174470051f99cb6101c72a4395832e1afc8fd839523f2395a1cac6bf0d6e0d341bc8b9506fa2e9c1ca85410a7e18346fe8ce1240b0c6c901c31920a547ee35f91fb1b5548063078b90a3ff06948e251fd81a236a28fdcdb5069a183c2a08b908e0b1c1411451f98a8247de3078c94a3eb1afc23e8481237d47b68f6822ca3e7183c70951f18586015406880ad0df21bf43f487db0e6a1c8417482290c46301a8f7c2b5017e02f4320863d0b8e190c11491eda11e0ba28f5c28d1b491f5e3f887d70cdd470635f91c106de2e528f4c6bf17cd479e02a825123cb00c40304377869a0dda8f1ceb50e710b6e05e80b703be079416d51e18b8e19028efc2b51b11477615b8e10a38b016c8e251db857a0acc71651d99d4a42548ebc43b1d220ed42018e7aa3ab02fc05e847908fa3a4476591d38be619028e8c4031bed45c635f9170a393120c23f90cf239219028e7d1c71cc947361628e28a3970e6c17451c98be63a5c8e3c0bf017a)))) (q (q (ReplayFast.packedGroup 6 0x101c72d46d582b60b3c15880c1017214fc2a081a1014a01b435f86d50dea425421d83b5220a101c88bc40d1cd944169108e8a9063095438246f580aa1adc6708e9f1c7237f4069847503ca095405687050df21bec37e85c70fd21fac3ed86370e6a1cac390864305ca0a0c11382930b6e481236ac15b0596150488b415b8a82017490e910500ba1b1435f86c302b6487c37a8079212a10dc21d802700360ed4061846d011220c410e86d5080e48862018e728deb44140ad8541034201b437a521fa20a056c2a081a100da124437a415b8a820684036921f2436056a90fce571d3e3874069847500ee446c6fe8e3904aa458290ec48b0c7a45d490cc48b0c7a48563288ea8a20b1504052805d0d864414245863d22ca45d470e8e39242a030c0398d5305560a5441552159c7238741b686c301ca037c6da83a923d7354c15591dd852a43628bac6bf00f2488421b51658d8601dc144828d018607ac90e510586da0684036805d00aa1b1435f86c3220a09cc15e916500f2425424884370876030c31e8641004e006c1da80c50c8611b406e80890cb220c42f0821d22ea3a2c6fd8db31c6a11d412a91eaa2eb0684036805508fe101c6f08e011b7238f412891eaa2cb150474f91650c82101c74385df1d5145962a08e9f092a101c74351058a82068403691052436445e8b491dd22c9441670e807722360a3490981df03d6486246ac64305d11b569038dd91c6a09de14890c682b745dc8b440a582b6056402e805504ee1b5473082d1071a0e2418a8323071e381c12b80a5091618f432086430b8e235472240a584ae0174168838d062a015436286bf0d863ac40699105014a3a92882ceb100da11c48828e250576445a882ceb108e201b48b08e448dab01b402e86c3069a389403b911b05960a2490d828d1c0e3a940ef81eb0582379412880310daa3ac4245921e8dab015406984710e0a02b42e386fb0c821fac24a86d122ea3a4213bc05d0d7e150490a8277240e1b54913917f212a3aa246ac0d1056a47b236ad21504ee481c168805d0a82056403686c50d7e1b0c36a86f5014b01e424884370876030c1da80a508d91bd674f847511a91b5613b92150a82056488291fd08ea486c74f4277a42a15040ad815702b201b402e80550d7e0f9c23f9223244a126c2459227239e395c063802d00f210dc21d843d075a020437b86f50fb61fac36a86fb002609dc056522789161a0c33d82d122fe0e3432083230bf548960ac8541242a0f9c23f922300da1b1435f86c311aa01e4248843708760ed4236807b244a0b4420391cea44b1b0c03681590a8211fc46a80790d7e124421b86c508760ed4236805d0186101c0528e5a91ab017402a8e571d3e0b44069838d062a0c8c6fe82bb03ca095c46a80aca447017435f91050916485c70e8e1300f210dc168863d244312c4061510580ba1b1435f86c3220a01e42488437243610ec70983b505a211b405280c2a20b01b470e8e571d3e01dc164911b0512034c1468dfd051e077c12b91051c7148562a0815900da0174361834d242a47f403b911b05960a2414681df03d6486c7439219090e487e061921d81be0aba90dc07705960a3401386bf092210ea90cc0551d0e3a7c6fe8ddd092a034c23a82c104a219042e38704a42b0d342a0815702b201b402e80550d7e0f9c23f916523ba126c072848b242e38749048079086e031c01680c3087a02041589162a3bb150402e86c50d7e1b0c9098079092210dc21d83b508da037420380c3059638828b2c47f07ce150403680550d7e485424d848b242e38746d2920900f210dc067802d087a47748b2521789161a0c33d807722360b2c31e86410ca217ea90ac5410d8a1afc361921300f2124421b843b004e0ed4236807b080e4824165828ca427101c74f405d834a0172908cd6120fa3ae28e7ce611cb635242a091cea41338946a18e210a8241f470e51c59a8e391483e920880bb471402e51f7a3ee395a907c6bf24170d345ca47038e0602b28fcc34d0dd919ce33991f8a19b1afc86652078d7e395473090950a82395a8fed1690a8238928fcce13057e39a28f2c403076a39428e6c43d086d471e8d39176a1ff05b487f8d9ca19f183c2144673857a4732313c4031c2d017602e86270ce64424716467380ba189c339914b1c9a471c72446ed8c1e2e9a210c2bd069a003c008816508420a0a339d0e700ba469c88c86271c220af40cb8055015a1bfc3e3875921ce189c6c4805d032e06946d491a71c220af41a6839906f1189e313805d221219cc376805d234e442431390e7034a35fc6d283a90f2b0d345b946ed80ba189c88483970ce706946d54627874219cc02e80bf017a18f488481b707521bb431391a723e2439c88c819700aa1afc36190cf0f2a367471491b321b22d945b682ab04be437486a841f1d7241f47554795a1ce01748d39119032e01543ca50cfa1ce01748d39119032e015473487958c4a097c86e46258c4a301a313c05d234e0b6416b86271c2626c41488e6504c6374a313c2d9180e0b645b982d705b202fc05e863d21ce01748d39119032e01548d982750c4e26c437c8e2704c61fa46e586e923c91bb602e8673221206dc1d483a1181519ce873805d234e44640cb80bd00aa1b0c3218795219e442432b865523e219cc14782a9055607a4131907d0486) (ReplayFast.packedGroup 6 0x56c04283950872126403c86bf018210ec1da82b1212a470c0d0806d0ec24854667c5d123a110e6139836d05a50e560ad853f010a02941ca8499057e1afc0ad909500f2470c0d0806d00ba015405686f90dfa1fa43ed86f30e421d84203843920fa10cc2428437087a030c6fb80e50ba235346d147619caa37ec71a80391d9110e615f805d00aa380472d81e50ba20e3418a822e872b02940ad8085034201b41a68395174e19ec35f90950d0617f45d1862317521b0c02e8657090a45d21cac395018e034c90843959c1e0af48e18055015a1bfc3e3875919c102160428395234e44247094395810a056c03c86bf072a10e406082c9087647949034439872a0294042849902b6423c21c862785720b0c6f844398d7e01e41468027087210f421d848505120a3c33d90950d0617f48e181a100da015405686f90fd21bcc8728d5108a239fa24cc0071cd10e5604286bf02b6425405291c3034201b402a8e291bda384c1618395211e455424c439582b601e435f80c108760ed41ca44998e420b0c02e838d062a095c8ab408582b601e435f8499018210ec1da8085234e189c8fe408582b601e435f8499018210ec01382b10ec20a2c042853f81a2034c882907d1c79021614780a50cf61afc0ad90950d0617f403c843b076a10dc29f91c30342054c362868522ce39fc24d907d010a2e9c5d18623175212b45cc8571171614640a281410322359c48a408580da015405686f90fd21bcc03c86bf086e10f435b815706960d1c04291591a82333c6a385d104aa079a73fc6c50d8611b432b80911cfe055c5d38ba30c462ea28b3d1d91d351d8605291fd1c52101c3b080c7241112660ad86bf211e12648d391fd238e10cc313508f80f2017406280d101a6030c2428e3c893302941b688370cf61afc0ad90950d0617f403c91c3034201b402a86c3015a1be43f486f309321d84144828d004e10ec21c8485211e055c5d38ba30c46195c5d450e5805a020a847c43d051e015405686f90fd21bcc33d86830bfa1b0c0428d510122195c73fc95512a2188c4a64d519aae101c6a84761814a470c03681a106da20dc02a80ad0df21fa4379867b0d7e056c84a86830bfa01e48fe8ded0ba22e8c0ab84071c424824242802d239a020224cc07900da1afc7148289051a0a3c01381eb087237ac21e87610062020c6b0415b8a8202948e181a100da056c24c8e1d1cfe395c16691850dea439273fc541093238740ad82b1014a470c0d0806d00aa0d3471c80d11cdf02b437f87c70eb20e5c1bc449982b60ac405c80a50a82470c0d0806d00aa0b2488d8e571bfa38e406880ad0dfe1f1c3ac849919c30c5c1be4499814a470c03681a102b60ac402a85411c72034405c911b1bfa095475582c91cae030424c8ce10a7e1adc1a5834703ce171c04e90631cde0fec207850f1d45079e05686fd0fb61c84382822d03ce0c6c829415b814a1504755815b1c3a0afc8e181a100da015473f86f5015939fe05285411d56056c70e82bf00ba1bf43ed87211cfe423c72b4e7f8dfe1f1c3ac8eab057e06841a68379072e38e20adc0a50a823aac8e181a100da1bd40ad91d68deb034471c4499814a150429f91c3034201b474f80d309321bd470e8e7f1cae0b348c290e59bfa38e4764c25522cd1bd68e1806d03423a7c0698055056202b4380879f0f9202e47558ce10d6e1b0c164911b1cae37f432b8e390c8a2ea4317834b068e18362e785cb20a512662a08e9f01a60294755853f23860684036805d00aa12648eb8e1d057e02b437d86fd0dfe1fac3ed87c70e561c843ac860d0dea439472b460d857e01746fe860d1cae0e3418a8ec88c1b37f40f282bf19c2068403686b7069a09f4141837906fa0d8c3069204a3af015403b911b051a37f401381df03d60b0c6ee82510e0a171c1fb809c8933150474f80d3014a3aac8e181a100da017402a849907ce056c70e82bf015a1bf43ed87211cfe481c847c38d062a3b241918dfc9d93015412b90ea9cff150437aceab1d3e1b0c1a686571752191471c430d862e37f20adc0bb014a150475591c3034201b402a911b051a37f40f582c31bba02b412880310619029635f815b014a01e484a849123ad1b5624891750c7902960ad80a500da3a9436a8e7f05620b3c16882cb1c8a381c7308e2501a2079412a819f0dea107c5d346f58916015438285c70dea18da73fc6d50916056c31e86f58ca23b2236ac15b1d4a150c67180a500da015435b8eb101a611c436a80c105620b3c16882cb1c8a381c7308e2504aa07940cf8705015a171c37d86fd0c6e1fac3ed86430e561c8436b828321d60a4c30892048dab056c75886d50de91cb612a82e9211e43aa37ac64102b6101c74885df1d911b560ad8eb1092a101c748415b80da1afc0d0854102b602e406082b1059e0b4416586d50dea384c9038e571c5a10dc22580d1242a39942e386510c6d1bd636a815b05960b3c15880c1017215040d080a500da1afc3969095086e41f42258395220a1bd43288e97080639fa37ac0550c6e171c90a8dfb1c6a095437a521580aa11fc8aa8df6a20b03440638d469bef015439084031bee38c40f2825504510e562a083948e5b0b2c16782b10182015470e8e391bfa095490a86f583ca18dc2e382290e421f6c5d4872d0eae09f416c83788dab056c16886d5240e)) (q (ReplayFast.packedGroup 6 0x17ec32891571c0238f41f682550ed20ba43ae873ea2af0eb41d88eaf1d3d455672d859d1cbd423e72d905d1b553b2629a85ae9bef1afc02e85871bee0eb41d88ccf1d5f1afc751c079087537de24086bf00ba162c27d858700aa0fb420485d11bed39ee04e80850d861224249849709323a8c72a8e7b1c6a195c88480390c8a37ec12a89ea9d47027404284970932124c24486830cf6101c72d8e3d221200e470085fd0ba209544f1409d810a027474bc0cf01a2034c4184e7b8912124c74541e79d3e3ae430781e690631afc6d4905d1c79079e1f386830cf6079c700409d813a0d344188e7b1d2d2e7e1678b9e9d2f01e435f8085091e10ec1da90951cda09cc0a986c50d8638d420686291d1601ec14a905d055636cc0c88177119939ee73d8085106211cc7024b9f973e18f2702c0790d7e123c21d83b500ba38142c34e778b3a10242018e769cf71afc042805d1062123c2c3807908760ed421b843d212a027415e819f00da015405686f90fd21bcc73d8e6d006638d42068629052a020a73dc4071c0b10242018e770b3a39ca418c08500ba20c45298e051cf539fe16791d29c0b021404e883114a60d34238841f00ba297c6ecc36d0d7e3a2c71a905d1b660ea46a6c39b16d9294e35f805d08de161c23c8cce90630274042805d1062294c8fc8e7a94a720c4042805d14a637647028d4d1cf5381616791d30c82178474b4dd980ba1d826a6c6bf010a017452985870b1a027415e806d033e015405686fb0fd61cac37c87e90f020d342b78e6903ca0a0c20e876119c618dc32184a5228612b45be4ce380aa171c382825523fd294e24984971d3520c604e808500ba1afc41891f914a6161c667c409080e3a8c2ce8e9e94a7027441891f9010a12249094831810a1b0c52988311d56125c167863d24322e7e32085e10cb120c6042805d0d7e2e7c06082cf0b0e1024203883094a7027415e806d033e015405686fd0fb61c845298dfd1c72095418b90ea94a7027415e806d033e015405686fd0fb61d8c37d87eb0e561c2c37c87e90e6a09cc1b6808500ba1afc21084070c1a294c2c5858705a613ec1f684090b8e18dc3218ccf0b3a19447604ccf9c0238f475782550b3e472c6dc4b9f813a0af4036819f00aa02b437e87db0ec61bec3f5872b0e160214210840714a7017402a86bf0c1a162c2c384fb07da10242e3864110633ae42ce8ec48c1b122424b8eb8813b067c042806d0d7e027420c8079212a123c21b843b087a009c1da860d068e446c90d828b051e2e7c8668dfb1c6a39b423b8255006618a45298830973f1afc84a848122cd183635f805d091e162c27d807908760ed41d6909506da01541a3911b243620dc05686fd0fb61d8c8b3860d1bb237ea306c055199e0fb21a3c48f08320d1c8b4409d810a01741a58b9f010a017404e91a71a9a469c306834780ba1afc2c38409080e0d1a306c48922ed0276306808519c602747024e7b94be3a1a702c085033e01b47028e6980ba297c6fd4e05858a0154056805d14be376603b86f90fd21cd43748e3504aa20c4147828b03d6479c6ec4831858a1afc17082e5073619146d9905d1d150276162806d033e015405686fd0fb61c8437c87e90dd20f9c4188dfd013a38e412a8229000a0182418c06d00aa02b402e86bf106237c46a880c10b0e10242038df79c0a16747004d5180ee1be43f486e900aa0a340f58dc90062096c0304831876201dc02a80ad0dfa1f6c3b1805d0d7e174420383ed09f6162c0608489051a38f40ef883099c70b14036819f00aa02b437e87db0ec6017470e8ded19c6353652f8e1a99c7017402a86bf076217441f6840709f63884670c4890b151836042834b0c192e7e52f915a8c1b0174306876194be3a6a306c05d0d7e10242038ec51d7212242ce85868697125c1a591a7059e182e32085e11c4d0d2e02e83950696173e52f85cb8a7e3a1c70d8471242e3a2a29fc3e708f211cc70e92171d3d0e5615b82c11be10d2e02e8497033e01b402a80ad0dfa1f6c3b187210696297c70d8379059647821c9c6c3059618f432085df22ca19621bcc0551bf6386c71a807705960a3412a81df04510d2e35f805d092e162c27d858700aa02941d883ed0b8e1024203864105960d1e710859d1c4502961f38e1d242e484a042c085014a0c6e35f90951d22100c2038e7b08663ac2052c085014a034472241e78bfa17445cf40a5814a02147658ea500ba079c730831b1c4a183c1a390ef1c0d0d1e05280851c8a00e412a89e68637017402a807722360b241118e07051a0e341c4828f0586077c0f58315071e379412882270e3a1fa439a82e11c89079e05280851d96079c8d391f91c49079e0428e07014a3b2c23e806d033e015416280ad0dfe1f1c3ac854319c61adc722825503ce0df41bc8ba706360c641c9860b20a5079e036819f058a0d2c1a3860d03cd056e03b82c5015a1bf43ed87210df21fa439a8ce30d6e0ba436b8393051e0a2c0ef8705044e173c2e59202810b02940ad8085072a14fc3b080c701a644248e74761810a02940ad83950a7e126415f80792386068403680550d7e02b437c87e90de644247169207080e396c3b091ce88730a5421c453f834201b41a6853f057a470c02a80ad0dfe1f1c3ac837d06f20cd45d54761852a121421cd1cd21c90e560ad853f014a) (q (ReplayFast.packedGroup 6 0xb1405686ff0e021f1c3cf879d0f92251c71a84871c5a3934162819f010a017489d8e4523ca15e470884fb0aea45942c680b313ab4184321862f0b8e0fea4a3c627010a48148d392008c4f09ec71e848b0c4e0b3c31e86511c91189e13d8e3d091638b40cf808500da017402a86bf072a02b437d87eb0e16189c8fe8e348c4f38b40cf827b1c7a021403683e7242e46a40b2840901d635a213dc05d04f611cc7398a5f08e611c423786bf1d0e01e421d83b5222d108635f914884f7126c04286bf0d86251c32b8421221209ec01c89d5080e251c210910904f600e4847862709361b0c32b806d00ba01546f88b93015a0684648ca5f1c892e4e02e80550df61bf43f587db0ee61c845c98e1100ee0b24146838d21c2077c18a8251044d2e4e35f90951c720214036860f084e127c648499b851e4622210c9471336126c3618657010a1afc8f98947010a101c24d86c30cae266c8898421082210347628e830ce70ecc28783f48843266c24d86c3128e195c20380850842469c3399159033e2e4a8acc6bf093239547098645212a480a5c9c06d00aa02b437f87c70f3a469c24d86c3128e195c20380851726124c8ba91cc97271afc74d8e1b0c8a0d345c944219336126c36189470cae101c04291130926455c35f8085080e251c24d86c30cae266c8899095106e030405d806d00aa108424c8df31cae191412a8c910dae183c14782891c251086042894709361b0c32b80c101761084146828903be0a3c86692071c1d43360368055015a1bf43ed8721010a095486e8227062a4702210c06d00aa02b437d87eb0ee61cac385849b0d86251c32b8407010a054c35f9207219a38a48d984211726127c2115113a40e3a6a4cdc49b0d86251c32b8407010a1afc7168e351c9a4804889913b1c8a266c8ac513b80ba44ea8acc19f00da015416280ad0e021e7c3e486ff0f8e1e740428575094618ba889c077223637c413982c5033e021403680550d7e030414690e103be0944382899b992a188c64b4947880e126c02e894705a20e34191915900ba444c4cd9179056a0e4c6fd511380ba0b441c6831500da015424b84951bf63a4412a82b50342458405691131c35456602e8e35092a0e4c73f899b23b238424a3c4070936021435f8947234e2e7c24a9158928f101c908805d0d7e484c4a3819f22ae48568a68e54928f101c9089213010a01b402e80550d7e251c72a8df3212a0e4c12a82b51cae384c05681e50df6338c3f586410c6e1c2c3b980b90166190c36b828f052a0a446a48dd30092025c049843d02e6109c13a8160928f021435f920b09361b0c4a3865900da01542039211056e02b437e87db0e42484c1bc8e1b0bbe10341fb83b31c2d0de602e82cb072619042e38378928f01b402a840724220adc05686fb0fd61dcc3859213010a1afc31b9215069a05945c9800f001a127c6718423128d48562039211242618dc2e3863d059601b402a80ad0dfa1f6c39083790bbe389a909c08500da015405d80c1092e12548ab8dfb1caa0b0412a80ad0df21bf43f487db0e6a1c8490985c70c72190c36b82e9051e4704144831521d6386a909cdfb00aa1b741bc5211810a017435f8e35092a47f61c991fca40f19148f6520587ce19ec34185fd0d7e37c439f8e4c973f1b0c5cf52039cae183c64852018d7e47f68d48b94a3e7191464b51ed8d7e325a4eac64504be27528f2d20f1c59189e41b862704f5478606080bb051a0a240ef828f2205476615d8df09ad339040a08d68a3a7474c90791d79cb6121c72a51d39c42121c70d51d18916125474551cf892e122c75851cd8d7e3a447128ecb212a0d349008ea4863702140368ecb1c4a0c6c75291c78762433a8bbc6bf172945d68d386bf172a15d41a685930b1e36940a28e22a2b339549058e1aa2af067c0d08e609d2f02149074c858b26321249ec93d01593a3e15d90ea91431afc03b91f3114139b635f846f00ba161c8ad8e8b08661674736840f1d1d39de2198e76991f381c2bc83eb191d39ee3f58772886f01e421b4e738d7e11d4238913492930c5c117482f9be6126439fc5d1191d02760cf808500da003c1d88165069a0292042c0851d2e027439f86bf010a017473d858b0ade39cc4a4905d105d455638981c2905f04cc417494980ba450a418c49905a201741c486bf1291027604e91091ce5027639f808500ba027441884991ce600e452f908f89361b0c32b8dfb1c6a095432289ea9ce71cfc042805d013a297c72a483189361cfc73d86c310620ac431e86410cb2177c8ff82b51bf520c673d849b0e7e20c44cdc05d00aa1b0c1688389071a18f4320838f062a190c32c85c70bbe47fc6fd825523d920c639f80850d7e017473d858b013a395428484111cbd1cfe04286bf00ba39ec2c3809d080e1cfc884840922a91cfe20383e71cf60274042806d00aa1afc341867b0e7e12642fe84811bee189c3b187db0dfa02b40cc81591062333c01c8e7320ba368c2e88255133539ce33d83e70d0617f470085d11745333e35f908e8e7f101c1f386bf010a017473d8587013a1da439f84790812100c667915500f210ec16883b50c7a45d473947698d0619ec158863d0c8217ec3288e01056a38f239fc40707ce021435f805d1cf6162c27d8587013a0154341867b0812455416883890c7a19041c786430b8e) (ReplayFast.packedGroup 6 0x3814722431b800609ec04286bf0636470c1a3834b0866120423e843920ba39b41d491f5212a0de472b44398d7e44d2219c6bf09323b2c82e83a91b8a0de61cd91e88697000c8e1827b0d7e3ae4758848108fa39b484a8e9e868f452c726431b800601740b08e13063645a420c847b0696389218dc47f0a7e0d1c712416188de486c1c985ca801f38f470882cb22c9000e04286270006003c01c825f014b1afc4eb409d80aa09548f0400d9c420b24006400f8006189c13d808500ba016c35f82d107120e34007809d091645fc32080a504720eac88f881d01ca030a052c00305a209ec02e838d001e02748bf8e0a813b0c8c700400f8c4e003c159805d00060b441c6831507120e3c13d806d00aa095487587250e3a1e7c3f487010e6a02b417481a10c86473c31e400f80ba000c168862704f60034245917f149a389a006c05d071a0c541c4838f00aa388403b911b04460a34700828f03be095415a91028007189c13d808500da015435f80a50006469c8f880ad0df61fac385872b0ee6003404e8161241e396c24c8e55212a395c450860f219e109c0078011087a057c13f8173051e0a546a480df0131058604e800d04f6029403680550c4e000c8d391f1015a1bec3f587730df21fa437980850d7e058472d8499238e395c03c907d090a10e46a441619d2e02763138003234e021470986bf074a0e5c5f3400d84f6029403680550c4e000c8d391f1015a1bec3f5872b0e160b3c04e800d1cb6122c32085e11cc90036167827b010a01b402e86bf069a21d40b28161001a03ac0b9827d051e0a54148831b0916190406185e101be357a18dcd731aae37845cf804d016a024a04ec2cf234e3884245860a800709ec0528627010a01b402a86bf013a20dc05686f90df61bf43f487eb0fb61ba4385872b0ee61c8418d83790006396c72a8df30932425412a8e570dba433c2e383af20c63942001c08504f609cc8e98837014a01b435f834d17220594006827d052a18a40018cd91c1d000e13d80a500da02141a681650006015412a806086f30c6c13d80a500da015404e8837015a1bfc3e3879d0df61fac3b98627010a017435f83791cb639548eb8df31c2642548b282551cae02cc21990631ca20ebc211840f087a0fec72f84b709f614242c685731cc110ce03b80ad0df61fac3b985c70e0a077c008828b08460a3c21e86d70c8612e21bcc31b04f602940368055013a20dc05687010f3e1f2437f87c70f3a021402e83791c1e37ec6f68e691c02121c70391650af215d405984fb0b1a27521bcc31b04f602940368055013a20dc0568627010a095439f882f06f210cc06085c711aa095437c87e90e6a1afc343867b192a188c46e48d59d36418c741840f07f6143c762482f86360274313827b010a017435f82d323a6229406180e5075248346d2473f8d7e1b0c71086571d7210cc6b791ec886701dc05686f90fd21cd449e8705062a077c8e0828b051e0b821bcc07711aa189a18dc27b014a01b402a809d106e02b437e87db0e42189c18d8379069a37cc24c82550ba21b721bcc08522ed0c6e33d809d0d060f9c2fe80850d7e20bc042827b013a19ec34183e70bfa02940368055106e02b437f87c70f3a1bf43ed87630c4e1afc18d8e0f1bda0de46fb8c8e86f303046a8431b810a09ec04e83790cf61a0c1f385fd014a01b402a8837015a1bf43ed87210df21fa439a862700ba095418d894700ee459405984330c861b5c174828f23820a2c18a81df044d10ce33d868307ce17f404286bf0e7e021413d837907ce01b402a80ad0df61fac3b986bf22ce10cc75583b11725251e35f873f1c510c6e042827b013a0de433d868307ce17f4052806d00aa20dc05686fb0fd61dcc31380bb01821224242831b11ab0a344a38288863738a418d85d123f50de633d868307ce17f435f8e010e7e3ae204ec27b014a01b404e91d106f2476c46a8e971be60794671863715ab194473248d584f60294036805506f2476c05686fd0fb61c8437c87e90e6a02748e88627010a380472d825503ca43ac67183150c6e470446a437984f6029404e91d100ba0de472a87698726384a1bccb8f04f6029404e91d10c4e021403680550d0e19ec15b80ad0df21bf43f487db0e6a1c841bc91691bda09543b4864311bb0ba419591c08ed301b402a80ad0df61fac3b9827b23a2021431e86370166338c25c801111b902960cf8199199e455a04ec09d014a476c313808500da015435f80ad0df61fac385872b0ed237cc1a6887502ca0584006817304fa0a3c14a82911a822b546e447698dfa1f6c39086f90fd21cd4245805504aa43ac36e83150b8e18dc321865105d2470473240a584f6021435f86870cf6396c1a6832b074a47045b2409d87ce09ec042806d00aa1afc5c7848b242e1da4709819f015a1bec20187eb1c4e385c38587730ca210cc04e863d014a02cc5c9c423087a12e25c7c62704f638047108e5b058201dc165828d0512067c4a3c1df051e4332313c27b010a017435f8e3d0c4e251c7269109007237c44e88e350842121c5268e110c1e095c4e94a4d859245924e8d1091be200e472686bf0d0619ec36183e70ba217f46448b8f13a209445c982730c1e09d471c8a4d20fa0aaa5c9ce11059243824a3c62704f638f48bf8e488c4f09ec71e806d00aa38b40cf86271c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x5722e5c5410871061e0b683950d8a1afc1d48187086614f602b819f00da14041a681e50b921bec3f5872b04fa0a3c29e45c98a7e38f46dc8eb101aa46da29fc471015a036406b8da88a7b036c59f45018d8a16ac35f8e111b4a3894710843b873615042c98bde830f0ea436286bf0d8611a40c884330d860aac36286bf0b5610ec1a681870a82242c5bb8b8d16ca286403e81bd1a7110ee36285ab1c22350c6d28e251c4211041cd8593176105b61ca819f00da000c67e8d191a02341402b80d908e20d340f280ad0df61fac385872b04fa0a3c14a829119d233e4039804902da062c06e8ced012603ac0b9815c82db0d3436286bf02da10ce24b83938b0e162c28585ae8637183c8da41879ab636fc7588177088224120b6c6c50b56000c35f90651a42346467a80a78b262e32052c489018502768b18082810b092c033405f9cc236ac36286bf0b56396c2c98c8080bb0c5c707400d869a15048bb4003801a0e4c0014007892e2e7a001d0e700be01e4052809f014e0034001805d0d7e360c6c480071b0a0b241c4838d051a0e3c18a8027013a10ea003c0031b12360c12a86bf00be42546c88419001a05b4341867b010a001c01c85fd0b92442c4b090fb20fa466a042c0a5013e029c006805d05a212441c4838d0c7a0e3c18a86430841017e87380a5013e029c006800300ba01546c18d8904aa017c03b822305920a341478389071a077c845405f8006029404f80a7001a017402f8d8505a20e241c6838f062a108432180850c79029600681872212439c18d86bf212a003400180550d0619ec6c18d911b12095415a80a5000e00e42fe84810ba246fc40f91608637003418d839380ba43ba18dc31b030f061c06880031b110c6e18d90e70006477c6c1431ba1ce00341b680031b12364c6c1831b08f611f42388d991062365218dc2550006364c038800d00ba015405691610dfa017c6c287db05a21c842e6838c801b000c006918e82e311bc23c8e7f1ca9003635f800d212a000c0b890e71b2105c600690e7000605c42808eae82e3000c242919a814b1afc84a800300ba12447578025076a42fc6c784031b210036052831b02e2029441b90e7000601746ce805f1b12364c6c88d8300e211f41c98a5f00190e4e0688055015a1be43f486e904aa0344001839301da337c6b1439380ee000c02a91e700c23604015803303d600a41d98d8e82e302940b8831ba34e439c02f43199c7238443078e4c82e3029441b90e707ce19ec34185fd22b6000c35f86c31b3a36246c98d830ba205c40cd800d1afe417432b8d950c8a330a0b8c5d100e2000c6c4825501a2015418b893c814b000c02e86bf014a0c6c18c8b9f059e39fc6c88075148e05c406180ef07250c6618d80a521ce0c621c9c6c508650c661ca800300ba1afc6c98d911b064534001805d1b220e4c6c281e502da18440388d8904aa034466980550d7e1adc0068d9922661c140568ce30dfa18dc3ed86430e421b5c875829304ea1a9c18c8b950a7a414a219c0e501be065218dd0e70635061e02e80cf01a2061c882431b814a000c6c9831b059e19041a5c5e11b350c6e0018d8900ba1afc18d8587081246746cb431b8006360c12a834b059636140f2847900e20adc0688055001a1c146cd85c7063618da1a5c3e700061a0c33d86410c7a17ec18dc6512335029687380a484f7476c8f88e10814b000c042c48b092a465c6ca405f800643fa006c1a321ce3662001c05d0d7e021400180c501a2034c00691051c7a01cc83e86f5001e001c01c89d11c6a121c5268e110c1e017c4e9400f85a245ea006c00d010a000c06880c701a6003c71e86bf014a352424c907d23ed0296042920f001b021400180d101a6003c71e86bf220a3844039911b240a38d4243800d20c638c41fd8c87081e0f4472085331889003635f800301a2003c06980cf010a38f488280731c22446c9028e35001a275c2438da9018a1a0c33d85f90bfe12f425c85a508b639042078e30801f000c06880851c5a10cc02e800f0916000c062910500e6030c1679198801f000c06980d11c79003602f8003810a000c18d800d000e442401c834719820954052400d8636000c237827b010a017402d86bf0c420b441c4838d0c8218f41c783150c860034007917f0daa14fc11c83ab01ca4174061834b223e207229fc36d015620c41a5842122e2381a210c0550e590d2e71c847b1c89003e13d80030636003423782d10c7a1904054808500da1afc3618e3d173e196470085ff04aa436c4cb827513a50036168862106da11bc02e800f02c2003436a8e1d08f620c4712431b810a1afc18d920b0695106e1cd8b648697000c1a591c304f61afc8c684991cc242542408e6c86970c6c001846f00ba10841a58e7f059e1b5420d8e5508f2395a20dc46f0c7a017436a80850d7e0d3490c8b9110ea106c06184b116ed0d2e001846f00ba1afc1a5853f23724854730453f810a10e68cc8433874a0de21a5c42106960c6c001846f00ba1afc23c847f0866398472b8e770b0d10ce001847f08f209ec042834d08663814529443384e61afc3618ea520fa0aac6ad829514311086001827b00ba1afc2108e8b212a3a7c23d91428843000c13d847908fe3a7c7028eb08697000c02e834b1c6a108423d8c9086f347048f4434b800609ec23c847f1c72) (ReplayFast.packedGroup 6 0x1d8229ec58d03850d1e02b807701821834144828f054643541268dea83cf15bc1ca819f00da1b1435f819103ce03042c3858b0b1a13ec1a38da31b8a47d469c8057019602b437e87db14be1d8c8a78db2868f067c036839b01aa14f46a08177100e0d1a29ec19f00da015c1a381771ac211f405686fd22421f6c1d885d10ec60fb21a3c6bf0de9056e1d48139068e172429e862901b600fc2e68439033e01b406a8057072a11f405686f90fd21cd438983a90b960e6c2a1870102b6019c12581c323961634321906082b711f402b819f00da3ac4322808502b51c06341867b0bfa3a44305c5d1180117362e58eca8b93000c35f8cf520ca48321a3c3a90d8a06441a3853d8b9636fa1a3c39b0b960c646ad42d3872a067c03680030d8a1afc6828df11b520d1c72685cb1c8a0b4c01f80db0a7a161c2c585350b5e172452f8e350ba2454c89f853e8b9301dc0ef81e105160a8c6e7453f80ae252229ec057000634146d4807701821224249828d1c7a38d40ef80d70ba2021438242d380ae067c03686bf1a8e032405686fd0fb61d8c0f380c122a1079e03b86c321da0a220c2c3a902720e540cf806d0d860b4c0b0816d05be061403980db018612242498657227a10ec1a681e70c161bec3f5872b0a7a07948fc8e0e8a7b036c01f827d05060a443078deb20da3b4221dce291b4a38841cd84338c8a302a0c2c1390752058436286c305560644219871d02da0ea41ca86bf087612242c3858d030910ee09c83a902c21b140c8843302da1afc1c981e500ae0d341ca819f00da124c21d87eb0df614fc0f3c1e71d1510ee1a6806d0e5647e413e82951ac110ce6d291c91a850c660bb892885bf000c6948d0119ea183c1a68d4c82db0ea42e684330836061c1ca853d001a381a0b0c31923522e9a09cc395033e01b4361816d04e601dc1658289051a0a3c0f582af027203742e48161018610ec24584951bfa38e46ee8e9f227a093416f45c9834a04e221dc6c302da01dc1658289051a07ac157813901ba0a3c1398395033e01b40b080c3092e125489e86a7087215048e790d105bf03641cb90dc827305b41658077051a07ac0ef8289051e09cc1ca819f00da04e46fe8e391bba36d402b824d0736035486e91ef02c104e60b6807705960a2414681eb051e10ec05f86410c7a06cc05883a9004e00641ca819f00da1a0c33d86c302720b7c2e786590bf604c482c42df8006348423d82de827302c4013801900061a0c33d86c31a0a39142e785410cb217ec1bc813920b110ee361807705960a2414681eb055e077c1478273072a067c036800302c210ec24b80c301b60b7c682443b87520e540cf806d0d8a1afc0e082df01b6030c24584950b5644f42e48e011b4610ec70345c980da067c1ca85c90dfa1f6c39086f90fd21cd44a485c70c72190c2e58dbf1bca035412691ca85bf000c67e8cf505be43c402b839b21b9070600186c50d7e34146d48e4501b61504061848b0b56321471e416d82da1c040d280031a2a02fc05e863d0c8202c41d48db503821c94754470182da06940b680bf017a18f432080b103661c02392c03f0b9d1c766d191dd1a811c061d486c3030e106c01f85cf0cb210ce21986288b9f17fc03345cd875237b4219850082db1a1c33d816d1c7238741a6832b074a0c341cb8afe8383387471c86c323d505b60b681c102861afc82e800320ca10e20e0c16d09160e540cf806d0d7e0ea40e08ded1be2368c1a6839b01aa21c45b68b65083e15040568e070df2161c3f4858d22a907061d4816d09160e540cf806d0d7e015c21985870b1a16740c280df03820d340f285cd0b9e00fc21c87011b7a0e5c2458b6d083a2d7c22d84ad1b5e18dc2008dc30bbe36ca380c05709160e6c06a8b6d083a107c5af84ad0c6e019c2e3824b0e09173e2ce80030d7e33d468e839b16da2d9420e8b5f08b6343452f84011a2117360b6805708660e541d4848b0d7e161c2c6818503820d342ce8da91c8210e41cc848b16da10745af845b095a38c431b840123fd070635f848b0b0e16742c683a9072a38446d28e230736035421c81c116da10745af8a5f08b6386c2008e168383067c036815703821c5c3e386ff0b9e02b20c2c057033e01b436286c305560644380834d03ca1c742e687251a720a540658a1f04fa107c0c247258e4a0d3436281910736240c09f8d668e4b000c67a91dd19d11c761a68da91a8e05dc1cc89028e03067c03686bf1c22350c6d2817701960e6c37ac1c1124a247438b841f21d1189e37f80ac8867015c1d48395033e01b420d8433069a1a9c21c85411b7e0e6c06a8b6d083e02b437f87c70eb2189a353c5cb1c8910ce03d849b241210e220dc6c50d860aac0c8841b069a10cc2e685411b7e47746ad45cd8d7e2d9450c839b052a34e2219c6bf1b52351c72281770a82242a20dc6bf1c22350c6d28e2502ee0e6c2a0891c830f000c35f8d011a0a33d4832834d083505b61ca819f00da1afc343867b02da061c7008ded1be211c406c834d086618a424b85870d4e1734147832b074a0e5c43890dd15fe1b5619b8b708d4f37c46f68e010d8a1b0c15584691a82110414a8a148c53172c7034433830e37b41a68df10d8a1afc1d48da307362d942a084331c0d061e0b68143030d189e18b83768c1711c445645cd81c207445d0415d81d6)) (q (ReplayFast.packedGroup 6 0x66c06a839b00be092c130911521b9017e8d391191b1635fc0cd815b1b2201646c282bd1b12035405686fd0fb61d8c37c87e90e260e6c167800319e2017c0f482430b8e070c0a383ed0a46365a02fcd8902b6364402c82cf234e361488c8d8105220d2c8b6400d93f2294419d8a2c800f001c09c800c800f00340a1805f069a003402e91a700061afc682807b074a001c1cb8b64800f000c8329077000d01ee0018d051a2a1afc3618d29030a417432b834680bf0034001805d234e32b2020c1a50185003602e91a72232000c361800d1a12395c7168e1300be1264307807b01c6029c0338041008600fc8af82a902aa359c46c40a7800634241328e6480f7003472b805d234e384c88c805f0932183c6d58e2d07521b0c32b8e5b0c8a0e84601405f859e017c2458ad50c79017e0b88dab033238b406a91a704f6056c72a8059015a1bfc3e3879d1c26337436286bf0d6e396c5cf84970b5639842a0859300be2e342b9861106920d3c27f400d875201748d3800d1c7236d470e839b0f29003602e91a70752061c03d800d014e0d340b0816d01c61b0c0c5826105522cfa0c5c187069a058482f416d869a469c82f82610dda1b0c1558e4d1b8a055486c40c983d20872053c0e30752469c7088da50736029c01f806704ca389a053cda50d8a064418c8d42801b01748d383a9030e0034132807b014e0d343768ed0801b01741d48187234e01ec053834d02c2003403386c50d7e02c405a8392814f1b0c32b843b1c210036280800d069a39146df839b03cd01ee02e83a9030e067c8d3827b22321b0c167815b014e126c245863d0c82190c328807b1c4e0d340b0905f049608e413083790552070413e818b02da03246d480cb1a71032606a80c91a8d09f623c841f1bb1070602c8871224a38d20c5c0e3167d05b605686f90fd21bcc0b68da91b9e351c0bb8037053201fa0b6c1550dad058636286bf0d86010401f915f008a359c235890b12221074482407b859e122c31e864301c6056c0cf83a9234e09ec88c841b00f601cc061812f06f215048e28dbf1d2247541cd80d500b20b9c1478b3e814f017416783a9030e469c13d91190d862e7c05d80b5017e125c20d8501038200fc05386390cb205761328066814f1b142d591a702b605740b6819f00ce092c11c826106f20584053854101b20a4489190dc830f469c0018d05030e0b7c1678497173e18f43288d2482db11e42388e8a82c31afc6dc8eb11c4215041a6839916c9057636285ab00b2386c7488e8b1b660d342c9887682b7125473f40a78d7e372c6f28da1069a1504053405d80ba360c6c58d890d0e19ec1d28542820f01dc828405d80ba041c09cc00302863422083c05d1be638b415a80571cae01b435f8dab033203540838499231a02b437c87e90e261cd409c83a104a60ba432186451cb614f483341399b5606640368e2d01aa37cc02b82b5231a02b437c87e90e6a12641d48e570006342435f8e610a82056c0718e65226204e46e981e107421c14174862317c5056e73084991b5638b436286bf0d86195c72d85ab0b26191464141079c5a36ac06a8199075237cc15a805700da0e84129815b1cc2125c08380ad08f239540ae81e505b61da20aec0d500ae47bc52f4107892e035415a86f90fd21cd41748643020e18f41658e1282b701b435f847b0a8243744418b6517c60a3c13a90511c2504e60018d090496093403380431ba5041e37e87db0e421be43f48713092e03540cc86bf0c86041c31e80bd0b91041e15a80570c860b7431b85c70db90176001815b0c6204e436186bf02b60c3482e86570d0e19ec1d2805d020e05741958397181619141698e0082bb09cc1d286c30d7e417436286870cf61adc6f88cdb065610e418b8b1b14c60e4420e86c10fea1f4c3998b2508d201ec1508b0702da2842083c13902b60c3435f905d074a0174343867b02c20cac08384331bd9041e1a6831a80bb0e540cf806d1c9a383c75c805708e2036405686fb0dfa1fac3ed870b0e561c840ae807700ba0e5c12981071336089a0aec0031a5203840cf806d1c5246cc0f2827d051e0a546b08ba1031605cc0ae8d7a868f000c6808d19069a183c1aa430d8d0e19ec1d285cb1c720cac18683468b970e94343867b0d4e172c7038543865610ce1cb82d3862e2c6a0c2c0031a024194907415b82720e541d4818502b637f471c8db500ae0e6c06a82d303663a920adc1850366056a1a3c397163505b61bc815712020244592415b82da056c35341e78d7e2d945b685410c1e3b2a0c2c3a902720e540cf806d00061afc0c28d151bfa38e47558db500ae0e6c06a81e705a63a941a3807b0866161c29e87170f8e1bfc39d80ad22d6189412591ca886711bc2a143479b6a1b146a9819106310b4e6da819f00da1afc8e180ad17ce2dcc37c81570fd21c4c0df41e79c7236d41cd83a90f2a38720c2c3a902720614169815b03ce0d1c1cb8a5f1b8a368c341867b0bfa182c6d94347872a067c03686bf073603541a38e0f198210cc2c3853d0e2e1f1c37f80ad14be44f2219ce0f0d86122432b84331c010d1e06a839b033e01b435f8057068e11f405686f90fd21c4c2a185c98a7a161a2a1c05700ee03042448289051e0a8c88e90dd049a37821a3c05701aa0e6c0cf806d0d7e0d1c2c3853d0e2e1f1c37f80ad08f2) (q (ReplayFast.packedGroup 6 0x33b62da85c2802701ec0094ce981ca03747a1407fa34601fa671c60f0c59337e03b82c901853376028802899b716e4356868e99b302d4059863c82e30acc1708171232909fe15981e3052209fa669c64505d1333e2878cc1835603cc09d4cad8a12324624983fa973f12345cf4c8f8ad602440ca491586d22452483c90706ca2d82644c5b30b813216261851d09c9320e2d990f29903045c18749298ad224a2622c11f061d300e2b0843297c7134427b4bb181de05a25d0c4cb08652e7e1dd83f6972b16fc5c9c7210f7d2e460fe909287cb013c1ef43db87b6006c1f24b8f8b961b8c3254b8d81be025a5bbc04b16cb11441da83dc967f1bf42e64ad58ab6132c2794a638f0a1eac2df866b09c5297e265841e94a7132421c4a51899213ca526c2f50621291e34e86cc945b15bc27b4a158f42165a4eac78709c9274e164838893a3084c3e5499b8246107a4cbc6d12159258629584e509c603f41e3819508da06dc24d859a9293132c24c49478ce21b3249ec125062124a608c84f2923b42b417787c306ad242e0928312830706f40c148dd8b6a185a2a4c4c50a912356164918a8013015c3b39141102e451c0048228915b01c423e8718810f15ac04380c300e60642450c55d09e121de025809486fb0d341be4871886e3a8c1da90748f7703943dd48378352039405248318d3a087a417c5650329207e01f8094903b06ac0798168900f187423547fb81f205a23fcc39b0336079a3fbc4d10ab215ec24c47f58276142c0a845ef8436087417b830e85030a440f182808bd317a42f7868e8fe3159c85b47eb877e0ef434747e98ac6118a3f1c48707ed1f6e2b481908fb3132421947d583c2479c13c82268fa712541fb47cb85ea424a3e4c1b101851f1e8d180808f830c5c2a947bb8b4207723d3c1b50f4d1ee60178060801f06c400747b58b8e0fda3d7c04300cd1b9e3b083e086a31b9c1a847a389261e8a3d6c3b307e91e9e168907a8f4b124c28a83fa8f470ecc3cc479f862a0e32222c44501011e762b384f28f3314541fa4795890e12da3c9c6530d991e461d983dc8f17009c1ef477fa10208723bed08104410a06159828104fd1dee84185c28ee70b4406146ff85a20e0a2e4c6ff0b911dc61c783828edf0ecc1ef476d81be116c04b476987660f8213dc06f0522078c13d4763862a0e2a3b0c3b9076e1a3a152c2a50d991d7e75a80608ebb1174366475b805a079a3aac2b50ea91d3e0658037053a1d3a3acc8170de201823abc0e5096d1d5606a90f884f70acc13d416d803605b23a7c06b225d0276035809c8e0b015c382474d80ae24f2210c2b508411d2e08d906a8e8b01bc8d0473f856e472a39bc071219d1cce03891c68af3120c2bc472d80d64392001c00320c91cae208908880c3015403046178d72185a30ac6b90c29184e35c86128a8b1aec2a245c38d2a170a113c057044d020e035808284ff01bc13f415f80da057a0b2c06d02c901fe035807e884b01c421243ed80b20fb2115c057045508be02b822e8453015c114422d80ae08b2211c0710845109e0388426810301ac04043098d320c22274c69709d1139e34b84e689cb1a5c272428380de0a0a214c07108510d4635e83508a931aec2a445478d76151a1abc6bd06ad0d4e35e835289c71a5c27145c58d2a17122dfc6950b7d170634a85c08e531f8c3c847218fc61eb238ec7f10ef91c3e3f8870e8e371f6c3a547198fd246ea38bc7e90ee11c463af87548e171d7c3a247098f4e1e92380c7a70f311bfe3d387928dfb1e9c3c546fb8f4e1dba37cc7a70e211bd63e987c08ddb1f4c3dc46df8fa61dfa36ec7d30ed91b6e3e987ae8ae71fec2b946d18ff61eea360c7fb0f691ade3ae87ca8d4f1e7c3e4466f8f3e1d3a318c79f0e3518a63e3879c8c4b1f1c3a646118f8e1c5a2aac7eb0aa918363f587188c171fe436045cd8fee1b022e5c7f50d8117263ec866e8ae71f5433740138dbe004a2abc6db00251556368801283cf033c02a81e68aa7015c74745518ad242722a7c4872325150e35d919e8a7b01dc3d1428580ee0a12280c05120d913fe071906089f30394838409b80e6026a04bc073012d0c4634e8310886b01e421a428d80ee0a32143c077050d0a2603b8288851701dc14544f38d3613ca27bc6bf0aa113d635f855289e31afc2aa44998d7e153a04ac0730129024e0398092813301cc04c443b8d3613e221cc69b09e910ce34d84f0883f1a6c27b430f8d3a0c3a189c69d062505ae03a816a82d301d40b4416f80ea05ba20dc6bf0aad0e560018d3c87270eec83f439181c644c21bcc0031a510dde0018d2086ab000c68e434f800634621a5c0031a290d1e0018d108637000c686431980063412186c0031a010b9e0018cfc85bf000c67c42db800633a2169c00319e10a860018d0884fb000c692427b8e5209fa0f3d1a500c107063e987328317034466f41878c3a0aa20c2c2b701aa0e6c17041718e6e1caa0b6c027044105862d284bc82b706a42c541558b0e1624268855482731e7c3ad40ad8582015c0cf8377015a43aa053c253014d02b639087db0ead029e12b8efc80f71d743bd405f8de61fa43844007a1ce001a02ec025002e0f82003c05d234e001c6c990ff02b6364423c83b100be000c0a18cf080bf36240ad8d9100b2362c8d38d85057a000c67891191afe) (ReplayFast.packedGroup 6 0x7c429e4dcb85820c5c3a6407f818e01fc0304dc9819e018245bc8b71b92232410288d69b93080410188ec916f22d44608207116d36562b28d949b8b00bc06880608c7307a412446378c6e030431c4dc38096024a6abc5d11aad36fe2b581949b7b159c20f4db987fe3c926dac4c509c5364e0f08d929b67428c2cd4daf8a9a05aa6d5d019081a40aa02fc03d00bd36a603582b501961c0a041c29d010536960f082268dcb1b9435a4da3a032103c8164da1880610248104d9d9d1210347354d9b8812101c8194d9983ca1c12457c2bb115d1f5612887d49b2f3c7c2008f169b2b186c3664d93849a03aa6c8c69b07c109de13b830c9b1f40ac208902c9b1715cc3ee4d639ac63bc26c4c69d20a9361620b86fb0fcd360e00583ec9b031874048846c9aff0ec42114d7b840e17126b9c14b075535be2d985be9ad315745234d678986138a6b1c24d1e05358643c8a148b931a942e490a89abf00641204445872e094c17440eb856a1c12066c6890d1a07ea02fc0cd034205e42a0844500be03aa6adc55f0329355e16182289aa7006c0108027209210e26a8c5e71a31353605a80b30c8103ae075817902bd152e2a583869a9342e41204d478a8205926a1c3c30d1d08be15d822e9a731a748394d358b961bd43094b9586762b2a4cbc7df0f5616fa452c4cd07bd22761e888998b6a16fa449c3cf0b7d220e0d38cde90f314a4439c3d114c5137e33584df0b8521ae2da8b950c2521a630e80910555219629b8ad490c70f1c21c485f82920eaa42ec60f1f65214e42981031025216e2518802909f0f542df484b83fa421241dc6fd09c520d62b58468902b0f8423547ff80e601dc3ff48118ac214c4528480f8c5e1a9c5d2480d8b6a1702405c4c509c9202603c80750ab6132c2784805805a01822ecc5d90d1d01a603488b29007172c37186468fff186c15547fd8b9615be36d85be80d301a41b683a5100515261018c888887265c30a438380e601dc15541f98d7a0d740fc406980d20dc605b80b9071a0e921a4c213055901a642d80b701720e0c4418349100a21ac1af86930d7a007409d80af00f21734305871100d20dcc18781dd05d61fdc1a9815710d101a638086fd10b601a405b80b90706220c1a4880510ba21ac00e813b00f201cc03a80fd027a050408f886108861fdc2b1886910be055c262854906e23d3a221cd4310ca06f47ca437380e601d440587fe86e3110c27340698692216c00e80b7027602e403980750ade14d40a08145101a203c1c1806906e220240ab87fe86e301d4402885d10ca055c0de8f8280d3203c406801d016e15bc0a28147028204ec29985350a160d2442d807900e601a403a8835102220143fe886110ba055c0de837106e63dac7a68f851f0e3b7c19f810108f644da408c883101f0d2440a885b0ade0504408880d028a1af41af8157074e0db4407481185d60bc4177830f1075203e1a987110d26182a406c01d016e15bc09d81410a36213c1a4885b10c620341af86a30662212c189889d03fa34922b7c56f016e007409d884f1149202e4398f7302f23d4a2b7c56f1007220c437456fa17a15ba400c52d11311ffe43c8f828adf0e3c05b801d027615bc528834910b601cc03a83ab02861ffc0ab880110c2350c7b78f511dc2040c08080c710060d04030866f0de1200e05c801f00ea092c12b82411f11200600e80b7027629443ff82f102ae0d7c34986bd1a6a460a3ffc805101e202c29586a306620cdc40187ff062607f4109881110020d74692456f816e02e41c6856e911712f4234456f827a0e9c2b7811f10d515be05b801d0276213c434813d01fa1a4c1a4885b0d7a220c402886110ba0d7c0ab84c50b9a1be438081810a8e06f42b785a910c9220e19a889290d3218c19a888290130cd4404484f80f201d4411c4d109e10d2642d801d016e04ec69c8823111621a44118693003a02dc69c813b2136216c35e80bb017201cc03a8383039e021c447818d032203f408b855f0692218441d886510c613141ad852b13a90d263498331108e2114426884b098a14ac27286fd109e1af403c807700ea10747ea8f8d06921732434c8691a83073c1d3488b80e601d43658191027a064a434c079000e426c03b807510d61a74366888f0ad6157c43483351a8221f44418d47111521a603c807700ea2184432885f10c621a42958d47883a3f54800834d1f19350e430852b10c9350643f852b1111223e03980750aca07440c8486b90d6217419d883a90d70cd41988842906b22241b788649047007405b813b2136216c6a081cf027a21ac44b888f0d2e0dbc1ac82f10d7a0cb4199885310460c4c109883503f222c26a0c07300ea063408b886b10a60cb41d5888e9a7b1b942724d3980e601d40a081450319216e05b80b9071a216a4eac9d50fe534a659f84e29a4b1a4c35a87df1a431eac85086650b81216e1d2885a90f33db40be8f4e90e705d40bb8f3a90b721e4439833510b5270e16381f1048526ce025809686a3270c1e789b283f309d41a841f783ee07e43474d1d80de0acc5d24d1983d2098c1214d158b3e1622688c47d076217441f64d0d886a3a8c2ae8be29a1301c423d87189a0b046c1894d018b1e15da67ec1ad02d133e60d380c299eb12541fd4cf199e23c0c12b8fb099e3094c12f8ef08a27134c28983bf0d1d)))) (q (q (ReplayFast.packedGroup 6 0x64a50ac5430ae228524f9c9f306c62a528bbc9f906c62a6a8bac9f706c62a628b8c6a30d4229c28b6c6a3216945ae2fd85f7046e18f28b4cad90ae22b3a82fd05f154d459e5548363140d28065008363154545964b5836312b143c68788aa8a2c701d40398192a2c31a8c3508b0ca2bf128c8234c938d761ae4649499193220ce458c513786c244da8adc3b5086945661b0915786ce28ea8aac119230d454e3569190a2a31304219514f8bf617e424a83f4a29b0cc45a14c958d7632528a5c20706ce421287cc6bb21f145263518b58a0530ae486e501d808e024a792d01d2052100c792514386c20d9c51a513f8a362b5289ec36711b119a63348308a2770d9c519513786ce28ba336cb49065a2fca0e9c1d30cda0c2289ac36106ce28e2899c6ad0b761a3a851d0a317e12d065a08be4a2371a2433f911a92e30cfc4b8512f95420d8c4ff49fb93f60d8c54e5125866a2cd2708ce111551448e198833d131944862b48119083d447e29785c1223b413c35a495f840e257a88dc23d0bf941de83b87f287cb156c26583e483070cc4592407d80fa060a507c32d141d4466355868e87cb10cc56a83b507c9445e2ad84cb00a2013420f51158c32195a889c61b0cad43461e890d0907720ec3d8510b898a318e2618c62a213081c102895ca16f42dc464836311c5441e1b0836906ce233a882c33116a1440e1ea8d28a1ff14a41e884e2a1df121487750f9898a34a253bc3d514c525de4bb833714ed43ce1ea90d1a1a21e2427150cd86ce4332878c33f130143be2568436a1db14ac5a24e838d723a0a875c0dd012543a633886750bed43662b190d8a1cb39dc21b4967840a259a870c7e50dda174a694c6971a5138b634b85cb0db638b286dc3311201435635c90d4a1b312b42d350d58d2e3a0e74187f2a1a31b6c44c50cf866a2a7a04dc0490135350e19d892087830f046a150cd840e3f523fec5b50d721ff285cc36b140d42de1b5836513e1419602480949ee729bc55f9065179529be7b98a6ea14b16d444950a3865a2d1a84ec33d134d418619d9060a11f301c19d8af6a117037c04a50898d422f72591c32d164541fe19b896a935b0cec4d649bb867226ea5dac33b176941ee19e89a092db0cfc4b64e77890a39da83bc721112541ce2428434a0e319942df4b3f967e13a2836c3d51acd41ae1dd848d0869419e35c90a0a0cb0cb459850618672276a5a0c32d1681417e4bf833314f941465608bcd067631827eac6b90b6a32f269ac6b90b6a34d27d9c5270d693e560a382689f1b1a843518b3a9d173a2c6024f8997d20cd45a24b93972633b24cdc56707b2266a5a6c33116991efe3df872111313e1e349869515d131a6297852718d128563cb8a1492df0cfc4b74f8586760cf44d84f838036087a7b9c33b06622c2a7b7c33b17cd389e19d8e26961f0cc45874f6d89a600a27b5c33b17f53d4e19a8aa094df2a5c19a8a6e9c93392454f4eb19d622a72539c33514e53d460e380c292c315ac3ef87e70f0a1c244b04e39897a03940c8491586b62452478ce3911e13d3e35585189e9b139c781c6fd0f613bf6356832a9de323bc1b28aa09dbf0cec6034ecb86762f12762c32d16b53ae607284bc9d630cd453a4eab86d20d844934ea991e60d945534ea58a6a146274fc5b30ff925361b4894c9d371f3c32343a783920e9a26ac4d50d1d3a5e1e88a630fbd3a4602883e09d1f06f48524e8b86720cec4f24e878b6a185c3df8e838e42227273fc4a91cef124432b491d8d322472739c62318ad39b61f585d29cd31ad43508ace9ccb0f4484b4e618a522b1272fc3f50bf9396e00c828c9caf2fe41968b4e9cab0cb45ab4e4d86762f4a722ce4517f52f5e19d8bd69c930cd453b4e45867632ea720c953020631725f6cca306762fb271ec33b17d124361ad8369121936ce0de8db29c730d6c1b489109c6b19748504e31972617024d6c33d135938b61e88cec9c531f7c35a4e139c262a041af88e291cf239c1b483611231239e4738365152d06060de81809c4f0cc45894e2581de04a2711c1bd181129ee5528a7b066a2be2710c051055d24761ad86bd123938761ad836906c2240a70dc6a314fd385e295851d1599384e1b2835911c1384619a8a7e951f36b42c98e7891e32a3c1af88f09c1f1ae457b47f583661fd2222c2b70889334e06c8cd29a0311d46804da981aa441a1bec2bd06f9108606884209b1f126c6c747ef86be1fba041c0370105368e02b8da89b4336846d14d478342351a68ac1a91a291d1615e87448e7f035439f473788fa1cda399c4790e6515e60d185789b5f06bc6d74d818ad6360237fc1b50dfd1eee0d487ba8e4b036c392472d818e1cb241cc6bf02de009441c80bf1d4606b400340fb835e03ea705c0490441381e21b843509960ed420f4e058596030a700c4a10b2d37f629b85a69bf71a6435e835b0b9537de0f482449be71a2c2fd47598eb208b20c2c2910309093e0f0824f044d37c624b8ded836a161a117c1e5045d241e483835906be24626f5c35906be246a6f2c93b06be2e2a6d5c56109e5366e35286a11989363e2038daa8e57363c793872b1e55363e6cd8d8e984f0f3c613454b98aa0f54614407f805a01fa07dc0fb0a9537860f082c1044d207e06d881e9bbb132c27b4dd98b7600a26e9c3b320b1373e2ef87d28a7b) (ReplayFast.packedGroup 6 0x34f669e86b4a20f46d40fe8273055142de30d86549d5702541574e1da14e087a709ce1d1c2506061b281809d533aac7544cd38572334a1bec19f06f9201e04888069f0f441c85b40838196020a5d0c55b1741119e34c8f8688cb119c36584649bc30c5c6f052518e461bbc927c061000a08a2926c6952141348634a8d20a497084c84943dd809e0f72924c13b05f20c3a8bdc0e522f5491e0fe85c49b5714dc6d552458d7a0d7c8504599837a1662623c52d0a5e311a921c0bd017e18f2920c07300f211aa91fc07500f213c291ecda11e5548ee3568239229d48e61968afc81b7036c04b4fa1829e0652758cfa1179519b63368eb0a46f0cd419d8a7ea46b0cac919c12f071117c62f8868e898b1314273522f829a09ba90fc485096d463e35685faa30f461c8c751ef8996133c1c351998ad204648b1507b8c6a0a327e3d21f1819366e26983c48d5f1abc8cc49859b3626127d0c51f17b526ee4dd8ab29f3b41ec54a4cdb85ea336a14fc275053d3d7629691ee92eb14bc4ba42238632088c16d4f598d7a1ae45d344d58d5613527aac079245d208e4118fc71eba0a647d0482390460a4414e8f5890473d5414a8f9c84ef0c64003827705bd13d641184f5233b12242c451818d9a46040c8415582aa13d2863c0b12339088e11190c7052a0c32918c1ad070d48be1da802896ff14bc2968b7ea45b39dc7515205a40a30ca915c2c9051909de1118276a4533abc00352278d1a0c3a8c3c52f230d476605891d8a44b12b45c6517fa2fe13c2911c2d10c81488624983f6a4234844533521f97560dbc5ae4993867e0cd44c951d7a32a13c2631d1d718c6310a905c6592416195290ec9c70a52276a5b9c35d06c62dca90dc6ad05fa1a3a90cc3b3241d485e4c9899f06de26c219cc9cd06722f6a90ac9711532460e19e89a492df460c4b78a96a42703dc3475211999209d45d54111822200a2907c2f705f200a217ec2fb05f948366a686568edb012c3b64a5594aa14a4521520b891612da17ec2fd005142ee24484b6a13b0b3c121505f9d16195485d800692e30cec4b84c77893a166a0e3d05f18ed059e0b381c7031d3e1684e8f8513da0ce46065209a3120cec8fd5207832a064c0e38386a3f347e4625c52d189548161e68c60a407024441a5201822e0c4a8ffc68d065547f68c491fb06760cb48c7d18f166147ee8c68bcb0a522fc28c6c52d231947e66308529195547de0e885aca3eb30342968bcca1e3059c2784f51839a3d4284ed0f115f9201e2b58806a0c3157c24c505fa0c242745f84c7795c225d419f8a9c932312744c849858d3e31da4b4c969130926461e68529203526164c8905e92d326144b451f38a4e2b2a8f8c52717b92f5e5eb8af69d8b3b145e650cd8d2a433457e487190e241e24f7c46910e321c421589ee9edf3dbc56c4c3d8a5a149c61e51ef8a4e2ef261ac52d0a4e30d28f6c6ab0bf1422635a833b2111450e660818e8c2f09cc30b4e8b8aca1b32500d1431401185e20c861695eb3a2c57a51eb840e08144b251e98c1217da8f3c3b307f1302e605833b15f547968b39092979f13142618bce9cdb188c736461f8c3e1b328f0ca65040e2be28efc2730f7d47763198656a3b7162c25585aea22b12b488a45478a8e42b28ecc0b50b15475e26284c7187d0a5e3118296a3ab12bc25380c2a3a70cec5754f6b9ed62baa8e8c6a118e539265fd833516a1389e7138e48a39f1a248e6c4cd229d472e355868f1bb316e46ec42338b7608cc2fd51c9a26600a28a8c3c722a1471e2938ac4a38b0f5c20f51c380a20f7c013821ca38303f41e3843aa2cf083c10b8028a2b3260419889929c233844198833b1635434e603833516b1428e8ac91669d8b0cec5604e55866a2f3271ecafd181a0cb45ae4ad795ae2ee256dce3d15b538c68698c88961f428c5704a73961e0cec5394b0f961e2a6a507ca39141e28125a0ce5515e92c8e7628af895af2c8c55946f396822b5a324c7170de50a5e34a8297214242b47ea87cf0da2192414891b4852f38c43e787ab0f7a203414b91b48f7f1efc8da51bf8d6a413c40651b98f561e1440691b909c944de3a187dc91bb106446e4967840e259a4fdd13713f546ee0468dbe92bf08144af4d618a5235824b3c967140d46e607e81fd062138c62da864905260a6c71891b498fb325c2a18c7ca36f1a543fe51b58b6a18526b0c4a31ac13a6e25188791d3546ce2738f03113146a629490d0a34b1fac1fe51a18d2a3f528cfc2cf1a91467605f84b6a337123c21b519989a61a3a2a3c78d0a8d46468c8804b03251f3616c86488d831b043e651978d7233228cac48f0869425e35086e5212d464e1e690968dbf0cb45ed4447898a107429483cd093a138c22386df0f1146460c7819301ba025a825c4c5209544d63308d28992b1ae464a507fa26a2a9c1b18a0492d325a419a907e92d325a419f8a6a9b171a4c34f85b71b16415a597c6a30d3e2cba625c52f1895463e2948b46a31b14bc5e05189a3122b842948abea31314bc2968ab8a30f14b4595499193220cb419789ae930b0cec19e83311309460e19d833d134545fe2478588a2f30b645c7488b80e601e405780bb111531ae63585290a5e45e2635d17f0a5a31aa8bfcc370a4e3122635c51f18d545e62918c3e93671a8c34f8b548aa315a408c85511366)) (q (ReplayFast.packedGroup 6 0xd48ae851b01fa05440ed92c08ffb39f402892c28ecf4b5c62c41759bae101c6ef40358cea19c401a894b04ca018c3b392c302ea18042fe862100ca44c434d83e100420f6c1e3851b0d921a4434e867713ea050c59181330a3204c48fe87790afa15ec06185af0596126c22d82a7192641fc84287fd10060c1c5794b238d360f6c28d80fd0d9231ac0e585af08b620ba4fac52d23e9252e01a80630ece4b0c34d83db078e1b1c34e8e93080a3acc22d8d5d129609846f38e47055e0c1c14e89f50a5a28124a5cd5d19ca03f436486750ce21a4434e85fb028647d46e081950a5a05f47548b231d3e252a3b3c7671cae39f23b3c03500ca1a6c34e91311c961d9c1838a970a5a2a9a725ce571ba91d9e72583070ecd392e34d869d0266392c2708f729c9738bc1d081431b5908a620784111ce1027e16182b51c9500f60f082b5045100d601e8175006a092c28d80fd0d921a6c34e81511cae47d429492a90a5a1044429809f25861e8c02892d90b4e377c1839188a5b34b0c0288151034a121c072906325a7030c70ac23704d1027e73e8e710c02179c2ef848709f203942e38df51d0239e42418e150e46440431486e900c2027c2bb4e15a54e22bc72788831c294aa61258035007a395c954869b00c2104420480c71d1239ac8718d4ea553395c01e92a925a3102473552a98dd6293c07e851b02ea00d401e91f502a219c434d867707b610f4296841108123a2422d84f91a9e1464063808102e6072a912c6e900c100f601e8d0b1caf13848fa49ef81120aba01ec69b07b600f467b8d2302ea146c07e869d02a20c1c8c4876713de012c72b49ef8c0227bc8bdc5e704d127be34d83db0d9219c436386770a3213e42bd89ee8ecf1a749128acc807b05d469186010b8e092c28d80fd0d9219d4338869b0d8e098c0a88cfb1a06069415a91f509c2342c1ed80510ed20f8468785fd075a0ed4689847907da1d9c40b88af007a33fc8bd8468a3eb1a6c34e8f730266489461f50e388b60f6a01ec0490d3a08a445781df21c633fa01ac69b005600bc01a803d1a16339c1ed8e578ed2116c68784051a2d30de22d887696471a745748103128524de34e8b228ef31a7472b8ae883971a7496c4175a58242f49608c370a361a6c34e8175126e4b4496981cb01861de495490d907b63dcc2708e2f1c9e0e5c8fa41cb8d92072c2bf85a8a5a71b242be84ab0b4d4aa649b92c102ea03f43bc92a925a6255c34d869d15fa040c63052a98af615fc0e890df25514b4e34d869d14dd476e8ed85a8a44b1a6c7ae869d067614b455b49378d3631fc474c52d18811de633886790ef1212619d884882eb146c61b92c1070a04cc96d869b0d8e0e244e982cd05a2195432b85ff025612b495083db02ea07440a192d3126d05d607e86c70d3a054403191310552489441792bf02d205d449c833b11d14b5624b8656a5a74b4c96a85d119f6103c6fa4a6f8a5a29ba96dc6c9039606d42d452d9959a1a6c61f810312714b5e34d86911faa313a96ac4011d014b4e687840f1cd54b460998068906f06943388677106e030a61bc51b25a21b242598c36a5a34b2434d869d259f31ac09991fca59b1a7434d918914aa081c965cc4f0a52326a964c1d707554b1e24a8518a58b01143b452c38d361da2960c69b23f1214e07e86c90d361a748b18853112d30ee11a826e986f07642d749378d361a7449b8ac9020630ea49ac69b0d3a24d45628103186d4afe34d869d177a2a64081891aa57b0b343e8824103e6424a95dc509072535261668d48a5731a5484152b785d6424a14fc35d053d3f965318e288f1700643c54fb1881a3f926b1cfb11ac63b8a7d8cfb104aa09447d14fb19f36096c7d842778d860aa413b474f87360adc3a75291a51e096c94852598d361afc92c44bf8d4215c425f40db8d960aaa01fc03f01b54ad60248b8ca56748a41da8006a5632274296911ca55f013c21952ad892e4a5a955c569083d1fa625687e8a54f0c5c953517b80ee0b2c8bd52a98d92063a953c2c1045947fe33f91fea54b0b3412052a385960a32950c48707f54a7e11c826a9afb169c07285a89a671a5c850417582ea35f40be8d3282eb05e40ba8d36a53b038c82c802101860dfc1d1529b9e7a100479f529993be25fc1038964840308041018ae8a51f00c4947529785a218f21f4c05907d21c6294ac02107bd4a4e2f08242a523478c17047158e2a0182947c25b00c14a3630881c2a517081c692515b890a456a944c1692507005c9415287835e05a20b8c1e3052205c2942cf391e6609ec79b5283804a0f7a940c5c703c208a282dc1b320b549fe0f882c7048149f624683bb07f949ee17a804d061d49e600580110e0946561da9194a4ef120c23b8596a4eb186c1544a6da4ea2c2419d8a6ca4eb0cd41988a94a4e70b3c31c527180a20882937d20f005204341874d258d2a349432f865d1979336e34e8cdaa4db047c189526b87a214b4934d11d0b89499e0a183a2870307241c083a2a20f411413547c38b6a1b6c37a91070b810d4e3e183529ad31afc6b44b5396a62ffc1968aee906f20dc2438518a4cb179c2c2526381c602960da80a4a4c301dc16380c2a4bf038c2ce90ba9bbb156c6ee525d8d7a0d7c85a454382ae150a92dc2ef06b60d4a92cc55b0d99495e35191bea4ab0bac2b952538986) (q (ReplayFast.packedGroup 6 0x2fec1b78b9c8a0f1434283868e947728ec508836f1449338e671824699cb340c1cd8d0699c718e41384cd79796249c0818aa699ab15ac231454b8a9632ba270c4e11d59334e241871898f33b3c74985d11c112dde023812896cb012c34d8b6496af1a6c8714b47809e04a2591c69b095631aa58cc04500cd2bce0948cea95d3012c9614a8f876a0f8215fc2bf19c525c61b28db28b47168c3ab496b840e28ea4b4cb33170a0dbc5e6487f92d644244d4487d880e0ffc78b4819804e0f823f7c33b103106f60de87ee908f132488c4845908a0cec43e483d90fe211a415c12512d120a6415883d06ba20a24b4c56922c5250e08b9162905b20a419d882c91130cec44449378942166a43fc33b10fd22fe261852109c90d26039807706911f6e03980750fb521d635d86bd10e920ae1ad83671055055635f80bb016e01e403a815490a71a5469a48338c3a41523bcc6810d1617da3b9c23904dd1d8e3408df28c6316242ac84f08aaf3b943078ef28417155c318820a8e2b134420d46ff8426480219cc6a10395073601284d711424a1c24c41cba23a22620e2c1cf0232323a082c2130551038619c81cb067a0cec07083ab020a25a44d2410581c203f436483ab0672072c19d8035060a0c1c19881cd257e065434d8bbd020604145e9833d07a21bfc3b18e7d1b5a38bc06a8e7504ce14e4685858d0e2a07123b1c6c9032a012434d869d07b60f8464780271c151bfe6f18ddf1baa012c9618dd7080e051c67b41cd875604cc6928b1283970ce4183830501c203f4364869b0d8e1a740e583ab17b62fe45e5885302062fc4493819512d20f4409981cd00921bfc7388b7707c2009c705920307b51bfe364819500921a6c1d58bcb17f20f44363869d093a128c5dc8c09191e196470582670046009c3fa83e1151d073634d8bcb17f20f4466b90848397073419c830701c21dcc37f8035106603f4364869b026630fc63881cb032a0f4402481470202101c3b183a11b5a1da46d847638d3638bc3b48e328dff37341d08d9e839b0ce4196838f060e0c14070869b0d8e1a7459c8f730ef2214c5a383d1039a1dcc2518b5b0cae1bfc66a908486730ce43b148538d923b2237fc3a10b2638ac37f8e42906738fc1d08dba86730ce4070813307561a7491b8aa88ee736dc1d08e3a8ecf0f5444c454d9a462bcc75943398d3a2b3a0e6c399072e369a080ccf30742340a070c0e106721dcc01a869b0ec6040462e810312a6073c6048e61126d04060a280350ee60ce44198763060e214c7568e3f034a378c3228ec3020207342a683a5026639744b48b19062e098c70141cd8d3607340eb8bcb0206249a080c833034a00d43b9876310a60e3c19681011286153408181cd12e11cb68d1872c8ec71a7457e40e190661dcc42986c70cae03841d281d70392153616887a70186125495440e1806a1dcc19c88330ece038434e8aa70a9a1dcc41986c70cae188442981a705a247f406140e18d3a2a9c070854d828a040671f83971cb9038634d869d157e0734479810103b2037407080c5016a02c40598ae90d8e195c1e88969049617fc2a680610dde18943b183428a9b1b2434d86c719ce342c0bc83db0b0a33bc23492a90a9a37c23b3c773117e0c1c1828766928720cc34d869d02663dca45fc8330ee6040c45f8943039e04cc3bc48bf860e0c143488fd5020620cc3b988bf129d25c609988fe917f073c45f832d180922fe0998b5690671dcc348869d159a31c418283071faa31e219cc7730d3a22fc5668c71060a0c1c19c897117b60cb459c8b23106631d2591c6911912339484148bf8d8e19643b98035117e0c1c75e814f164522fe34e88be8ee7334c3b991830d3a2aa291bc69d246d39863048601028a3ab471f80d91cc1460e669869d159e1a74099923699a70cec198877319a62f4c0998b1299a700d418283071a491dce8c1813302861b1c3b986210cae00d41c792c10c12092c0a28ead1c7e346c06c8cd2a5833af47238eb3029e0364691825f19a71ee48f18cd2a55319c433b91108ee7460c1d281a70ee602e41c64773806a0e940eb81a723fa05143b98ec2a3fb00d43388677028a3b0c3d392c6a31317f43005183839e1a6c34e8acf1882040c49d504f89462b2a730c5c704960c5411c8e03056a08b40a191011a361ba43dc4833847220ca72bd04f19112c8e7598de71a461ff6203840d0ffa3a4a579c4071d2522fe57c8ebd1d66128c29a8ae08673395c19c810312e20cf40e788be92e3073c0e5433986720cec8c14935880639d2270c4071d1900d601a84e112e224d473081330d361a748c48b2315e525a634e89689cc31a740e78968926b25c427080350d3a395c7308935039e071c2958338926b00d472b89711269398634d869d1cc22ada49ac9350a56072a8fac0d301a238ea725d1e305d125c627081db006a1a744b88969826625a24b8c4e103a2076c01a869d039625c495f44e18a3603f40a884e11c95395e34d869d137e30fc19e8ab69c970eac8fa4af3a30e0cbc19889c689c300d428d80fd0d9213848608195164616bc8618dad09c2146c07e86c90d8e1a7486089f5032a2c8c2d790c31baa2bcc6a54b238d361a748c481030a5214b449f4af382fa0abc45b49f58d3a010c10f81eb04361b1c86082aa9297113c06f848509711d9e34d8766806b) (ReplayFast.packedGroup 6 0x10447a241e19e6a078479f8d570e4e44348d684ff223a09747a185839c8a101479f44ff89020b0c2e8805707da002c27f8f4704ba39747a144ff82863cc40ce91470583035479c425d9c8a3d2479c83911e66038c24481351e7e050c79880d503e20974861824b04ca3cd41d082c11e96380c3288f3b097a066c6f0858d251a1c8a160c1431e620e840f080d501ae355c391910d0c221ce42f282e91e6e4a7466f858d1e76066c0e1425da53604d60a18f3101ae124c09a802507660eec79c82c104ba3d141d0851519ba04ea160c3b31e7a3d0c0a38d5284bb124c284859d24be160c27f86190aba11aa09ac4930f31035e06b81b31e8d035e6698f4304ba3b4c0a18f310b2611d406981351e6a015c0cb81b103563cec79782c100da189c30880d684bb334c7a192371e7e02fc208840d1e8a19cc79e40d78732070a069c0d301ae097291bccd31e864a1c91b52e78b8e18fa943c14719a64a1c7a14cd39e92334c76981431e6204d479a8f39056a03540d98f471b524b9c03681ab1e5d36a623f8da91e7d4b9e6698ed307223ccc09a8f3500ae065c5d28817026a3cd40d88f3b062e093a669ccd303623cea6d4c48308f63d2c6d48f40a5bb36bc79a4cd399a63ce26d4c3bb1b9d334e0d28f31019e06ac797806d03663d1c7a481351e6a065c05f80b104aa0e6c6d481c30b1a12f409a8f350582015c0cb86430ca21cfc7a58cd30e6936a60d28f31019e06ac797806d03663d1c09a8f350582015c0cb87130c221c64928847f0b8e36a479f52c183ee0a326d4c47b258104d609a8f389abf02fc05884bc8c5f0354068825d9e62050c769413584ba04d40d88f3b04863b4c0c28f328bcb0acc1488da884bb1cc409a424781a24a3a121c2631e9106160688397056e4a4414782910a7a3cda09ac1351da604bc12e4135826a069479880cf03623cec12380bd00c21bc439e812f048249fc0f48f371e66061479c4135817a02dc6988d2d006200cc7998f3d03d2090c12086ad064204d43b0425d816202f46af4247816202f4125825d025e091c0a38f451e922c642f3929a84bb02f47698f4904ba346496e425d9e923b4c02a8197017a171c2f085e70bca3d2c79f8481036206ac0d28f3b1e5e3cc4162806d019e100c8d58ba51e7a227c353862f04ba090493f81df1e6e1d1416b8f3884bb02dc6988d2d047a097419081350ec23cca972c2b91e711d963148764a44b034479c47058e0a001638c800524494b8e0338ed2a5c312541fe52df836204ea96ec25d1e654b660a28f30a5af101c79f52c78b421622960cb9f1e811f161688dcf092a008406147af9e96191406083f10f8903ae03781e51b2603ac799824b04aa1ebc76952bf88223b4a94ec6430c8a12f47a1529386463cea943c4051e89484e191813b01ea484a931c4071e851dc615982910ee24a4291bc4071da547f627d813aa3473cc415fc2bf19d137ce8228da78bc23d22318c6310b15354e2058f4487f7101c2048f430b3a3d12056c19b056e1c62015cf3904be06dc02d80e702a203140598dc9251e00ac0028f3319fa03ac79a81e904c6387412040ab815a3b4c0558f4507f6102479f43fb826611bc1fd8133015a354c7a18ed31b4e3d2c23e8df31e8102ae0568ed308de04cc0558f4308e63cfc7eac7ad063f103479e40ab815a3b4c05080ab08de04cc09787591e7e11fc18f8f468eb30c546988d2d0f5a4a841fa8f3d0b8e1ab43f5803306423cd412b8758815b051c0564df3826637cc7a38fd500b611bc099812f23060c7c0a85183828a3ac62048f449be711fc7ea4daf856a3ce2193c48b063f16742c440ad826634c469681431b5e3d0c0568f3b063e0c9c7588f3f090237cc1688f4a9d631fac82c4daf8266354e23984711e7e0e4c7a040ad815a1d560718150815b05447988133025604bc18a80a908de3d141cc8cdd1e7e11e423f84811e823d1c7a5807901860b3c1658f351e6e3ce40f282530eaa02b40b98daf1e5d337694e90591ba6354c7ae8eb08ec31d8466e517d86463cd288ed11d1e8d07c615882b3056a0ae479b8f351e9607c41329292a2b70e840e1511d89fa39126f9c47f1be63d1a88cc4051e850dee79d839706f541562008f3d21861cc61328f48857f101c2028ed3029e3d1213fc60f04fe1cc435b82be9abf357c0334fd587263cfa779c3af16323cf26ccc06f1b3133f60cb819d1e8e12242ce850b0b1106fe9288611037e05cc00083171e763bcc0368f2f01e633f2779c7190e0a1ba40028dc8800308b43a6910100024892772c3911e913b2612682551e923ccc7698e6107223d0a730c4071da639762028e45828e3d12715c44b22b5380e24482d122fa3d226f9c47908e63d047a1807924c536ce2258f3c8daf0ad402b87050dae077c0f2828f050a3cda6d3c5df1e910fa603681530362369c769814702863d147988405080206647a18f3d1e92038c1c890c30912337c799824b04ca3ce479b82911e6a0ad406a8da9115e0fa439a4da78362016c2048403080e3d1479e8f43028a142c244859d0fea160c00b802501ee0f7c22588a08f8b0b1423b83f507ee13ec28a850f0b8e3d1c7a281a30c5e340431487c48bb317742ec4d3589e624a45d84cef99de3c4c203901a99df0ffc2018f229803391457541058c3604125aacc0117460dbc5aa450d96a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x171c6c1400f8ba23b24004c00924f20fb2002c5eb01d200940798f2f00da003c05080051e960b4416582cf1e723cec79b8f350c5e0d3402b808500223cfc0cf8f4703763d046a3847b0db1004600780051e963ce41678f3504a60b4479d82cb1e6e1f0400780051e960b3c79a805701e63cbc1688f3b05963cdc1a68f390c5e0284060806d0bd603a4012871f221a43f48a3816508f20042042c0051e9603dc07a8d311a5a0df2002c0051e71004629d8ea31e81001600780c101ee03d401280231a6234b40028f3500223cfc04285f107fa04dc122408580223cfc0028f35001e0304012823707ed00460798f2f001e001479a82cd1e760b1c79b834d014218bc03685eb00223b4c02a84811cdd00460798f2f001e001479a82cd1e760b1c79b834d0166005c0428f3b02863cc41cd862f02e23ccc13083a31329001600780b3002e0014125825525c5001631780a1001e03040798f2f00da17ac01280111e8e120c0028ed3019e3cfc3da862f1b323cdc1648dcb1e75033e31785d11b263ccc7308ee51e850016050805701e63cbc03685eb174a205c0678f3f000a355a067c00f0182009409683f4802300940088477090217d2008c0570c5e028400780f31e5e01b407b80f50bd600945d2881700223cec05080f31e5e01b400780c1004a1e6479f85d11b95004606082c91e6e07946ab80111e7d028600780c101e63cbc07b80f5004a06840cc8f471e62050c769801123063cfa008cd311a5a14547a485e307f9003e0798f2f004a003c0af8f3f002206843cc8f468023007406b800f0186033c7988ce9075e3d2c79c864508ee028406280111e7607d479a80f31e5e01b40f986d6819f0ebc7a5872f019d07ce0af8f3f001e00943da40cf81e63cbc0cc800f02be3cfc01287b503ea3cd40798f2f00da17ac00e80d7001e030c06280a10022033c79d415f82be3d041d78f4b0142007406b800f018603140088f3b03ea3cd40798f2f01ee17ac01285d109020afc7988199045e07ca0afc0d700223cec0af81370719057e1608f3f075e3d2c23e84190142007406b800f018603140088f3b03ea3cd40798f2f01ee17ac01283fd0b8e057c3188f4685830ebc7a581f51e6a174416043af801e004479d80f701ea34c4696837d24450b06050801d01ae003c06180c500223cec0fa8f3501e63cbc2f5847902be3d1c1178199234508be02b806d0e9a2e9418a881707d1057e03681a1019f1e7c3a640a183ea3cd41298f38801f07d479a800f01421d1479f40a1801e092c0fa8f35019e028479b846f016a015c0798f2f00da17ac249848d092a3d1c7a08f4b03421504381807b0e6e3bcc12b8ed2801f07d479a80cf01423cdc237805701e63cbc03685eb001e3cfc249848d092a3d1c7a08f4b03421504307870300f6057a007c22f019e028479b846f016a004479d81f51e6a03cc79785eb003a121c00784891e7e3d2c7a385d103423662067c0d31e86121c79f82c11da6033c8c18f308583050c1608f30845f39847a1415f88de009400b8429084e0ebc21e83df1e790286011828c802303cc79780e900460044050870d045e125c248815f1e8d08be00880f701ea34c4696822f06fb17647a4422f8c8200420afcf411a8e0d340af41f39d4610d42ae84f6837707cc970419f8a2a4b82050c011014203cc797819f03ea3cd402b806d01ee03d42f580251a6234b431381bb1e8e08bc23984711e7e3d0428a85e924f908be00880f31e5e067c03685eb03ea3cd402b80a10c4e007406b846f01861cec39180231e8633a40718f311e723b4c1cd825505d2190c31f85c7115e057a0ddcd311a5a11fc79f85e90fa5028600e80d7018a034c061848b1e8500460798f2f033e07d479a80e9003a008c06b8f4b0022031406980c31e86121c24484851e7e3d1c7a08541045e13f47a280a10eee1ccc0afc28d1e6d02860698f4309123d1c2428f410a820284386862902be15d40dd92d8845f34443b2857880233d2c0798f2f033e07d479a805700da17ac1be8731174a189c8a388170c52450411784fb19a63cfc2e883ed002214fa669c4fb01e63cbc0cf80250a2a143c7a38f451a021f8c7a1422f83ea3cd4012822f0ba20fe479f47459d923ce2398c483090211f47a38f3f1e82145493e422f81e63cbc0fa8f3500460a3479b8317045d0df62e38f4b01e63cbc0cf81f51e6a015c2f5801700460a3479b81e5069a0df43a2828f0e5e3664125821d1e66080c5ce472f804a120c23b84811e8e17d67a18f3f0a2a41621bec06d0bd603a4397889f0e1a46ac0b2848108fa14ec79f90951e8108be1178723237a0df20fac12b01ee03d40118d311a5a09240fa8f3f0be317b42fa868e83eb03dc07a8023049209040798f2f0bd617c43988ed3244a07d40d08f470912498a0facd2d1a6207d43988ed31e96120402c824b00da334a2f8c023048217c43988ed28be3007406b80c3018a34b469880f701ea008c12481f51e96120402c8241049603cc797806d0bd617c4669d0d700623d241318f328be3007406b80c303323cc42038ce88bd70ac49728f4b00464b742f58da7049117ae96e8f39056e4a4a0fac5eb0be107ce2488d0c82bb334c6988d2d03e607d42838f45004e00641fb80b5082205747694cd3804e0fe2339c2fb223644ca2f2c05722f9164e798814509ff) (ReplayFast.packedGroup 6 0x30c1fa8f3b05961eba075c0d31da6015479c862f02723cd415a800f1e7e12347a0825509263d1c684873501423d0c24a8f4b0c8a0ba41c780a91e6e035c07589d31e7503ae79c81391e6a0ad431780d31da601540078f3f091a3d042498f471a121cd40508f43092a3d2c3228444815302847a180a9001e3cfc79c81391e6a0ad40698ed304aa18bc02a8d991a3a171c353840d1e7a0ecc5cf87d31e823d2c30786450c590286075800f1e7e034c7698f3902723cd412a862f0142171c8318f3d006605643af877482b3003c79f84870142171c1fb83ad2542057c7a08f4b01ae06640b08cdf1e6e183c7a480a91a6234b4212843d09721e5432985151e8e06748348f308143057c7a08f4b001e3cfc24380d70332058466f8f370c1e04e479a81e501523ce415a80d31da6095400288af0e3e1c9c44f8e7b0d6e0a0c3158643097210f4213853b02b202820ccc15f1e8201c40cc8f3902723cd415a862f02be3d0403880d31da60154054800f1e7e09542e390631e7a00cc86b419981523ce409c8f35056a034c76982550c5e015438241619e76121c06b81a303363d1c7988515258d057e0078f3f0776034c76990591c563cf4207850f1e8902a60078f3f000a035c055813b0a2a3d1c23a848302be3d0a007c00501ae0584054800f09f602ac09d41619cc23d0c0698ed302c210247a28cfd25b1058609c8f351cc23d0c0ae8f39056a034c76982550c5e001406b800f09f604ec18a800082bb17440af400f801e11e423f8f4102ba3d1a007ce611e863ce409c8f35056a18bc007815f81d63d2a0aece611e8612240698ed308060fec6d984b68273034c769815d1e864b5c0ae8f43027203040698ed31e92499418f415d9e9204e41638f37059a3cec1678f4b1e7234c4696815d1e7e179c2a787e3173e0efc7a0860f02be098c6fb83210d5d057e79b862f01a63b4c799825b072e09ea0aec16102ba38ac7a0415d82720b3479d82c71e6e0b3c7a58f390c5e183c0ae824b04c60e5c942415d82720b1c79b82cf1e96183c0b0815f09020b3479d80c11e7218bc0ae81991e664a1413f839b0c8606ea0ccc1e900a238746fb416181a606fc769415f82720b3c16382cd1e760ac479c80d31da608dc11f823b02be3d0471581be82bf3d2c2408f3700de034c769860f02ba263c2018f3d02be3ccc153829112c5057e31780d31da60154028821d051e26741cb837521b90576069825f1da504e679c80d31da6035c0ae8f4322523d040af8f3f04be04e20afc15d1e86035c24380c300423d242f387e2827305747a18f3901ae04e47a3848924c2030c79b80eb1e96183c0af848901a63b4c1fd84bc82bf3d2479b862f0c860a047998263104104e60ae8f431e72034c76984091e9203ac7a28f4b03420ae41d8847900e218bc0698ed300aa001406b9147174a450409c815f07da47f4191831506f5057e15c862f01a63b4c02a88ad0dd2171c68c928f1e6505767a4815d033104d6159813482bb3ce431780d31da601542f38d5102be3ccc7a3803104b611d40cf8f4b02ba0ae41248161173e3d0403890d6833f179c06b8495033d06fe2018f3c83773cc40698ed3081212f42d28f448343067496c419f818600841fb41999cc23cfa0b8d2131e7504d614882e481a73d2472280d31e8603ac7a5813504ba3d1c241817109f6050c79885911e720664389879b0aed0666317915a82e3050c798819d04ba3d1a069c13502863cc4069819d1e8e14542c14135828e3d1409a817122323cfa0b8c1351e7e051c7a2839101d63ccc7a58f3904b241540f04135800a035c09d81471e8a050c79881351e8e06740698f43090e33741d08f3881a73ce40b881f102863cc4069849b000a035c72e8f3f0742051c09a81c31e8e16b4389847503320e4c09d8f411a1217941d188848333050c7988d2d1a620e840e1871303e204cc28b851103321c6402b88851e6a0e8c1328d48833301bc03688871e6e3cbc46a83a282e3050c79885951c8905960ce8f3082c3068c949415f995a13fa09bc7711e6d03de072865109160582075cf391e921944245849b01ae03ac05780b319d2038c7988ed301ee3cd40af81651e6e04dc0b8819d1e8e142c1934171862a0ad412f83a10c5e18846958d2f02e23cf40198dc903ce1bbc37886250e7a0d041748369100505c615a862f062a1f5479981eb04be00140288f5500523d041d98f3f08f24b9c00041379e723cc47698f35056a097c02a83a10c5e001409b41659e72126c7a480eb19d23cc40718ed30916194407b8f35056a097c02a83a10c5e00140b28315026f1fd47a38da9033a04dc0df41659e720ad412f83a10c5e188424d8d2b1a5e154c210910d0e720b84149880282bf03ac24d8ce90ea903de05980f681d73ce4328848b01ae03ac7a28171018601dc79b815f01ee3cd20afc2531e8a05c4328848b033205941d08f310286057a0ccd2e7115d059612982b50c5e05920b8c62f05620b4416582cf1e763cdc79a8317072e094c2a98165a21a1ce417082911e660e440afced3081e102479e8f3f025b0ecc6e740eb8ca2122c25e8f390b3a16947a38f311b5206740968f3501d604de2e38600825b0b3c07bc5e10c7503ae31780d701d63cdc03b8e04819f015482286391e6e3ccc03782bd0062435a050c3871e5d021624b8d148023)) (q (ReplayFast.packedGroup 6 0xccc19f88fe901f22e446283351179201636191a705551fe64dd8bb88fd3148429589ca8fab27a44b282d9135d06a62d781a90b4d1f4e3e9836106d2245a3e9ca9506ca23923e0c35f06b623ca3dac4b30cad1ebe10983128f3f06b43fd479b81a2015415c848121ad184e1d283ab03ae003a21fc43f0c251e6603380b304811dde1ad88cc8eeb26041018205140d1dc628f8c7e8ecb2b3c2908ac0831b06346ad81aa8ebf11a46e184628eb316cc44942c7858e17f22e4c523098e15c42e447558d761af4543474d8d2a49123a2c4a10c951cee041912d19151cde00a92948e67128c4b8473185a20e221b9c373102504a6012801b02511cbe58d833713611c9e02887688e47083410a8028818f031c402471f8992300a38ccf9d067625b2389c4ad0cb11c368d382a68e0b29b456b4703994e388c4a946f395ce2d3465b46e782a628b236cc6810cf21a1c34692c08daf14bc53a46b786d20d7c54240f581ea4b7a0fbc68b0d021a1c34681f7234e4a8c2fc46a9921a1aa447546af858213c2354c90d06be2a2207cc0f902dd1a9e1ad90a08a071a8426385710d6a44dc281467d8d522d72336c10f023a00a2288c0e50a21194e34d8846839b10bc0e6463f88f235fa31dc61d1ad105c635581708c73159c8e24223a1f6088a318c6190fd118be2ad8948835706ac86f44958cf61a0c31b85fb092a1afc84a9297000d18b606f8c368c57186c157407d86c601f214bc6b9052d18a617f896682cf157c0b3462785f644ca2fac6191cfd17c61d983bd083d17ae1c98dd308d117a610d821f03d6036a2f2c0dd10ed178e53986f28bb3158c2d7445180960ed422883de8b2f068c407415d82ba33bc204840508023c420aec15d0b2e103c2058f188b2f404c2088f0e82bb057480a459587aa14ac7f24593823e03aa2c1c6930fe642d4390865f112515e63d586931126199485045458b2e151424d841919a915de2618960864f186c19382ae8aeb42d435a8665132d07ee11e81fa8a931a5c4ea45478232054229fc5371251145e0ab854688ff0ffc23f45118916003a246c695091913fe1fc902c891b16cc83b44859e0616fa23fc5b30ba505760ae902688fb35f425c85a688f7014440c822088ef0f6c1f0804b20f111d664b815712a9111657a89ad12f60cfc551443594f610d458b833b16b510d61968331181110a67088e3c884f331466586231991108603580552271067e0cf926e87f716ec14643f78ace10ca1f6c13d0b510fa6177835b06110efe13483af859a09221bec4dd20a50dee0fe920086eb429c3e5811b01910d4629291be86530f1c19c43278436087c30d91ae86470f441e78c108643148c2b890aa863f0c7c467835911990c7e1b1835d12050c461b5835f14450b9634b8b3e858305a40b781af09310afe15f82c1136d0b1e3f583f485830f341a842bf87a20d4215ec04b0dcd0aee0688dc90742392a159c25b0ff10a6605780b703b90a4e83887f28523103479540f181e23db2141c52707d6438482b42818ac2047c279868d099a133c8b3831084ff0bd466d91c884f7186c92c4047808e422a12ec0470129090e3368b0e847f413c562423b804e0a2a117c52b216907d622e879283e7128432341f18c3241320f2c61b042a0aba0f0cad112e627e42a48ad2837f1324266923a8377186c32c41a187b236f20cfd27b0f95066617a811b06210616330865d13a905c62dc83f10bed059630e82ae82c715842d74161890a113c21b400980123d7c7ab82911eb5057e0d7838682bb33bc2068f1a82b3186c30e84b882730aec6cc4137878e072a075c53314a1035e311864681a746141c440cf8a4241b2055c3c7248d028e1b1924c814300a482483d7255500ae30e920280231a2c33e832a801f0b4467c400b82fa1d3a004c0091f920a647d14009853a0a547cf4005889e2e3400d9072800300040028f3f0a1e0282002c0d31da63ce40028f35000213ec0048f470a163ac2004c2b501a63b4c12a800f08fe00240ce91a28013003c06280d31da600ac00440058002003c0698ed3000a3cfc2878f45082203aa002c00102663ce400780c50166034c76980050dd24a3c79981e904860902002c00102663ce427d80051e8e002c15c82b31e9637cc79b400b81a63b4c79c825f001e031405980d700223cec00585c719c6346482281371e65002e23f8163001e03140698ed300aa0fb4203800b19d2059438c401188fe058c00780c50166034c769805503461c6400880ce800b003c0698005057e1fd2000c00f015e034c769800501ae34c4696813b02723cfc79c80011e6a0c8c19483211e76028c79981e90ec206fa051c0d3030a3b4a000c1391e7e034c76980010057057493140019e720ad40698ed304aa04e479f800501ae04ec0558315001e03141168001080e44040518f4919d21ba40158f308273003c06980a1028a039c00280d70276003c06280b501a63b4c6988d2d0eb23ce482c92a11b5e0adc2dc86ad02e23cd2050c00f01a60284075cce902a102a6292852b177902867a280d3257d003e0698ed3001e3cfc0508f43015203ac2498f47033a164a075c0eb01423d0c0078f3f01a63f5476940eb81423d0c0078f3f01a63b4c28784fe815302847a180d31da60c7c0078f3f076602a479b807701423d0c0078f3f1e72035c07583f719be) (q (ReplayFast.packedGroup 6 0x44c0d0920e9a5734cc5de481990322ef267cd20f1a55256e6d388bb06d6256a4aed16506ce0d844ae4a1b99f244ec897490f823215a40c748d791ae243c1b58a1a91af0d741af88d696d334b4487836516d134b61ac835f124134ae937802323c9341608f881099c7085c68248e1829216ba464d0b911920d744704c8b820622fa632c52b0a422b12491cef106d20d844914be3953e322a5b5c80b117e31920f2c08b03c92cde00c820d1d552c8630d8d4724e923ae33c88ea962b338c1374a1d96d60d8c1ac8a1c932b26544c14a8b9b2a34aa53cc6610d461a7c5978b2122062d2a518c69f1b9d22f66968a31124122d66d988bd06c622d240ec81d06623d4a40ecb15067629e23cfcbd5066a2cda0d6c81d17c504863cf81ad17620c3a088c121042e083c0884121a1260c4c090920e93fb362c545835d13f904469078111061d28266f0836306b228226f0caff06ba282a68cc33b1619264e4c9872e8b2f120c2cb4995866e0cd44ca4ce999d20e9468c86589ba7041410991069b9f1a843518b369b97351c1544d6381ba0aaa5d4cd6324150d5e178827502ae0d5a077c0ef15a928de30e87f0940728dc1b18361140528de51b8367154911d623a8ba89b8714cc2648567139619b407541af835e16225b7d20f02260c3a518c36b146128865b7835906c628825b7ca3706ba2dba271c66709c536ce1b5836512b936be586833b14e136a61b5836711c1369e1af835d11693666293852d187136561ac836314351c7e34e8c81022e4804343871e9b2714b45e14d8f8662433a6c5c35b06ce286a6c1cdd90bf135fe01f81949afb012402681949ac7037c1554d5b89b212624dfd0491aad16ae2d5814b0b4d1fa63f489be8977426425d4d578cda36aa6a9c561092e37f2259c4b309561f22463c8c706ca26c2054c0a917a214845e04d51a18e42ba6a3d0650555350e85b81bb1a7b14441d24d31896212a406140bf816a02fc0ee4d2f9b2a186c35f865921de417a696c36306ca235a695ca3106ba2da267cc361225d2dae519835d16d5284e19d8ac8863f0c7c67c835f06d6284a68ec0270036087268cc5110755058e29b81db02c525ce4cb92891bb903be265855b0d5e03bc278495f92be25ca058c0b1016a161a484c36512111a3e34d86bf09961a3a68ac9e11a230cf457549c189321b2434749bf937e14944e043fb85920fea541c3591505049e36386588227049c0894d0d8ace3424279843307ae19b2684c567099a412433683d9087533f62dd8cfc9a0316240d784f099fb1a242dc866d09e52c5e1548b1705550af623182bd08d133e61b2831e99df4abc2794ce98d96195266ec1450b55336e1b28e8e933704644cd4c978996325a2a3c1d10a8d334e0699228972b2e545ec4113822600a265bc12b0d3a066413f4c978d361afc88b877c958f39345634c8b9a8623b254fc36506d22a7a627c6b91969066610b8198977f0bd4853874b21252b965fa833b15c903c6078810d2395134e26991ca8e3f0be45df42818a6e0a02389c6190e2514c6298871e988b0dac9264c37895a1762608c4190fed2efe2b281d1105e36540f892b5007e1fd42d54ba58c323622544c3c710952a16542809115112e4e2b281d10356063a5adc3351eb92d362b18d38967f0aac8408b178092087a587c05120911b463d486d123692bd608f8a4c95af047c8534ad1834200a2551c0b320dd2a262b48ad509e6133c9034a858ad22b54279843b099e1334542499b93360282543c5f10ec52a161ef804b240d06fe34481be858f1a2434682c681f715a429f81190a6e07442d480fb031d29ee0fe91a094eb07f4406483b87aa20ec52f4a73822e323a532c3d50b2a20ee32f8661107616fa52fca771c5128b607e8a4c93f3187404882ac93ab0dec40649cd8a662b524e5c3d707ed044609081109377100c7dc49b78b6e39b24d6c65d0cce34f24d4c3c7210924f6092893d0d1a13ca4d2c24d19f5267630c8a46932f156c52f47cd8c461f324c7c6031ac52626048816492f71ae46c5456f8b6615ba4b8c125244e4aaa4b6c61b148d259e2908d6692cb07f45c949638d2a3a7a4aac60104dd24361ae835f11b517be213901081eb047c8538c450bde14cc07a83a491d71a2c34086870d1a17ec8cf8778917318242fd45ef823e429c1b8811f06263114346843900a2486427985670d9624a417c8dab0d02429c45c88eb0bde1ebc48645ef874a1a2c340868d0bde4ab428c80f48bdf01442f7895512c3098c8c449558bee0ebc8ae826e929343141d2490d8d96014410e83a512060eac2f282aa92070b2436c48eb87560e940eb92df0a3242ec3d3865691cb0b441c648cf879e49a243ec8cf1b1e21f478f48cf9e4e407c201902a919b41ec30248b985ee3112323c569087510fe311843f0c8d22b680890030c1e3f4244fd16915c5221e34d8c6b1d791e66810902d07fe40ca2d6d1d90b590986130804303d21e6409f8e1c85bb02dc1c442d585aa0b7453248858d2a1a5c627441fa092107a423c847110a2f6c19b89a4910b0cd419989cc908f262459c833f1619208633684389033131c5df43518d420d4240bc6bf0d1e136626c84d700511b561b2835f15fe1b544ca481390262d3c4c6833f1625204e40989df06662fe2409c337066a26a2407c80f102623e419b89269027) (ReplayFast.packedGroup 6 0x2f640c382970f3d18c62da83370d4618c21bec5b50d721a4c40c87d70fbe1ad429088472496240c175837d236d1f5e35c87d70986240c69548198b6a18c65de8bc91346061c5e2862305050f26179820b10c6033c35183c90c6220642da86b90f562464420880c8c630bcc35188190d46218c10582f30c620f26349890b07921f5c40cc7df1eba1ad23ebc5b50d721eac3eb880d05d62e420bdc7971766419c0bd904a8c6316d43d587bd0b7e0f1c40c8a3511ba18c2420c1fd0d461a4c26192b70fad20663c287ab13de23421e4cbcf10310bce1058d3310c5082e351820b1b1e4ac47b9420b9b1e0cc4421883f10822a6406788e3066e218c2b085370d721a8c3498527067246fc35a83c7079e0f4c1e487df0fba10cc38287ab1a12289c0ef82f3188a082a513c6b90b6a16fc8a8857290c7033c3518863066e2a0482186b90d6a1f7c3d58aff144e292445e889d1001289e82186b50fbe1eac53a87850d72289c5244aff902622744d14a8190c6410c06786a30d721a4c35a87df05020c7c8504281823e1ebc9368281102529d65e9889d1779289e3d780fd117e241a431c0cf0d46410c19888e30d6a1f7c349924515011f4e3e98be2826f16d435c87ab0fae22642608862819f033c0e88565026e27c608b9142826f0cc406786a31532363c29392b11ee6046429b81370c8d27be26d889d16bd14fe0e88565032a022c647853f0a6e2296452864691a32d6c5e1422f83fa2622067c6a313e202a419b88d10d6a1f7c3d58785019e2bfc11740cf8d4627c419b80cf11a31ae43498bc117a2090c4d384c3022e0c3c189818705d607f45f58be90b6e38c2117c6b90d4608bc7b98bc314ea0c4a067c6a313e202a435a87df0f7a1eac0678b5312da203451381fd2402428a067c6a313e202a435a87df019e2a545e940cf93e20cdc4f786a301521ad43ef87850fba0cc435c8693190a03f44b688d1019d27be7b989a3022e1ebc4f74b5f97862f4c8c98bb296b742945d64b538f0a2bfe07e811706622a5c6428a98952b2ebc53b8bbc93e3410c35189f10dc31ad43ef86b90dc106860d0830e951715c42a24a658996475c6ee49f18d461ad43ef87bd0f5604644b685b5237e226405581fd078e428c30b90a50e0925b65458d8f0f5e204a485c6bf0ab225b2055c0ab121500ae6c08f5500551b6630d80b30db20aa243fd10910fe080c4f840cf95322a540678a9694ab0d941b088de9483314c3ac8c0e81af128c06b4a3596c209d4514435797be0d5c5b347d3a14a1f4a513d1bf0b6a072c0fe83c70c2d234e1b2836311a5246648c8d2a943f0d941ac88f691970d941b188ca88ff188c23f80d683431a340d0471fa1621c7a2a3c5370a8d285e2958a648cfb1a8433e45038a4a140a0fbc67903ed12fe29284be927b0d746d448858ad224f20e6c55d0399196e34988848c73133431c45178d7a145a221c6b908850a4e34a829286431aec19042bb80aa435a0c2c65b030909fe34e827e8567097c15d40d580620aca056c0d5015927e68f78d348673149c19c49b781a24a4241bc0e5106d207640e8b5291b3236452a49118d4a26da30bc9f90c2e201a46cc52d0a5e29022bec57d06d60d74488457d943e0d7c46c4187830e15f428d8a17063e320434689290a5a27ba50bc2130dfe49b4484c52d120d240e6f58909120515f60c3857d063e21bc8589201151628240fe92568afb061c10986ff24da15f44838b6914174ac433090d093df27bc514835d16c127be1b18359142d249647c836b14152466515836b123523462da88d0922f2bfc1af88f8920b247c1af8b66920737ac5b148d1898649548dc486f90de28d41ae8b6c90df0d8c1ac8a1e900328a41b589188aff15fc48b836b144d15fe1b1836511a106660cc8a5f120d06660cc8b5f06be245a2bec57d16da0d7c492457d86ca0d64488419986ca0d644824187833220042be924b0f5e084c0c391a7120609a40a483a28afb06643d7811b100218741a48cf9042627bc92586810d1a49b44e88b5b07e22e1c752857f0afa04fc96948018332084c936924b0d162dd41ed89d11eb21a0434687af02361a4c85087df170e304467c88010d6a1a8c4374c1187e2366c752857b23352dd60cc821324da27445ad90bd170d2d6e0cc89d11f1a3d64109926d164f42d45ad852d0a4e2c9a4f7c61d13dd2846355868b1422483a5acc6872495293630c8658949334b485a466387a20f3c5ba408d811a014a194c527065102ae0558970850307f48df419985021ab417a823906560db409981990f9603d40fe88e90cc5066611c8199149a0b7609f826883331ab411c82f5065606640d8c0b905b9066617a86ad04720cac0d880d30256066465b91671bb20ef439885fc94230fc42fe428194223e347ac828101ea42d4474c52711d10a067c68a490a4e14b4696889b05023102524cf59216928465248d8b217a34147248d4718de0f445ac8b07142243e46084d8b8a5a351e6828b33066a42f45e64c1184ea2d0c6088e8698df1a8c35a87df18de0cd46034c6f8f56227472a4a499eb229245c3cf59189642d433086a322922ccc8688b50949314cc07a811f0626294c0fe83c7210a3e245a8852f22d9198e3498d25189e42d433186a1170e29240fc8c6e9a67047c9138daa9a5b449482141138226459c18941a185ee)))) (q (q (ReplayFast.packedGroup 6 0x186c3ff8883001e0aac6e581f522250ba6068825500c30ba48f180608e2315f44098cc88df31be438848198fa60e8a409d1492169203e61e8cc888db11b421b480b8e5e0e923e8c7d107491f5e206905920651f4e2cc8d5f219212f2170c0d1056a0b8439c8eb5221a493a3cfcf2b018e3d9a3b3d0590bf91c463888eec8e5f166494b47119dce0ffc77440a7814e3c143078ef48df31be420684071f6d1be64dd8fbc800300bc01680008deb3eb442e8fae8aaf155c77546e784de0ebc1d243bf877e0e92370c04f00a20c4a36cc30f0dab04f41d546cf818e1ee4000434f9b42365a1a3c34f06360ffc1a343d789da06861eb81a08d6740ec7f5864520651a5e34583c484eb09d452146319d720eaa2ccc0c10d9d165634b85cb0db60f442acc5bf0cd634a229fc1190a7d1376256887121b10a7e0e682fc85031a7c3508bd484171a8410541c1830a42d2067c6a10a4a42d2002c00521a501f636c80950c5500160678b510382033c34980051d062cca002c07d053e38440e080cf000a0a042ac86f51635001603e80cf000a1b8437a84dd1612198435990f2800b00142ac44dda5621b8214fc0cf1c220a7c0e0807d0d722c9c36a832983a215944f842818b3228220e0c07d1a66389c067807d0502070435c8693236e42841e387df0a6236bc3508fb2850314dc84d81191b5e0ca432341bd878e05ea03ece11019e1ae4349828100fa282485087f30fbe1c84318889d1c220a0406786b900fa282434990a10fbe2c2c19f8595230e1ad203ec2811c2201f406786b90d261b9c37c81bd16222d1419f85b5236e1c444c590ad09ba1acc92a924a837b033c03e8e1105021b9c37c852b0e222c4c43388130c621ebc37f924b0fbe03f408d88fd16061c3c0de920f039a2cf2388c6b9234242d40fe8661062603f42a446f98d721a4c585886116560cfc4c385cd0f5e1bfc92586f901fa046c47d8b01037a483c0e68b288dcf1b8437a8b110a561b9a37ac359067e1b5437f89948dcf282c58946e196160d9419f88fb0dfe261a140ce1100fa033c35c869303560a7c59a86b505021f7c50490a08b2b033c4c38187165d0a7e3508847030e28c20e0ca5514d60da447c407d8b2a1a4c35c80cf03821b543f987e100fa0a7c318c0cf102618c40c3905716950a7e2ca80cf00fa0a7c19f86b903821b548d081fd062603f48c380cf216a29e40c28187130d01f634986b9019e16540e086d50fe61f842e686f9023e1b8437386f511fa2d1458f8813141a2c0c0c3807d1696055c82b913f16791bd68d081fd24d91b9e35c86930b961b6c58490a516251b8608f87af24da29ec40946d5943e245a2acc8cb12490a7e5888b091626285c58541c18b2a033c35c8693022e156436a85cb03820cfc640920105d607f48d08b03131a1ebc50681f9072e0a7a36ac0cf0ab216541ac8a090dfe0cfc4ca4631a1da2cb22accb090ab22c4a2cac6b9019e1a4c2ca863114aa172c36d86d48c6318c41218a6d1c4e285c7b946318b2a033c35c8693213618c43f987e1067629c48b88fb28dab29b48528e268c630d8453f4595819e2c245898a6b0ab223e41b483cf236d15665888a171616426c58691610a4a18c2250c4a1208d0a4e3ef87e10f560a4a067c335019e301a273c5bf0cd6139a21fc4a103e624dc700864b24ee0ae40ce90f6855b148452f41ad8aee2f1a067c335019d04de03b80730559033e5fd8e11019e04dc0d58bcd0d464ac20d5c5670b2505ee29984c907ed04de19a80cf026e06b40bd80051a0a1ae4349831f0b961b6c5e6843f177500160e88565022e20bc0c781ab0a6a1fdc2bd800523ed10fe3b38bfa835b0cd40d6417b866a1b540bd8595026e1ae435186930e221b8485087f30b960cdc3e787210dea15640c383c924961b9c1758bfb0b6a46dc82984dd175a10fc5e245599026268c3b389a0835b0cc4554417b8e5e165409b80cf0d4605ec48486b482f71a8c3ef81ad0f56234495887ab11a21a4c4908d9302f62f820d6c5590af606b2397c6d50e231bfc39746e797922fdc3b38bb68dab1c142ca86a31b1e29bc318c3cf039516562ca8137019e14c41e38d05236e363a2cac137019e426c6828e1286af0e140034137866a04dc8fd85950c62033c09b831f0a5e247c51786b90d26182c1218711023e27341ab4631866a04dc067909b2319165619a85950c62033c09b91fb0a36047c3d78a53078e46dc40945958c62165409b83350daa241c29589048dab047c3d786d5101d18c609b852f0485165619a81370b2a1bfc318852b066e269a318c6ff019e426c19b89a28b2b033c84d8137048614ac7b941998bca054209bc6a30dc218c40678595026e2da20bdc78502f6202a09bc6a30d6a1f7c8df81fd033214cc09b46318d721a8c85a8595022e1a8c4b686b50fbe1eac4ea45958c621a8c1218d8f1ee6165453646318d461b84067909b0d461ad43ef87ab0fa5033e19a80ce8b33074453941378d26047c95b813687932d641e444c38a4e24ba0c0c99701fa1664373818086fb319455b852515710bce1e38996841716dc14140cf819e1ae4351820b05e60df45e988131786130c290818717ea25ec85a82eb249622f21e4c69d0c361ebc109924b03e2046c15786d901290df619b82f30416033c351869307920df431887d70fbe1ad429088471456) (ReplayFast.packedGroup 6 0x3e40fc908485330f4427340f581ea32d20fac50d16aa4ae41b7417997362d3c65982f102f100760aa81cd003a49ba04dc00f013607f418f84d303ea33220fcc3cf07a2304a04dd09305d6026c2699197001e3f1c18f865b02261fcc3908cc9113a32ea0bccb9b03f22962089c38d148503e62c185951829026e0078385023e49b4187820f042e1a3434082f909a63f1c14c81130c7210c404d80f902f214cc07588610d96486428c813120b645cc32b837282f3029c2c08f8b1eee3d940bc895686e7134c08f830f05f21a2c340868d24da085c107800f070a3f1c14c81130c7210c41b9853310c2232c90c828b19921464098917312c222b2218c6390ab61abc2188e0686e7029c07c85811f1613dc7bb429985320dca27bc4b50136401c7b2904102f2254a269c00f000911b645e857f1076115e469880087e709843b1436386d60d8c49343bfa0023f3c307900e871b31640fc8b8286df16cc2df875907a2198c58e836f17590c468028f0d080e3ff2185c69519790ba64068c89197d08de885854882ab07342ae8155005103d63118cb081e345fc27b40dda07a029e6558c990ae231fa04cd2c1054d003e8ae910f001d017e62683cd1845003e85e800e80931b1435f86c3000e4acc236400f801e1a1c36c400f91a2017c34e80f1009218644ce845707560e940d3837101322e7c06e8ce90f8a195c254800f0092017c30c899d06e233a404c86050092017c04c83a50c3235a407a83bf0daa07f418782eb014d037625880dd08c9029e32d836d014e236411b92cb199207248d04237988e07e45bf40a7814e33240e481f5a34232ea0e4c90d0622244a053cc95039102662ab805f00920e9430c8d6907560dc40d380f101ea0fc417492bd0daa0c4c187838d241e18d41648219212a47e464a8099014e1c4204ccc9512b6026433090b513d9029e05381f48133279c4e489dd23522782024c0f101ea017c1b8830b173e238c11b8313061e07f404c84650092483c0e688630c0e37dc67888850fa508de11b860709a601343b483f289a708dc30383710aae424c17b8099023649bc1f7863107e735cc148430b86e203c42ab83f307e20c2c189830f05f202648b386090afa23aa185c55701e20fcc07a85db009a1da4318830b009a134c1f8869d0e96182410e81ef0a0e0a422edc55707e220aa2beceb91031134e34e8257009a0c2c10784d30bb617b41374257a2f609c2078c05f0aae03c430c8d6907560e9412b86191be2417432b40f186e203c42ab857d0c0e184c3708051102621f2370c5570dc2204e1d584f904ad1b8607a837101e215f430386131bee1b8402f830f241e33c4395851b039a07f43e9480b936649a23e9cc951016279c4d991bf216a23041af89988dc30dc4078857d0fa61b82405c9e9138e276c4ef84271d351f4e3e9908c8dc3181c6b9872a8c271b54189457d86e203c411bc2371026424a11bc2f70dc107264d9857d216903c62ab805f046e18646b482e903920c3c849804d0fa203c401181210c66184a0e4c5570d561a2c1d5813d0392095c18987d122e617f2174c3ab074a17fc0d3826f059a0e3211bc5570d5608dc47c82e9061e013407881ef03d222e2174c2e9046f155c47d820f042e03c4187868b10161d8c11b89489017155c355880b12c103c634e830b01e123ee2ab86ab0626424c346813d10ba09a41d18237036a0e3247cc2e9212523ae287829080bf017c468c1330aad20ae849811b241d1e461ed887c857f4104618849d194d017e02f80f5057e1e44415886390260c4a415c4b507b6180458a826f059a0e8c0a582908f230afc1b880f500be12d42ab86ab0daa0c4c18787af042e1a2c1ed809b241e0fc46cd887d02ba2584248814510550afe3c8830f0d3a017c07a82be90570e8c07382d10f910afe340868d0c120afc4318cf0857f12d41ed82bf1056407a3c8c0f500be12d408d86090756052c3c8485d82821462409c20f0dc3180437342e98c1223aa12bc13d061e1a34340911082431aac6ec85fc81331b8490c405f8aae04cc07a83db07560e940eb85570b321d5c0d3838d05922c8404c82cd0562048407a8643071e04f40a2815d10261454835825700be0004174405f91a23b647918f291e423c4c770805f1db5095e42e825691a3234446c4813902623e420784111fc523e677f840b1df5204e4098f008f231cac3c88290869f0d3c91e48d191f2102c77b8efb052a3b5238ac71511a2100c2068ffa8e2b3fcc78384071fdd135646a871489a71354269802891f33bfc76b82951df10a461488885910a103c2058f26910b3c5c208901e88af186452384570cb204b432b482b9056127425189b89057276424f89b4834320ac09281a0885723741ed87370f1604944428b0f09e50e1e6af84b5004a10bc4a5842b070e38e2471c4870c610a468108291206523762b4856b07b5235e69e83aa8afb15f48df88d68faf408491e87d71e55234678483ff1e15232e3708079076a2dba433c5e104d11bd637a83aa90c735241d24861a44e10e242ec85d1dda103c7dc485d8822102c7734847a08230c462e8991194d210678a8db91e3920be02783e090273ec47f346f58ffe350a226c44d243d0efe84982f7077d155e1d581c90daa429c92442579dde3eec2068fbe814f094c12b80a683eb155c12f86f4801f)) (q (ReplayFast.packedGroup 6 0x3a92055c1171725025e63e8ca880bf011c007805f0222250c002856b0abe466445888a3112a229c223889680bf03d402f8097249604140fb8dd2812f003c023809701ea00147e38f590042044c1e383b3076e041c07c88dd024a13cc1eb80aa8227003c002838512e23f1c65d834918c103d602f800f008e17fc37f80051eb2044c07a83c7034203e632d8cbb198a35bc090908281eb017c0898619008e15ac01386ff001e025c145800501ea17fc1c2869d12e232ec0b88c6107a239443c98cd507763fbc38a80f90ba209947da41719ff23f4c1e8818c8227009c02386ff001e0a2c00280f502260f6c46e812501570c3c8c882eb02a632ec5d580ab0f520d4c090cb7314cd044e002838512e232ec0fc92111f9503e650e91b7197d03d600780051f8d017e04b800f008e017c07c817902e204841e38113042607d407a4213870a4042090c09701f2048410940f581ea32e2109c00f070a001422f41f59eb2084c1bd9084831b316413a8b8282e303e43004121801e011c02f850d02f203e44b8896907a2044e286869516aa3d6451d8d6f0db6044c34a85cb052e21ba089cf591442172a07cc09701f205c4023800f000a0e147e38107076625c463585392019041e3bc8c8081f3017c023800f012e00141c28fc701f2041c1d983f1100e25c46358539047632ec1df8ff507a2316207cc00f008e025c02f80051f8e0e1434e80f903420ed40038d891066116411d8ccb022631ac29c83bf200a128c651411380360094010812104c6480207cc5b900360084013897101f2366c1e284d9071903e62b5801b004a00842178387071a1c54132812080bf063407c83b303ea011c4b8800f020e009c04b81130dfe0e141458ff7202222b402f83d105e1044e00786ff0225063607c83b3008e25c40c641f5808e03e41d9897103ea1802109ca2110de188c50e41139eb2044a0fac3b3031b003c1c283f1096a31ac29c80051f8e211c80240f9808e003c1c280f9000e063434e81f4831b03e4023818d190107d646e83db024a1ebc30f418d8d1a1a5a07cc047076a0f0c04b800f000a3f1c1c284b501f2109c7ff900907fe3fe2089ca3b16e607d207cc971022603e42fb411392e203e44b0920081f31a0435590930a7210aa04bc00f070a011c07c8107000e025c2b5894302220ecc4b88ba5001e00141de83850319025e023809700d2044204bc04701f2041c1d989710426009c9518105001e00147e3802725460ef41d9801b070a48147f88fcb02260fc46a68795012e3fcc7b08fdd08820a5451e4213808e03e41d98971077a041c0078385000a063631b8fc707e2044e0c6838c820f01e41dd811081f3003c1c2804701f2044c0038ba5020d06be2e582e51a521b6c26f417984262622083c00f070a044c003804701f215ac0b9824b1a72362400281070c6e3f1c0bc846108b2332c640811724021a34340868b05f2481c830849722d6099c65584a31f9a3f847b18f0b052a01fa0bcc0471902045c346868b22c60f140884113808e01e40888027254603e40d78105001e00141da8971070a1a747e38c8124021a1c175865b022605e41f9834987a23fda0d7c047001e01e40888005085e0094248863d059e0d2400783851f8e06bc6c443498ad6115408b9206835f1a1c24a82a104ce424a0c6c55f20c213c424b81ae81f3003c023818d01f200147e38385001e1bfc0029201000e1a741f9834912e248147fb43f38c9a0fcc46e86cc81f3011c90080f9085712d421582f68793465c8428cba81f3146c02392010dfe32041a480f886e700fc7d040f981f218da1a4c3db213633042a840f9801e25c407c418d808e480408b807902220ed4248818d05ee12dc3ab806502a1063628d800f008e48040fe8c81022e1bfc03c8111076a25c400d8491070a1a741b983490792051c38a8b8d0eae06321f9c65104ce1c521e4c50d1f8e25a41e8880a8693124403c85ff0c6a0d2421b8f51171a431c327855f23010dce28d84b501f218040a3879081f312d40fe83850692099c38a850d1f8e25a41e892690cba03e21a4c3f30f2103e60fe83850bc2099c38a86f90a1a0c5c50480f885ef0574133809a85e3317c7398c5a85330d9446d409b8f32026c80f84052031026e2058401205501f60a68268808f026c03e924b0d0e2d34023415990ce09c2023c07d01360f2403e809b0f5e03f4109926d001e0e141ed8299000a48140238601084e18dc8124047a4961a04343868d0f5e084c34e82f102b2011c04c41598d9602cc0608e1502b2053447042f1855e011e40f804704ae1c5203ec09b0f5e084c03e8105234e0b7203ec09b24961a1c03e800f1a72338c30e834919f20bdc00e821324da1ebc07e8385053200141c682f105ee084c1b9845308bf18042f744538c3a0d24345868d04260fc450883c508a61c321c6c53918d61604053900a86e7187495182a885e3117c15742998a1a3f1c4b482f107a213a43c486fd0db61f9c35a865f0b7d01f604d821324da492c3d7800f070a338c002807d1f8e0f6c25a92051fe6211c820814b0e063e420bcc0051f8e05e204dc00f000a026c699865b1f8e05e4699865b1eb20c7c3f987870e4200147e3829903fa0c4e8d08cc88533196c189909301fa0bac14c811286df1a543f991a1210a1c841e88a4085e33f1c296896881f3) (q (ReplayFast.packedGroup 6 0xf441de46978d2e0cec5d6855f175d1a5e555855f1559134e04a84d30d272eec19d8ab48aa331ac2c14521953a033c54c44d3893e1484099855106762bd42698ace8cc347fc6014551812a127c09984d317b91486290849f012a1f2c2a8896e8cbb2b043b2865c8a43127c04a801d02660f0c2c14117803a045c2698bbc822f1a4c32e85211532246c08b8bd48c531f2c24fc095093e264a269c5270b050cd619a83311a310cd654c833514e1127e04a8125803a10a204ac4d30f960254688812513c202562698095093e1f2c19e866109a61f2c24f833d11e9127e2698095024a17543e58980812b134c3e58697067a2ad435590bd024a134c3e58697067a02547078adf0d26182425a849f171e09647d2409589a602543144697824a26f434b86ab8a5e160a34bd0bd024a277204ad2750c560eac1d281d706fe396c04a458b8d7a162a345c9dd067a2b8a314c125217a134c31487cb15c614bc3ba8d2489a7049426986068c530cf4314852f13b919a6534835f11bd049685e8125128a00745758369193a0cc45a88b9d0d7a033c0998c72824b049485e86970d1619a234bc01d0d1f198c1b4852f12811a2e85e81250a5e0f3c8db8ca48cd314bc61046638a5e2b8a0dcc1b9224d04960928915024a007447a866186be2a4a092d0bd024a160c33086bd16f919866108331019e2c940998c1a824b00742c18ab4822f16cc08b8103024919761ea83bc8b070f3c14986b50cba160a32dcd25040e15f2327cae31582285c55a464d9cd223d4549874d0fbd18a63148d24842742d46928665060e084a2afc3d10abd145e26385168c5f17fc94f4623a24625da30fc66921090496333812488ff11fc8528aae8c0f181c8ac4613904e0cf442c4607867a0cdc53f45ef8ab629920fdc5bb03f517b626689ca8b93258430442e985d21df22cbc6bb0b910b1616285968a2f0d7c28b45e58d7e27022edc7190ff10a0e35082828bab0da41ad88ba8b87329450b8c5a8b5b0f1c20f458b867a267a2c4c951248a2e9a2bfc9c3131d15f652b8a3f142e29122afc52d212d155e2f288770c5a16b22a8c52d079a0ef2163c0b519b20b1a2a5cecb157515267aa8d5a8a3b26ac19e8aa08a27384c283d0b509ef1ae476f8e0e8793410c19d83c889e713cc19f87ee89e7210c19e881a89d319b44cb44e7899214cc41043bd8d260ef43ef86b50cba44d21dec78507790a06350869f14260a02178c52d05e1138e054833f0fd1025e23a809689bf3e041838faa88a7132c2ad845288ab14bc22a41238996156c1eb868e802f15a400b8123240d13662b4915489231a8419e89ce88c3232449e83690eed07ee17d81fa88bf16248ce92d486e705341b94459a4ce09a222ac52718d9114e4fc80f0888f1f7c3f287530dba111c92d8b8b17462df481f8b98888f2bc45678ab5207e2b8a220c13318d510de1b4835b11ed10ae21b833d066210aa21bc975066e1b5a215c52f13150fce2d483a3036a162a1f8c6bd133d0f9657b8369227a2bda1ebc7fb01e10f2629791c6818f1cb406343c39eba0cec3b243bf82a2069409d43bd89c642821ddc4ad0b550ede00e838d939214844e743878a5a36d21bdc01d13250d661998c0c8693065c6d14237846e1f5213fc4d904fd0ba600e869d0efd0b562998a52846f0b5460482d5046d0b5e29c86071fd50a66368880c84772ee4602841d17c9004e1d880130c7d01fe795807f1ecd08de16b8a38842f186c05982c91b960aac22e8656841f1eec32c41f98d761af450c41b1a09236aa023cbcb06ca24ca00ec04702660074007869d008e0bd435682391dfa04bc0d880d3071232dc06082d1058d062614c892706be2dc20c3c0b3097900761bd801c812715ac26c842f114241848788189233a20d200ec04702660d24174800f008e274418f8187232e0d6411d80fd03f2083c10b865b012631ac3f990ad0f0e1e3400e8387046e0eda049c619012508de11b838c85d307e40fe8187084e18dc007804713a20c7c3008ecd232e1fcc39082e919750ede4998939190a24fa1c6cc3f1886150c624438797062e246428b9686b30d641bdd0b1008d0d660c3804713a20d248cb800f063e07e40fe835886c730cc2468cc486b3196c2e583c90db6152c6448cba86a71a543bd4349823e08ea194cc7518aa147464f42f98b8633b42d98cbe85d729848db8a5885330d941ac891284eb16cc0924187830e274402341a18d6a1f7c3d585c5237e32246134107802a09d2049c5630126068408340938342024a14bc13f04d90a2e0d8801084eb00841f09240830f011c56b8187008e04cc474423ba14e011a109c6bd0cce2df40928b84830f011c56b818683f31f2c0234187808e42c40c341f78b6617520c3c00f030e003c18f80470266261435a87df0d261eac85086650d7a1ae462785c1170207f451689ac83eb0f9407741a19a9a1ed20bcc36302f228e20c6cb9f0c5e48842898c9082f30d8c14c41718ac2300c677876e824b0f547a6884e822f0f5474f4113892e162a088c4f314a219fc8e74107895a41d4547875e820b00b415940f988960f92055cf9307423f7a02fc06304d1011e023805f0e3e02aa07ac7eb210e4692055c0ab0c6e003c00283851f8e117a055c0ab008e0ca402f40ab808e3204355805f008e1a340558565247e1fdc2bd81110776) (ReplayFast.packedGroup 6 0x242c3e581fd214e047c07e90b100b632541b5855f0f121b9436d86a1101a31ea1b5cf5d186a203c2da880d06161ec41b286fd06d6130a351cbc7067e27121dbcf5d067e0eda1aac04d217a016c7c2404d8266198c3ff8355214e043408f82f52126084402680fd0d3a016c35186ad1bb2003c40b84e389c61ade3508bdd067e273a271c4e30d6a1f7c3c2855f96d62f3419f89c886ab04cc02d86630ffe186c35b83550d46157c1d583a507020dfc0eb8d3123ba030a2afd2150abe25ba1aac05b0cc60d541d2910f012a43d434746b780b6198c35b8f850dc31a141d546b78d6e02548878f848d6f186c7c283ab074a075c87a910f1b951a8e02d86048d1f0eac0eb8b208cc7016c30444918c9a124485a421f803e005410f43e98d5a0cac2fe812f0e610d562ed81c7142e25ba0d0d2c9221e186c06dcb370e05016e099805b034215ac30e809106aa07546a081cf038a0abc06d8c8f022a0644106812b012748c4049802886ab068402d8663003a0f0c13381d1191e03f437c87df0f561d044c4801d03fa203457b833b07d1099e3318267012210f4125828f0a720d544198d59018e346a133c2671311198e08c91990c721b844c441a180b6443c02d801d0342162629f83c30df21f7c3c287ab003a1a5c85286a2834306842b2c01d07921be43ef869714ee3b122a8c3d1079e2eb2164c3cf0d2d06860d0801d079208e402d81190ad2466416484b384d20e1e08c81471509034e34380d322a50b2600e81fd041a085420f83c70b8a1b6c3f286f88343016c300861b0d1e0e1c2c4861b0aa2159429781d1003a1ffc0d081fd04d20aa41958147059212cc2d745518d0e19e474541a187860a040d043878d1e00741e182810d2a1ad43ef869714be15441c386628d1f016c300861b01f611642c4c263046a08c414682a888b300741e481190502423c8df81cb03fa0f1c20ac269028e191a0adc8f10b1246fa02dc15b217a1a3c35b805b082a08e48a2441598d61c4202dc15b0d1e1c3435b86ad047204ac85e86290c3a159c44585d9192a007438882690552116402d827307f6051c09f843b078e1a5438a86210bfa0f9c20a81cb236e16263508de4882b331c2c48ca50ed6128c20a47158d2a1efc4788cc710b63292388c01d06a307f41a8470da17a115235bc61d070242f400e8601130a0e943ff83ab06fe34c432b86210d0a31ac35a87df0fca1e143e18af718f6316c354cc8b12a11a1651b8685028a04f43ce468f82b642f400e809503fa1a3c1a8cd250d5223c41a886b712751a3e04a81fd18d21a3c8d047038c360e94964922b1b95056e00e815b0a0f0f0c37c87df0d2a1c0c71a85068e0721cc47346ff8cd2428237cd0891cd118f600e83c3012a07f434b863d1076239a351caf717ae0cec7328bc681b701dc00a802100e601e406d88148cc31a5c31e8a5f11cd18f61e18d2482b700740ad86ad0bfe08e428984f70a6e17b417d80b7017202ec31e838907ea00442fe42fb8a6e17b42b382390d5a33f417d8627a466030606082d11cbd0bee11c915323fe0bec6ab44f78792384c27b86268bb31afc2ec46278c9a1a5485990888bb31a6c26581cd0c4e19b456845138472007428985610a6e176405b80b90e6e0e2433045d9812a085410681fd003a10ce8248433078e384c0fa86a28a27384c109c09503fa0f24692415b8c02186c1098513095a1d4429b90d90bb2354c0ad813d10c9023e5d0814d132d014e047811d07b2014a289c01d07920a0428943e987d22db2370c12b0e45084e00e809503fa384c109833b23422bda109c09503fa47c469241bd930a1ad43ef87ab04260c0c64481bc8aef1b8419d8adf159615dc55e46e197de2f242bb8bd88db31f7c3d586d917891b7655d86d9845e322236bd0b51a4a0c1c4d642ad803a0a0405486b50fbe0cec54a8bcd055a2eea353c3030fe51a4e181865c86bf1ad43ef87ab19123484477835f151919763c287ab19121704690866b06d20c14272893086fb32244918d24822f007470986930cba0cec08b40a981520cec1be46a3a10a19a635d8f6e8cc72a0c54b438786c20e1c5b0465b8e561f5c3b6879e8b87073c2b580910322170c1d441d38fe6074c185457d8afa193c1b3865a8c0f443c0c145c391aa21a2297c67b128d045608a91ba886f1fa419e837c878b24d474643c1804e3e0a1c3c6bd0d4d0cc62e18c2e837b0e1c6154183830600120dcce5720ad060e0078183066206e485e86628373060c19886a31526497447a4183a17a060c2978b4883070f040dc90bd030629fc5a48b070d7a37ec06790b50db62cec32f81bd0b7d0f060dc8a7f12022c1c59986bd020607020fcc695214234843aa820703f10dee1e083c4837310dc3344183830606e41bd449f97e60d944a043879942285c62b436b87a20e1a0f9c92b248a2de20dcc00f030707cc0dc818283e72ad40dcce11093e06e41988369217a1aac5a441b98c0e1b5c85e824b012a07f470d885710aa2b8c23086d915f6198c1b586b50fca1f9c371870903e61d1449b9277057206e236cc62915e216cc88f46d7a17a02540fe86631a491b463c592708c5317fc37a449fa1b623d204ac0950c52007424f833f13c118a624f91d30129134e54f836111d9025604a8bfb093f127c3e584d2855b1a8415644d3812a384c31484d28d8b))))) (q (q (q (ReplayFast.packedGroup 6 0x44007804c80ff1afc13f404d8022429c08f80fd003a04cc026863b09c50136008801d0f9607f485890a7023e0cc48d08907093e231c50b833f1775004600890bd0022443c099808b00fe0044026809b086e03d404a85391f4e18742e3838f051e0abc1548feb2182096479582e1136e3f0c15b823d2456403207ac07f013610dc1a8409b811601fc008804d0136025430e8137011e0abc15490c104fa03d434d86ad06fe0fec96091a72399023e2f6808e81eb05141d1408f8ace1ab4047409b83fa026c28d8d250a3607f40ad409b80220e0403f804d08a632542c084552072124407a889e811704cc04581bd01360134045807f00221bd41c780950c3a31ac29c8fa7051e0b5c15782a92182270c7958fc3056a26da045c09b03fa06e4635808a837b01fc04d8437131206f432741b9a21e0042045c1b90115026e0998011221e0a3c0268011071e026c03f80950c3a0abc86082a913861bd42bf898508aa1ad43ef87ab038a004404a804d0dea187415790c1055215fc0fb8303130107de248858b0c9907167d18ee31f363224170409b80fe0f040088381013607140e78569121e35f41ef91ef2241026e03f8455130a07f40dc835f0136349207ac33d0ba9026e19e8369118501fe008804d00fe4a7c0fe8133221e11540ad8d2480ff04cc03f408b9a4a2534578407f809a004404586f504960e3c1478695062a261463585390d6a3fac75f87e50fc21bb403f809b04d63e9c1128cc303ee0ae417187390e361a9c1a0409b80fe0134008808b0dea07f44c28c6b0d6a1f7c3d58c89198501fe026801101361874045898518d61ad43f286ed0fbe1f8429c8ebf1d823af403f81fd04d60abc4c4822501ea07dc310875d0d6503d634a87f30d262bc203fc04d0022026c4c2808b18d61ad43ef87ab0a720e04125828f0b8a0f1c07a81731a8202444038d8106fe01fc032912881eb1ad43ef865d06bd026e0458c6b0a721bd425a83db20420c8c3598cf50135022e37a8133011618742b3888b130a06b4686851b0d6a1f7c3d5861d01ea09ac0f9d1a7055103d60d68d0d0d3607f410a85c10b8a41242d883c71b7a052c0a6922f021e19b41d1827d064a0c7407a837a811704cc4c281ad03e6073c26c8d41023215a43ed818f01160db420f8153150a0f1c28d84470d6907ce099809503fa261434a84550d6a1f7c3d58c89119e07ca107c6fd21fd05fe2b186ad0a6e17b4047ccfd229e08f4686401180223e12010c6b50fce1c243f286e30fbe1c742ed8579093a31dc1e788cf060611240bf839f00d62a9441f843e802304cc026808f0472083c30d86550c6a08cc01080b7002248ea119c08f041e186c026823904d607f413782330caa18d432c84ab00ca0a2e09780c284670f2437c87df0f562034847420f8266023c11c812b009a083c11981d1111e14fc14581151bb2463c1c98769100d0a2e10785890467083c0478507046608e402685370bda0bec145923a80230e2400842338a2618f2107c08f0256013427b83c9041e18742b58091111608cc29c88871d8220ca119c56b0d5a06fc890899b0bd608ca107c4f7011e01342b286ad047204ac0df9199023215a4097912101a61e2c107838704d9083e34d8723150e1d82057c095015e30da047c133011e3e12057c20f21b1023e04780af009a1c4c16481d101f634bc1ed8dc11cfa391c1d085508593023c02680af0e260a0404a81fd05920f0c33042c9811e01340578713012a0854106861b0cb212ac32a8641017230ec117c13f036102be04780af0a7e0b24117836a8593023c057853f07860a0416486f90fbe1eac6b7835514be152a057c281011e013405792150a4e1ad43ef8785086611641f5847f12de0f444b3447f8a6e17b427f44598a3a0cec19f897888670254156c1fd098502be140808f009a0a3c12580af087a18742b182ad00e601e4083924108d214dc1e3849b07fa149c7b386b5018e36121fec84911010ab60578281055a0f0c37c87df0f560ff41e88ec487fb35bc491857486d70a049358ec4855b0ab417bc21500a50ab6026808f0a6e17b44df81ad846208341354117827e10ea057c08f012a083410a81170a6e06b401080af01761cdc1fe84b905ed06b604a81fd011e14dc2b08432811f04cc047807709e606b48cc8869055906b60d687ff011d06b6140804d08fe023c14083c90d6a1f7c3d580a90c3a159c445408f811e3e12054c36b0129023e140808f015211642af861b0aee02444c481fd0df246fc5eb8af7067606b45f64577811e02a4026853907b60b24810455f88b2023c05482810d6a1f7c3f287ab0dc60ab430e80910aee157c53183c71b02262424d81fd0c963494644839d237e2ff22afc7df0f561b6419d86dc855b0ab43274459811e02a402686950df211643ef447f81521ad43ef869508b3384c85085391d7d023e140808f023215a423f81e507921ad43ef87ab211e116444c82310b5911fe08c828107921ad43ef87e50fba1eac3de86ed0dc6423c35c85b5101a22640fe83c70c2e1a541e383cf0b7a4aac260857306022bdc23f8ab089871ad43ef87ab1912233c1aa408f809a1a541e486f90fbe1eac709908f101a22640fe83c704e2023c37f437d8cd24932029c06300a50dae0fe837c86ab2ed4557405ba13a195a026c13306aa003c331804d06aa) (ReplayFast.packedGroup 6 0x149c1fe4021803a00340ad80ff107a14ac00e80ff0022044401080228223003400e815b01fe20f450b8845022215ac35086b50fbe1e1445f80fd22c503fe006815b1012466407f87df026e1494088415b9112213209bc6b50d42044609983fc81ff00447c3837c81f31a5464140ef840e452c8e080ae8143452c57b400d801a003c00690bd014103060ed85a92256122409981db07e5028e0b18537174203e4077409b88c2349404d8ac110ae2154503834111ea2a4c1de820903fe1d2435e83cb0aaa03fc0e0409b9a4a026c0518307030a2912051c09b0dae2912050c0a102661152050c0a1002204cc23080a308c2026c52b8a4b019e1af451240af8d2a074a051cae3159e2a4c35e80ce8143443c006409b86ce4a2a04ac6ad047217fc6c1407d803a0dd2011c0112412008a010d20906763e1c0104023a14634944b580218d8a2b02006c133001a008404d90b100463d7400e80110d6a1f7c03e89b08047003400e802100460cfc1c640238022003400e90b1067e22d404d802280fb01f41018d2510e6115a03ec8731451008e1f890b480432b5c006c00d07861be474b8ec480331ad43ef87ab039635ec57b400d802201f410d8021001a186405080950a6e343461b80af0032008c87586050bb2137204ac07d242a1a8429386b50fbe1eac05080210022071c04a845907d6140c05181e10676442464440a38ace132c22c81c70fce1c243ef870f0f56028c64483c7116e060443f409580fa4854350801101423e1c01086950182025435a40c18256176203ec00d01420084008807d011f18642b3869b0a6e12b42f68c3721b206a40ec875f091e334c0f8407d811e0a041e486b50fbe00440508f870d2a028c1e386ff0792023c14080a10042030403e81fd237e423a060c231039a13a203ecba100fa265a051cf870525023e006801101423e1c01086950bfe04ac04785d90a361be404ac6ff0fbd003600692150d42028401080110c12149c04a817f08fe0fac22c40958d6a1f943718f87038e056c43f8d24801b092c010800d0a6e343411882fb0c0209ac0fe81eb012a47c42f683f90c020a040088567062a1ad47e18fd90fbe154c3d591010b8a1ba41e381170cb50256010853703fa17b41fc8601002202847c38d2501460f1c04a40a38ace045c1a74095802217143d587cf06762bdc8f9852715921f344fb400d8792003414086b50fbe1eac300824b002202847c38695012a04dc37f86bf002202847c3869b00420c540dc811d053e0634060820715422a740518a98818328cc5158a2f01470fac74a80ce812b0f2414086b50fca1b8c37687df0f5600447c38695018204440fe86ff0c0202542d98d6f07d60f1c2eb8ba1132e08940a6826c801b0f2400880a11f0e008409585d90146003494586690a4100365158a2f001a1aec06740a3879200447c386950cd2172c85a86e30d420302050c0210022028407d83c90146485435081bf10fe46fc22241bf81f60f2490a833f12ba349435086b50fce1c243ef879701f6071c30c8119037e0f1c890899709822a2c4af41bf92ba15d2051c021014203ec1e4811900220c5412581bd05021ad43ef87ab014604dc0dcc3c905021ad43f286ed0fbe1eac0dc8aa115320d042d983eb05061d1c2eb82c32202093a0dcc207146616cc6b782f30371028e07d83c905021ad43f387090fba1d0c3ef81bf067603ec1e48119078e44844cb84c10f2e18640fb81c50d761514051857113ed071656281c515b907de5618ad3038b227c85441bf8d6a1f7c3d58d6f143615d20dec1190c7217fc0df923b025616ec4cd40a181423e120adc33b067e25f48af8958814303ec1e4801102b60a0435a87df0f56028409bcd251912286a088cc89012902860ad801101f6046408880a1078e16f44cb81b9153a2a6454d8137154906e634a8207060228cc5158a2f0b2e0032088c15b05021ad43ee87430fca1b8c07d8119067602841e39121132e1304088415b8022008407d86ad009a07f464b815b0676455c692415b9a4a27ec501917522ee04de25184be82230044060889f21520252060cb95067608fc82389f68143008400881fd009a0a0435a87df0fca1eac3718d6f012a28cc1038aa0812b0cec56e89ff22be2bb2026c1190c7200fc1ec812b01420bf48a9812f13a607ea010c0110042013485883b7012a07f42368d24809b008400883c30d2e428c2c140218022008429b8561009a007457a811f238610ea026c0210022013404a80a98436158429b86d1180610ec5d084cd0cda07a48ff812f027a04fc8ed8c03099a1a2433f8955011703041c4404d8ac2074408c8d7f0a8d008656b80210792013414082ad009a0a041e48011012a046435a808b0fbe286c3d58c890eb20c0c4f9404d879200440548011012a03d490a85db009a0f3c19c8a0081eb15a408c85ff047209b41b9811081171ad43ef829305e607e2026c1c70d56176a01fc23902321052010c011009a0f2404580f5007e071c90a86a1004100fe11c82690ad2046401f8143032903d600883c9015307f48518d2481173e1c109404d80220a0430083c90d6a1f7c3d580a9098607f40268021038d01362b4811904e2018c1b988a512510046008800f00221f2c099809b003a01340fe808a8137007435b408b876e46fc93586a2809b01346998010809b)) (q (ReplayFast.packedGroup 6 0x6201dc011002a014c00680bb021e047435681331bb204bc091803a807f0074230803e80eb007403a8268807712d415f8086802b00340298011002a00ec3708567070200a4042837f046a0232042c6191a624834042408da3fe0e8c0a2879c810b186469880c30bea1d7a01dc03b0c360e9434792c9166e48aa01dc029003a11841c0808d02661b2c01184cb132e25cc00b9283232a0b02014c01d047218bc2ff8133025609bc03182211bb2009c91d401580a600341258315071e0d143a391010e9218340088015016e18e417b80290c0206b404240298ace03ac17b8639051e092c18a85c7047204ac2ec87230052160405381df04563dd401d8f98816f0e041258315096a0afc05d85c7047204cc0958169016e03362c080a71f823fa415a822c816f132c21885ee802b0034029824b062a0e3c1a287491cf6004400e80cd087a159c31c80eb232e00543008637084e0fe481780b70a76265c31f83c710d60f9400f40158ace03ac09581c90bb2029c8cb8567003a299c00a8afc819b014c008800d057e12d405d8087025604bc2ad89cd02d2005a05cc7c11755023600e8461070204cc22f89730045021e1258315071e0d143a391010b8e08e409980a70b023f0495385530456401c7eb81df0509014e0468053010e04cc087811d0022003406680a7232e1a5405c40cd82aa083406640d38cda08c414b40cd84620b7205dc637096a180421382bf206d021e00880530266003434a801d1d52465c2e586db017633248528086817705040fa40879832307c4968b7b183a15c428b4085825600a2029c08d00a602140998011003a00347548695232e021c4cb80a7017332ac4ab8c7f181a148c66d4087a32e1a541e3809a80471a540118c930d2a42b43c6848d010d021630d82390bfe04ac13587730e46019431c920a80a7023400680850ace18e40758053017101ce1068072817318dc30084271da228da05bc58101b9028634a90851d3e0c1c57740538d3604ac391805300ee376490d812f01a5021600880850266007400684b50d2a3aa430080a1078e265c2c08c93014e008c81a8f7f0b664104185830715f1028634a919701373a7c662408581360034008801d1d5204cc34a80a100ee324c856878d010902860998011001a007475486950136324c2e586db014e160409584b5078e05bc57e85c5060e3dec7b8904108e9026e0068011003a3aa44cb83c7236e332204bc1fd234202bc57b407583fa01d2046c00d003a33248668a66807f324c03a81fd007e299a043cc19183e2dec4968543183900668db801905d501d634a85cb0db632240578aee8043007c01086950b961b6c00f8c8900ea0f3c51e40238046327a042c4390a36324c04b895719561ccc6064077899a021a00fc695003e3a7c52e4075840e16f44498ab2802b081c34a87f30e5203ac077830b0a36197c3358014802f132c0784011a21e004400b804d823215a434d80910326187487386cc802f004400b820d042a04640fe909b009a15a420f83c7001a0be43d886fb078e32ac6628c7f207e30ca026c1190ad20854106841f07be17c41dc904912524a0c84d869b0d5a08e42fe812f01a60a949038195010a152200bc0112136003400b8581014e013403a861b0552046454291a71f2901d630084270c6e40f200bc0110232426c00e800d15aa059c0268075002e023403b8afc811b186c0f940778c6e109c26f4075932e1e2c94185690c02186c0f282a90a92427c146404d847212ca008d10f0021008e6468c2918ea12741904017828e09b2008c011001a299a008c00d0022008c0268075099e007485181190ad201dc3238017046247fc0a29231031d021e34686890cfe08e4313915280ef325454440179c16005c8244075992a007485181fd023226a46de404d80ea0134039904880eb046403183d90119013684d804d037a324c00e907f023236f41e3801e809b426c00e804d007d01ce11880cd025e274c8ff403f8b02029c3008fa9040e2bf2011c1190022426c00e800d132e0f1c0909197004606f400f40238232003400891970242265c1e3884b023205cc26d824b001a0c5402686010c6e109c7d58f81040e082408483430cde1c1a00fc69522963a7c5774019a32e0282008c00d0032004453340198232426c00e81fd20fe00640538c931a420c2c842878f0cbe19ac1e386470a36005200cc1190da2265a00ac50518fd004608c8569003a003434a80110a3610ec56a83c7002a41fc6498018802b046456a800d2136160400e907f014e324c92680150f9e2be45708aa709422aca008c01d001a004400f8c9315fa1a5400e907f0b961b6c8a58207191203d4010c3cf1851007e00e907f02321a544cb83c7232e006674f914b01ea2bba008d09b003a00442c0907f014e324c92687a1002a2be45708e01156500568a58207078e3ea401f86008023046434a8997078e41fc8cb914b15f22a9c16c9041171d0036008800d0032005400f821d0f96184a00cc021217a0062010c021189600840068011003a00641c7824b062a026c00e8075017602e405b81cf010e15f2010c00d002204cc4048875003a20a445480cf11350066008800d002a007c00e82210042008c41e852d107a20b400a801f044201cc03b88230a6a0ff435083d10031008e09980730a6e007441680771046) (q (ReplayFast.packedGroup 6 0x32ec64e845518e61a8403f4023801a32e464e8c731962008c65a4019801a016c7b58133001a016c02380191b3227f462791d1216900662b08537003101fe35a87df0f2e31cc4a28b9d0a86321a03ec5b70885011e023800d1939016e0068cba808f00345758133001a31cc52d83671976313c0674011928a0044575401f8d1a0f5a008c10318a1003600f8133011e011c008800d001e42c4853811f021a046c5df802700fe324c3e581fd0312468462c880f0b290046023808f0022026c68e800f05ea01f40cf812f03de1ab4045832a808f023c85880950022003404b809b03fa028485380fd023e02644858c6300b6465c902836f016e46cc023405b8c36084417a8563169a12b4297805b065602ec16887ec813300340478011012e026c853811f216218dc213860303fa02a405182611e5a097c04c40a38c6e109c7e282530131028604d81fd012e023c85880950d3a004400681790142047c8cb80a3018202cc80e80cd232e0dbc0f884ad0776186435f88708183465c0bc80c10c82125c24585ab019b158c1b740c18146465c06087ed03e103060bc836e81770bd491a40b798b232fc13a8c2c8153465c05489e51c5a271a051c603046e026204ac133011e028c3e58211043207f48538097001a0254858810d023e01fc6648c6301fa468440680470f621bf463584e4812b023c3e590a701fa025c00690b1023e07f48cb8094815326bc1b288c48147026c0fe8097001a023c85881792342003466440958312025204cc63701310286853808e81371f2c0474099884e3fb204bc00f011d025634a830b0fe619ac2d9878718aa0ca4272408f80223e140068afd221e004400680b913da0814189408d929e040c62c40858206271a03bc205234101d604480e680bf1e741ef84388023004400fc00d1165004600f90bd001a00740428010807716cc03b4011801a00440998c61232e1dc42ca401f803e00ec006801d221e02e2029c053140a0d74548405386ce0d6c511403b826600ea01fc1cf022900ee0068011232e31ac2ca8c6080430f4402f4015896a0f6c29c8014803f04cc006801d0022014c010803b003e02343c4856f007d014e03a800d19560034008802118c202340298cc4811b17fc3b9812b00c6019404a86330c6a0a2a043c56b0122099c014902c80a700740298afc80770f4401d408595fa0d846064077840e0c2a011c02301ad00860108075802200341e88c6080e71c8c135405f8d2a01cc3f987870b961b6c2df866b21fd00a61c985eb08d50086008801d001a017c014803b004201d200fc075007601dc00f8d67159901de1828361190a2f6a03acae106c22fc2010c01d20fe0a3c125807506c221440104075911a008202fc011001a017c65580110d2a01cc2e586db08821562039c6650cce121487f405fa36e3162029c52900a635bc333820f0f61014e34a82e5060e06ba01fcbff06c22bba01dcbcb06c22afa014cc0906c22be2011c6c1122100862518d6110f23a6c294876b0f421f3c93b84170b36192c02a80d1073e0674814401f95c2385c55f4015a40a31ac15f901a802300442b08537002a00660ea80a3018100560088537002a03ec00c8d0d186e08c4047820d00e609a40a48daa8033004400a801d001a03ec754801f003208e48cb8362803300640d6826f00c608ba00cc021027e36ac2678018804317fc07d9197003a3aa4134820d042a00fc0d8401f801a004400a80210472007a010c1330042008c29b8561099604bc09e91da8047008409f85371806007436882688043007407d8ea90a6e15846d588650876133464986d107be018c13685ff004100560088015004614dc2f68d0d0266083417d860100e6034c6d54023801a004400a80230a6e007434a853f026618047548029023a00ec8248c03078e014c649809a80a714dc0fa403b804e083406940298a6e158400e8dab10ca10ec2668c93078e479c1ef80a11ef2018c7be84091db9008e29b85610d3600743568133047233f429f8ea903ea465c03b8c0302e20f1c2ab85fd07d21a1c84281fd054e0b2c04c40198a6e15846d5843b099a1c8c02f83de802b00440068015004614dc6868231003a1584300826f022e0f1c83f8018804704cc17d4015801a004400a801f81f6007483f853703ea324c0104015802a04fc00e8239026602a413440158a6e204407d80151a1a0bec300823104d607ac533826f22de18dc2138f691fb60a547f6401590ca324c29b856108760f1c00e907f003e36ac26685370ac210ec11c801d07be1b4402f4011801a004402980150076008c30d83ab04f64b240a48133014e16041bb8a3701b5008e1c080290046159c042837f211900fe07e8074804700a400e846107022ec40998023002f156c00b403b802a014c006824b062a0e3c1a286250dde1d1c8808011007600fc0438637084e18040d68d0d029a13b40a58f2d204a3e5c0198dc8810f03f409f9197003a02e4046403f81760e04087811d04960c542e386ad047204cc6ec8123096a0afc066403b802a0034125831500a60e3c1a2874722021d2473d80110076021c31b8427026610f408e80fd0d36092c18a8601007e3b4429d829f031a40bc31f9031085e19b40ef82311f8a089c15a8fec810f07248cb856701fa021c046814d022d023611c801d012e09a2043c01d078e) (ReplayFast.packedGroup 6 0x1b2433a86710d361b1c34e83db1d2210f4083845b02da0aac67382731a46098c2e48cfb0c42235c16580b31802414474d829901b610948ea807b0691037634d83db0d3a0214088816d051e0144961801f0cea19c421e845b018e35142048d5d1ab2098c30085c901ee34fc2e38d3707420372088c0511b2103d634d83b508960f8a05dc0510d361b1c34e821b078220c41f1845b022101ce03980858d3a086c10f86750ce2003400f8f85012e1f4446b89df0c1202142fc80f480e71a6c34e807307560e940d380e5017600341b8817104c607a4166824921d2121c0614171817619d4338826f02de121c2e4416fa17a18c205dc3c70d921b1c24580bb02d2490446b41698d361a7403940bb817642f425d40bb8d361a74600905107aa02ea0b3c45b018e353a0b2c40f1cf9058e6ae876d01a504ce574813280af015c6f141619f8e399a0adc69d01b5055634e80f0829b1a745074137812e015a099c40d1cf904267488108815702ac1cb83991f1d04be860862a825714a42ca40a38cea4622036c06d01450496036879a815b01b4056412380da0aea090c06d21b904760369126823727b400fc11b001e007a033d1c305a9007e00f833706b1007e1258067023a092c00f411d801e025a00fc01f00e2019a08dc24b012e046c1978afc8237092c04b8066822f073c4874103a182040a089c11713ae00345a18113065e2b62089c11713ae003c08941179932007456c800d2299044e1998be6817f1a2426887668163143c1c9408584de33c44f6800f04de33c437a90bd001a0eac0db842b0d161a7c4f586b50fce1c24251859a80f302144bf407398020f44828406f801e0042036c06f00e6215c00e882500da0ccc448407380de01b4196889080df0034436406d801e21ec42b806d00de2472038c07100b5017e298801100be114403c861d0222370a02fc00d00220d5c51b40118236204484d800d099214cc4e682d500220544022805f076602fc0588073163102fe28c8f4f0d020c3c00a80bb008e32542468c008023050c408909b154602fc6a882d50f161cdc4e68533022e003426481310716161c089805f076614647a78681061e005405d8047192a12342868010822f426c40f8533022e046e08f80f0822f066416a4115967e0aa2089c5330992006c67784e70d963882088d1af055d005675481830029021e06882b52122021a01dc3670075043633e8c7e8217014402f410987b60f84025816482070abc02185e881ff4a0c27783be81f7115485e805a81eb33140068607008d03c600684288153039405440bd8d3e02f204bc0971f0902de05b8af881df00342f140eb85a2085a06ec25505c1036e006824281af2ea40dd40d39a46033e74984031cf903362da83528193001411d85e30e0a10745a040c18226338432b4093812629f205ec6a518fd02ee0068704816f2b9c05ac071181502ce00684348153168485d40a38e7e02b439a40a19a02160204dc29d018d02666bc8d770d99025e00686070c4501c60068606802701640388012811b023457b40959c822be2033c00d16b9004618880670021024e47f81031661023e0068335159a1b7c59c40818c920202035c00d0de5019e20884091ff5015e94c8057040247ac502405793be080452c40498036009c0248067011e015c00383852456003c1e0827680af0b9c02b86430d7e1a0c33d801b004a009c20c90951eaa0e541a3816104fa0b6c328806b0632088c1bc85fd0da60a842e88b55058a0ea482e8376811f190c35f86c3234e09149528241061a171c1508007063239dc05e82cf00de106487286d306f2195c1ca84ad00b2161c162837680cf006c02486bf004a009c03392a50542001c1d28319212a3d5490b8259068e0b7c4a588050191019e00d804905ce019c1bc80270632094c0478007069648ac186860f13cd023e1bc82e70d7e1a0c33d8419212a0e542fe85d113c5019e01280270e5e4a8c92182a1061a42fc18b82d3069a0c6412989828093430403380b501c6432c024408b801a04ea043c2b5049a369203fc607000901ce006812480b70034002404d85221f8c1a74047801a2072014c3932542479c23140238bbe33d2008cf09080a3c2a006c011001a22aa00fc9e1004632ea008c011003e007400689e100b6008e19f8bfa803f003c00840199e4a2104203840d202d005e6b18dca802300340088d15197500460998010802b2a7c26989208023003460090bd001a300400880190342004400c83a506fe0eac0d3862900b626140068d31222618843428c6b0d6a1f7c6398aeb196231443c2910f04161aa2008c00d003e005c008800d096a31ac00a853900461a8435a87df0f0a31448c98c2480470f6c6338c391322305a00bc017001a443c6004017801a30041c0812b02d2005c02340118022003400fd0bd180100460068019002201fc30e856b012200a400f80230a46099c0268539010e1ab411c85fb025616e40394087801a008c00f85230c3a021c1f58ae5195d0136026801880ff15ac048861d039e350401f82af191e0644106810b0125004600680111801008e5638c70803f2b6c64d40118032187400683810046004402386ad047204ac0b486bf0aba03c400f867723fe0b1c1bf87c9085a13d415e401198d632ec639801118a226149294023804604ac2ec8047801a)))) (q (q (ReplayFast.packedGroup 6 0x4ea035c0090106345c03d869b0d3a0ffc6878d230c02177c6938645001a02cc035910f07a2060c62e40838012023c0418e710452100c7568e890d921b1c34e8677001a02c466781451d3a118c27883ab0191020e004804b011e37fc8fa803d04961b2434d86c70d3a0f6c02e8eb30c02171c0418e9100a2009c1da816d08d200ac1518b471c3e35c445782790f71023e03d803d0496012c34d840d080e023c7048df51bf20f6c5748727025a10f469f8dc71c1a0ae4322873a811f101c208840d00f600f412580090d361a7404187fd0c02171c0478d9d1cea00342ef8e810c8a02cc035910f0756060c0a580951ad5023e364869b0d8e1a741ed805d1d2201443938027076a05b4234802b054604a470c8d6d115e09e40c54083807a012c134407b807a092c02580090d3638ec6818def23ea01ec3749101081a101c7178e331c8e1c9c09686011b9a027c940407b881a38bc34d84071c660ecc574882f0d9d00f6004803d00f6020c3048eb2810718243fe403d807a01ee3048d22807b002404786091d6604cc01e405980b201ec67b82551b8d01ee12d89a480b3340c6e682511bdd012e363869d0096016430189c300f6379c154813680f71b1c34e81e900f5016602c804b0c0209c2039c07305b202ca039c69d01ba2fe202cc00d03d2098c0259273075e1b9c002842702c1012e004869b0d8e1a7402c8073010602646918d170bce17841318d0f1a4e0abc67b83ff0c8a342c05b80b300ba012c183910f15e50266041828f00e60164004869b0d8e1a7404c85e70bc2098c1578175013a3adc74482b90902100c20489b71ce2091c1c7839d07b604245b286e920a210f41d68e9d0e2e43e4211409d8d3a101c74c82b90c8a26dc1c780b28133002403980591d66026476785f30a99026612586750ce2188404c85f6810701cc12580590012027404185e70be63acc767809981321ff46f340998c8a0ae434d840d1cfa0f6c574843d0e763572041c009013a01cc02c854d0bc2098c0ba80831d32101c75b40838d3602647448481080639c412383db0dd21bac21e8717149e020c6aa8b651d3a14f41d884250c1e387a04cc69d01310276039805900121a746918d170bc2098c6938cf70133191403580b523c1023e00486090a9901ce04780590012179c2f98eb300e63b3a047c009011e17842a6408f8cea19c48f440738c8a007c4f540598012391c71d8d030bce101c719403d9bce1b1c34e82af026d002600480730062016430086090b8e092c0478d1b007a342c20082571a1d00f667b8d1b1a061b2434d86c707b6116c21e8107055e339c0278083094e12bc37b92db221a030c01e82cd19f5023e039803100b21824300825704961a6c04780991c7e027474640599a46379c75e800b013100c60a2802987560552004c029028a00a40188d230c1201cc67b851b001209a41d4869b19e633945e68d070336340c12582b71a46333434e85e10bce349c687848100b2300408e829b0b2900c634e8031074a3e1201bce331ca636c43a78d4e8063092c01b803100520024039867922a605140a083a504ae056406280050156100c7278e2f1d0236b40cd812481570e9434e80ab1ada0c1c55340c5874a19c4039849b0cea19e434d86910d8e1a7433b83c707b60174225845b1b7e1fd415780150bca001464a80b305d645e4606403780520024039869b1b9a379c6e88609056e092c12b8dd7080637541ed844b08b6376c69d8479028a10840cd8d9e805300a4039869b011e00dc68d8e3f1d1a096c04ec4031cea0f6c22d843d0136356201bc69b0132340c6838d0f056e01642008d0b07b6112c22d843d1a26339c23c803701960a7404e819b034633cc27c8d1e81331a6c20784091cd638cc1ed845b04b610f404d8d4e811f33dc6eb84091bc500a600480730052095c30440859a06103c717404f8d36312c96640299a463af4005c4870d921b1c0b287ad258613ec02780350131002600486011a46398c042800b1d7a10240b290631d25002e36486c70b4a002c28780288017348c039800b1bcd021603980090c02348c6f38e631c8e02142d283a91b820e6c047800b9d26002c067408f8d362f348318e7d079a15445d94085811e00243008d230d923af42048e93090e11f2004c4b500e61b1c00482af01be116c25e8601090e034a004c0f5030e023c31b80f500e61a7414484bd018a039406f83a90c023e146918e471cc63b3c7638dc10012092c02a82b70346120c04240f5887a023c039846f090e18040b18d231c8e379c7318ec7005a032c14e8055056e068c04e408f8c02348c0478e7d019e103c6568ebc81bb081c553408fa0c618040398de71cc63a4c27c800b9a4600c4723825b056e1b2434d86c71b82066c04784791d4e2d941da844b1aba0f740058098811f348c72380d1024502161cd812080f72c5c10d407383fa126c039808500f6342c06e83e7090e05bc364869b0d3a300482885c50f621bec37e84130a364b3c28f808f006a35ac26280ef0af60fb206ece2f01a21a7400f86750ce21a6c0678e6b04c618042e484091bea171c3108e75056a03dc92883ab1b5a18440598c0120a20e8474d80db038616740ce8e7880f71a6c34e8051258601ec687811102da0a3c1ed801f087a059a03dc0dd00a203d468983b108f2340c961808503fa) (ReplayFast.packedGroup 6 0x1a747c280630d360e8466b89271ad605dc7128d8c801700c4000869b0d3a002c8ae92ce80171a74005807100463002005c69b0c421a7400f802301b63004828800b20fe0082011d15d0001002e000800b00c61a6c34e816901b630048288e751d360f6c1f08ae90166024422d8e8d0252049c6ba872501c20fac662401f8002002c03286c71ab2008c00f82ae804738fc00680010d3a008c6f1829d140a053418383ab029235d2011c001003f44c475e400b803e000434d86c70d3a43044fa8097055e487402b400980021a6c962400180020024321869d004600ac207802d092600cc00581b30a2a1e8c3d283f50a9e02142ff8027004a006c6fa883101f604ec12a8dd512fe277c18a8207010d00b60168023005610242078411001200bc2568e8880671b1c019402d804600ac204802d000100ce0938657025a08a2016c04b0d3631ac34e8515006635b2015c02300121a6c34e802b005a12b40258ceb00671b54967402d8046000434d83db1a1610049028d0f0a2a03ea015c02300121b1c09386571a2e10142058d0f025a342a011c0010d3600ac68d80231a1e00b468583ff006e345a016c02b1a36000434d805d0366142c045402b80021a6c01684930066008c71f8e7507b62ba41d98585087a3564748802b0136378a011c00100121b1c28480550b3a049c0118656806700b4000869b081a01440198e3f0a12167429c4033805a10340288001006614540048001095a1b2424986770726028202ac69b0a1214e2028c00100121b1c09386571d5a142401140338066000401680090c8602a402a8ebd1b7619440288ec280ab124c3648677257614242ce80a0805b000400486430d3600b41ed80cf005e103401984031d1238cc05486511b623a64028c2b9056500be34d83db005e033c00080090c86014471780a90b3a42ec3288dad01be3a046a582b9020900b60168055080638cc00480cf081a3a243288e990572190c00f84031c6600cc030838f02d10156017869b0002014401bc59d00b100b621e869b0d3a00b47468e33006e116c6a78055018e0a3c14e847b1bad0156719824b04b602ec6eb40378d36000402c80090d8e195c719869b0d92041c000859f1b62015474283b516ca20bc74880e71a9e35b40ba87a702fa096c01b40558002167c6d8858d1d1200243638e3301a21a6c21e80550c86106423884a508ee1e0c3c083ad1cf602b42118e530a7606d428580c0805b1a6c02e86c70d92041c02a80010012101c0168069095a167c88a806b08ee3a74013847900da01e46ef406d804e36dc71d80010012190c34e83c124e2092c03a806d0f4e396203ccdb71c7647d402a80010012190c12d824700da1bc472c873d0f4e0b4409a8075050e387a035cdb71c76000434d83b516ca20bc7488d5501ce35c46ef87a702fa035472c40698d360174203802d000201662858538805b10f400080090d9219dc7568e3f095a112c22d80d11d423564016905b0a761abc31f8173010101062e88cc4805f0f1420792d08057096c02c85e71bcd0006035802b0012190c363800d003e01a40208001071e42f436a83ab039e235c0a2865500f217fc03d802f00963b0c71f82b900c101ee34d8d6b1aea418c9548c6a80f3007c34d869d012e231490e80791ae9000634e869b20a20024015806b008200041ed807b011b051409e80839cea35ac01ac51f006901ee7178e790d921a6c34e8dad033a0e8403d8d6b028216a49678e7480f71a74600801f001a1a6c01781e702e601ea000c009005601ac02086c90d361a7433b84ad259e00047218e2f1c7e050402e844b08b6051429c84991c6e065409880ef02d615046c340018d361a740158009095a4b3c258806b0082007c041800101da050473a8ebb1b76116c5a3819d074235640b9875a800300ac035801f0d3a002402084b1095a1a6c9678083001a01a40a88539026234c4046802f0002116c6b5408d85621a7460080710d36414400f86430d920acc0308dad1aca0e7422d90d5032a0232041c0d1087a05140d2813d1cea35d40ee845b005e37140b987c71ab101060b48033001a01a400f8643071e0eac0eb88d7028a020c03082b10572010441b8b231d85020e2078e3e80c30344030406b9a3e00ac364869d00d6346c04184fb006a33ac36a813d19e616a42c880da810700ac68f808319d61b540aa408380d6346c00680fd006a0efc27e802520b2343a035c141028a0eac035407b8306335a035c69d18021a6c828810119d61b2403883d119ae342c8718194805700ac03584fb00f6346c070814119d501ee03584fb005601ec756814101c235c203dc009024e1b1c32b806b09f600ac3388677080e103403d812d10ba03846b6407b9cea143c028406b805600243638657024e1b2434d802300f601ac68d407b8d921a6c270806b99ba14e2028ce6b1ce2101c685403d8bbe1812015c02b0d92146c2d380090d36345c028803d1ae10146364851b0b4e1b1c32b81270ce21a6c33b8c6b045204b442e402b8d92146c2d384111a3e00ac02586d519d5012e34d803d806a13ec635402b8b1e056a004c03d009609a434d808300d6342c02e83db00f6002468b80d9009633ec01e824b0d921b1c34e8e9100a2009c1d983b502da343c234802b054611cc5bb8cff1a4633ac30085c7001a038409c84fb032e)) (q (ReplayFast.packedGroup 6 0x16dc35c806b006e173485090ad12c6214c8d087010f6e0f4c20c81e30016174c009802d01d2005a00ed0bd00c218dc25a80690c0240da00bc01f002d0046001802b004a00445cc804300460bfc0358f590039009600190bd004a012a00cc01900610096002835b0d7a04ac0234023a21e000a00ec12b0009005e1608022802342f4001400780663d640664001803a426c00381fd000a000400881ab1c260112000c5330092007484d80070992000401e804d021e01641fb8025096a1b2c1d283ab0706217c96481a7002e1c8c0ae83ef19bd0166003804d078e03f4007802f213607f400285c50f661c2c035861e809b003c017909b000e07f400282d5078e3d6448a9084807b003c299800709920f0401e810b05a900f6003800f0782087c00e80010c1200bc299909b000a19b40f781ed03d2016442f804d078e00f40194059a3da12543294049803a42f402f401d800e012400e81ab023e019a024c00703fa00140298045a34200ca01ec915236d001e00385670b2600f40bd4007a136011416a802501fa047c365801f0d76012423080068093426c00882af25920972003c005000e00e61e78038800f001c057805a808b426c00283c7007a01bc007831f007100f684d806b078e001401cd1b7006500de036803300c201f201ac207005d00ae007802e804f148c50a400b80e2002c00a8573098e013a011c4f10225007e2ad811280371afc08940198612081c002401585de0bb4022400780b6081c02e4003804603c2000d0bd221e00640158009001e001430d800300ca0f6c18d80150ada001c32b86590072188430285390bba134401991df0001001e004800300ca001430d80330b6a001c85b80d72416188413980df0c2a25943154007874a194400c86050006002430d83db0056019418d80150ada42646e590bb0f2a1134003801f2455001e93f88d5083619fc26b80be8007186c00c801b005600d401c803d0952186c227845d002a1afc41c8007022637b4001401b8012003c30d8109004e006c58b83270c5a195c4668658806b002400c802b001e001402483d100b200dc01a836900ee00ca015c00f0c3600ac0974049801214e400c87ff0c360c6c00a804908ba022432b86590c0a18d431981310185012630d831b002a157400c800f0c560f04024922d08c9012630d803d855612c425483a511060eaa01cc6570cb200f40ae40198c360e941d581a7001a0064472865680330064006862900da0e941d581a72592443c00487ff0c36144401c801501d611340618d31090e1a3c03283db0ada411426a8c6b0a7240547dd85d120450066964910f074a1ffc30d87a7222600e405280eb0029002600690bd04f6044c30d83a5001201d432b865905a237c430285df0c66006400a918b009243ec7578072803337c400781030ace01e4031801909d603fa03ac00904f6443c03a83a480f313242998f4e80eb044c2cc90cb1bda12dc51b883921f641f4039d0c1000500261d2861b075600248898039002a28dc2cc85a28013443c002862100660024347827300aa0f3c3df4005800a32ea011c0050045002e002800a80e30014086406d800a3312029c00500a501ae00280b880d3001415f4065800a4812031c005014d0186002842680bb001451e405b800a2aca02cc005157d015e0028cca80ab00146194051800a2eaa027c00518fd012e0028caa808f00146304045800a2c12021c005170501060028956806f00144e34035800a24ca019c005199100c60028a66805f001457e402d8996044a015d0c1008646c2002c00d000900a64cb8112804b14cc3ec4023803a046a000c0010229008600082e8803f0004339401580021b32005cae311e62a442a18acc800b001402d40098c3a0e9431487f10b32488c01c4005800a181c8824005801e181c5754001803e002c000869b0d8e001432b8021001201143b480151d2610147594021800a007c28d80010d92102c0b483ab225605240258d708013002c36380050cae1a747388e811c5e009432290bd0165001600f80010d361a740028009004605a48288035004100160008005005245740b440058002038c00f800b0cea19c434d86c7000a098428085f90caa31e466282f11d9d00165ab800121861a6c1ed804501c6007c00586c7055e00ac002804f222a0054723402b803e002c000869b1bd2375c6f3801504ca173c88a8dc718960102014c00b00021a747358e7d002a009485e8f8504ca17fc6fa80470ba23a02012c01f00021a6c34e804b259e217c6b54005801a007c005869b0d8e1a741ed8b57055e013c85e9115000a01cc0a6401f8002051c00586c7003e19540008657027e0e4434e8e3f1bc635d40068307028636ec1d583a1180201fc553401f8002007c00a80090286051c1d581691ce900560058014803f0004014814f1d79005600086710c120994051400b801642f402d8001027e00040a3800b002a0744364818f001a16a466080f30af6057a00ac00102861a6c34e800b217a003400a8cd701261a7491c40158d36000434e800b217a009402e8b47003e003400a814719a21a7400590bd0c421b2434885af186e126c40180b2804b002c34e869b217a414400081691c5e02346d683a119ae008609f8d6a803f000434e869b20a205a41ed881f1a96007c6d6814f0292020a00fce2f0002) (q (ReplayFast.packedGroup 3 0x45c0204005801a003c0048053006600bc00a800b078e46dc002400b80223d6434c860b0e1600a407e80188013003c017800906b60142004c005001200e402a4009803628dc0084007801a001c00580090bfe186432a863506e2293469884b10c661f241d3400980660044004800f026e001402991a0800f003c008800900a600140098055079e00d4003401380220024018400b8022002c0048031001e001401986b900da00ec017400ba17a01b401986b9001e004400080bd0c6e018400e843d000a119c3008ed1001a1ac400585c3023200fc0178f81002a0c1c07c8fab09820082005c0610022000403680bd0066) (ReplayFast.packedGroup 0 0x190bd00220004027805100220014003804b00ae128c013815302ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36041 : (runProg 6 (evenMask 217) (s36041,get4 s36041 0) p36041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h75 h76 h88 h93 h94 h100 h114 h117 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s36041 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4056,Z7783,(R u1 Z4 1)⟩,⟨Z875,(R Z5204 u117 117),Z875,Z875⟩,⟨(R u36 Z1820 36),(R (R Z5646 u63 63) u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6432,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z269,Z4436,Z269,Z269⟩,⟨Z1047,(R Z5327 u93 93),Z1047,Z1047⟩,⟨(R u7 Z1996 7),(R Z5819 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6626,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z458,(R (R Z4965 u63 63) u127 127),Z458,Z458⟩,⟨(R u28 Z1290 28),(R Z5421 u93 93),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2206,Z5984,Z2206,Z2206⟩,⟨Z3388,(R Z6835 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z5087 u63 63) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1585,(R (R Z5547 u93 93) u117 117),Z1585,Z1585⟩,⟨(R Z2448 u127 127),Z6240,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3689,(R Z7172 u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4176 u117 117),(R Z7813 u52 52),(R u65 Z30 65)⟩,⟨(R Z915 u114 114),(R Z5232 u93 93),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1888,(R (R Z5737 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2825,Z6476,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R Z4636 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1100 u54 54),Z5347,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2044,(R (R Z5846 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u57 Z3021 57),Z6658,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z483,(R Z4985 u114 114),Z483,Z483⟩,⟨(R u75 Z1381 75),Z5459,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2245,Z6020,Z2245,Z2245⟩,⟨Z3501,Z6870,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),Z5116,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1623 28),(R Z5578 u93 93),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2489,Z6296,Z2489,Z2489⟩,⟨Z3759,(R Z7518 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4263,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u67 67),Z5270,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1928,(R (R Z5760 u63 63) u127 127),Z1928,Z1928⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6520 u88 88),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4915 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R Z5381 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2083,Z2083⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z6696 u52 52),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R (R Z5041 u63 63) u127 127),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5486 u124 124),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2310,Z6052,Z2310,Z2310⟩,⟨Z3564,Z6895,Z3564,Z3564⟩⟩,⟨⟨Z782,Z5150,Z782,Z782⟩,⟨(R u65 Z1703 65),Z5610,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6342 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3806,Z7624,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4332,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z999,(R (R Z5308 u117 117) u124 124),Z999,Z999⟩,⟨Z1969,(R (R (R Z5788 u63 63) u124 124) u127 127),Z1969,Z1969⟩,⟨(R u57 Z2940 57),Z6592,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4938 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1203,(R Z5401 u124 124),Z1203,Z1203⟩,⟨Z2151,Z5930,Z2151,Z2151⟩,⟨Z3331,Z6775,Z3331,Z3331⟩⟩,⟨⟨Z623,Z5068,Z623,Z623⟩,⟨(R u62 Z1513 62),(R Z5511 u93 93),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2386 126),Z6100,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3642,Z7001,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5626 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2646,Z6384,Z2646,Z2646⟩,⟨Z3860,(R Z7700 u88 88),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4072,Z7790,(R u1 Z13 1)⟩,⟨Z883,(R Z5208 u93 93),Z883,Z883⟩,⟨(R u36 Z1827 36),(R Z5650 u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z6442 u52 52),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z289,Z4444,Z289,Z289⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5333 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2012 71),(R Z5828 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),Z6634,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z466 u12 12),(R Z4970 u93 93),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1313,Z5432,Z1313,Z1313⟩,⟨Z2220,Z5996,Z2220,Z2220⟩,⟨Z3441,Z6849,Z3441,Z3441⟩⟩,⟨⟨Z683,Z5093,Z683,Z683⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5557 u93 93) u124 124),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),(R Z6252 u88 88),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3712,Z7328,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4192,Z7824,(R (R u65 Z34 65) u67 67)⟩,⟨Z940,Z5237,Z940,Z940⟩,⟨Z1897,(R Z5745 u124 124),Z1897,Z1897⟩,⟨Z2837,Z6492,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4672 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5351 u63 63) u127 127),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2059,(R (R Z5851 u63 63) u127 127),Z2059,Z2059⟩,⟨(R u57 Z3034 57),(R Z6668 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z491,(R (R Z4990 u63 63) u127 127),Z491,Z491⟩,⟨(R u75 Z1387 75),Z5465,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u36 Z2253 36),Z6028,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3517,Z6878,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z740 71),(R Z5121 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z5585 u63 63) u93 93) u127 127),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R Z2503 u128 128),(R Z6308 u88 88),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3775,(R Z7564 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4280,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z969 u67 67),(R Z5279 u114 114),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5772 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6528 u52 52) u88 88),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4921,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z5385,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),(R (R (R (R Z5871 u63 63) u117 117) u124 124) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3205 126),(R Z6704 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z583 76),Z5048,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1455,(R (R Z5493 u63 63) u127 127),Z1455,Z1455⟩,⟨(R Z2320 u46 46),Z6068,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3582,(R Z6899 u52 52),Z3582,Z3582⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5156 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u36 Z1715 36),Z5614,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2625,Z6352,Z2625,Z2625⟩,⟨Z3824,(R (R Z7641 u52 52) u88 88),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z194,(R Z4356 u117 117),Z194,Z194⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5313 u93 93),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z1974,(R Z5798 u117 117),Z1974,Z1974⟩,⟨(R u57 Z2944 57),Z6600,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z387,Z4943,Z387,Z387⟩,⟨Z1207,(R (R Z5406 u114 114) u124 124),Z1207,Z1207⟩,⟨(R Z2162 u46 46),Z5956,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3351,Z6811,Z3351,Z3351⟩⟩,⟨⟨(R Z646 u93 93),Z5073,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u62 Z1519 62),(R (R Z5515 u93 93) u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2393 126),(R Z6128 u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3651,(R Z7036 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R Z5190 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1771 36),(R Z5632 u114 114),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2651,Z6398,Z2651,Z2651⟩,⟨Z3866,(R Z7724 u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4100 u114 114),(R Z7796 u52 52),(R u1 Z17 1)⟩,⟨Z895,(R (R Z5221 u63 63) u127 127),Z895,Z895⟩,⟨(R u36 Z1836 36),Z5714,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2738,(R Z6452 u88 88),Z2738,Z2738⟩⟩,⟨⟨Z293,(R (R Z4467 u63 63) u127 127),Z293,Z293⟩,⟨Z1077,(R (R Z5338 u93 93) u124 124),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z5832 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2965,Z6644,Z2965,Z2965⟩⟩,⟨⟨Z472,(R (R Z4975 u93 93) u117 117),Z472,Z472⟩,⟨(R Z1339 u94 94),Z5436,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u75 Z2230 75),Z6004,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3456,Z6858,Z3456,Z3456⟩⟩,⟨⟨(R Z702 u94 94),(R Z5100 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 Z1607 28),(R (R Z5562 u93 93) u117 117),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2461,Z6268,Z2461,Z2461⟩,⟨Z3719,Z7453,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4240 u117 117),(R Z7842 u52 52),(R u1 Z38 1)⟩,⟨Z945,(R Z5241 u114 114),Z945,Z945⟩,⟨Z1908,(R Z5750 u124 124),Z1908,Z1908⟩,⟨(R Z2851 u63 63),(R Z6504 u88 88),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4716 u117 117) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z5370,Z1129,Z1129⟩,⟨Z2072,(R (R (R Z5856 u63 63) u114 114) u127 127),Z2072,Z2072⟩,⟨(R (R Z3069 u124 124) u127 127),Z6680,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u76 (R u75 Z526 75) 76),Z5016,(R u76 (R u75 Z526 75) 76),(R u76 (R u75 Z526 75) 76)⟩,⟨(R u28 Z1398 28),(R Z5471 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2269,Z6032,Z2269,Z2269⟩,⟨Z3525,Z6886,Z3525,Z3525⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5126 u63 63) u127 127),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u1 Z1672 1),Z5601,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6322,Z2507,Z2507⟩,⟨Z3782,(R (R Z7586 u52 52) u88 88),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4307 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,(R Z5290 u124 124),Z973,Z973⟩,⟨Z1957,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1957,Z1957⟩,⟨Z2910,Z6572,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z340 7),Z4926,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z5391 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),Z5883,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,(R Z6712 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1469,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1469,Z1469⟩,⟨Z2344,Z6076,Z2344,Z2344⟩,⟨Z3589,Z6928,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z797 76),Z5167,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1726 36),Z5618,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2632,Z6366,Z2632,Z2632⟩,⟨Z3829,(R Z7658 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4369 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5318,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u7 Z1981 7),(R (R Z5805 u114 114) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),Z6610,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4948 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R (R Z5411 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,Z5968,Z2183,Z2183⟩,⟨Z3357,(R Z6816 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R Z651 u93 93),Z5079,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1555,(R (R Z5519 u93 93) u124 124),Z1555,Z1555⟩,⟨Z2402,Z6150,Z2402,Z2402⟩,⟨Z3661,Z7065,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),Z5195,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z5636 u124 124),Z1805,Z1805⟩,⟨Z2657,(R Z6408 u88 88),Z2657,Z2657⟩,⟨Z3875,Z7770,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R Z7801 u52 52),(R u65 Z22 65)⟩,⟨Z907,(R Z5227 u93 93),Z907,Z907⟩,⟨Z1871,(R Z5723 u124 124),Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z6466,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z297,(R (R Z4588 u63 63) u127 127),Z297,Z297⟩,⟨Z1082,Z5343,Z1082,Z1082⟩,⟨Z2024,(R (R (R Z5837 u63 63) u124 124) u127 127),Z2024,Z2024⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6650,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),Z4981,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1352,(R Z5441 u124 124),Z1352,Z1352⟩,⟨Z2236,Z6012,Z2236,Z2236⟩,⟨Z3489,Z6864,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5109 u93 93) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1612 28),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6284,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3739,Z7498,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4252 u63 63) u127 127),(R Z7849 u52 52),(R u1 Z42 1)⟩,⟨Z952,(R Z5245 u124 124),Z952,Z952⟩,⟨(R Z1922 u117 117),(R Z5755 u114 114),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6512 u88 88),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4906,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z5375,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u100 100),(R (R (R Z5861 u63 63) u114 114) u127 127),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6688,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u75 Z538 75),(R Z5027 u124 124),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u28 Z1405 28),(R Z5479 u124 124),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6044,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3547,(R Z6890 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z762,Z5145,Z762,Z762⟩,⟨(R u65 Z1695 65),(R Z5606 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6332,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3789,Z7607,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4312 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z981 28),(R (R Z5301 u114 114) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1962,(R (R Z5784 u117 117) u124 124),Z1962,Z1962⟩,⟨(R (R Z2930 u88 88) u128 128),Z6582,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4933 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,(R (R Z5396 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u121 Z2128 121),Z5902,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,Z6727,Z3324,Z3324⟩⟩,⟨⟨Z615,Z5057,Z615,Z615⟩,⟨(R u62 Z1504 62),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2377 126),Z6086,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3610,Z6978,Z3610,Z3610⟩⟩,⟨⟨(R u76 Z802 76),Z5175,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1756,Z5622,Z1756,Z1756⟩,⟨Z2640,Z6376,Z2640,Z2640⟩,⟨Z3840,(R Z7683 u52 52),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4416 u93 93) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,Z5322,Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R (R Z5812 u117 117) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6618,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4953,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z5415 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2188,Z5976,Z2188,Z2188⟩,⟨Z3382,Z6824,Z3382,Z3382⟩⟩,⟨⟨Z657,Z5083,Z657,Z657⟩,⟨(R Z1577 u63 63),(R Z5537 u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2427 u63 63),(R Z6164 u52 52),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3668,(R Z7156 u52 52),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z856 65),Z5200,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5641 u114 114) u124 124),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2661,Z6422,Z2661,Z2661⟩,⟨Z3879,Z7775,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4060,(R Z7785 u52 52),(R u1 Z5 1)⟩,⟨Z877,Z5205,Z877,Z877⟩,⟨(R u36 Z1822 36),(R Z5647 u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6434,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨Z270,Z4440,Z270,Z270⟩,⟨Z1049,(R Z5330 u93 93),Z1049,Z1049⟩,⟨(R u7 Z1997 7),Z5820,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z6628,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z459,(R Z4966 u93 93),Z459,Z459⟩,⟨(R u28 Z1299 28),(R (R Z5425 u93 93) u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2210,(R Z5986 u88 88),Z2210,Z2210⟩,⟨Z3390,(R (R Z6837 u52 52) u88 88),Z3390,Z3390⟩⟩,⟨⟨(R Z676 u46 46),(R Z5088 u93 93),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1600 u93 93),(R (R Z5549 u93 93) u124 124),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2449,Z6244,Z2449,Z2449⟩,⟨Z3690,Z7298,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4184 u124 124),Z7814,(R u65 Z31 65)⟩,⟨(R Z916 u114 114),(R (R Z5233 u93 93) u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1893,(R (R Z5739 u114 114) u117 117),Z1893,Z1893⟩,⟨Z2826,Z6480,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z308 7),(R Z4644 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,(R Z5348 u117 117),Z1108,Z1108⟩,⟨(R u36 Z2047 36),(R (R Z5848 u117 117) u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3022 57),Z6660,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z484,Z4986,Z484,Z484⟩,⟨(R u75 Z1384 75),(R Z5462 u124 124),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u36 Z2247 36),(R Z6022 u52 52),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3503,Z6874,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),Z5117,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2495,Z6300,Z2495,Z2495⟩,⟨Z3760,(R (R Z7520 u52 52) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4264,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u67 67),(R Z5275 u124 124),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1931,(R Z5766 u124 124),Z1931,Z1931⟩,⟨Z2878,(R Z6522 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4916,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1148 7),Z5382,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R (R Z5867 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),Z6698,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R (R Z5045 u114 114) u124 124),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R (R Z5487 u63 63) u127 127),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2313,Z6056,Z2313,Z2313⟩,⟨Z3566,Z6896,Z3566,Z3566⟩⟩,⟨⟨(R Z783 u12 12),(R Z5151 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5611 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2585 u54 54),(R Z6344 u52 52),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3821,(R Z7628 u52 52),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4340,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1000,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1000,Z1000⟩,⟨Z1971,(R Z5794 u124 124),Z1971,Z1971⟩,⟨(R u57 Z2941 57),(R Z6594 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4939,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1204,(R (R Z5402 u63 63) u127 127),Z1204,Z1204⟩,⟨(R Z2157 u46 46),Z5942,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3335,(R Z6804 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z624,(R Z5069 u117 117),Z624,Z624⟩,⟨(R u62 Z1515 62),(R Z5512 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2388 126),Z6108,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3645,Z7004,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5186 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u114 114),(R Z5628 u117 117),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2647,Z6386,Z2647,Z2647⟩,⟨Z3861,(R Z7707 u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4084,Z7791,(R u1 Z14 1)⟩,⟨Z885,Z5209,Z885,Z885⟩,⟨(R u36 Z1829 36),(R (R Z5651 u63 63) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2731,(R Z6444 u52 52),Z2731,Z2731⟩⟩,⟨⟨Z290,(R Z4456 u117 117),Z290,Z290⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5334 u93 93) u114 114),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2013 71),Z5829,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),Z6636,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4971 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1322,Z5433,Z1322,Z1322⟩,⟨(R u75 Z2222 75),Z5998,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨Z3443,Z6851,Z3443,Z3443⟩⟩,⟨⟨Z689,Z5095,Z689,Z689⟩,⟨(R Z1604 u127 127),(R (R (R Z5558 u63 63) u93 93) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2453 u127 127),Z6260,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3713,Z7367,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,(R Z4200 u93 93),(R Z7825 u52 52),Z35⟩,⟨Z941,Z5238,Z941,Z941⟩,⟨Z1898,(R (R Z5746 u63 63) u127 127),Z1898,Z1898⟩,⟨Z2848,(R Z6498 u88 88),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5363,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2064,(R (R (R Z5852 u63 63) u124 124) u127 127),Z2064,Z2064⟩,⟨(R u121 Z3058 121),Z6672,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 (R u75 Z522 75) 76),Z5007,(R u76 (R u75 Z522 75) 76),(R u76 (R u75 Z522 75) 76)⟩,⟨(R Z1389 u92 92),Z5466,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2254,Z6029,Z2254,Z2254⟩,⟨Z3519,(R Z6879 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5122,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z5586 u63 63) u93 93) u124 124) u127 127),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R Z2504 u128 128),Z6316,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3776,(R Z7566 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4284,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,(R (R Z5284 u63 63) u127 127),Z970,Z970⟩,⟨Z1951,(R (R Z5773 u63 63) u127 127),Z1951,Z1951⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6530 u88 88),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4922,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z5387,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R (R (R Z5872 u63 63) u124 124) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3207 126),Z6708,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z5049 u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1459,(R Z5494 u114 114),Z1459,Z1459⟩,⟨Z2334,Z6070,Z2334,Z2334⟩,⟨Z3583,Z6900,Z3583,Z3583⟩⟩,⟨⟨(R u76 Z791 76),Z5158,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1720,(R Z5615 u124 124),Z1720,Z1720⟩,⟨Z2626,Z6356,Z2626,Z2626⟩,⟨Z3825,Z7652,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4364 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5314,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z1975,(R Z5800 u124 124),Z1975,Z1975⟩,⟨(R u57 Z2945 57),Z6602,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4945,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R (R (R Z5407 u63 63) u114 114) u127 127),Z1235,Z1235⟩,⟨Z2173,Z5958,Z2173,Z2173⟩,⟨Z3352,Z6812,Z3352,Z3352⟩⟩,⟨⟨Z647,Z5075,Z647,Z647⟩,⟨(R u62 Z1520 62),(R Z5516 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2394 126),Z6138,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3653,Z7053,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5191 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1773 36),Z5633,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2652,Z6400,Z2652,Z2652⟩,⟨Z3868,(R (R Z7728 u52 52) u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4116 u124 124),Z7798,(R u1 Z18 1)⟩,⟨Z901,(R Z5222 u93 93),Z901,Z901⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5715 u124 124),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2740 u54 54),Z6460,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z294,(R (R Z4468 u63 63) u127 127),Z294,Z294⟩,⟨Z1078,(R (R (R Z5339 u63 63) u93 93) u127 127),Z1078,Z1078⟩,⟨(R u71 Z2021 71),(R (R Z5833 u117 117) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6646 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z476,(R (R Z4977 u93 93) u124 124),Z476,Z476⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5437 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2232,Z6006,Z2232,Z2232⟩,⟨Z3469,Z6859,Z3469,Z3469⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5101 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1608,(R Z5563 u93 93),Z1608,Z1608⟩,⟨Z2463,Z6272,Z2463,Z2463⟩,⟨Z3722,Z7454,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4244,(R Z7844 u52 52),(R u1 Z39 1)⟩,⟨Z947,Z5242,Z947,Z947⟩,⟨Z1919,(R (R (R Z5752 u63 63) u124 124) u127 127),Z1919,Z1919⟩,⟨Z2857,(R Z6506 u88 88),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4732 u63 63) u124 124) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5371 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2076,(R (R (R Z5858 u114 114) u117 117) u124 124),Z2076,Z2076⟩,⟨(R u28 Z3081 28),(R Z6682 u52 52),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u76 (R u75 Z529 75) 76),(R Z5019 u124 124),(R u76 (R u75 Z529 75) 76),(R u76 (R u75 Z529 75) 76)⟩,⟨(R u28 Z1399 28),(R (R Z5472 u63 63) u127 127),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u76 Z2272 76),Z6038,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3531,Z6887,Z3531,Z3531⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5138,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u65 Z1689 65),(R Z5602 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6324,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3783,(R Z7587 u88 88),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z87,(R Z4308 u124 124),Z87,Z87⟩,⟨(R u28 Z975 28),(R (R Z5291 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1959,(R Z5779 u117 117),Z1959,Z1959⟩,⟨Z2916,Z6574,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z341 7),Z4927,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1177 u88 88),Z5392,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2123 121),Z5890,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3320,Z6713,Z3320,Z3320⟩⟩,⟨⟨Z599,(R Z5054 u124 124),Z599,Z599⟩,⟨Z1470,(R Z5501 u124 124),Z1470,Z1470⟩,⟨Z2345,Z6080,Z2345,Z2345⟩,⟨Z3591,Z6937,Z3591,Z3591⟩⟩,⟨⟨Z798,(R Z5168 u117 117),Z798,Z798⟩,⟨(R u36 Z1728 36),(R Z5619 u114 114),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R Z2634 u52 52),Z6368,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3830,Z7659,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4372 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z5319,Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),Z6612,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4950 u124 124),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u57 Z1251 57),(R Z5412 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2185,Z5970,Z2185,Z2185⟩,⟨Z3372,Z6817,Z3372,Z3372⟩⟩,⟨⟨Z652,Z5080,Z652,Z652⟩,⟨Z1556,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1556,Z1556⟩,⟨Z2423,Z6152,Z2423,Z2423⟩,⟨Z3663,Z7073,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),Z5197,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,(R (R Z5637 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2658,Z6416,Z2658,Z2658⟩,⟨Z3876,Z7771,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4140,Z7808,(R u65 Z23 65)⟩,⟨(R Z912 u114 114),(R (R Z5229 u93 93) u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1874,(R (R Z5724 u63 63) u127 127),Z1874,Z1874⟩,⟨(R u126 Z2813 126),Z6468,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z298,(R (R Z4620 u63 63) u127 127),Z298,Z298⟩,⟨Z1087,Z5344,Z1087,Z1087⟩,⟨Z2030,(R (R Z5841 u114 114) u124 124),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6652,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4982,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1359,(R (R Z5442 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2242,Z6014,Z2242,Z2242⟩,⟨Z3495,Z6865,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z713 7),(R Z5110 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R (R (R Z5575 u93 93) u114 114) u124 124),Z1614,Z1614⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6288 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3750,(R Z7499 u52 52),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4256,(R Z7851 u52 52),(R u1 Z43 1)⟩,⟨Z956,(R (R Z5246 u63 63) u127 127),Z956,Z956⟩,⟨(R Z1923 u117 117),Z5756,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2874 u117 117),(R Z6514 u88 88),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4907 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z5377,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2080,(R (R (R (R Z5862 u63 63) u114 114) u124 124) u127 127),Z2080,Z2080⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6690,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z5028 u63 63) u127 127),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u28 Z1407 28),(R (R Z5480 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2295,Z6046,Z2295,Z2295⟩,⟨Z3548,Z6892,Z3548,Z3548⟩⟩,⟨⟨Z773,(R Z5146 u124 124),Z773,Z773⟩,⟨(R u65 Z1698 65),(R (R Z5607 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6334,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3801,Z7608,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z141,(R Z4316 u93 93),Z141,Z141⟩,⟨Z982,(R (R (R Z5302 u63 63) u114 114) u127 127),Z982,Z982⟩,⟨Z1963,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1963,Z1963⟩,⟨(R u57 Z2933 57),Z6584,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4935 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1198,(R Z5397 u114 114),Z1198,Z1198⟩,⟨Z2136,(R Z5910 u88 88),Z2136,Z2136⟩,⟨Z3325,Z6744,Z3325,Z3325⟩⟩,⟨⟨Z618,(R Z5059 u93 93),Z618,Z618⟩,⟨(R u62 Z1507 62),(R Z5506 u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2380 126),Z6092,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3611,(R Z6980 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u76 Z803 76),(R Z5176 u124 124),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5623 u124 124),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2642,Z6378,Z2642,Z2642⟩,⟨Z3854,(R Z7687 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4419 u63 63) u93 93) u127 127),Z247,Z247⟩,⟨Z1041,Z5324,Z1041,Z1041⟩,⟨(R u7 Z1992 7),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6620,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4956,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5416 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨Z3384,(R Z6831 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z658,(R Z5084 u117 117),Z658,Z658⟩,⟨(R Z1578 u63 63),(R (R Z5540 u93 93) u124 124),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2428,Z6168,Z2428,Z2428⟩,⟨Z3670,Z7164,Z3670,Z3670⟩⟩,⟨⟨Z859,Z5201,Z859,Z859⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R (R Z5642 u63 63) u114 114) u127 127),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2663,Z6424,Z2663,Z2663⟩,⟨Z3881,Z7777,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4064,Z7787,(R u1 Z6 1)⟩,⟨Z879,(R Z5206 u124 124),Z879,Z879⟩,⟨(R u36 Z1823 36),(R (R Z5648 u117 117) u124 124),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z6436,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z271,Z4441,Z271,Z271⟩,⟨(R Z1070 u93 93),(R Z5331 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2007 71),(R (R Z5822 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),Z6630,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z460,(R Z4968 u93 93),Z460,Z460⟩,⟨(R u28 Z1300 28),(R (R Z5429 u93 93) u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2212 u11 11),(R Z5988 u88 88),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3415,(R Z6838 u88 88),Z3415,Z3415⟩⟩,⟨⟨Z679,Z5089,Z679,Z679⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5550 u63 63) u93 93) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2450 u127 127),Z6248,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3708,Z7301,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4187 u63 63) u127 127),(R Z7817 u52 52),(R u65 Z32 65)⟩,⟨Z917,(R (R (R Z5234 u63 63) u93 93) u127 127),Z917,Z917⟩,⟨Z1894,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1894,Z1894⟩,⟨Z2828,Z6484,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4648 u63 63) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1121,Z5349,Z1121,Z1121⟩,⟨Z2054,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2054,Z2054⟩,⟨(R u57 Z3032 57),Z6664,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z485,(R Z4987 u117 117),Z485,Z485⟩,⟨Z1385,(R (R Z5463 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2248,(R Z6024 u52 52),Z2248,Z2248⟩,⟨Z3505,Z6875,Z3505,Z3505⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5118,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R Z5581 u93 93) u117 117),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2498,Z6304,Z2498,Z2498⟩,⟨Z3762,(R Z7559 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4272,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u67 67),(R (R Z5276 u63 63) u127 127),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1937,(R (R Z5767 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2888,(R Z6524 u88 88),Z2888,Z2888⟩⟩,⟨⟨Z334,(R Z4919 u124 124),Z334,Z334⟩,⟨(R u7 Z1149 7),Z5383,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z6700,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5488 u114 114),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R Z2316 u46 46),(R Z6058 u88 88),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3570,Z6897,Z3570,Z3570⟩⟩,⟨⟨(R Z784 u12 12),(R Z5153 u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1706,Z5612,Z1706,Z1706⟩,⟨(R (R Z2586 u52 52) u54 54),Z6348,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3822,(R Z7632 u52 52),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4344,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1006,(R Z5310 u124 124),Z1006,Z1006⟩,⟨Z1972,(R (R Z5795 u63 63) u127 127),Z1972,Z1972⟩,⟨(R u57 Z2942 57),(R Z6596 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4941,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1205,(R Z5403 u114 114),Z1205,Z1205⟩,⟨(R Z2159 u46 46),(R Z5947 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3337,Z6806,Z3337,Z3337⟩⟩,⟨⟨Z625,(R Z5071 u124 124),Z625,Z625⟩,⟨(R u62 Z1516 62),(R Z5513 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2390 126),Z6110,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3647,Z7006,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5188 u117 117) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5630 u124 124),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2648,Z6392,Z2648,Z2648⟩,⟨Z3862,(R Z7708 u88 88),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4092,(R Z7792 u52 52),(R u1 Z15 1)⟩,⟨Z891,(R Z5216 u114 114),Z891,Z891⟩,⟨(R u36 Z1831 36),(R (R (R Z5652 u63 63) u124 124) u127 127),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2732,Z6446,Z2732,Z2732⟩⟩,⟨⟨Z291,(R Z4463 u124 124),Z291,Z291⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5335 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),(R Z5830 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z6638,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4972 u93 93),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5434,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2223,Z6000,Z2223,Z2223⟩,⟨Z3446,Z6852,Z3446,Z3446⟩⟩,⟨⟨(R Z699 u94 94),(R Z5096 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5559 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2454,Z6262,Z2454,Z2454⟩,⟨Z3716,Z7384,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4204,(R Z7828 u52 52),(R u1 Z36 1)⟩,⟨Z942,Z5239,Z942,Z942⟩,⟨Z1899,(R (R Z5748 u117 117) u124 124),Z1899,Z1899⟩,⟨(R Z2849 u63 63),(R Z6500 u88 88),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4693 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),Z5364,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2070,(R (R Z5853 u114 114) u117 117),Z2070,Z2070⟩,⟨(R u121 Z3059 121),Z6674,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 (R u75 Z523 75) 76),(R Z5010 u124 124),(R u76 (R u75 Z523 75) 76),(R u76 (R u75 Z523 75) 76)⟩,⟨(R u28 Z1395 28),(R Z5467 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u36 Z2256 36),Z6030,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3521,(R Z6883 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),(R Z5123 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z5598,Z1659,Z1659⟩,⟨(R Z2505 u128 128),Z6318,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3778,(R Z7567 u88 88),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4288,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,Z5287,Z971,Z971⟩,⟨Z1952,(R (R Z5775 u114 114) u117 117),Z1952,Z1952⟩,⟨Z2905,(R Z6532 u88 88),Z2905,Z2905⟩⟩,⟨⟨(R u7 Z338 7),(R Z4923 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5388 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z5875,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6709 u52 52),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5050 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1461,(R Z5496 u114 114),Z1461,Z1461⟩,⟨Z2336,Z6072,Z2336,Z2336⟩,⟨Z3585,Z6917,Z3585,Z3585⟩⟩,⟨⟨(R u76 Z795 76),(R Z5163 u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1723 36),(R (R Z5616 u63 63) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2630,(R Z6358 u88 88),Z2630,Z2630⟩,⟨Z3826,Z7655,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4367 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1020 u92 92),Z5316,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1976,(R (R Z5801 u63 63) u127 127),Z1976,Z1976⟩,⟨(R u57 Z2946 57),Z6604,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4946 u114 114),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u57 Z1239 57),Z5409,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,Z5960,Z2177,Z2177⟩,⟨Z3353,Z6813,Z3353,Z3353⟩⟩,⟨⟨(R Z649 u93 93),Z5077,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1553,(R (R Z5517 u93 93) u117 117),Z1553,Z1553⟩,⟨Z2396,Z6142,Z2396,Z2396⟩,⟨Z3656,Z7059,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5192 u63 63) u124 124) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R Z5634 u117 117),Z1791,Z1791⟩,⟨Z2655,Z6404,Z2655,Z2655⟩,⟨Z3873,(R (R Z7732 u52 52) u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4120 u63 63) u127 127),Z7799,(R u65 Z20 65)⟩,⟨Z902,(R Z5224 u93 93),Z902,Z902⟩,⟨(R (R u36 Z1843 36) u52 52),(R (R Z5716 u63 63) u127 127),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R Z2741 u54 54),Z6462,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z295,(R Z4548 u124 124),Z295,Z295⟩,⟨Z1079,Z5341,Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6647 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨(R u75 Z2233 75),Z6008,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3471,Z6860,Z3471,Z3471⟩⟩,⟨⟨(R Z704 u94 94),(R Z5102 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1609,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1609,Z1609⟩,⟨Z2472,Z6276,Z2472,Z2472⟩,⟨Z3733,Z7457,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4248 u124 124),(R Z7846 u52 52),(R u1 Z40 1)⟩,⟨Z948,(R Z5243 u117 117),Z948,Z948⟩,⟨(R Z1920 u117 117),Z5753,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2858,(R Z6508 u88 88),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z322 71),Z4904,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R (R Z5372 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u100 100),(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6684 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u75 Z531 75),Z5022,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u28 Z1401 28),Z5474,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u76 Z2275 76),Z6040,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3545,Z6888,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),Z5141,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z5603,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6328,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3784,Z7597,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4309 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R Z5296 u124 124),Z976,Z976⟩,⟨Z1960,(R Z5781 u124 124),Z1960,Z1960⟩,⟨(R (R Z2926 u88 88) u128 128),Z6576,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4929,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,(R Z5393 u117 117),Z1193,Z1193⟩,⟨(R u121 Z2125 121),Z5895,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3321,Z6723,Z3321,Z3321⟩⟩,⟨⟨Z602,(R (R Z5055 u63 63) u127 127),Z602,Z602⟩,⟨Z1471,(R (R Z5502 u63 63) u127 127),Z1471,Z1471⟩,⟨Z2346,Z6082,Z2346,Z2346⟩,⟨Z3596,Z6955,Z3596,Z3596⟩⟩,⟨⟨Z800,Z5169,Z800,Z800⟩,⟨Z1729,Z5620,Z1729,Z1729⟩,⟨(R Z2635 u52 52),Z6370,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3833,Z7674,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z5320,Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R Z5809 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6614,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z4951 u63 63) u127 127),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u121 Z1265 121),(R (R Z5413 u117 117) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2186,Z5972,Z2186,Z2186⟩,⟨Z3373,(R Z6818 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z653,Z5081,Z653,Z653⟩,⟨Z1565,(R Z5532 u93 93),Z1565,Z1565⟩,⟨(R Z2425 u63 63),Z6154,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3665,Z7104,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z853 65),Z5198,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5638 u114 114),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2659,Z6418,Z2659,Z2659⟩,⟨Z3877,Z7772,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4160,Z7809,(R u65 Z28 65)⟩,⟨(R Z913 u114 114),(R Z5230 u93 93),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1879,(R Z5730 u124 124),Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z6472,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4628 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1088,Z5345,Z1088,Z1088⟩,⟨(R u36 Z2041 36),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6654,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4983,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1378,Z5454,Z1378,Z1378⟩,⟨Z2243,Z6016,Z2243,Z2243⟩,⟨Z3498,Z6866,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5111 u93 93) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1617 28),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2485,Z6292,Z2485,Z2485⟩,⟨Z3754,Z7508,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4260 u93 93),(R Z7852 u52 52),(R u1 Z44 1)⟩,⟨Z958,(R Z5266 u124 124),Z958,Z958⟩,⟨Z1924,(R Z5757 u117 117),Z1924,Z1924⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6516 u88 88),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4908,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),Z5379,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u100 100),(R Z5863 u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6694 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),Z5031,(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨(R u28 Z1409 28),(R Z5482 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2306,Z6048,Z2306,Z2306⟩,⟨Z3550,Z6893,Z3550,Z3550⟩⟩,⟨⟨Z774,(R (R Z5147 u63 63) u127 127),Z774,Z774⟩,⟨(R u65 Z1700 65),Z5608,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2570,Z6336,Z2570,Z2570⟩,⟨Z3803,Z7613,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4320,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u28 Z984 28),(R Z5305 u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1965,(R Z5786 u124 124),Z1965,Z1965⟩,⟨(R u57 Z2938 57),Z6586,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4936 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1200,Z5398,Z1200,Z1200⟩,⟨Z2138,Z5918,Z2138,Z2138⟩,⟨Z3326,(R Z6746 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z620,Z5060,Z620,Z620⟩,⟨(R u62 Z1509 62),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2382 126),(R Z6094 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3613,(R Z6988 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z808,(R (R Z5177 u63 63) u127 127),Z808,Z808⟩,⟨(R Z1760 u100 100),(R (R Z5624 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2644,Z6380,Z2644,Z2644⟩,⟨Z3858,(R Z7697 u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z267,Z4428,Z267,Z267⟩,⟨Z1044,(R Z5325 u124 124),Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R (R Z5815 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z6622 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,(R Z4960 u114 114),Z440,Z440⟩,⟨(R u121 Z1277 121),(R (R (R Z5417 u63 63) u124 124) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z5980,Z2194,Z2194⟩,⟨Z3385,(R Z6833 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z663,Z5085,Z663,Z663⟩,⟨(R Z1579 u63 63),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2432,Z6234,Z2432,Z2432⟩,⟨Z3672,(R Z7168 u52 52),Z3672,Z3672⟩⟩,⟨⟨Z864,(R Z5202 u114 114),Z864,Z864⟩,⟨(R Z1817 u67 67),(R Z5643 u117 117),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2665,Z6428,Z2665,Z2665⟩,⟨Z3914,Z7778,Z3914,Z3914⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4069,Z7788,(R u1 Z11 1)⟩,⟨Z882,(R (R Z5207 u63 63) u127 127),Z882,Z882⟩,⟨(R u36 Z1825 36),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2717 u100 100) u124 124),Z6440,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z288,Z4443,Z288,Z288⟩,⟨(R Z1072 u117 117),(R Z5332 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2010 71),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2960 121),Z6632,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4969 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1302 28),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2217,Z5994,Z2217,Z2217⟩,⟨Z3418,Z6848,Z3418,Z3418⟩⟩,⟨⟨Z680,Z5092,Z680,Z680⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5553 u93 93) u114 114),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),(R Z6250 u88 88),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3710,Z7304,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4188 u63 63) u127 127),Z7823,(R u65 Z33 65)⟩,⟨Z938,Z5236,Z938,Z938⟩,⟨Z1895,(R Z5743 u117 117),Z1895,Z1895⟩,⟨Z2829,(R Z6488 u52 52),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z314 7),(R Z4668 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5350 u124 124),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2058,(R Z5850 u124 124),Z2058,Z2058⟩,⟨(R u57 Z3033 57),(R Z6666 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z486,(R Z4989 u124 124),Z486,Z486⟩,⟨(R u75 Z1386 75),Z5464,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u36 Z2250 36),Z6026,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3506,(R Z6876 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z739 71),Z5120,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2501 u128 128),(R Z6306 u88 88),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3763,(R Z7562 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4276,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z968 u67 67),Z5277,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5770 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6526 u52 52) u88 88),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4920 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z5384 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),(R Z6702 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z5047 u117 117),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨Z1450,(R Z5492 u124 124),Z1450,Z1450⟩,⟨(R Z2318 u46 46),(R Z6060 u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3581,Z6898,Z3581,Z3581⟩⟩,⟨⟨(R u76 Z785 76),(R Z5155 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1712,(R Z5613 u117 117),Z1712,Z1712⟩,⟨Z2613,Z6350,Z2613,Z2613⟩,⟨Z3823,(R Z7639 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R Z4348 u114 114),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z1012,(R (R (R Z5312 u63 63) u124 124) u127 127),Z1012,Z1012⟩,⟨Z1973,(R Z5796 u114 114),Z1973,Z1973⟩,⟨(R u57 Z2943 57),Z6598,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z386 u88 88),Z4942,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1206,(R Z5405 u114 114),Z1206,Z1206⟩,⟨(R Z2161 u46 46),Z5954,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3341,Z6810,Z3341,Z3341⟩⟩,⟨⟨Z629,(R (R Z5072 u63 63) u127 127),Z629,Z629⟩,⟨(R u62 Z1518 62),(R Z5514 u93 93),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2391 126),Z6112,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3649,(R Z7032 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5189 u63 63) u117 117) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,(R (R Z5631 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2649,(R Z6394 u52 52),Z2649,Z2649⟩,⟨Z3863,(R Z7723 u88 88),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4096,Z7793,(R u1 Z16 1)⟩,⟨Z892,(R Z5220 u124 124),Z892,Z892⟩,⟨(R u36 Z1833 36),(R Z5713 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2735,Z6448,Z2735,Z2735⟩⟩,⟨⟨Z292,(R Z4464 u124 124),Z292,Z292⟩,⟨Z1076,(R (R Z5336 u93 93) u117 117),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R (R Z5831 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),Z6640,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4973 u93 93) u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5435,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u75 Z2224 75),Z6002,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3452,Z6856,Z3452,Z3452⟩⟩,⟨⟨(R Z701 u94 94),(R Z5098 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1606,(R Z5561 u93 93),Z1606,Z1606⟩,⟨Z2459,Z6264,Z2459,Z2459⟩,⟨Z3718,(R Z7437 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4221,(R Z7832 u52 52),(R u1 Z37 1)⟩,⟨Z943,Z5240,Z943,Z943⟩,⟨Z1902,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1902,Z1902⟩,⟨(R Z2850 u63 63),(R Z6502 u88 88),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4709 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5368,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2071,(R (R Z5855 u114 114) u124 124),Z2071,Z2071⟩,⟨(R u121 Z3060 121),Z6676,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 (R u75 Z525 75) 76),Z5012,(R u76 (R u75 Z525 75) 76),(R u76 (R u75 Z525 75) 76)⟩,⟨(R u28 Z1396 28),Z5468,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u36 Z2259 36),Z6031,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3522,Z6885,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z746 71),(R Z5125 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z5599,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2506 u128 128),Z6320,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3780,(R Z7582 u88 88),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4300 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z972 28),(R Z5288 u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1954,(R (R Z5777 u114 114) u124 124),Z1954,Z1954⟩,⟨Z2907,Z6570,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z339 7),Z4924,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R Z5389 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z5878,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z6710 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5052 u117 117) u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1464,(R (R Z5497 u114 114) u124 124),Z1464,Z1464⟩,⟨Z2342,Z6074,Z2342,Z2342⟩,⟨Z3586,Z6923,Z3586,Z3586⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5164 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1724 36),Z5617,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2631,(R Z6360 u88 88),Z2631,Z2631⟩,⟨Z3827,Z7656,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4368 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5317,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z1977,(R (R Z5803 u114 114) u117 117),Z1977,Z1977⟩,⟨(R u57 Z2948 57),Z6608,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4947,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5410 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,Z5966,Z2180,Z2180⟩,⟨Z3355,Z6814,Z3355,Z3355⟩⟩,⟨⟨(R Z650 u93 93),Z5078,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1554,(R Z5518 u93 93),Z1554,Z1554⟩,⟨Z2401,Z6148,Z2401,Z2401⟩,⟨Z3658,Z7064,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z847 65),(R Z5194 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1802,Z5635,Z1802,Z1802⟩,⟨Z2656,(R Z6406 u88 88),Z2656,Z2656⟩,⟨Z3874,Z7769,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4124,Z7800,(R u65 Z21 65)⟩,⟨Z904,(R Z5225 u93 93),Z904,Z904⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5719 u114 114),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R Z2744 u54 54),Z6464,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z296,(R Z4584 u124 124),Z296,Z296⟩,⟨Z1081,Z5342,Z1081,Z1081⟩,⟨(R u71 Z2023 71),(R (R Z5836 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6648 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z478 76),Z4980,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1346 28),Z5440,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u75 Z2235 75),Z6010,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3472,(R Z6861 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z705,(R Z5107 u93 93),Z705,Z705⟩,⟨(R u28 Z1611 28),(R (R Z5570 u93 93) u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6280,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3735,(R Z7488 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4249 u63 63) u127 127),(R Z7848 u52 52),(R u1 Z41 1)⟩,⟨Z950,Z5244,Z950,Z950⟩,⟨(R Z1921 u117 117),Z5754,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6510 u88 88),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4905,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z5373,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u100 100),(R (R Z5860 u114 114) u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3124,Z6686,Z3124,Z3124⟩⟩,⟨⟨(R u75 Z535 75),Z5024,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u28 Z1403 28),Z5476,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u76 Z2281 76),Z6042,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3546,Z6889,Z3546,Z3546⟩⟩,⟨⟨Z758,(R Z5142 u114 114),Z758,Z758⟩,⟨(R u65 Z1694 65),Z5605,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6330,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3786,Z7605,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4311 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z978 28),(R (R Z5297 u63 63) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1961,(R (R Z5782 u63 63) u127 127),Z1961,Z1961⟩,⟨(R (R Z2928 u88 88) u128 128),Z6580,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4931 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1195,(R Z5395 u124 124),Z1195,Z1195⟩,⟨(R u121 Z2126 121),Z5899,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z6726,Z3322,Z3322⟩⟩,⟨⟨Z609,(R (R (R Z5056 u63 63) u124 124) u127 127),Z609,Z609⟩,⟨Z1472,(R (R Z5504 u117 117) u124 124),Z1472,Z1472⟩,⟨Z2347,Z6084,Z2347,Z2347⟩,⟨Z3609,(R Z6957 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5171 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1743,(R Z5621 u117 117),Z1743,Z1743⟩,⟨(R Z2637 u52 52),Z6374,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3835,Z7679,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4393 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1034,(R Z5321 u114 114),Z1034,Z1034⟩,⟨(R u7 Z1987 7),(R (R Z5810 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6616,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4952 u93 93),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u121 Z1270 121),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,Z5974,Z2187,Z2187⟩,⟨Z3375,Z6821,Z3375,Z3375⟩⟩,⟨⟨Z654,(R Z5082 u114 114),Z654,Z654⟩,⟨Z1574,(R Z5534 u93 93),Z1574,Z1574⟩,⟨(R Z2426 u63 63),(R Z6162 u52 52),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3666,Z7142,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z854 65),Z5199,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5640 u114 114),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2660,Z6420,Z2660,Z2660⟩,⟨Z3878,(R Z7774 u52 52),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4171,(R Z7810 u52 52),(R u65 Z29 65)⟩,⟨(R Z914 u114 114),(R (R Z5231 u93 93) u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1885,(R Z5736 u124 124),Z1885,Z1885⟩,⟨(R (R Z2821 u114 114) u117 117),Z6474,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4633 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1098 u54 54),(R Z5346 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u36 Z2042 36),(R Z5845 u124 124),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3020 57),Z6656,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4984,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u75 Z1379 75),(R Z5458 u114 114),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u36 Z2244 36),Z6018,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3500,(R Z6867 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5114 u63 63) u93 93) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1618 28),(R (R Z5577 u93 93) u117 117),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2487,Z6294,Z2487,Z2487⟩,⟨Z3756,(R Z7510 u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4261,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R (R Z5267 u63 63) u127 127),Z961,Z961⟩,⟨Z1925,(R Z5759 u124 124),Z1925,Z1925⟩,⟨(R Z2876 u127 127),(R Z6518 u88 88),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4912,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R Z5380 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u100 100),(R (R Z5864 u117 117) u124 124),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6695 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R Z5040 u124 124),(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨(R u28 Z1412 28),(R Z5484 u117 117),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2308,Z6050,Z2308,Z2308⟩,⟨Z3551,Z6894,Z3551,Z3551⟩⟩,⟨⟨(R Z779 u12 12),Z5148,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),Z5609,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6340,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3805,Z7623,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4328,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u28 Z987 28),(R (R Z5306 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1968,(R (R Z5787 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u57 Z2939 57),Z6588,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4937,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1202,Z5400,Z1202,Z1202⟩,⟨Z2145,Z5926,Z2145,Z2145⟩,⟨Z3327,Z6764,Z3327,Z3327⟩⟩,⟨⟨Z621,Z5065,Z621,Z621⟩,⟨(R u62 Z1510 62),(R Z5510 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2384 126),(R Z6096 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3620,(R (R Z6990 u52 52) u88 88),Z3620,Z3620⟩⟩,⟨⟨Z811,(R (R Z5181 u114 114) u124 124),Z811,Z811⟩,⟨(R (R Z1761 u100 100) u114 114),Z5625,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2645,Z6382,Z2645,Z2645⟩,⟨Z3859,(R Z7698 u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z268,Z4432,Z268,Z268⟩,⟨Z1046,(R (R Z5326 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R (R (R Z5816 u63 63) u124 124) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z6624 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z447,(R Z4964 u124 124),Z447,Z447⟩,⟨Z1288,(R Z5418 u93 93),Z1288,Z1288⟩,⟨Z2200,Z5982,Z2200,Z2200⟩,⟨Z3386,(R Z6834 u88 88),Z3386,Z3386⟩⟩,⟨⟨Z666,(R Z5086 u124 124),Z666,Z666⟩,⟨Z1584,(R Z5544 u93 93),Z1584,Z1584⟩,⟨Z2434,Z6236,Z2434,Z2434⟩,⟨Z3675,(R Z7170 u52 52),Z3675,Z3675⟩⟩,⟨⟨Z871,Z5203,Z871,Z871⟩,⟨(R u36 Z1819 36),(R Z5645 u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2699,Z6430,Z2699,Z2699⟩,⟨Z4052,Z7781,Z4052,Z4052⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36041 ok36041)
