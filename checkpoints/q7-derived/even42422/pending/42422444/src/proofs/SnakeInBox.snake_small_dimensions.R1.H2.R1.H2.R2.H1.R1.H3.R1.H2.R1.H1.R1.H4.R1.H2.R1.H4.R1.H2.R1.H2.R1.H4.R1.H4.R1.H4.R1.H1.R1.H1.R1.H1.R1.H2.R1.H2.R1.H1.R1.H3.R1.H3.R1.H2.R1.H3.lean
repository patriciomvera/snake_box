import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s25975 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13690830888) (lf 90117) (lf 90117)) (node (lf 4362477609) (lf 9150593979034708475980) (lf 4362477609) (lf 4362477609)) (node (lf 15101272265) (lf 7969732107153134878732) (lf 15101272265) (lf 15101272265)) (lf 3195163)) (node (node (lf 253963) (lf 126455380754476) (lf 253963) (lf 253963)) (node (lf 1432179870104207390) (lf 1130517864806744072) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 15772459235) (lf 855785095008075808) (lf 15772459235) (lf 15772459235)) (lf 3277145)) (node (node (lf 119857237680274) (lf 8486340043499488362550) (lf 119857237680274) (lf 119857237680274)) (node (lf 15503794375) (lf 1130507970812559392) (lf 15503794375) (lf 15503794375)) (lf 893005) (lf 981870486713860124)) (node (node (lf 94569074278532) (lf 9150593969139103825978) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465225) (lf 1130534363252768862) (lf 5436465225) (lf 5436465225)) (lf 2023607) (lf 9150593952646429409308))) (node (node (node (lf 1089541) (lf 1053967664244621352) (lf 1089541) (lf 1089541)) (node (lf 1387172460461703188) (lf 8634085149367948017748) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029675162) (lf 7674539170375017906196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260711)) (node (node (lf 1812127763) (lf 1026922976333217844) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389089) (lf 936825696159399948) (lf 106115691389089) (lf 106115691389089)) (node (lf 7449927779) (lf 7969930278730879074340) (lf 7449927779) (lf 7449927779)) (lf 3424613)) (node (node (lf 88521223348365) (lf 8265060179407863906358) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912455614601) (lf 1130507971215212582) (lf 114912455614601) (lf 114912455614601)) (lf 16040935654) (lf 1035913683047710748)) (node (node (lf 22542605918217) (lf 7822338327135587500096) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698586323) (lf 828752500516749320) (lf 14698586323) (lf 14698586323)) (lf 2105595) (lf 1035922479140667432))) (node (node (node (lf 1351813) (lf 100067101294636) (lf 1351813) (lf 1351813)) (node (lf 1107989974287311026) (lf 9150621008329054142554) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 12913153249393756454942) (lf 972862187813158934) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522869)) (node (node (lf 14295408773) (lf 13422362676) (lf 14295408773) (lf 14295408773)) (node (lf 14161600707) (lf 1130517865612050452) (lf 14161600707) (lf 14161600707)) (node (lf 843849) (lf 7969849220534656024624) (lf 843849) (lf 843849)) (lf 3408249)) (node (node (lf 53330676293663) (lf 7379562422871689527354) (lf 53330676293663) (lf 53330676293663)) (node (lf 1053962173263995074) (lf 101166881923120) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 679987) (lf 8043618171436002656284)) (node (node (lf 26941055131661) (lf 9150593972437638709312) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832803989) (lf 855785093397463048) (lf 14832803989) (lf 14832803989)) (lf 17248821441) (lf 864791188308672552))) (node (node (node (lf 1155085) (lf 7822338316140471222316) (lf 1155085) (lf 1155085)) (node (lf 9224227824150620029082) (lf 128658296356966) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025179297) (lf 972862187813290010) (lf 123710025179297) (lf 123710025179297)) (lf 3506497)) (node (node (lf 118757994430600) (lf 1035951066443415604) (lf 118757994430600) (lf 118757994430600)) (node (lf 14295867525) (lf 138004682096662) (lf 14295867525) (lf 14295867525)) (node (lf 59930565173291) (lf 7969930293024530235454) (lf 59930565173291) (lf 59930565173291)) (lf 837769590141796359)) (node (node (lf 2886000675) (lf 8265060181606887161914) (lf 2886000675) (lf 2886000675)) (node (lf 13758980237) (lf 1130517868430622782) (lf 13758980237) (lf 13758980237)) (lf 991349) (lf 8486403079600620503068)) (node (node (lf 1062946280693858444) (lf 8634085142770878251080) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769417) (lf 7010429357724455305228) (lf 66526963769417) (lf 66526963769417)) (lf 3178765) (lf 900825483422728232)))) (node (node (node (node (lf 286731) (lf 1035944469373550632) (lf 286731) (lf 286731)) (node (lf 1466419) (lf 9150611993433217990732) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 7010555458514021908492) (lf 52232909905947) (lf 52232909905947)) (lf 3375389)) (node (node (lf 2214731789) (lf 900819985864507444) (lf 2214731789) (lf 2214731789)) (node (lf 12953575607) (lf 137998104707084) (lf 12953575607) (lf 12953575607)) (node (lf 15504007363) (lf 972878685319921696) (lf 15504007363) (lf 15504007363)) (lf 3473755)) (node (node (lf 1286173) (lf 7379562420672666271798) (lf 1286173) (lf 1286173)) (node (lf 48933703852103) (lf 1130525562998865952) (lf 48933703852103) (lf 48933703852103)) (lf 7315497005) (lf 1053928081825529884)) (node (node (lf 125355869642884) (lf 125356808634426) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436448785) (lf 7969624018563054534664) (lf 5436448785) (lf 5436448785)) (lf 1153058410315284664) (lf 125354795368476))) (node (node (node (lf 1409392645) (lf 1117019159478976552) (lf 1409392645) (lf 1409392645)) (node (lf 34638307680279) (lf 8634103163766457532500) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853205) (lf 7969714097152671875092) (lf 14832853205) (lf 14832853205)) (lf 3260715)) (node (node (lf 12013756563) (lf 918839882200645684) (lf 12013756563) (lf 12013756563)) (node (lf 106115288670369) (lf 1130534357749841932) (lf 106115288670369) (lf 106115288670369)) (node (lf 127008828350631) (lf 828759099599880230) (lf 127008828350631) (lf 127008828350631)) (lf 3178857)) (node (node (lf 8117414157133615890572) (lf 9150539923744552026166) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663051) (lf 1130517866820010022) (lf 1663051) (lf 1663051)) (lf 7449747505) (lf 6863008536317934354460)) (node (node (lf 2751782921) (lf 9150503900445091135552) (lf 2751782921) (lf 2751782921)) (node (lf 1728707) (lf 8191093033839028895752) (lf 1728707) (lf 1728707)) (lf 2105581) (lf 100059182432296))) (node (node (node (lf 581639) (lf 8633913990591875072044) (lf 581639) (lf 581639)) (node (lf 12953526455) (lf 136354072559706) (lf 12953526455) (lf 12953526455)) (node (lf 15034212570) (lf 111055640805398) (lf 15034212570) (lf 15034212570)) (lf 3522871)) (node (node (lf 1252030384766599174) (lf 1117004865827602484) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 14295834819) (lf 137999446966294) (lf 14295834819) (lf 14295834819)) (node (lf 991333) (lf 8781623053369664536624) (lf 991333) (lf 991333)) (lf 3539321)) (node (node (lf 53330676293649) (lf 8412580091001303466042) (lf 53330676293649) (lf 53330676293649)) (node (lf 1053962173263995074) (lf 1130514568956166192) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 2007251) (lf 9150422815860589019164)) (node (node (lf 59926672416781) (lf 125357211287616) (lf 59926672416781) (lf 59926672416781)) (node (lf 14967005383) (lf 7969849198544423469064) (lf 14967005383) (lf 14967005383)) (lf 3260675) (lf 1035927976698888232))) (node (node (node (lf 81000833945388945089052676) (lf 9150503889449974857772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953559227) (lf 1130480481410842632) (lf 12953559227) (lf 12953559227)) (node (lf 9445746397716005191888) (lf 972878684917268506) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227975)) (node (node (lf 1269787) (lf 15301640244) (lf 1269787) (lf 1269787)) (node (lf 954875284611940484) (lf 1130500273828397082) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 109412288176133265261609034) (lf 7969930297422576746566) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 14227767303)) (node (node (lf 12013838499) (lf 8043735281518988918842) (lf 12013838499) (lf 12013838499)) (node (lf 8707854109071898132620) (lf 1130514570432561222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2040053) (lf 9150503880653881835548)) (node (node (lf 1450151) (lf 9150611991234194735176) (lf 1450151) (lf 1450151)) (node (lf 16711885013) (lf 7969660049559096819724) (lf 16711885013) (lf 16711885013)) (lf 3293453) (lf 1035933474257109032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026940568519524392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550856883) (lf 126457528238156) (lf 12550856883) (lf 12550856883)) (node (lf 12765696389844702937114) (lf 972878683977744396) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3490077)) (node (node (lf 3288473609) (lf 1008906378532012084) (lf 3288473609) (lf 3288473609)) (node (lf 35738356162593) (lf 1130494775330652172) (lf 35738356162593) (lf 35738356162593)) (node (lf 8634112179769926238370) (lf 7674593222366639472676) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277151)) (node (node (lf 18143888187405) (lf 105565330604086) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964745) (lf 792723702625468452) (lf 48933166964745) (lf 48933166964745)) (lf 15906676941) (lf 7379472334386467536924)) (node (node (lf 10847144904496058220550) (lf 128655343566906) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 123159329734856) (lf 7674539163777948139528) (lf 123159329734856) (lf 123159329734856)) (lf 1007723) (lf 128653330300956))) (node (node (node (lf 10000343173) (lf 16643981352) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503578646) (lf 126458065109076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305037) (lf 7969849205141493235732) (lf 15101305037) (lf 15101305037)) (lf 3522861)) (node (node (lf 29139004465157) (lf 1053947873035026484) (lf 29139004465157) (lf 29139004465157)) (node (lf 9445602263833815416992) (lf 1130494775867523092) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1071983720075411622) (lf 8781505954281794551846) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408241)) (node (node (lf 6375612447) (lf 9150566945342316298294) (lf 6375612447) (lf 6375612447)) (node (lf 58829979607107) (lf 138000520839210) (lf 58829979607107) (lf 58829979607107)) (lf 1657385143260282928) (lf 7822239228152575868956)) (node (node (lf 3288670217) (lf 8634031095177303195712) (lf 3288670217) (lf 3288670217)) (node (lf 1744981) (lf 7674593206973476683784) (lf 1744981) (lf 1744981)) (lf 2007261) (lf 116553870114856))) (node (node (node (lf 79791760605864921497911300) (lf 8412580083304722071596) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 136352328261814) (lf 126458870415456) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332689952801) (lf 972881979022753814) (lf 53332689952801) (lf 53332689952801)) (lf 3522875)) (node (node (lf 12416458901) (lf 1117009263874179124) (lf 12416458901) (lf 12416458901)) (node (lf 15369674947) (lf 138000520839190) (lf 15369674947) (lf 15369674947)) (node (lf 8120999977) (lf 936857586492899398) (lf 8120999977) (lf 8120999977)) (lf 3391869)) (node (node (lf 10625756967207516225552) (lf 105565599039546) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 59928551710733) (lf 104465953677374) (lf 59928551710733) (lf 59928551710733)) (lf 2023603) (lf 8043645193033766928412)) (node (node (lf 11068532859376786243596) (lf 136352327729216) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 135254830153938) (lf 7969930263337716285448) (lf 135254830153938) (lf 135254830153938)) (lf 3482023) (lf 918836583665713192))) (node (node (node (lf 112711552835717) (lf 116559775957036) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953559197) (lf 1130491476527284232) (lf 12953559197) (lf 12953559197)) (node (lf 9445746397715736690848) (lf 8191327230915257237530) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3490125)) (node (node (lf 85232590831888008332066826) (lf 16643981364) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026937276964864132) (lf 1130514567479771162) (lf 1026937276964864132) (lf 1026937276964864132)) (lf 1126029664987136202) (lf 15704342535)) (node (node (lf 1017911383462019235) (lf 9150539925943575281722) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 7449747535) (lf 1130517869235929162) (lf 7449747535) (lf 7449747535)) (lf 8121147495) (lf 9150539909450900865052)) (node (node (lf 1958055) (lf 128656283091016) (lf 1958055) (lf 1958055)) (node (lf 1843417) (lf 6051225687487578062860) (lf 1843417) (lf 1843417)) (lf 3260687) (lf 1035937872303685672)))) (node (node (node (node (lf 1335443) (lf 1026943867054456872) (lf 1335443) (lf 1335443)) (node (lf 12550824083) (lf 8412697198885266473044) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 693635708220522516) (lf 122610245066955) (lf 122610245066955)) (lf 3244321)) (node (node (lf 5436219409) (lf 864793387331960884) (lf 5436219409) (lf 5436219409)) (node (lf 175926222913568) (lf 101164466003980) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789605) (lf 7969786163542802956324) (lf 15369789605) (lf 15369789605)) (lf 3440993)) (node (node (lf 1279039888305586188) (lf 8486403093894271664182) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5436416009) (lf 1130534359360454692) (lf 5436416009) (lf 5436416009)) (lf 1957999) (lf 819740897712701468)) (node (node (lf 127005875298467) (lf 8265042170506912530496) (lf 127005875298467) (lf 127005875298467)) (node (lf 15034097864) (lf 6493974564656153624584) (lf 15034097864) (lf 15034097864)) (lf 2056411) (lf 864785690750451752))) (node (node (node (lf 11074117765) (lf 1053936877918650412) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091751) (lf 9150593986731289870426) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832738461) (lf 8191327227616722354196) (lf 14832738461) (lf 14832738461)) (lf 3391797)) (node (node (lf 14295408787) (lf 981894675969933364) (lf 14295408787) (lf 14295408787)) (node (lf 1663171) (lf 101165002874900) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 909831583300042794) (lf 843877) (lf 843877)) (lf 3391859)) (node (node (lf 4228112407) (lf 125356540198966) (lf 4228112407) (lf 4228112407)) (node (lf 120410282221763) (lf 138002265882666) (lf 120410282221763) (lf 120410282221763)) (lf 1007699) (lf 100066027552796)) (node (node (lf 10994736881380184383498) (lf 8412697187890150195264) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1531287650685304852) (lf 828759097586614280) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 1810621) (lf 126450682724392))) (node (node (node (lf 106507) (lf 8265042159511796252716) (lf 106507) (lf 106507)) (node (lf 11585104751532957909018) (lf 126459138850916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457250336) (lf 7010483408616565243930) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3350935)) (node (node (lf 14563942537) (lf 1053962166686400564) (lf 14563942537) (lf 14563942537)) (node (lf 15369674953) (lf 138002265882646) (lf 15369674953) (lf 15369674953)) (node (lf 8120770601) (lf 1071971072872398928) (lf 8120770601) (lf 8120770601)) (lf 3506557)) (node (node (lf 15101075617) (lf 8486403096093294919738) (lf 15101075617) (lf 15101075617)) (node (lf 1495254455284244492) (lf 138003608961118) (lf 1495254455284244492) (lf 1495254455284244492)) (lf 1859795) (lf 9150449837458353291292)) (node (node (lf 130304007577741) (lf 8634031099575349706824) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 6124985642184786214924) (lf 1777753) (lf 1777753)) (lf 3211529) (lf 1035930175722176552))) (node (node (node (lf 112161729912964) (lf 123156845821996) (lf 112161729912964) (lf 112161729912964)) (node (lf 35738356244535) (lf 1130500272620437512) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 6494001599448057430048) (lf 7181475939) (lf 7181475939)) (lf 3424597)) (node (node (lf 120407060603027) (lf 7822257256844736544822) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217785703672605851654) (lf 137999447048224) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315742821) (lf 837755296490520604)) (node (node (lf 55528894308389) (lf 8634058113476532584506) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989319) (lf 972891876976427088) (lf 6375989319) (lf 6375989319)) (lf 2040055) (lf 119857237147676)) (node (node (lf 35737416605737) (lf 9150539935839179931724) (lf 35737416605737) (lf 35737416605737)) (node (lf 136904298930389) (lf 828750301761896460) (lf 136904298930389) (lf 136904298930389)) (lf 3227927) (lf 1008918473160097832))))) (node (node (node (node (node (lf 155653) (lf 981901273039798312) (lf 155653) (lf 155653)) (node (lf 11215908654132547092496) (lf 123158993305676) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 16711950553) (lf 6494001588452941152268) (lf 16711950553) (lf 16711950553)) (lf 3244315)) (node (node (lf 647199) (lf 9150638997438796218412) (lf 647199) (lf 647199)) (node (lf 1432179320012849182) (lf 1130525561388253192) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 15369789635) (lf 891813892027105312) (lf 15369789635) (lf 15369789635)) (lf 3359067)) (node (node (lf 119859250954395) (lf 8633913996089433210934) (lf 119859250954395) (lf 119859250954395)) (node (lf 15503777987) (lf 1130512368859136032) (lf 15503777987) (lf 15503777987)) (lf 892973) (lf 1008892084880736284)) (node (node (lf 125355869642914) (lf 123157785346106) (lf 125355869642914) (lf 125355869642914)) (node (lf 53331750395977) (lf 5460866824533992112136) (lf 53331750395977) (lf 53331750395977)) (lf 2039929) (lf 123155772080156))) (node (node (node (lf 872488965) (lf 1117018059967332392) (lf 872488965) (lf 872488965)) (node (lf 11363716796102272647188) (lf 9150593983432754987092) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224362949183415074970) (lf 7969687075554907602964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309863)) (node (node (lf 10403094675) (lf 1116994970222805044) (lf 10403094675) (lf 10403094675)) (node (lf 141300197744825) (lf 936825696562053132) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927719) (lf 8191327236412815376420) (lf 7449927719) (lf 7449927719)) (lf 3457381)) (node (node (lf 8117414157133615939732) (lf 9150503894947532996662) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14027399305) (lf 1130512369261789222) (lf 14027399305) (lf 14027399305)) (lf 7449976913) (lf 1053928081825628188)) (node (node (lf 2751782949) (lf 8412634137495366893632) (lf 2751782949) (lf 2751782949)) (node (lf 14295916739) (lf 7010501413119470108680) (lf 14295916739) (lf 14295916739)) (lf 2056429) (lf 1053936877918584872))) (node (node (node (lf 73735) (lf 7084387488397454164012) (lf 73735) (lf 73735)) (node (lf 1107986675685277862) (lf 126458467762266) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1576312652513787934) (lf 999883785980035094) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3359031)) (node (node (lf 954848892909928580) (lf 1008918473160097844) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235342531) (lf 1130525562193559572) (lf 15235342531) (lf 15235342531)) (node (lf 843817) (lf 7969903263730184568880) (lf 843817) (lf 843817)) (lf 3424633)) (node (node (lf 35736342732817) (lf 7527136375461634375738) (lf 35736342732817) (lf 35736342732817)) (node (lf 119860459299010) (lf 138001058758704) (lf 119860459299010) (lf 119860459299010)) (lf 111830139851395718072385586) (lf 8264979100320919928860)) (node (node (lf 24741897609229) (lf 123158187999296) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 891813890416492552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141303889002688) (lf 900819985864507432))) (node (node (node (lf 24740152582149) (lf 8265060173910305767468) (lf 24740152582149) (lf 24740152582149)) (node (lf 1126004373065261210) (lf 136354877866086) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 141302345490641) (lf 7969786158045244817434) (lf 141302345490641) (lf 141302345490641)) (lf 3522881)) (node (node (lf 118759605141652) (lf 1117015860944044084) (lf 118759605141652) (lf 118759605141652)) (node (lf 15369609349) (lf 1130491477735243802) (lf 15369609349) (lf 15369609349)) (node (lf 59930564976683) (lf 8191327250706466537534) (lf 59930564976683) (lf 59930564976683)) (lf 864793387331960839)) (node (node (lf 3422871587) (lf 8412634134196832010298) (lf 3422871587) (lf 3422871587)) (node (lf 15906513101) (lf 1130522266477199422) (lf 15906513101) (lf 15906513101)) (lf 958565) (lf 9150485866255372320796)) (node (node (lf 1062952877965025420) (lf 9150593976835685220424) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1549304248956297288) (lf 7305577262904345001996) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3195149) (lf 918839882200645672)))) (node (node (node (node (lf 286739) (lf 1053958868151468072) (lf 286739) (lf 286739)) (node (lf 3691421747) (lf 125358016593996) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 7969786150348663422988) (lf 52232909840411) (lf 52232909840411)) (lf 3391773)) (node (node (lf 3288473613) (lf 918834384642424884) (lf 3288473613) (lf 3288473613)) (node (lf 12819325111) (lf 1130488178260787212) (lf 12819325111) (lf 12819325111)) (node (lf 15504007331) (lf 7969849211738563002400) (lf 15504007331) (lf 15504007331)) (lf 3490139)) (node (node (lf 18143888236565) (lf 7527136373262611120182) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436416071) (lf 1130534359092019232) (lf 5436416071) (lf 5436416071)) (lf 15906726117) (lf 1116978477548240924)) (node (node (lf 56628540153895) (lf 8634112156672061128762) (lf 56628540153895) (lf 56628540153895)) (node (lf 6510223433) (lf 5682263782215928414216) (lf 6510223433) (lf 6510223433)) (lf 9445854497302812229816) (lf 9150620974244193681436))) (node (node (node (lf 2483134469) (lf 15435874344) (lf 2483134469) (lf 2483134469)) (node (lf 34638307581975) (lf 9150611997831264501844) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 972858889278406676) (lf 14832853197) (lf 14832853197)) (lf 3309867)) (node (node (lf 14161240211) (lf 981890277923356724) (lf 14161240211) (lf 14161240211)) (node (lf 9445602264933595545776) (lf 137998641578004) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805189808295) (lf 7010555472807673069606) (lf 135805189808295) (lf 135805189808295)) (lf 3359083)) (node (node (lf 2214846491) (lf 116560447045686) (lf 2214846491) (lf 2214846491)) (node (lf 58829174317131) (lf 1130522264866586662) (lf 58829174317131) (lf 58829174317131)) (lf 892977) (lf 7084369465202851627036)) (node (node (lf 26940786647049) (lf 112163071557696) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728659) (lf 6494001586253917896712) (lf 1728659) (lf 1728659)) (lf 2105565) (lf 102258474123304))) (node (node (node (lf 1122313) (lf 9150422824656682041388) (lf 1122313) (lf 1122313)) (node (lf 136902151184567) (lf 8634103170363527299168) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 118753161723926) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 1252030385236402182) (lf 13690830900) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 15369576643) (lf 137999715434518) (lf 15369576643) (lf 15369576643)) (node (lf 827465) (lf 891817192172601406) (lf 827465) (lf 827465)) (lf 3187075)) (node (node (lf 10625612834976808796176) (lf 8486367067296275890234) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128657491845314) (lf 1130517867491098672) (lf 128657491845314) (lf 128657491845314)) (lf 2056439) (lf 102265050841116)) (node (node (lf 59926403915789) (lf 9150620994035402981440) (lf 59926403915789) (lf 59926403915789)) (node (lf 16577716423) (lf 7674737322161552801800) (lf 16577716423) (lf 16577716423)) (lf 3318163) (lf 1053942375476805672))) (node (node (node (lf 81000834017446539126980612) (lf 112161729380396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685107373) (lf 1130484879457419272) (lf 12685107373) (lf 12685107373)) (node (lf 8302034753247350751392) (lf 7969849208440028119066) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293511)) (node (node (lf 50031738724379) (lf 15435874356) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026932878649868420) (lf 138001058578458) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 9224444023324234498250) (lf 8191327257303536304202) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 15033171975)) (node (node (lf 15235063971) (lf 8265096210403906191418) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 1130517868967493702) (lf 5436465227) (lf 5436465227)) (lf 2007269) (lf 112160655638556)) (node (node (lf 1564849) (lf 125357748158536) (lf 1564849) (lf 1564849)) (node (lf 1777877) (lf 8191020978444014092300) (lf 1777877) (lf 1777877)) (lf 3162383) (lf 1116998268757737512)))) (node (node (node (node (lf 1204357) (lf 1053962166686400552) (lf 1204357) (lf 1204357)) (node (lf 12282388643) (lf 9150639015030982262860) (lf 12282388643) (lf 12282388643)) (node (lf 12765696388194831515674) (lf 7969849200743446724620) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522845)) (node (node (lf 5435957257) (lf 1026920777309929524) (lf 5435957257) (lf 5435957257)) (node (lf 175926223028272) (lf 137998104870924) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 7969741127546529169444) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 1279039888305635348) (lf 7527172402059630149686) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4899528713) (lf 1130500274499485732) (lf 4899528713) (lf 4899528713)) (lf 15906676909) (lf 8412490002516081475612)) (node (node (lf 10847144912192706764806) (lf 136351925076026) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 123159329734856) (lf 7969687068957837836296) (lf 123159329734856) (lf 123159329734856)) (lf 1007707) (lf 136349911810076))) (node (node (node (lf 11074084997) (lf 819749693805723692) (lf 11074084997) (lf 11074084997)) (node (lf 11437512780695877238806) (lf 128657088397396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101304989) (lf 7969903248337021779988) (lf 15101304989) (lf 15101304989)) (lf 3178801)) (node (node (lf 46732801187861) (lf 1116998268757737524) (lf 46732801187861) (lf 46732801187861)) (node (lf 1597507) (lf 137998641741844) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 7969903258232626429990) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457393)) (node (node (lf 2080595991) (lf 119858981978166) (lf 2080595991) (lf 2080595991)) (node (lf 99739700883462732043010058) (lf 16845832234) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007735) (lf 8264961085922410414108)) (node (node (lf 58827831877675) (lf 9150539929242110165056) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972369429) (lf 7969741112153366380552) (lf 48933972369429) (lf 48933972369429)) (lf 2007229) (lf 119852807651368))) (node (node (node (lf 9740205152083120300038) (lf 9150449846254446313516) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1531963) (lf 128657893703776) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 999903577189629974) (lf 53332287299617) (lf 53332287299617)) (lf 3244351)) (node (node (lf 12416360585) (lf 14227767348) (lf 12416360585) (lf 12416360585)) (node (lf 14295867593) (lf 16845832214) (lf 14295867593) (lf 14295867593)) (node (lf 991305) (lf 972886383511928902) (lf 991305) (lf 991305)) (lf 3416479)) (node (node (lf 12953329821) (lf 7822320309438543102010) (lf 12953329821) (lf 12953329821)) (node (lf 1495254455284244554) (lf 138001461477438) (lf 1495254455284244554) (lf 1495254455284244554)) (lf 2056419) (lf 8265006121918684200988)) (node (node (lf 103915728511141) (lf 8486421118188385828936) (lf 103915728511141) (lf 103915728511141)) (node (lf 135254427451590) (lf 8191327221019652587528) (lf 135254427451590) (lf 135254427451590)) (lf 3547567) (lf 954865381221548072))) (node (node (node (lf 112711552966797) (lf 8486484153190006341676) (lf 112711552966797) (lf 112711552966797)) (node (lf 12684992669) (lf 1130493675550572552) (lf 12684992669) (lf 12684992669)) (node (lf 9445746396616225063072) (lf 8781623041275036631066) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3178833)) (node (node (lf 85232590957989897477251082) (lf 7084387493895012302902) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1630279) (lf 1130517866014703642) (lf 1630279) (lf 1630279)) (lf 1126030764498763978) (lf 774704900767809564)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 1130522267282505802) (lf 5302214727) (lf 5302214727)) (lf 8121147447) (lf 116558702215196)) (node (node (lf 1958079) (lf 136352864600136) (lf 1958079) (lf 1958079)) (node (lf 16711885001) (lf 693631311247785996) (lf 16711885001) (lf 16711885001)) (lf 3293455) (lf 1053952271081603112)))) (node (node (node (node (lf 1597587) (lf 1035951066443415592) (lf 1597587) (lf 1597587)) (node (lf 837769598262853778) (lf 119860995244116) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610245066907) (lf 720657306387398676) (lf 122610245066907) (lf 122610245066907)) (lf 3277089)) (node (node (lf 1204243) (lf 900822184887795764) (lf 1204243) (lf 1204243)) (node (lf 106115691421873) (lf 1130507969470382092) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676901) (lf 7969849213937586257956) (lf 15906676901) (lf 15906676901)) (lf 3490145)) (node (node (lf 88521223397525) (lf 8633977046484216512566) (lf 88521223397525) (lf 88521223397525)) (node (lf 5973286921) (lf 137999849701414) (lf 5973286921) (lf 5973286921)) (lf 7449960551) (lf 837755296490618908)) (node (node (lf 15503646887) (lf 8412616123096857378880) (lf 15503646887) (lf 15503646887)) (node (lf 1728595) (lf 7969714090555602108424) (lf 1728595) (lf 1728595)) (lf 2056379) (lf 954857684640038952))) (node (node (node (lf 1155205) (lf 1116987273641361452) (lf 1155205) (lf 1155205)) (node (lf 135802102669479) (lf 123159932829786) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 8781623037976501747732) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 117108525670547) (lf 1008916274136809524) (lf 117108525670547) (lf 117108525670547)) (node (lf 1728707) (lf 138001058529300) (lf 1728707) (lf 1728707)) (node (lf 8121016421) (lf 972888576092618794) (lf 8121016421) (lf 8121016421)) (lf 3424627)) (node (node (lf 6375596055) (lf 126456051843126) (lf 6375596055) (lf 6375596055)) (node (lf 129206375243971) (lf 138002668585002) (lf 129206375243971) (lf 129206375243971)) (lf 1007667) (lf 7084387479601361141788)) (node (node (lf 10994736881380117200906) (lf 8634058116775067467840) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1531287650886656020) (lf 7010555456314998652936) (lf 1531287650886656020) (lf 1531287650886656020)) (lf 9445858999802391134396) (lf 136347495333928))) (node (node (node (lf 221195) (lf 8486403088396713525292) (lf 221195) (lf 221195)) (node (lf 11585104749883086422042) (lf 9150639028225121796196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401054597152) (lf 7969714100451206758426) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375425)) (node (node (lf 14564139169) (lf 1117012562409111604) (lf 14564139169) (lf 14564139169)) (node (lf 14295834757) (lf 138002668584982) (lf 14295834757) (lf 14295834757)) (node (lf 13282196221107966115880) (lf 999917876880851032) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3539325)) (node (node (lf 123158188531868) (lf 9150485882748046737466) (lf 123158188531868) (lf 123158188531868)) (node (lf 14027432139) (lf 138004682702958) (lf 14027432139) (lf 14027432139)) (lf 1859763) (lf 105563585773596)) (node (node (lf 103915460010125) (lf 116561655005256) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287332425) (lf 666609713483513868) (lf 53332287332425) (lf 53332287332425)) (lf 3227913) (lf 1053944574500093992))) (node (node (node (lf 112161730035853) (lf 8634103141776224976940) (lf 112161730035853) (lf 112161730035853)) (node (lf 35738356244511) (lf 138001058430984) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181492323) (lf 7969741125347505913888) (lf 7181492323) (lf 7181492323)) (lf 3473749)) (node (node (lf 120409073885339) (lf 8043618185729653817398) (lf 120409073885339) (lf 120409073885339)) (node (lf 12027736546106405347334) (lf 1130500274231050272) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7315742797) (lf 864776894657396764)) (node (node (lf 55528894341157) (lf 9150566947541339553850) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731143) (lf 1130525566220091472) (lf 7449731143) (lf 7449731143)) (lf 16712130743) (lf 8412724189696705167388)) (node (node (lf 3288703017) (lf 116561923440716) (lf 3288703017) (lf 3288703017)) (node (lf 15101272277) (lf 7010483400919983849484) (lf 15101272277) (lf 15101272277)) (lf 3277079) (lf 1026932871938015272))))) (node (node (node (node (node (lf 286725) (lf 1008922871206674472) (lf 286725) (lf 286725)) (node (lf 12953460909) (lf 8486529206778466173004) (lf 12953460909) (lf 12953460909)) (node (lf 16711885001) (lf 7969741114352389636108) (lf 16711885001) (lf 16711885001)) (lf 3277083)) (node (node (lf 9961593097067841011718) (lf 128654404042796) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 106115691405495) (lf 1130534357481406472) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789603) (lf 909828290536620064) (lf 15369789603) (lf 15369789603)) (lf 3391835)) (node (node (lf 981886983818403986) (lf 9150422830154240180278) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 126457260597442) (lf 1130514567882424352) (lf 126457260597442) (lf 126457260597442)) (lf 7315693645) (lf 1026906483658653724)) (node (node (lf 125355399856260) (lf 8486529196882861523002) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436448841) (lf 6124949611188743929864) (lf 5436448841) (lf 5436448841)) (lf 1693419988264583256) (lf 8634103132980131954716))) (node (node (node (lf 1409359877) (lf 15301640232) (lf 1409359877) (lf 1409359877)) (node (lf 1387172460461588500) (lf 123159530176596) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956382669815962) (lf 8781343814799604269076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195179)) (node (node (lf 12013707411) (lf 12482723892) (lf 12013707411) (lf 12013707411)) (node (lf 141300197744817) (lf 1130517865075179532) (lf 141300197744817) (lf 141300197744817)) (node (lf 6912794663) (lf 909818389160345638) (lf 6912794663) (lf 6912794663)) (lf 3506533)) (node (node (lf 8117414157133615939724) (lf 112162400469046) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14564270217) (lf 1130514568285077542) (lf 14564270217) (lf 14564270217)) (lf 909393) (lf 1116978477548339228)) (node (node (lf 26940786663433) (lf 8486421113790339317824) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 7674584199774221926408) (lf 14295916691) (lf 14295916691)) (lf 2056413) (lf 1116987273641295912))) (node (node (node (lf 188423) (lf 7527109346167288709164) (lf 188423) (lf 188423)) (node (lf 1107989974287311014) (lf 9150639022727563657306) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1576312102422429726) (lf 972865486348091414) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3408183)) (node (node (lf 10256632915856606773254) (lf 1026932871938015284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161633475) (lf 1130534358286712852) (lf 14161633475) (lf 14161633475)) (node (lf 8121016393) (lf 7969930285327948841008) (lf 8121016393) (lf 8121016393)) (lf 3449251)) (node (node (lf 53328528777233) (lf 7822284280641524072506) (lf 53328528777233) (lf 53328528777233)) (node (lf 128656552321218) (lf 1130507971886301232) (lf 128656552321218) (lf 128656552321218)) (lf 2056437) (lf 8412553052910864777244)) (node (node (lf 26941055082509) (lf 8634103152771341254720) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564352199) (lf 936849886690279432) (lf 14564352199) (lf 14564352199)) (lf 3187075) (lf 954863182198259752))) (node (node (node (lf 42334217805837) (lf 8412634126500250615852) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126003273486450842) (lf 136355146301546) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025113761) (lf 855785094605422618) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)) (node (node (lf 118759605043336) (lf 15033172020) (lf 118759605043336) (lf 118759605043336)) (node (lf 15369674885) (lf 1130494776270176282) (lf 15369674885) (lf 15369674885)) (node (lf 61030076801067) (lf 8781623061066245931070) (lf 61030076801067) (lf 61030076801067)) (lf 1053947873035026439)) (node (node (lf 6644097059) (lf 9150503897146556252218) (lf 6644097059) (lf 6644097059)) (node (lf 14027432077) (lf 1130525565012131902) (lf 14027432077) (lf 14027432077)) (lf 958549) (lf 109961632350236)) (node (node (lf 1062952877763625100) (lf 123158724870216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101272277) (lf 7453151215494289850380) (lf 15101272277) (lf 15101272277)) (lf 3244301) (lf 954868679756480552)))) (node (node (node (node (lf 548883) (lf 1117009263874179112) (lf 548883) (lf 548883)) (node (lf 3959857203) (lf 8634112166567665778764) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844703002698) (lf 855785093665898508) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3440925)) (node (node (lf 5435957261) (lf 954863182198259764) (lf 5435957261) (lf 5435957261)) (node (lf 105565935583414) (lf 1130491476795719692) (lf 105565935583414) (lf 105565935583414)) (node (lf 15772442819) (lf 6494001601647080685604) (lf 15772442819) (lf 15772442819)) (lf 3211615)) (node (node (lf 18143888236557) (lf 7822284278442500816950) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453641) (lf 1130494776941264932) (lf 44535120453641) (lf 44535120453641)) (lf 15906726093) (lf 10469310492)) (node (node (lf 56628540137507) (lf 126456320278586) (lf 56628540137507) (lf 56628540137507)) (node (lf 101553310987325458780586000) (lf 7969660047360073564168) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1121531563521802424) (lf 126454307012636))) (node (node (node (lf 2483200005) (lf 1117021358502264872) (lf 2483200005) (lf 2483200005)) (node (lf 65425170161687) (lf 125358553464916) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832853149) (lf 7969786154746709934100) (lf 14832853149) (lf 14832853149)) (lf 3440941)) (node (node (lf 945853788618653843) (lf 1008911876090232884) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 9445602264933595545760) (lf 1130488178797658132) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108016365720846534) (lf 7969786164642314584102) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457387)) (node (node (lf 2214846487) (lf 8265123229802647207990) (lf 2214846487) (lf 2214846487)) (node (lf 58829979623499) (lf 1130525563401519142) (lf 58829979623499) (lf 58829979623499)) (lf 7315529777) (lf 7379517370382741323804)) (node (node (lf 3288670245) (lf 8265096213702441074752) (lf 3288670245) (lf 3288670245)) (node (lf 14698569923) (lf 828753600028393480) (lf 14698569923) (lf 14698569923)) (lf 2105533) (lf 105557411659816))) (node (node (node (lf 9740061023700435124228) (lf 102266124582956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16711622839) (lf 9150612004428334268512) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018385) (lf 972874282441244694) (lf 53332690018385) (lf 53332690018385)) (lf 3391803)) (node (node (lf 10256632915856606773254) (lf 1008922871206674484) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14295867587) (lf 137999849668630) (lf 14295867587) (lf 14295867587)) (node (lf 827433) (lf 936853188446388286) (lf 827433) (lf 827433)) (lf 3219847)) (node (node (lf 10625756950164884652048) (lf 8633941019886220738618) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1679437) (lf 1130525564072607792) (lf 1679437) (lf 1679437)) (lf 2023651) (lf 7379562406379015110684)) (node (node (lf 11068532859376786292772) (lf 126456722931776) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1108007568621060294) (lf 7969885227341442498568) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3416479) (lf 12214255656))) (node (node (node (lf 95118293049477) (lf 8634031084182186917932) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685107357) (lf 137997836271624) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397716005191840) (lf 8191210137324945391642) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195211)) (node (node (lf 50031738740763) (lf 1117021358502264884) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026937276696379524) (lf 1130507970409906202) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 1126030764565946594) (lf 8781623067663315697738) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 15301640199)) (node (node (lf 12013854883) (lf 8412670162993851039802) (lf 12013854883) (lf 12013854883)) (node (lf 5436465223) (lf 1130525565549002822) (lf 5436465223) (lf 5436465223)) (lf 2007253) (lf 8412670146501176623132)) (node (node (lf 1958065) (lf 9150620998433449492552) (lf 1958065) (lf 1958065)) (node (lf 15101272265) (lf 8781316788803793485836) (lf 15101272265) (lf 15101272265)) (lf 3211535) (lf 12885426216)))) (node (node (node (node (lf 1335429) (lf 1117012562409111592) (lf 1335429) (lf 1335429)) (node (lf 12282388627) (lf 128656551526476) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 8191327223218675843084) (lf 122610379350219) (lf 122610379350219)) (lf 3178785)) (node (node (lf 3288604689) (lf 1053942375476805684) (lf 3288604689) (lf 3288604689)) (node (lf 175926223028256) (lf 792710508485935116) (lf 175926223028256) (lf 175926223028256)) (node (lf 7315693605) (lf 8191102056431446442020) (lf 7315693605) (lf 7315693605)) (lf 3342687)) (node (node (lf 1279039888305635340) (lf 7822320307239519846454) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5973352521) (lf 1130507971080994852) (lf 5973352521) (lf 5973352521)) (lf 15906480301) (lf 8633850931400998748188)) (node (node (lf 10847144912192639614982) (lf 7527172407557188288576) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027423944) (lf 6051252706886319079432) (lf 14027423944) (lf 14027423944)) (lf 1007675) (lf 94561490010152))) (node (node (node (lf 1122437) (lf 864785690750517292) (lf 1122437) (lf 1122437)) (node (lf 105015777091763) (lf 136353669906516) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832804045) (lf 8781559987581718446100) (lf 14832804045) (lf 14832804045)) (lf 3244337)) (node (node (lf 46732801122309) (lf 12885426228) (lf 46732801122309) (lf 46732801122309)) (node (lf 5033746499) (lf 792714906532446228) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720617126) (lf 8191327237512327004198) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3482023)) (node (node (lf 4228112411) (lf 9150593966940080570422) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385855918090) (lf 138001460477994) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 974931) (lf 8412535038512355262492)) (node (node (lf 10994520700901422022666) (lf 116561118134336) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1531287650886656082) (lf 8191102041038283653128) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 1941725) (lf 123151745187880))) (node (node (node (lf 13490004101) (lf 105564659515436) (lf 13490004101) (lf 13490004101)) (node (lf 34638576050203) (lf 136354475212896) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457315920) (lf 972888576092618774) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277119)) (node (node (lf 14564139157) (lf 1008926169741606964) (lf 14564139157) (lf 14564139157)) (node (lf 15369609417) (lf 138001460477974) (lf 15369609417) (lf 15369609417)) (node (lf 991273) (lf 972888582535184458) (lf 991273) (lf 991273)) (lf 3441021)) (node (node (lf 15100813469) (lf 8265042167208377647162) (lf 15100813469) (lf 15100813469)) (node (lf 12249124497688531386380) (lf 138002266783818) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2056403) (lf 8412580074508629049372)) (node (node (lf 97318390243469) (lf 9150503904843137646664) (lf 97318390243469) (lf 97318390243469)) (node (lf 135254830153926) (lf 666609712141336588) (lf 135254830153926) (lf 135254830153926)) (lf 3383707) (lf 981886979388424232))) (node (node (node (lf 94568470126724) (lf 119858310889516) (lf 94568470126724) (lf 94568470126724)) (node (lf 864795044787617948) (lf 1130494775062216712) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1859683) (lf 6125057710773940551712) (lf 1859683) (lf 1859683)) (lf 3375445)) (node (node (lf 85232590957989897410068490) (lf 7379535399074901999670) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630151028807) (lf 1130534358689366042) (lf 56630151028807) (lf 56630151028807)) (lf 1941613) (lf 85765396955164)) (node (node (lf 29140078370853) (lf 8265123232001670463546) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989323) (lf 1130525565817438282) (lf 6375989323) (lf 6375989323)) (lf 7986798647) (lf 8634058096983858167836)) (node (node (lf 130854635831462) (lf 8412670172889455689804) (lf 130854635831462) (lf 130854635831462)) (node (lf 1777865) (lf 7010456379322219577356) (lf 1777865) (lf 1777865)) (lf 3162391) (lf 13422362664)))) (node (node (node (node (lf 1597603) (lf 15033172008) (lf 1597603) (lf 1597603)) (node (lf 29140480991253) (lf 8412724220483030745172) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245001371) (lf 972858889278242836) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 1543675923) (lf 954865381221548084) (lf 1543675923) (lf 1543675923)) (node (lf 106115691421857) (lf 1130512367516958732) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099008066820260004) (lf 8781505953182282924068) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3514795)) (node (node (lf 88521223397517) (lf 9150485880549023481910) (lf 88521223397517) (lf 88521223397517)) (node (lf 14027399367) (lf 1130500274633703462) (lf 14027399367) (lf 14027399367)) (lf 7449960527) (lf 900805692213329948)) (node (node (lf 126456052375714) (lf 9150485886046581620800) (lf 126456052375714) (lf 126456052375714)) (node (lf 6107603027) (lf 6125057697579801018376) (lf 6107603027) (lf 6107603027)) (lf 1007725) (lf 1008900880973791272))) (node (node (node (lf 11074183301) (lf 11543150636) (lf 11074183301) (lf 11074183301)) (node (lf 855785096552530086) (lf 125358956118106) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 53332690034767) (lf 101165404733462) (lf 53332690034767) (lf 53332690034767)) (lf 3473717)) (node (node (lf 10537312389) (lf 1035937872303685684) (lf 10537312389) (lf 10537312389)) (node (lf 1859779) (lf 1130507970007253012) (lf 1859779) (lf 1859779)) (node (lf 6913040425) (lf 972891874627551274) (lf 6913040425) (lf 6913040425)) (lf 3252619)) (node (node (lf 6375858207) (lf 128655075131446) (lf 6375858207) (lf 6375858207)) (node (lf 129207314784459) (lf 138003608223786) (lf 129207314784459) (lf 129207314784459)) (lf 811091) (lf 7527109337371195686940)) (node (node (lf 1417261) (lf 9150566950839874437184) (lf 1417261) (lf 1417261)) (node (lf 14295916693) (lf 7674638242969750470664) (lf 14295916693) (lf 14295916693)) (lf 17249018081) (lf 426024))) (node (node (node (lf 352267) (lf 8633977040986658373676) (lf 352267) (lf 352267)) (node (lf 105016045559963) (lf 128658162139236) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212113) (lf 7969732114849716273178) (lf 123710025212113) (lf 123710025212113)) (lf 3408193)) (node (node (lf 14564139145) (lf 14630469684) (lf 14564139145) (lf 14564139145)) (node (lf 15369576581) (lf 138003205521430) (lf 15369576581) (lf 15369576581)) (node (lf 1925227) (lf 7969903271426765963326) (lf 1925227) (lf 1925227)) (lf 3383707)) (node (node (lf 2617548835) (lf 109963645616186) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 1130512370872401982) (lf 114912724082829) (lf 114912724082829)) (lf 1728691) (lf 7822320292945868685340)) (node (node (lf 846773498580074636) (lf 8265123239698251857992) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 66526963769429) (lf 6493920523659648335884) (lf 66526963769429) (lf 66526963769429)) (lf 3260681) (lf 1116994970222805032))) (node (node (node (lf 918828892453707908) (lf 9150611975841031946284) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11732417495893935570974) (lf 1130507969201946632) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 7181459523) (lf 972865486348173344) (lf 7181459523) (lf 7181459523)) (lf 3490133)) (node (node (lf 120409073868947) (lf 8264979114614571089974) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027736546106338197510) (lf 101165808181280) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7315742765) (lf 918820090991149084)) (node (node (lf 125905692565667) (lf 119859250413626) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 1130534362313244752) (lf 7449862223) (lf 7449862223)) (lf 2023655) (lf 8486511165991677591580)) (node (node (lf 4362477613) (lf 119860458373196) (lf 4362477613) (lf 4362477613)) (node (lf 14564368585) (lf 7969714092754625363980) (lf 14564368585) (lf 14564368585)) (lf 3293463) (lf 1053954470104891432))))) (node (node (node (node (node (lf 548869) (lf 1026937269984591912) (lf 548869) (lf 548869)) (node (lf 12886352044) (lf 8634103159368411021388) (lf 12886352044) (lf 12886352044)) (node (lf 1794139) (lf 972854491231895564) (lf 1794139) (lf 1794139)) (lf 3293467)) (node (node (lf 1140957193) (lf 136350985551916) (lf 1140957193) (lf 1140957193)) (node (lf 12953575611) (lf 1130484879725854732) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 936849888300892192) (lf 15772475619) (lf 15772475619)) (lf 3440987)) (node (node (lf 119859250946194) (lf 102266795671606) (lf 119859250946194) (lf 119859250946194)) (node (lf 1646665) (lf 1130517866417356832) (lf 1646665) (lf 1646665)) (lf 7315693613) (lf 1035913683047612444)) (node (node (lf 1026915284114751620) (lf 9150611983537613340730) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510223437) (lf 6493884492663606050824) (lf 6510223437) (lf 6510223437)) (lf 1153058410315284696) (lf 9150611967044938924060))) (node (node (node (lf 2483101701) (lf 1053968763756265512) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 8486529211176512684116) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 7010483405318030360596) (lf 15101305051) (lf 15101305051)) (lf 3244331)) (node (node (lf 14161191059) (lf 900825483422728244) (lf 14161191059) (lf 14161191059)) (node (lf 141300197744801) (lf 1130525561656688652) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029808136231) (lf 972868784883056678) (lf 61029808136231) (lf 61029808136231)) (lf 3539301)) (node (node (lf 8117414155484147122316) (lf 8265096208204882935862) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 972891882211819656) (lf 936839990213214246) (lf 972891882211819656) (lf 972891882211819656)) (lf 909361) (lf 10469408796)) (node (node (lf 3288670247) (lf 8633995066380284166208) (lf 3288670247) (lf 3288670247)) (node (lf 1794259) (lf 7969732104954111623176) (lf 1794259) (lf 1794259)) (lf 2056381) (lf 11543085096))) (node (node (node (lf 319495) (lf 8043618180232095678508) (lf 319495) (lf 319495)) (node (lf 1107989974220161190) (lf 128657491050586) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321435) (lf 972867685371379734) (lf 15101321435) (lf 15101321435)) (lf 3424567)) (node (node (lf 1252017190627065862) (lf 1053954470104891444) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 15235375299) (lf 137999044263958) (lf 15235375299) (lf 15235375299)) (node (lf 8121016361) (lf 8191327243009885143088) (lf 8121016361) (lf 8121016361)) (lf 3506553)) (node (node (lf 53330676293661) (lf 8043645209526441345082) (lf 53330676293661) (lf 53330676293661)) (node (lf 128657491853515) (lf 1130512369932877872) (lf 128657491853515) (lf 128657491853515)) (lf 2007267) (lf 8633913981795782049820)) (node (node (lf 59926672416805) (lf 9150611986836148224064) (lf 59926672416805) (lf 59926672416805)) (node (lf 14967054535) (lf 972878683709308936) (lf 14967054535) (lf 14967054535)) (lf 3252619) (lf 1026920777309929512))) (node (node (node (lf 80999653353768227677749252) (lf 8633995055385167888428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1126004372998078618) (lf 138002266234954) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490593) (lf 936849887898239002) (lf 141302345490593) (lf 141302345490593)) (lf 3162439)) (node (node (lf 118759605141640) (lf 1117018059967332404) (lf 118759605141640) (lf 118759605141640)) (node (lf 1026937276964864194) (lf 137999044395034) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 61030076604459) (lf 8781650082664010203198) (lf 61030076604459) (lf 61030076604459)) (lf 12885426187)) (node (node (lf 11208532131) (lf 112162668904506) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323533) (lf 1130534361105285182) (lf 130306155323533) (lf 130306155323533)) (lf 958517) (lf 8412634117704157593628)) (node (node (lf 8707709976289488437388) (lf 8486529204579442917448) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564368585) (lf 7674512144379207122956) (lf 14564368585) (lf 14564368585)) (lf 3260685) (lf 1026926274868150312)))) (node (node (node (node (lf 548899) (lf 14227767336) (lf 548899) (lf 548899)) (node (lf 3959873587) (lf 9150621000632472748108) (lf 3959873587) (lf 3959873587)) (node (lf 12765696389844703002650) (lf 936849886958714892) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3473693)) (node (node (lf 2214731785) (lf 981884780365135924) (lf 2214731785) (lf 2214731785)) (node (lf 1581121) (lf 1130493675819008012) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 828753601907441700) (lf 15772442787) (lf 15772442787)) (lf 3244383)) (node (node (lf 15944730714125) (lf 8412580088802280210486) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286983) (lf 137999715483684) (lf 5973286983) (lf 5973286983)) (lf 15906726061) (lf 774704901304713244)) (node (node (lf 10846928731713944436742) (lf 9150639005135377612858) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 123709085556937) (lf 972852292208476168) (lf 123709085556937) (lf 123709085556937)) (lf 2056315) (lf 9150638988642703196188))) (node (node (node (lf 9463472261) (lf 15704342568) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503578662) (lf 8634112170965712289876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 972878684514615316) (lf 15101305045) (lf 15101305045)) (lf 3457325)) (node (node (lf 1220629) (lf 1026926274868150324) (lf 1220629) (lf 1220629)) (node (lf 9445602264933595480224) (lf 1130491477332590612) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720846502) (lf 7969849215037097885734) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3285391)) (node (node (lf 4228128799) (lf 8634058111277509328950) (lf 4228128799) (lf 4228128799)) (node (lf 58829979639883) (lf 1130534359494672422) (lf 58829979639883) (lf 58829979639883)) (lf 663601) (lf 7527091322972686172188)) (node (node (lf 2751766537) (lf 8412670166292385923136) (lf 2751766537) (lf 2751766537)) (node (lf 14698569875) (lf 7010510420318724866056) (lf 14698569875) (lf 14698569875)) (lf 2007277) (lf 109955995041832))) (node (node (node (lf 9740205138888510980100) (lf 8265006130714777223212) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16711688377) (lf 125359358771296) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018337) (lf 118759604551702) (lf 53332690018337) (lf 53332690018337)) (lf 3506491)) (node (node (lf 10805747849) (lf 1035944469373550644) (lf 10805747849) (lf 10805747849)) (node (lf 15369609411) (lf 16844668950) (lf 15369609411) (lf 15369609411)) (node (lf 8121000009) (lf 972881985465417790) (lf 8121000009) (lf 8121000009)) (lf 3375485)) (node (node (lf 87046201075363972919820304) (lf 9150449853951027707962) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535388921869) (lf 1130534360165761072) (lf 44535388921869) (lf 44535388921869)) (lf 2023635) (lf 7527136358968959959068)) (node (node (lf 11068532859376786292748) (lf 128655746220096) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122060287918278) (lf 7969903241739952013320) (lf 122060287918278) (lf 122060287918278)) (lf 3449251) (lf 864793387331960872))) (node (node (node (lf 112710479093893) (lf 9150539918246993887276) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953559213) (lf 1130488177992351752) (lf 12953559213) (lf 12953559213)) (node (lf 9445746397716005126304) (lf 7969903251635556663322) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457357)) (node (node (lf 85231410240267290920763402) (lf 15704342580) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026937276964814980) (lf 1130512368456482842) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 1126030764565946570) (lf 8781650096957661364312) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 15301640203)) (node (node (lf 15235080355) (lf 8486457139288823463994) (lf 15235080355) (lf 15235080355)) (node (lf 6376005711) (lf 1130534361642156102) (lf 6376005711) (lf 6376005711)) (lf 2023543) (lf 8486457122796149047324)) (node (node (lf 1564839) (lf 126457259802696) (lf 1564839) (lf 1564839)) (node (lf 16711950553) (lf 972854491231731724) (lf 16711950553) (lf 16711950553)) (lf 3244303) (lf 1026930672914726952)))) (node (node (node (node (lf 1597573) (lf 14630469672) (lf 1597573) (lf 1597573)) (node (lf 12550824099) (lf 136353133035596) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350171) (lf 8781623033578455236620) (lf 122610379350171) (lf 122610379350171)) (lf 3211553)) (node (node (lf 5436088337) (lf 12214255668) (lf 5436088337) (lf 5436088337)) (node (lf 1441187619047604256) (lf 1130500272888872972) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134604257418382426148) (lf 828759099465662500) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3408225)) (node (node (lf 1279038238836817932) (lf 8265042165009354391606) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933703852041) (lf 1130514568150859812) (lf 48933703852041) (lf 48933703852041)) (lf 1067481769849749676) (lf 9150359765465805717532)) (node (node (lf 12282290339) (lf 7822320312737077985344) (lf 12282290339) (lf 12282290339)) (node (lf 15034097868) (lf 6125039683181291503624) (lf 15034097868) (lf 15034097868)) (lf 2056427) (lf 819749693805658152))) (node (node (node (lf 10000375941) (lf 918828887084269612) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957927) (lf 8634085152666482901082) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803997) (lf 7969930269934786052116) (lf 14832803997) (lf 14832803997)) (lf 3375413)) (node (node (lf 10537312403) (lf 954873077803057204) (lf 10537312403) (lf 10537312403)) (node (lf 1630403) (lf 1130500273425743892) (lf 1630403) (lf 1630403)) (node (lf 9076870067985174806694) (lf 972874282441244714) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359091)) (node (node (lf 6375596059) (lf 123157516910646) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385788735498) (lf 138001997414442) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974899) (lf 9150404801462079504412)) (node (node (lf 10994736873683535806474) (lf 8265123235300205346880) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12544308436063486623764) (lf 972852292208640008) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1941693) (lf 125351036878888))) (node (node (node (lf 13422895236) (lf 7822320301741961707564) (lf 13422895236) (lf 13422895236)) (node (lf 11585104751532957909034) (lf 9150621013826612281444) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457315872) (lf 999917870841004054) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309887)) (node (node (lf 12416458889) (lf 1035947767908483124) (lf 12416458889) (lf 12416458889)) (node (lf 13758963845) (lf 138001997414422) (lf 13758963845) (lf 13758963845)) (node (lf 598057) (lf 972891881070067792) (lf 598057) (lf 598057)) (lf 3473789)) (node (node (lf 123708011454621) (lf 8412616119798322495546) (lf 123708011454621) (lf 123708011454621)) (node (lf 1495254455082893324) (lf 138002669437008) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 2056371) (lf 8633941003393546321948)) (node (node (lf 103915728511117) (lf 112163608428616) (lf 103915728511117) (lf 103915728511117)) (node (lf 135254830104774) (lf 5903624713299868942348) (lf 135254830104774) (lf 135254830104774)) (lf 3178761) (lf 1026922976333217832))) (node (node (node (lf 112160656171140) (lf 8634085127377715462188) (lf 112160656171140) (lf 112160656171140)) (node (lf 1564735) (lf 137997836435464) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 6493992592248802672672) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 102814874558611) (lf 7527109351664846848054) (lf 102814874558611) (lf 102814874558611)) (node (lf 12027628456416746422278) (lf 1130494776672829472) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 893035) (lf 819740897712603164)) (node (node (lf 55528357437477) (lf 8486484160886587736122) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731147) (lf 1130534361910591562) (lf 7449731147) (lf 7449731147)) (lf 16712130791) (lf 9150566931048665137180)) (node (node (lf 1450033) (lf 8634031101774372962380) (lf 1450033) (lf 1450033)) (node (lf 2040025) (lf 7969687071156861091852) (lf 2040025) (lf 2040025)) (lf 3211543) (lf 954875276826345512)))) (node (node (node (node (lf 106663500726404) (lf 1035953265466703912) (lf 106663500726404) (lf 106663500726404)) (node (lf 1387172460461703204) (lf 8486511196778003169364) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956933029675210) (lf 7010456383720266088468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227943)) (node (node (lf 1812111379) (lf 1008908577555300404) (lf 1812111379) (lf 1812111379)) (node (lf 106115691389105) (lf 1130514566540247052) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 7969903257133114802212) (lf 1892455) (lf 1892455)) (lf 3539297)) (node (node (lf 86322065875085) (lf 109963377180726) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490512009) (lf 138001058676774) (lf 13490512009) (lf 13490512009)) (lf 16040943847) (lf 1026906483658752028)) (node (node (lf 26940786663461) (lf 109964048269376) (lf 26940786663461) (lf 26940786663461)) (node (lf 1745107) (lf 6493992579054663139336) (lf 1745107) (lf 1745107)) (lf 208915397509228) (lf 1026915279751708712))) (node (node (node (lf 1220741) (lf 8412535047308448284716) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651925158) (lf 8634112174264247173210) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034719) (lf 855768595756695574) (lf 53332690034719) (lf 53332690034719)) (lf 3506485)) (node (node (lf 14295474325) (lf 1117002666804314164) (lf 14295474325) (lf 14295474325)) (node (lf 13624729795) (lf 1130514567077117972) (lf 13624729795) (lf 13624729795)) (node (lf 991335) (lf 999917870841004074) (lf 991335) (lf 991335)) (lf 3375481)) (node (node (lf 1318945) (lf 136351656640566) (lf 1318945) (lf 1318945)) (node (lf 129207314768067) (lf 138004682096682) (lf 129207314768067) (lf 129207314768067)) (lf 811059) (lf 7822257242551085383708)) (node (node (lf 26941055131685) (lf 119859653066816) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564368533) (lf 7969786148149640167432) (lf 14564368533) (lf 14564368533)) (lf 17249018049) (lf 837769590141796392))) (node (node (node (lf 614411) (lf 109962706092076) (lf 614411) (lf 614411)) (node (lf 1126004373065261234) (lf 136354743648356) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025179345) (lf 7969741122048971030554) (lf 123710025179345) (lf 123710025179345)) (lf 3440961)) (node (node (lf 101165808386184) (lf 1026943867054456884) (lf 101165808386184) (lf 101165808386184)) (node (lf 15369674957) (lf 138003608223766) (lf 15369674957) (lf 15369674957)) (node (lf 61030211084331) (lf 8781560010671462629438) (lf 61030211084331) (lf 61030211084331)) (lf 123151745187851)) (node (node (lf 2885984291) (lf 8043699252721969889338) (lf 2885984291) (lf 2885984291)) (node (lf 14832738507) (lf 1130514569895690302) (lf 14832738507) (lf 14832738507)) (lf 9224480056518695862450) (lf 8265042150715703230492)) (node (node (lf 1062952877965025444) (lf 119860189937736) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 66526426865737) (lf 828743704692031500) (lf 66526426865737) (lf 66526426865737)) (lf 3293449) (lf 12482723880))) (node (node (node (lf 253969) (lf 125355869110316) (lf 253969) (lf 253969)) (node (lf 1432179870104240158) (lf 1130514566271811592) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 15504023779) (lf 7969786161343779700768) (lf 15504023779) (lf 15504023779)) (lf 3539285)) (node (node (lf 102265051635858) (lf 8412553067204515938358) (lf 102265051635858) (lf 102265051635858)) (node (lf 13490512067) (lf 855771898385514528) (lf 13490512067) (lf 13490512067)) (lf 893029) (lf 954848888546983964)) (node (node (lf 125905692565637) (lf 8412724206189379584058) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712209) (lf 1130534362850115672) (lf 1712209) (lf 1712209)) (lf 16577781943) (lf 8634085118581622439964)) (node (node (lf 35737416572945) (lf 8634085144969901506636) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711885013) (lf 828752500785184780) (lf 16711885013) (lf 16711885013)) (lf 3326231) (lf 1117004865827602472))))))
set_option maxRecDepth 524288 in
private def p25975 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3766096813315c52a3e0df8a8e9baf165c49e4dd5804a01326e9cb25094e2da26e8c6cd0bc5373e2cc859715ca2bc42538a0515dd341e2a1859f1a0e1ada6e6c51b148d372e01c80749b931b343124dab9b56187a6e3c0471b7d37162f586cb0bc1370e01780749b1b166c4c6461d8b4e16940178031024d172e1bb837b16d1171630e86230b8a172c2eb866b1b1937062f780849b1b36340284dbf82c206426c0c5990b2e36026dec5a70b42166c2ab854b04860ac41464db98b36089c6dc828c9b77361457d4db985422d0a6dbc5990b2e0ddc1bd8db5969228145a34db3940a2db26d8c04d000603126d6cdad010936be35e85f89b5b17e46d5c6bd0bdd369e04285ef0b8e17e40664da18a522a026c8c133026e2b7a6c6c00705f1361e02d805d15cd35be574813315a104860908d6e9aff1b2c2fa4d7982f220f26bbc0451b1935d60428d750bad181635786049ae7165c4174d718b3606cc3ef438184720a3217ac2f503d62d3a17ac2f50702169c2d18b7f83ee077a324c0470b36021431985ef051e171c146861f044e063a17ac1ef16fe0bd40848d9515ea2cfc5ad864916160a8457081331afd19266d0838103aa2d3c3248a85167e2cbc0238b7f05ea042401c807700ba06f42cd8d771b220a341478d731ae1358e6c3861c8c930bd40848d950c922bd25bfc2f50212365457a8da1070207545a781ef165e0694542864996b6035c0698b0b02162b1217acda1070207545a78b7f150a35e417a81a50c922cba17acda105ea2c2c6c28af51af2089c5bf8a850086369c2e285f515c2358c6d4c1330189369e6bc8da1070207545a78b7f150a024402182f51616155c2a585d7009a009456280d11b4b07bc1214d85823a36526bcc2f51616166c6c2828c96ff0bd458580d716b50bd66d0838103aa2d3c2cc8d77012a07bc597804705ea2a146d2822716b603745708b7f1ac603142fa85c50c2a0534225844f1af136960f78b2f008e36841c081d5169e02546bb859b051a0a3c0a58ae10c2a358c2e285f5018d0bd66d08381167e07bc597816103aa2d3c02e859b1b220a3414782f49b2336841c081d5169e069459f8161044e36445704da38d9618726d0c38103d636726cfc6cd0c0136762d385a303c5366e36586669b331b342f6438187022d6a6cbc5c50c2a05326cac59b0b32040a6c9c5c50bae01326c6c0a11ad302142f78b198b8e17e406343819ad22cfc02e85a70b4a166c0f781eb165e2d3c0b081bf03822c64554803900ea04246c6828d051e0a8458582f5150a060406980191ac2048a17ac1a5012a35dc023814b0c2a18642e285c70bd618742ed80850322014c24f82f507022dbc68d8b7c9b1b2cfc6b481eb169e06fc58c81c1155200e403a81ef165e05841138d8d15c13646023818f0c3a17142eb80911aee3644001804c9b1b00e40c080191ac22bd409980a11b1a36440698a849b23011c0d280c5031e363e2fd86af0c41363657a80a10266011c2d385a5158a048c06b8a85004a06940488d8b818a01346c4c5f51b0f1b2c2eb4d8585422d6a6c1c09716f936061ae83469aff35fc6b1c09b0142358a6bfc0450b360a3411381ef019a2cbc2fe8161031e35f62e586228313188c04285cb0be5060e0c18015031135ee0b0818e9af311245c04d77825a2b82319c203010a18cc6bac6cb0bd535ce2cc85970132080c31985c50bd602141b5836d1ad535c61b28b7c9adf00dc03a4d6d8b32165c1bc83751ad72dbc5028b769ad307bc0f58b2f169e1ace0d387a68ba317443594d67802e00740c04d65806a345a6b1cd6115e91b3e367859e9ac3166c6afc599020d192611c8b5a8bab15542a583d28ba7174c32445cd84b2192c32685d50b9a18dc322821f034608ba6a4cd490c9535762b683e90b1505b60b6816f0abd356e07581128c731b4c31c4d4d8b3e11646a686d09ab305ac00f4d578baa196a6aac5d50cb60a526a9c2950462354632d86438dba190a6a7c6771a9b1b4c34b4d4b828e0a5231dc56d073e0fac21b80bf0785173e31d82950b9e197a6a4c6dd0c6d351e1108d2b8b3e34ac31d45858ac2161235dc6bb0a8519e636286789a8b1a2c34e864e8d071b743414d4382ae11ca131c59b04c535063068d3f8d8a18ea69ec0190036124269dc2710b7534e622a8bd18d861b1434c4bcd8026006c1744bcb82d234da507c2bf0685281615f834a861f0c3c25c84c9141d0c3e50484bf14090c2e1878bd106162f32187c315061e2f2a132c59b04d6099269bc59b04c934d62bc858c9a6709bc2dd4d318afa0c12697c6af0bf534b62cf86a11a571b1436a416b82d205ac2af43cf8afa0c141e74d298af2161a693c43106d134962a6855907a1348e429826b129d34862cb859b13210f561ea854f079d118e2d085a508e51176231845d0b75347e53f840b150534761e883cf0afa346a689c2b91a25346e18e8d19856e0c1268bc32300ad345623284489a270d6c1a14d118b3e0a4c36886d30cb9343e21c82730b75343621c85ba9a17164c19684fb081a34262cf86831a0f1b743674d058b2614240e68d038b3e18bc35a86d69a0310c42dd4cff8b260cb42094cfd8156040267dc5590a9e12cc67cc1f109590e962b085730b090e8e1d183a5003d33de2ca820f04f2095a67ac50106a533ce0fe8503039933c61c2838b1401) (q (ReplayFast.packedGroup 6 0x393e12a800d001e03d419881ba845b09544a84229845a08a46834e4d940a2dd2725c1fb03fa1fb22e5c5cb16de0dcc5bb4e498bd60212421c29104aa210a723cd8715ce05840c44db39b662dd20c4c189032139162738a46960716642cb837706f62c0a35cc6d30d72150a718c5990b3638c413c897c9c8716644df4e418006031a71fc0a1018d38f602181a1004e0132497c51d125d09f612a827c8c6b176c31a4ab782122ada6bacd7500a538ee0478e39834a063a71bc361068d2ac601180251522047c5584dff8b32165c6ff4e358b3238ce2cb8d8b85720d2a0c7c0431b621a4c311818f001600146c54db18086177c2fe8db09adb0df46b64dab9b56064a718c59912652c0e5828a05160538be1ba80849c5b2d141158ad0950f0284099805d04aa08ac0778a871c4f36bc3014e239c322532710c6930c55387657a8255167d385e32b86930c0d37166e280849c2b17b40424e13966209545a243818b360e026fecacb053135ce084814a962700f45574aad8086021c033804f0bcb176c2f24a8781420312458c25503691d1e02e81b48333389c04240df8b2e23bc14f80df1b0a165c2cd8991033217343a388850b4e155c2a5858f0b46378c13b824703d2078a3a3cd61002600646c285570a9606f40c08a8f162607ac0f4824683330a7c6b9859702e6037c6c2819911de05d444241998b4e168c0f240df9ae6173414f804b01be165c2cd899111de093453285570a961d1c123820d0ace166452385450aa6168c543821f0c82199433f84d9098e13444f88a6114ba066424e804105b20b2c519801f073a028c45883b4950f35cc2e6829f0096037c2cb859b132223bc2ab854b0e8e091c2d385a302e605d470a89b183d2077a458c3d901c11d1e2c782770472378c0d581a103d62c7206fcdfd01bd1936369864c8e4736bc30c429f9ae61c8c556829f15d21d1c0d88a6e8e8f034c575429f8e8e0a7c458474783d607a470945e98c561a4c2f447238b9a35cc57582490e46035c53787471c2606c40f48ae88e8f08e40f58a868e471c8c5748747116307a42e68aeb0492384a3a3cdd70e47169c2d280af02462b8c2e68aeb049235cc2c785970b3622c439187570e8e0a446f18aed033e08e457248b18b4a02bc2e68aeb049235cc2a285970aaa385c1e18201136222c270bcae30b9a2bac1248d730b2e037453781a515ca08e45768291139d26c605989b09b9707546e54dd783d62ba258cc15302452c360ac847295971b0c32f4a8795ca069457445cd8b4e2a1c09f85a51c46173409185970f222ab42a2855511de02cc7108a328b9b35cc2e68a870b2e24f458685a10b4e386470b8277027e0abc0f48acd0d0a068c5654b0d8b42169c70c8e1704ee04fc157822b03d204fc2cb85450aa6168c4778685161a05e424e8a5c9577167c36086d30da12ade0a58b190c312a1e2e68e191c2e09dc2d385a11bae2a1c1578ac9045607a457b4a879c46173470c8e170b4e168c70e8aad1b0a2a1c55d82a9156e38bc5594e1d8b9a386470b85990b3638747164e2f83c6070470a4e2d8b9a388c70c8e1715d616942a285970aaa054c3c880db11de0f0c0598a329c57152c2aa83d69c53004c01781290209388e6fe8e229c4f1abc2f84e238b9a386470b82770b4e168471182ab01a20aba711cac70b2e24f42e6822b03d22b925e8cbd108ad17362e68d209c430fac1e145cd8b2e173449e46858b32166c08381030b4e169400c8013014606040ea81288b8f171c58e464b8da61a122e6c20f1ae6163c2cb864b14ca15842b985cd11dd192e107859711de159c2cb8e21139e35cc2c782590c961b7431b824f16a607bc0f588ef163e2d0c0cf821e9c4335cc2c78e23041e3882712c573045e069c1494e238b2e35cc2c78895041a388612c864b0dba196c70fc201052535566aa864a9c3b054c08146c38d8a1b0a33bc6d30ced386e2b3820d044138661478e111a41385e2cb859b1c22253270ac5971109384e5728aed0aae152c2cb859b158e091c1158e1112050a7e14f8aea9c23165c6eb8279139d355e1498d570c95383e0dd86270d7a187c706cdbf1c17127c2904e09841a087a703cb5f06ee2d9a702c0a3020d047e2cc859b023d380e2cc859b0046009454d8abd023f028c08f81048d671acc3d34e0195ce139c57846b383de1acc0d38b1e9a3f347c5374dff86f20dd46f44dfd81463582359c6b303e6171a557c16703012a2e5578dfd150e042c5454dfd822204345564aaf955e2b8c0878a8c9bc7159c6f14dfb960a04b456c4de3841a378a6eccdd9158e04ac5644df995f204b45674de7836e36660428d990c492a3e6f38a8f152537de1bd837706e22a742e58a9f16e20c846fac02f00ad37ce2cc85971672281459b46498b2e05843248d71105d37c635e861e9bdf02440458a689bcf07140e08b0e9bbf18642edc6bd0bb5375602381a51ba9171e0f78de71bbe0bd42cc8acd0b8e04b409d8af7165a34542948b289bcf017458d4ddf812a379c57b45c783de2b3402282f51bd602142f785c70bf2377c6f6c045018d37ae2cc859706ee0dec6f4cb25140a2c8a6d3c0451b4d379e04880d714e9377e04d80a11bbd379604c80849bc7087c6a482589bc31b743254ddf9ac22b9254ec5990b2e28141a38a9d06ba2daa6eec095012229c26edc0d714ed) (ReplayFast.packedGroup 6 0x165c0f98b61168a2d7c59a8d811a2a0d1c54d81e3024a2c041c7810d03821c4254ec3410452166422481b9153a348618881f316572d8422f8b62953b0d04333805b00862a7404285eb0bde1b2c35e85d70cd20bdc1598007056a19cc0288b49034a2c9254ec1b90452166409581f313172d8468a8b008683199c0dc834103e238cc2724341861a0db433385990452112422581b900b6010c33584e5131603b40428a9d0681262e2a582f30aa612dc4c5466b861a0db402181f3166a2c845a28161034a19ac17b82b3056a19cc5af466b8b2e19ac34986231c160642333c1e9037208a402d804303da13941bd866705fa19a435e85ef010a04ac59581eb16012cae2cc8d1503d62d8217ec37b05e61664224804305fa0acc15a86731ba639b417d46738b32165c1a542fd86f61664224804305ee0bf418884a71655199e0dc81ed09ca199c25381eb1641199e02182290b32112422581b905e607b4272830d0cce0d041bd854b0aa612dc02d8e371b190e362538b1a86830dec17985990b2e17ac2f786cb0d7a19cc334838d05ee0bec1a682b30682374a333c30d037207b4272837b0b3208a4224844b00b6010c15a82f70cce19a436586bd0ce617bc1c6832d1a4238de0768084968f14a45a34e3383de14a45a24a9d8bde1af4334830d00860ad417b498b9b1a129c2948b1c837308a42cc85570a96165c2cd82770372023c04880870126396471f8255131607a454e8e331a2a2c1457b81ed048e2b24585822b09ce240a719c2770aae152c2cb859b16e22b6c5948247045607b448184e716f9262e11481b9011e021c0498e330122396471f82550b32165c0f48e37131538ce2cc8aa51a2a2a324c5c2f30b32154c2a585970b3607b425b8e331a2a2c145858af709ce262a719cb7116fa139c7194e598b322bec68a8b4a9c7f166459d8d1515f138ce17985530a96165c2cd8e59165137ce1b881f11ad506e62cc8e331be6095409a82290086166471f8449089606e456c80a1018e17d436586151d0a07c45bb837116e234545828151052207a45a44e8595b209dc2ab854b0b362c941238e838456241a0dcc2291be638fc2cc84490896095409a805b06ee0dac1978e8303e23a045be85f50bf6345436586af1616185431481e902a206e40fe8b4e9d07165c2cd8599089209dc2ab854b1d0607b45708b2f0456091c4814e8384ee169c2ab854b0b42165c2cd82471c3225340ac82ae9cff0a444a64ddf8b321124225813500860bcc1b9836d0b9639b45b88d15160a07b40f88b49164a069414880531bbe054271fcdf3026a016c02180850bde1af42fc8e7f1ca238fc56c4e7f80b604d402180850bde1af42fc8e8103e239fa740c0431c7e2b8273fcdf300b604d402180850bde1af42fc85971ce2058413f8ae11cfb148473dc043093e06a40c4427f826a016c13f4e6d86220c345b9845f16e137ce7078e6d1cf60dec6f94e7b826a39ce02d8043010a17bc35e85f91c7e2b3a738c0431c7e2b32595cb2b08be2ca2736cb3f1c1f07c409a81ed16362cc456781a51b2308ac0c74b6d826a016c58d8acf04ff02841158da6845316642cb827f0452383c5028b6d1cfa39b47398b651b222e04738837b00b6010c0b081eb094e39ec0c44e739cda016c09a8e729cdb021c0498e6c9ce72e042cb8599140a2db41bd8043010a17ac36585e11ce62d342948b7b1b022d9c5534e738b2e16645028e7317022db41bd8043010a17bc35e866903d22e045b6837b00862cb425382fa9cfb08a459e4e7b834a2d32739c5970b3228145b6830d1a262dea72cc4b71317129c4c54e0f84fe08a45c08b751c1e2d9459e84e71cb239c60f78b2c9cb308a42cb81eb169a06944174e0f84fe08a45c08e5116792d9e0e08e5909bd299e2e38b1e8453165c2cc8229140a38aa272c2f516cd137e011806a8813146c3c64229881609fc6b6813700b62ce41148b5f03de07ac72a8e0e8453102c59c827f16ee299c2048d6d026e016c021858f0b2e166c12a899109be139473881e91692024404285f10d5e195414182291cc539c62058b3904aa2c9473882770aae152c2cd8247120d39c61158e629cab024473d4e0f964a2d241b7c1a50c9109fe2cc85971b1609fc739805b0086165c5ba81ed03e207cc5a68b2d16ca2cf40488161034a04d41b7832f1c1d0dbe02185971cf909fe2cc8597081607cc1b7827f1caa2d7a13fc36f081604dc739805b0b32165c72a827e8ca702440438a9684ff07c40f6804316722d2459281a502c2165c290849f0322187c35e86270ca606d40fe827e86df07c40f6840b026e016c2cc85971ce2362c021859716e22d24592809306de05840d28e7d9c16062273dc1eb169139e60e088429ceb003417b4e739ce607cc73a8b649ce716642cb8d8b1ce539de0df86b29ce739cc20581f316bd39d612a8b3c9ce70954738c40b0b32165c6c58b389cdf028472b4e6d954e36045bd4e6b967a2a4c59d840b1b022ce2734cad515b2393c19b4e678b32166c732c25512f9394612a85970b363942731cadf08162b62730cae106ee2b6272fc6bd0bf2395a6f9cdf306ee2cfa6b5c5990b2e35aa72ec5990b2e2d745b28a0508162d7a72dcdf308162cf272cc34d068d395e02180c69c03037c57ace0115e90cde27383369cab0d6c1a34e5385e638aa728c4e71321))) (q (q (ReplayFast.packedGroup 6 0x16642ab854b0b362d840f8825516522b6c115824711f50ad67188e4281eb003400381b901da169c2cc85a10b2e03d46b682b3056a2cfc1bd8377066a345432482af160628145af83378522390a19ac5990b2e36ca15ac00d000e16642cb8b7d06f60ddc3248a0516e10ace6db8b4e81eb383c59a400d837203b407a800d056607bc3338599102d0ace0f9800d81ea001c076805b008616642cb82b3010a17b436686010c4a19b42538529056a399c2728b5d140a2d7c2738337066a0034007834d01e206dc08481bd038201ec54d42b58a52129c00382b300b6010c07a80850bda1b3433685eb0d96178407685990b2e19ac5b084e5056a2d7c6c08b67153519ae294866981da399a294c007056639ca253c1f1000e0acc02d8043010a17bc35e85f91ce203d4076836d8b32069440b42b3826a04ac4c582b281eb001c0dc80ed0b32165c5a582f706da2d3c25380f51c8a2cc2253c1ef163a2d3c2d385990aa6152c2d185970b360bcc25384b7147e25dc59884e703662d244398d8103c50db617b82770a321c42003c0ed0b32155c2a585970b36001c1b6837106d635ac6f981f30cd228145af8b250a52383a334c36d06d638d45b44529848e2b6417dc255045623ea07ac5990b2e36d2003c0f505f60bd429480068ccf06945334007800e06e407a82fb03de0bd45a38b1d1662165c2cc8a05169203b4199c4e70352204a17dc2f70a5203d402d804301da001c17b892f026a02142f686cd0cda189430085eb0d96175c0748d6b167e387472787d9070a0cca17bc1b901da1c8a07ac1f303e20bf402d859701ea2c8417b8b3481eb016c021800705f602142f686cd0cda189430085eb0d96175c07685990b2e148433382550fb203d4006800b070a39ec1998de88ccf0bec18c8b2285f706e402d8597168a04d40f88b31163a0bde0b08e7c800f06e407685990aa6152c179800705ee07bc17a84b70a520bec58e42f78372001c0768723153a001c07681b90ccd001e0f981b903e2001c09a866a800f0c3402d804315ae02142f585ed0bde1b2c36686bd0bae1804312866905ee1f6412a8b21034a001c02842f780b6010c0dc80850bde1af433485ed0d9a18040768e1305ed2b5e56b830d1647016c2cb8b1b034a382c1144ad783722cc254ec135125d199e391830d00b6010c04285eb0bda1b2c36685d70c02189433387d904aa24be29484e48fb303b402d804301ea000c005805103f606d2391c5990b36384c4be4667966214a459f45c79cce2d120dcc1e903710d061a08b6088bf1c8c0a842b5856a0cda17ec13502662b52159c135026e2d920dcc1eb037106ee6d58084837306e407685990b2e07b427282b316ba28140dd8b5e8567139417e8b20837306e407685990aae152c2cb813508be0acc22481ed0896171c3248a05048e398471886671bd608ac49746678b322df47408d150bea2c2c3658d208c9316642e58d1316d5171e2cc82f306f6172c6898b7c856716642cb81ed1ada2e041bd83771c9a0aca22fc13500b6010c04285ef0d7a17e4738845f037204d402d804301da02142f586cb0c2a1664224844b0aae152c13f8adb1a2a091c5648e3102a1117e09a805b008602142f886af0d2203b42cc859b1cca2cf409a80ed08890d064be825516750bee2538a4283730bec0dc834085fb16642a9854b05e6129c25b8a42837306e417dc36d06e20dac0f68d6a837304d4076805b008616642cb81ed010a17b42f786cd0d7a1804312866d0bf206e47408e71140a09fc7348b6c837307b402d8135008602142f786bd0cd206e4591827f15ad06e6021830d03710bde73a80f4856716642a9854b0b2e2dbc25b8dcd148508a602180850bd61b2c2eb8051000a06220ddce45166906e617982f705f60acc15a86731ba62dda076c229037203b404780910126262c0f58e5881db06ec0f781bb01da06e42cc859716ba28140f88e070ccd06ee17e80ed0b3208a4224844b01d2165c2cd87d90a3206ec54e8b2b1a2a117c2ea8a051bb236f42e38649160636dc73080a11c76395c11385f5051a1b2c1478d218c2a0542324c05b008602142f585ef0d961af42eb85f91a420694324804d1c822b3a690ce6f15a12cae02d85990b2e2ca45a58b6b15b60694502813316e20ddc3248b3a953b07ac0dd47d9837213940f981ba8e2307cc27241bb845206e42cc844905fa03b4225805b0b2e2c845ae898b140a04ac5af8ad5166a199c19780a102c2395c2fa85fb0d961abc30a8629029a03ac0dd42fd83720bf40f884e506e207bc33342fd86fe03b42cc8229089206e42d285a105fa13941b8866703d62d1c1e384730a52016c0748d6f15a202846dc8da68ccf06e41a0c05b00862b5405081331ad10bf60dc81ed01da16642cb81f316ba0bf4502836b16bd0bf607682290372016c0218b2116ba2d140d283c715aa2d8c09983171ae903b61148599089206e402d8043068203b40f884e503de0dec595898b062204ac04285eb0bde1b2c35e85d70cd2013c003c00705ed03b61a0866705e606e4114805b008616642a9854b0b361c4427284b706f60bf433486bd0bde021409580ed1cb22a7468a8af7094e06943ec4a9d8a960bcc2a984b71652129c6c6498b8b32262a388c3410b3208a422481b91a42199c1a08a9d06e608a42cc8449037203a42d385a50b46) (ReplayFast.packedGroup 6 0x2a6c0e187148193001c53e82f30b32165c72e80c90642015c018802f0c3a2a2c3ba40218aae152c123859b04aa00845928e8315b100862ab854b048e00840ca822b1ca22b82031c40b1cc608ac596402184aa16642cb859b0dc223ec481832f0666139c19880a1165e058413f80cd0bf617e435786bd0b9218a43018011036a03bc0108063037a042403a8aa8810338ac2cc854b0aaa02020cace51165d03d60f680830aae152c12380070b3229dc59a8b3916362b3c59f822b06ee03d4179819504fe06e468a832115f202246fa8a928373001c53b8b3b011a2a4c017831f00ad06562cc8e5b126503d62a9854b166e12dc159893a81bf155c2a58247000e16642cd8a7514da29f468f82fa81932d9458085a50b3216842cb846f16c2114451b408395ea0a7a006cb71012e2c12003c00d03de16642cb859b01ea012c0038ae70192001c5748ae5034a165c2cc80f5140a2bbc19481b9010601fc00680df0086154c2a5833505ea12dc6e78d710f4236fc6ce85c51b020c3457940f58b32166c0ca810700260064064800d000e037c19a82f501ea0d046c28d9d0d66060454743418372001c06f8df909ce37ea0dcce35001a07bc00681b9068207ac2e34341812200340038dd6837306e4006800701be0cd428e82f4866b07cc00641b98372017402f8b388373001c06f80c9001a06540f980f505ea010c04285eb0d96175c1a084e706de2c920cac00d03e60dca064c1eb001b001c2cc85970b360034576810700360e34003800d01be03245908b3509ce07c427240c980be001c0068ad515da16642cd810701462af46ca8109032a171c7018b451baa176436685e3019204ec0968b651602262c6c28a9b069e01a2064c195001a2d140038ad515da16642cd810701462af42e38dd50bae1b2c2fa809b1cad003671a800c8097041c00d834a801b001c06f800d066a003406483730b32166c08380a3013606542e381b90086012c1b68b6915b22ce402e85df010a37cc6b68b710c422dd21b6c00d06e616642cd81070146026c0ca85c70086012c02f836d010a172c1ba837706d62e045be86219a2a0f1c070436d800e0db406f45df9cbe17ba064c00d01910de615b801e837300340ca800701be0dcc2e3833506e616642cd810701360bcc2e5800701be010c0dc805f010a0db62f786bd0bf2395c199c33315c106e60218b3915b201746b440f596922cc42738b4e81030de4224400d83e206542cc859b0ca636540838109014603d40408139025e00343108ad115562b3c56483c7004a361468a8add15122b6c0e08317155903d60ca86530b8e16642cd81070146026c02180f506da2c6c5668b2500ba031c2fa85fb0d961abc2eb85f1037202121b6c5970a42166407a81950ca6171c2cd81070146026c021849f0cd206943338dbf00ba05843118e7b0d26177c2fe836d0373155c2a58247032a001c06f85a70b3216841b5832f03720ad468a82ae8cd306547168ad10352063a07ac1950ca6171c02180f5163a2c6c5588b2d00ba37fc04285eb0362364a07ac1950ca6171c2cc859b020e026c07a81a50cce19ac3348d9115b119ae2cb85208cd3058402e8043093e39ec6df83750c462b7c349822b1b6103d60ca8b491c5a2b4407a805f1b4d199e6c88ace8ca7001c5748ae501220694563864982723642310c5990a96155409c812f001a2b24224846188c20f4a2e3c08f012236ec32943418b32166c08380a316622acc6ea8b1a837306e45948ac11baa2d2a0cac00701be16642cb859b03da065457684e5020e006c1a084e7071b0d2c5af4341966a06560f480070b32165c2cd838d032a28141a58aef0036041a0cac1ed0193001c06f80430b32166c1b9810701360d042e384e7164a2b640b0822b019217ec3578621094606522e3cb39159e04e42e3434180862b8459f8b2f027208ac1a085fb0d5e18840d48d7a8b8f16642cd81070136001c06f804300be0ddc2738b1b159e08ac06285fb0d5e17c4042808f010e2be46c28a92871b1664729844905e6152c2aa837987e20f4a1b9c0071c010db617b8ad88683010c57082f7165d0cd609c8ae115b20cce2738ace85ef08ac06242b3871a2cfa0dcc007011e021c0498b07154a361457940ed9b36175a006c139027a2b7a003c5990b2e03b40038091012600340dc86531696360472a81f305ea07bc58e8333166106e60f5800d800e024407682b30b8e07a415980ed000e021c049800d037216642cb82f7153613945908d8106662d7a17bc6690567001c0488b3103d22c6c07685990352205a0dcc5990b360d02006c007012203b42cc859b03da2cc45a2825503e22c740d487d4800f03b40dc800d000e0bdc17a81ef05660db46f542f783e6001a07acb4906ea2d32003c0ed0b32166c07a8e65001a0bdc00385990b2e381c2728a0506f6192217bc1f1066a0bdc07a800d0106010c1b9837916422d740d28ad50142395c2fd86af0c4236fc294c49f1a350de619a81b901da169c2cc85570a9616841bc8d15055e129e12382b486f30de42cd859901da03d412a82f7165a06943ea4379801a0bdc6ff81a501ea09542cd80ed0b321f521b9c33505ee03d4006859906e60de46898b5e86f300341bc8373037203b412a84a71c6a377a253c5a70b32168c2cd8b751b02078c55381c1108d0cd607a800701da)) (q (ReplayFast.packedGroup 6 0x18c07a802103e2001c53c8599150a06640dc41b5836a2d52116c0f5000e29dc06b8b3281eb008403180f503e213942938b4481eb16842d38063055e166c07a8b49160a2ce4148822c84ff059c0c2427d86d60ddc5be40f58042018c2d085a7055e03d401a8057063e152c2aa805707ea0f4a07ac00714f207c407a423f9b062c2a0aec30107a5033604285f10d5e1a44220406383d20086010806315d6001c06b8a6e8043018c578802115d2169c2d082af15c6020c5768ae5053e03341978336819b025409781a7008e165c290849f1c8d018e03180cd16a6037e00380d714f90336031802116be016c580812b01be381c5a98b45160202545908047010a17b4366862509ca2cd40038a7d0b4e16940b084e7036e06f40e08a9b019a370a06fcb4516022c840038a7d047e09f406f827f05662c540ae812b008e165c290849f03222b5431180a10d2617f406342b38066015a13fc00714fa067c02b8033162909f62d285990b420bf211fcb01025616842d382af00b62d941ba840b168a025402380850bde1af430f8b35047e011c2cb82011c1908fe59a8b45008e16642cb859b128e26ec0d981a70c65066668a8198836b165c2cd8255056506660038da0829f028417b40818102175207ac0070b2e166c5428a7714e2139c12a8e7e81030c8402b40638042001c0318a7f0102035c5aa4081967209545a485a70b420abc58282910101037e2a9854b0b2e0c841b740818b362542031c0210102018c07a80df066a166468a840b01ae2d62090c5a70b42035c15540df8b32345406f40f58b32345459e840b047e001c6ed4063804204d402d85a70b3216842cb859b055e018c58d8b1d15ee095414880950dc625344a3832f0816021459685eb08921b2c2258d2080c716842d38021055e02042cc859b008e018c224844b01ea048412a81b5029e00bc1a082fb04fa09fc0cc81ff0fbd09fe13f8ac885f7165c2cd8291129a0cb44a1838f00ad053e00385990b2e166c5388291129a053c4a341b58042020402380630b42169c15785990892112c07a812104aa2bec1a0827d036a06640a18a8715a106662cb859b033109f62ab854b0b2e166c197894d048e38620dac27f15a104862cc8449089616842d382af0b2e166c5988af9052202541a08121033325340a7c32d06ca250a090c13500b6155c2a580eb029e186c35785f1010a0cbc1238e1081eb011c09a805b0b4e16942d185970b36078c09280f504aa05840cc812104fa2a340e0808b109206d41978d9884fb095409085970b360a4404a8843129a0704197836c833309542cd8afb152e04343a540f5826a016c2cc859716622a4c57c810d01160a440a787570ea2186c197819881e717c40424063808e16842d38021055e04d402d85970b3603cc07a825505f60dcc2058b09052202544a6832f010a17c4357865500c609f21b9c5a10b4e0abc1a0c5570a96129a17dc5570a962d3420584a681eb01842d085a7055e0dfc5988af91cd60cda079c5a70b4a168c2cd81e3024a03cc12a80f50242102c5848e79154d04862cc859b128e211c14881c1151903d62cc859b15f62a5c5a6810d08161d02079c59916622a4c57c8b3d021a0a4420587508103008417d808101e6035c58f40f381022c6c12a8021163a169c2d285990b42166c1578af70522251c20582fd1659020601082fb026a016c2cc804701e60204224812101ea09540b08373037a0d040da80d70c561a4c2f98b57071b0dac6f2437382aa370a1b7c4b30a410d0606b8b4281eb2cc459d809901e904862cc85a70b4a168c2cb859b03c60da4090825506822d2c55281c11092211c196884486830dac1a08a9701320db613f8a8886830dac12a859b011a0d3c13f884503822b42090cb3115262cec04580f586d62db2040c047026a020407a825502c20d045bd836b00b62d3404c80850bda1b343008625036a06f46e1812102122b0c04f80ee81eb0d0459e40818b4e16942cc85a30b36078c1b4808104aa0db407a8b4b16f60704205884686db2a9c1a0c40b066b035c11fc5a70aae152c2d0823f05560ad207ac5990b360d3c422895f0382102c5a640818b322a4c59e8b3b08160202079c02105f6169c2d285990b420abc07a80f305fb11241f8847281e7011c09a805b05fa09540b083350bda1b343008625036a06f46e1810901e603bc0508e62866b0cc45a58b0716f60254717433186d6021404c809715f50bf62d085a508de16645988af9167a2cec148840b08a226da07ac5570a96091c07a42fb826a016c0038a75150229dc53c804701320dac12a8161010a17b42f886cd0d5e18043128655036a06f40e081bf14d229cc01c82fb024229ac03a809f021203ba17dc135000e29c4148827d045629b206cc0d907a10bce06b8b528567139c71141b9800e347c7338a76832b100423940f58b4e16942d1859b06d204940dc825501ea0acc1158b2915ee065454842b38b362b2456d8195151106e659d8af916362a4c567834f021a08ac3974195821a0d3c39e40f58b32165c2cd890311f60cb447b40cd81a6048a064c1a3031102061a789fc80d737140354021804207b417e80828043361c00385a70b4a16642d085a30b2e07b404180f50102008453e8b5f09ca139c5a980d7019211241e384730642015c0188033005e187454581e5162a) (ReplayFast.packedGroup 6 0x187600e82ea81e337b471380f0830f05ac0c3436786ce01e230dc50f03bd078609980a11bd907760f085b703b9185628685ba8c2734b424b461186ca01e2305c50f03c518066d78dec8bf710942c682948bf30af42fac2bb0abd0dbe0268d8906dd17ce32186368be3108c2aa84548bdf147421145c5873a0ed2122c581048d08f611e8551048901ae02c806a8313011c0c44049809217121e7c3cf07a117b602e88b08bd715a469445e38ad234d2046c12d0119177e0968e3a89bf016426f45d98b2a378a028c04300a10136021804c809f010c02740538086014a274c59109d110462c98410881b164c20644978ac6125a077c05b01dd06de02e81b681e3016c07842f980920be2033c05900cd064602381908327011c0c940cb808a032a062c045018901a602c80688bab0e1c67a42238ace088a110c567044108962b38224877715941dd43b98aca0ee21dbc565076d087e2b3821e84af165412b44138b26104a207c593081d096e2ca825a84b3165412c43b58aca0ed204bc569012d173636286ba8b971b1432345c98d8a1a82210c6d30841171e369860a8b3f1b2c724458d8cca198a2c5c6650ca1162633286408b0f199431845578cca184a2aac69d0d35151634e868a8a871a7433e451d8d3a19c2279c69d0c2113c635a86ac89df1ad433744ed8d6a1a8a1c6c6dd071913ae36e86aa89cb196434a44a78d5e1a4224ec6af0d0111be357861a884b1b6c2cf44238db2167a210c6d10b3d107e36b859e87871b542cf438d8d6e150a008c5c900210dce0238d7a86df02840228da8823f04ac08f436d8ace38221a0c56b09390cde2cb84ec84c3166c13043358ad2161a199c56d07850cc62cc8420865f165c27843218b32108a17ec599083d0bee2cb84ee85ef165c27942f38b2e13aa15ac5690b110aae2b4858c853f15a42c542678b36099a12fc59b04bd09f62cc8424847f0ca40104007800e2a12116c007150107560038a7e8377001c53c41b9800e29da0dac00714e906660038a72829f001c538414b800e29b2090c00714d1047e02d809f021603ba07ac48d003d037e31e80d98d6a18ba063c0911ba9025e1f98d28810b189c35e85f9026a011c0a740818d26195a010c1eb001b031c5aa800d018e2d4a006c021018e03a42ab854b0482173400681f10101003601080e90aae152c06382410b9a168400685a70556037c04285991b0a16942d18555012e03d41b48d1501b1037e0638083004206ec06385990b36041c05181b501c5031e0068021000e031c06b8a7f14fa021602f8d95023604246c280070b3229e45368def14d229ac02281390052032403385e30d9a17b41c6808515020dd468a8a828193001c0e08a76818f001c0638a7d01ba2d8c0108ad5160200345a28b5f000e29f40dd812d008a365408481991a2e2d82063c00d0042001c0638a7f16922c14069809505222b6455f809d008a2c146fd811e818f0324010800d0b42169c15780df024204e402281bb0b32166c083809b00ae06e406385fb0d5e17c468b814a837307c413e83210b95048602f800d0b42169c157802115922b4414881b9024207c473041b98b2e1b940f8833281bf001c53c8ddd14da29c409c829101be29ac04e800714da011408fcab71b29037e0038a7714f2169c2d1811f14d2078c0e0885481930034010800701922b5453e8b5f168a06ec06e8d950aaa2d8c580800714fa04b406f854b0212015c0cc81b916c1066604a805f071a114c6cb85ea8193008406f800d000e032453f8b25169237ec5828ad90376034c115809505222afc04680dd0bea2dcc365861502a2114c68b8b708193008400685570a96091c2d085a7055e032406e85450b0e09420a5c05f066202145a58095160d04865648ad1025e025414880850bd61b2c30a814b02123652064c2b501d21734197805f01be001c2cc859b14ea29e46ee8a6d14e208ac09c8291010a17ac2f786cb0d7a18542fc808d14d6028c6b98104811b0274062400d83d20032031c01b05dd0036010800d0aae152c1238007024216642cd81070136004c6ca8d8501d21734031808302a6025c0f68d1701be16942d1836901922ce45bb8ad916e22a7c02e8139018a0dc40468dac81eb066415a409781ea2b4a041c00714f5018e06b8062801b00840068b5f01d2155c2a582470b9a2cd427381ed09c9020659984e716b5003601085570a96091c04181bb03da03a42e685a70b42020415680971a2e00320ddc031037500362d385a3040e079408f800c812f16642cd8e0503a9020604180d301ba025c04081bb8b4e16942cc859b1c5106e619083d281930ad4199832d0372249204bc08301a603a42e68685012e034c00640978b4e169414f400d81be018404b8b251bf62ce40068b77162e058402e8df70946032204bc0df00be0ccc13e8139012e139c562823f013a08b204bc13916362be459f8b3b161e08ac04b84a3034606ea0eac5a70b4a081c0ea829f82523652116c0df00be0ccc13e80850bde1af42fc80c5037308ac58d84e7165d06d61fa805683330cb449240f584562c7a06fc045008e2b32041c0e90b9a018e0038a7f03da2a142738a768043018c01081f10105018e0318b5300c6037c07a412185e629f2031c22d01ea00842ab854b0332018c06b824103e206d45ad406381ea066403181208333)))) (q (q (ReplayFast.packedGroup 6 0x340c0e74b498c5a34fc2c38567043e14ec2124b479a3a11a25a2c01900260612154c2a902b52d0e0b3819c967f1204285834085ef0bdc19b40498aba090a002c00500912cf601e80c2965f132425f898494db13dc28084ff140d27b65978a6d18b527a621783328fe3132c26084d314ad0c2e25f84d50fe10596185831302c91fbe4f689e909aa1fba4f6c4d709a6208a4f3c4b9099613244f640ab93d212fc4f3400b8156002a59dcd8f01952ce61d083308e3f157c2fc87138916007a387cb390e3e1c3c0bc87128e3f05d40bb871e96731bcc382817b0de912b62be84ac966f082c6834b35823a01da599c0af0e8126ee4dd845a966310740804603825a180a597c11102162fda301c0950c052cb614c845b0aaa1982595c12d165302746f64b2583fa0a62591c1a50c912c8627f842480d304440448068963f110427285fe963b1624112430d861a335a58dc31719a106260b08188962f13dc6954b159cee06e211fc23f03a92ace5598e1a961f1b0431c8aa882cb0c6418d8ce882c705940b1838c961711fc1a044b58ab215341e944b1896a15342584b09826635da076c6c10c72087a007c17906d90016007800501d92bee1368afa849715ec1258a72960f144c2dd462584161892582c6390cba2c0e10082989603067c0d08bbe95572aac10f484984e6212257dc42d01f6048a57cc63904412bde5488e1a95eb32440d48ba495e706940d08c96832311fc259404980920642303c133026a354a2f4c5590aba05c22f3c0a9014a048a20dc36103830ae41a1400b8836041a001c2550382179c0778003001617a22f3c6070c0a38842f385ed000a019a578c26d1a1901d608e807481e304cc050810b01e12bbe2788688916309a44584aed82b20382575c59b04d216ea574c50906a52b9e1cf8ae58b02157a571c5c11a652b862c08abd15bd2a4e29a853715252b7e1d382fd05e20f5a17ac1f305e92b762db85b5024a048c01b80788fab0d0402087d495b7120419b4ad98a12019456bc41f09de0d622f7c5ef0ba92b5628d847b09d12b4e139851500e6078a165c2cb05ba007a031c01300c52b4601d807c959f05cc552c56715492b3623f8acb860212ca564c173158f159c1e18d3f043d0d9e2df8d5c80a30d9c0284ac58af20ad2561c57508f6341a560c9bb08ad2afe21c8368957b0fd41e84ab784422ace2c486c90b092ac605786ca955b06140f24aab89da18f2554c20b04412a9e2be815c8e8310bc3a041c39a7e0db20dfc1c3037e3022552cd2b06d91b2e2b083dd08460f0c2a186ca953f0cb4274440d865a103254ec39d076d2a6e60c8bd5021a306a54bc1b3065a32e4624822b19492a4e1db82211523162433f4a8f87420c82546c43b081d29e61278a78951711fc2af45d1883e17442984a718b2a1082537ca6f14e1174e2b985d294df29bc613810f17f529c65388c589513140421145d3846216142e986c8950f1b1c1d24a85841a351a541c3a706411796011804f0bca137a2f9c573041e08842f98230950310cc0aa812494ff15cc10782791aa529f61ce8e1b14f718fc2a183b894f315e414f46cd8d9a0f0a53bc775076929d62bc8a7387ee16fc14f4a71983e04445fa4a6f821604345f04a6d821e2ff20e5c5670c7210840e58224827b04f46e04a6b873a103a534c479092d299e55d83a48e8f07f468842f785ee14341a145e98382019c2f48746947f0e7468549bb8aaa108a4c5ca05141e25de28683368c0701146b446018266180430180ee92bf010400f492f825a36b4065460f80ca0d64307811691f709dc12f48f79a7e197a458c28510e7084412f4849887201cc0944847908e1eec26688e6908f135426487b6856307ac1584845880610cc23648438b7e16ea409c0a301fd1f661f4875685e30afc18242e785ce005c17847d585720ba23d0c20b0b12087a3bac54308451d5e21483a106651d061cf83e506651cf628083c28e4716041eb47158ab20d0402082bb05d11c461cf83328dcb0cf433546e3888e0cc2370c48f003d1b762c082408db7120417942ad82ae0ab236cc42b067a0bf236bc4f308451b562c083eb07a11b4e242801e8da3150c36385848d9b19e41db46cb8d860edc29a85848d8b0e1c28083548d7b1214241801e8d770e8417e46b781f61ad61d383308d5f09ac2dd46ad95960a52355c0bf06651a8e278841e8d43109429985848d3b1b3c1068de104b51a6e27786888d2b083412d469395761612348c14702291a2e1ce84128c1f13bc307459f80be0ddc2cf468580260602340c42b064119f601d80768507095414145e1807a061217cc5e102660be22f0c5e1187e04ec63645e1827204d409e8c4285f304dc09a8c5281db0be40768050811b00a402280890cfa02346bf85e08cfb044403346718ad60612337c433025119b6017807688e3106c67e446b88e216ac235461780ce185c0a6466b874e109c22382fc8cd3028c08d80fe8c63142c31840f5891e03d2333c4910abd0b0616182c10abd0d9e6b1819083b307641b34665873a1032331c50d065d19666a882928caf01040c0465588ca056a329c4350b75194612a813501dd191e1088d368c83010417446179ba2185a319c5f905d918c6240832e8c5f33b41be8cea8c5710d41994625843e18e432e82928c4705ac0c246219bc21b3a30fc2b705d1) (q (ReplayFast.packedGroup 6 0x181444588c9117e234446d88ed073a0cb4574488b81de38ac31d84c50c0a20dc45b88d916d622344458a67111d222e41b88d916d6222c44a8a67111122561ce8ae90b8a0cb42a18a871129222e41b8a67111522360778e2b0c76131441b88b711b22dac55d83a51119181645b889111c6233430288d481df131471580ee95d30e0c1da835309de19ea46bc5351a2d18162b9860481df18ec46b80ef15d238145248df913e52ba643383dd1bfa37cc49986d187ba3632077c63b11ae21dc07746058da21712077ce4114a9004607786050021235e512886111ad27de69c858491af28d471b8dfd10db37cc495486190c2142427d886c90c327dc27e8860918f342453544c58c762ba445b8e2b1c9e20dc46c82110b3620e426288da907320dc6c644c59172131453b8e4711ad20de41b88c71071394e34588cb065a23ba727c63b11a52ba67158ae90c7628d41368e4e9ca301e40934e4f9c0a159c70684230a8a084469b80e9149239363458a17065a2992724c39d19fd28de2c98591146d391e1cd8a8a9c8b134c4ed4ae99c562ba46fe856710ce39041ee86931c8714d453b4a8b8ad62a2a574c63b1bfa159c71589fb10ce286c4ed8a2510e228cc2118383065a2ba26fec5911bf939064f28a3b07be36324ffc6a10b12087c29d85370d2521de43b84fb09fa218a43bc9ff0a1221da5e5c26d1c5214441a082cf1796386271fce131a6d38ae2888e2b05c638b41a0826d050e38d271dc4d5097e206a718ce31144a38de1f089da9c6b060410b825e9c6724d41ed891c9c630f741ef89e49c5f082c2b9822e9c5b12142418e189c57170c7004e298ab634da4cbc99713592d4e1368262917707e414948b7916e22fc47183db11a122de45d8b5307c222da45dc8bb07be23324cbc3e1132d389e49383df122d388e709825e9c4315cc2b8893a91b3164c2c888d88f5f134c26a87ae9c3b134c45d48c78a12231a574c51d15d138661368e13003e03dc69b4e13842e086400f4e11890a05c26a3c5671a8d383e2c887469c1b164c2c88a448d431b243504e0b8d9e1a0c67f45f1870e17c2704c56b0b36085c242855e9bbf13dc6ef4e07815e2db25accb59081d378e27b8de29c0b381427d84fd10d1381644185091425219e27b886699b3148466c47f984161fe4701c175043d38062b5851115e137fe266882e9bfb164c5234dfb815e04fc0914b19815e2c626fcc3db1b1937de0ba8d769be715cc68b4d8d8b2636326f7c9f1098229826f6c4211bd7197414c4de9828e374c08c4de583fa14c26f1c5031105377e28188849b6336c4091471f8b36007c10b871e9bb7071411248678a02140c4334dd98ae624f21a4c2b906912db65b685330a762ada6ebc14708ad3756442850714b9374e2b3860d0aae34fc212853b0441373e105893e9b9b05ec5034dc58afe122c2af4dc382f605e43d24b6d8ac22db26dfc5610d251f8626787e09b7b09dc1314dbb8ab6097a5e8cbd10b0936e6268870c9b6f1d5c6dac2b91b6700fc1754db1815e2aa25b6cd17078614dc5b64dad9a2e15c43c64dab8ae228426d4c57d0e3d3686108828b04bd366e2bf871e940f159c5034d998ad2166c108857b0abd1e660bd81790f311b2e05986ca95e3166c5784d9789fa108a6c9c3db1b1b0e7453b4357821e0d5a6c4c1790f4d1b4e1a082e30da5361e0b983409b0b0fdc2f54a8b8b022a2a53bc56514ed180e04e860281db03b41d24d838b020f426c0c03900f935fe1ee8d169af705ec6bbc20b043d2c7658e84249aeb35c45274d7389f235ca41bc4fd09f620da503c7a1084909861348211050a098243dc87b0a0e1414433487b90f614245034d7389fa13ec4324d7187ba35be0598a929adb00e403b4d6b841634d26b4c1470bf51a9e35286a70b12150c6ae822296b70f74549ca9316b535762a083b89aa713ec27c8a089a6b05cc10f4d33875e03f41984d2980c2079a690c63f0b12150c21285390771347e5ac83b89a2f159c34947758eea0eea68ac2bf06893436074841099fb040413240ed841603b267ac47f19db15f42af46af8b361aba47fce1b0442082c47f49038416240a674c5610ac6239a334c66908d9335e09f829499a315a42de85ba997337f42c24ca581d204fc0924c9189a220ba636c57d096d31662ca8a858ace2a12629c5430d4931261d5801e93c30f741ef89e096b7161436086390cee2d6a621c541076d30fe1c78468984f051c08c4b6396c60eda60fc7750771306e69f8224983308043864b8181662e02604c01f04322fee1d5855e97eb0eac0564b81828e2df65548b7b91ee0a625bbc577095d210e2b4884296eb082c5614b738d2a35241b64b7188b62dbe2968298961f2c3c1d246ad8d5a0e925b6cd3f04412dae2b0856511a12da669f8aa8925f01144974b6787b60f743b14b658af2157a5b1ca9104492d860a3811296bf028c0614b5d9c36348a5adc3b716b31504110469d8b2a1a725aac4ff14b52d4e1ed83dd117d2b9e2c888ee8c2f022430b4ae1874e2b8209ec0470279183e284860e908b15b4573460182aa2112050c0a10c012ce62148b3880d300a40344a6989f229a21b3c24f06cd2b5627b8ad48d6f10b435b44df810e137a36dc50b0db529d61278a74969f0ae41a24b4d8aba34da5a5c3f102b211b259cc0fb16711a8e2b386a2839f) (ReplayFast.packedGroup 6 0x73e0fe81ce8d530a5447b82208c0b10dc07d8a8e86a70cb41a9444d889a0d4a26dcd7310f513162c88565094334b4534447d88920f42008c01101f6213c008826d01f610b447142b58b22365a077c4d50f850046077801111b903be15a82d5002218ec46982b510ce37f4008826d0aca1b3c3418e5301d203ba15ac01111ca004431d88d300220ad446e43c583fa174215ac2b507b6377c6c642b580222302130c683081d00461308a75002105062bb824f14e50046008863b04da050421680fb109e34dc2a886050b522b7415a80db066905066fe847d0ace004431d814109420f142628867084a162426d893310ea35dc0ba881689b711fc2b38dfd10ce10942c484db09d624946bb817311ae0d0226dc56709b613ae19685ee89b727ec6c989d6894305046fe847d0ace004431d84a110ce108436786b109d6136c43c86a90ace219c2118545084a1624210865d04da0e743788a111102273449d8e4903fa03a471488da8de3159c36784eb0e2a082c37847158d9e13ac56186f190ee249226dc63b04da191c074859f09b51aa64fe8a4310ea26fc1c3851b1bc9167e2bd888c89b71aa46fe88670846151426d8e49142213044eb44a1828211f425082d50c7613dc6fe859f0d53277c2608a428b3f159c26d839d1b1a0f6c48f8b7513dd12860a0801109ee0b541718dfd0c76167c50d8e2d0941167e26d8d8d0af621c226dca310982276a250c57b1b320e6c4388a76828337f423e85670022160c31d826d0926128424f847f078a13144338421084a108c32e86b10b12151438a83071466273c44286f1142a291c49e81fd070e35dc29888db053205d426d80e902920504354859f0d151c564338dfd11d91316008857708fe09b428882e306820b3c70c8e3502ce07cc25743c5802215dc23f863b04da3664262864701ee225423f8d99042215dc31d826d0e2a16a415a8335078a12cc11c825e898b09b423f851105c60d041458e34894318ec6fe8567098a248443384210d6228cc4e78885142a2984523893d03fa0e1c2ba839d0a62128459b44c58c7637f42b3826d1242219c3238421084603a432e85451466273c4428a4703fa13146c6492185aa37ba476ca3313e2364c52348e39a6e157446ccb4f064121e64fd8a1b146221de1968ad488fb004453a826d08fa38a42b388d910ee270c52988790b221084212865d0b1207f446d8647126d236e1058d77053208840b9813f015e0d042da81228c0b38a4077860491b311f4427488f8a362942427c2e317951e7642782010f3911f60088a7501f628dc07485670c7611f443b84230a8a294c4478a24912b225446bc5a9012d225623f83410e2a0b2c18081670965223e5018e49147522361f987f888fb03ec51b856708fa294c27b8421084a108c35885870a8a03ec17184390a2203a44e18879147607f4716868b065222342738d8719e5223628185110a620dfc1b4834100c205cc0e8487187b21fe612682aa8023098447887f90c7609b400880fb1c5609845b5842d0d6e10ec573886711a6223457388d3106f0f7456047f991ca098671580110d6e10ec1308a5510c6159c433826d01f610b4211851d142e0e1c6a6813f024a0e9c030832106520d52130c0110ff21adc21d8e2b04c220da41cc38713ed098613680fb04c2159c433842d0c7620e41ee88710b222b04446c13f1562048a438c3dd04da03ec130842d1bb224f41058b19156d20e62b389fb146616441e18d3f070e3534495813f1b6120de00880fb1c56219c3fc826108fa294c2c889371be620dc1ef821704320b2c4f247f98ace1fe443888389117082c14c8dfb1a8d21c671580110d6e218c2b5826d0b3610b42e185bb01f610ec7028a17070e353409f8adc90c71644532486184da03ec323483994aa1fe6136801101f610b4715863b1072218413b87f910ce159c4388a331c1e26d2430c26d01f6098a41cc26d01f6159c43b89c314a621e42c881fd1b7a34423fcc3dd152602bc375ce510da300ec09346058faa1c54190401180222374008860511e1028623f80a08c0b004431d88e511a60f7431d8e2b002220e446940ef9a6e085c10c82ca805b15f456540119c5603bc008802d149117360f884ac879b0c0419342338416351a016ce0d04660f3453283d9073a159c70284230a8a09b472680e90b9a285c6858dcf087600b449f45cd9c1a381421185451c9a03a432344c58b9a29aa1e6c2331c0a3632016cac3005a298a119c63b146900467158011147608cc1ee88670ace37f41e685350d250f3643383dd1bfa29da119c63b1435004671584c50022219c368416384921b72050c301095900b6180857d169a0f32008ca5310ee164c30287f90ace164c2118545073a33fc02d83c31a7e1b3c321810904a602843758937041615cc119821f1a8e058c01680108ff3159c43b83c31a7e218c3fc89208c0b08442c9856710ee108c2a28a53073a09b43028a02906f09b469b45cd889e0a62262c63b10c2164c2b384c510e224ac10583c31a7e087c0ba880e898b131431d88610b26159c136821114660cb421185450b9a0f6441b839b1b0634dc21d8d0c906f09b4302ccff01d234da2e6c5670b26108c2a2864701d2235c67f44c58c7627ea23ec63b144900462c98d0b0b9a33fc09b847d013e0042077ce2b01de20dc31d88b7098a))) (q (q (ReplayFast.packedGroup 6 0x2f461ec80ec979715742a883d09087165c286884297730cfc17e4b9187560f4a509cd45081d0266048809917211ff627b85010ff90a9e52d8505142506760b6819c853b0a9c14e85ba86bb0d7403b801706852dee1c38d4c96d72dac32e4b75890e2bba2f7c5010bdd2dbe13c8b368d5710dc3554b6b8c9a2cda5a7c0b315512cde1068258963304fc1ee8bd0962b083c13c822e961309ac12f4af39b762bbe2878336817b10dc05e461b84d6186a300c5bd0c0129ae2138a6a94e7144c5394ae98ace33a250ac59b14290a7e2bd85bd049a0a7a573ca050019181e095860695cb016c5844add83922b720e5cb7b1c3507262ce81c9039637aa56ec4210786197469f8ddb05311dd62b28774880702cc70d429f88060a7a510c3f108d527a66a08e1a93c30fec4f449d993c227641f08a2095ab13dc2808a1295972e4c62e8c6b18be31040d08d9095870c141e948599242216255dc55d0db9000e0458002956316041e94aab8ab615341204a8f87e212d2543c27102ae19ba48ac39d077115fe2bf84b2917f245445f4a73890a05f41a04917922e007a48ec91d13a117d62c085f4839b06cc0e64a6b888e1ad2090c39f1b5103260dd80c90241299e2ca8591132129862c9859512f929462be8bfa948f16b40944a438b32290a522c1bb001a2c540cc4a43924228ee1d38ae48d6707b419b40c981921aca32bc1690cad1a1600c8684946f32cc5e781a5198528c615c801e92a7254c4aa83df12d5254e1ee8952942b00646af46738ce60032508c2c50685175624085d4922b389c1f089148b9f173c10f49ff8ace2daa328c8d703de1b72141cc630522316a04fc09f0ca2385c141491d932609e449f4917885a0ebc07c83450641180e02f83770c05245648a891707ba24724fec509100127de28481d093831f343ef82790fd91b8e3718ba115e6323a4a9c3e112a5265e0ba836c90b316045fd485790b20f7442b46938ac2388434949218426265a308c03b0c211b8e49086e28bab175419b4997842a007a494c535076924860d5819f175923f616588ed8b020eac10a855e817710dc1d1801f01760cca471c107024d2216718888491af1604121469d8ace1a7245fce3312512236446899d13660f6c4e0488d932e0f7c1ee8998910b27cc51a83db14a91b8e6548af31771029e10d85f8814b0294053855e8bcf083410588fc8bab143c240834102fa05cc020832f05721b8c19482730ad6165c442833d085a22342dd85c30a3e22fc00f85790abe08242f3813f11c623b410f863d0c7213bc32e82990baa235a476c7ed09862732471ca510986207246dcb6f08b1235e1008800917f23ac26187bc910b0ae444283428dc7143c45f88850dc522fe13981ed03bd1b8e2878481065e05f40bf82b906862234371489584f21892446c3af003d1b8e219801f01f21b8a440c2730902143c19b88810902143c19781c1111712042878337110b07b4569488383820cba440c0fb03e6098a43dc50f0b2e10cc5714879899627ca155c2ab095b09b46d043559b16349a155c4c905560d5444388630ac612b2435c21d07710d5600885bd06aa0f642f544a18afa12ba1aac63b06a910fe26588be86ab132421f886b002212841aa821110f2363452444ad884a162425648799c1a0d5443788d11b9a24a2435c01107de16f42a883348943111c35b443f90d60d542508a35087e36345224877886616f41f7887582aa11ca435c011109f16f42bc83ef0669098613086ce887f10fc443483d827e37b20cac38f0329136e1cf871280d32bbc67f401189b60044527801109b6297431d806909b60044427883d0ac223a443f89ff02ea2092427c4fd10fd20f61ee8a2c8e27082c6f983d9039e0cca377c3dd11a51bb62c88e0a8b93122438943b78cea0eda2a2caab14d113b61e185c91a7e087c29f849689d70f9c38841878082061a26dc4c900d1128613684da80d301a400884a114bd136e07d8d36894301a42508886895b23c46bd893e894301a45328069087f0d5443188f102f612821aac50709f2220a15ac55b095901a642780690022293a034ca7500d1073e0578d4680df05ec037414981d2048a05fc3e90e2101be6c4883c80d30044136806f1bfa01a405f89c9147a136c5058a5d11d2159c20f84ef0d9e1a0c210865d065a21fc2bc838703fa0d541fb863b00c228b419a82991c9216ac65240bf802201a403780bf0ac6136c6fe814910d613ac44241499bfe158c6fe84db083e13b40a4817b14d105262b18dfd09d6232a05fc01100de01a42b184db1bfa02fc43a411f870e26ea034c84f002210e4155834d00de37f44e48a3d0c7609b41298a5d10fe23a451681fd0ace0ad421085450cba01a453580e90c8e222c49c40698ace108432e82b50a8a150c1ce81fd0dde1bb421f843d10ee0a640a4844f1c2a0edc6cf8dd1023e01a434584e7039d21de210865d03fa0f14228829890e30f0c6a386791885213e008806f109e13343d3484f87ee158c2bc82ab1bfa10942c4884f02f635dc25087f9127912862b184a0909f13343de4715899a203a05fc8dd02f610943d080be8de3108432e8b24855713dc6ea40bf926615ec12684cb055610144ef40bd817e0ffc199406f81f610b40378579074e0c8468a83f707a501be21680fb04da0e9c34083391a6e384c05e806f024d) (ReplayFast.packedGroup 6 0x30fa5f6c3fb17d91abe28a86ae852f14b414b4bf58a060f0a583c56b160d2fb61cf8b4697d70e5423443bb81660eea5f4c0b302252f9e2398d6501c12f9652480eb0f25146e531851b14c92f8e2be83d297c331fc66281550ca92f7e4da80b30eb52f760328d0303a12f6e02e8de697b30e841f284470cd60ae41e74bd58d0a2cf2274cdef058109066d2824080d30cb403484e886cf15e41b3411f8a02047a366c5650d992ed61cf8711007e0bac5d8c2b707a52ea66a8822e94f316fc53c4b998a1a2bc2435c2010f4d1ae633b856710d61ae25cbc2d312852e564d98ac5849a2b125c1cd8504a12cee26584c913e52bd62b582e3148524a64948584948f09e44cf49e7824a00dc091408582c202142f6495f9bb6220467e47f190262a0a36bc6d71ab5106e051810080ef00dc03b415d87ea05720d0c32f08360792004c7f10011067e4af819f1732068463c419f8356067c5cb495f98ee2e540d28c7491ef16546df48d98a1e09ac0f244518ace34420d7c1af1c5623642288af491b332540d48ba8835f32340d781a3176a11445d848c786820c7c25a45d784e6048a294c4cd102d149e1d4830307a512c601e803301c9129626a881689470fb41ea43c783e20cda156c5c104e20ab21bdc3eb0e210c4e28c8ada84572cfc46c42299a5637da0c9c0b710910626287832e827b0b3400f848f01570cf4331407f8b26014e2b288c680a316ac523400993ce02aa002c00500a62f9a002c19304522f8c002813d17b223dc5c181a503122f6c02885290011014603f81f300a1064e1148be303262f9c1158d1a8327001409e8bd9031223dc5c181a503262f841b88bf484572f7c002813d17b2062447b8b83034a064c1154229800a04f45ec88f7170606940c484a506262f6c4af8dc6827b07c403fcbed0a4e0012029c00503ee08a2002cbdd1c0600142518e36800b23dc5c18b3b03da2fb447b8b83000a07a45ec84b117b601fc0f5805d1b8e2f846f88da30bae014c47b8b8306362fa41e38d91027a2faa002ce0303da2fb447b8b8317b601fc6e38da30bae2f545f1837b00092f565f288f700a62e0a002c31300092cee0d48e0291ef358c59d8e3683272f5409c88f680ff2e0c5ea818917ba07a45ec81eb17c206a40f68bed094601fc0c94e3783da2fb2701c1e917b12fd60f98bec895708545fa44a9895212ac2af4bd786e23702028c05117c1041e2238106967714946b28be6845707cc5f0419384562cec0c94001835200020c4c09501222f5c0c48b82804f02440134d6397ba35946b14d9186f60df45f183c717d5358e2978be697cb0c1c68c4bdf97da0dc41bd837d06ee2f9c5f18beb17ca0c0c1808d63090e2f7c17b4d63860228145efc4470731273602e8dc092bf358c02945f98bf2257a114c52f17b9062606b8bde80a304e45ea400980ba0622000c4a304520004004805091ef36445ea446188c20f5a45dc8bb11ee380a4bcc59112f126360ba88e8927727344c68279127538d649c89c904f22622420c855108209e44264e33936a270c1ee89d08ea70f7445683dd01661d4a718c9b30eb202cc4594e2d8b2a351a36ec9210db925e62c9859512f109fe2b5827e991f17dc6e485ec980735c440c45e5810e17925d6c03701852e8601f80c2845306a41144b87970e06a40d18ba0970f323c0d78bac970b300c5c381a71709300e0d481b11805105e20b81029c5731d40d48b94991b06bc0d18b96975702a407f4b9d975632345ce8bab191a2e7a713c92b12e609e44da4e218f5a1e643f34e198af20fa419a4e17821a185a5d5c1ad035e068c5d54b9d834e2e7220ac59512b90d7e1af8415038135760598d5d1a8d1bb627d86ec9c2b051c6ad4ced873e33b2707c4f713db02cc6a348e783fa239a414c9ed105137b62b08dec9a1f145468747478a061d1a706c06506b132360d481b1035e3232705c595028e37b2702c21104c937fe1cf83e507a537ee086814c9bf309ac13146d38a221b4a6f7c01d0036086a6f5c0b907d603926f2c59109f61082340c01b075a03fc3404ddf84d6388a6edc01b043218c413280fd068537561358dcf80ee07926e6c59109ee36fa6d8c1f3066d36860f484ae9b3f1e240bc870c806b00d402b4d9782f21c2a6c9c15708d936261b2867c965304e459442818a0a2b5a12dc56b0ad20132040c081050106ce10681b304b510662438336858b0b1420c834a8c3b204c3404015802a18726b9c03f0e21357e2c983c29aaf144c1a0485990b2007a522c5a70b46077c5224d4d808602440794d45803a00541368e228407009c0d582029a830e7c5584d398b6a16e40f14d2d805e01e268bc6730572003236ac39f0da9343601f87409a13143c131825f0ab602a4598832e94af15d40c58b1491cf33dc13c8d56912716f41fc833490532fa4611810d1851013640f804d104612e441447bb90461eec0bd87a4907f05d40bb88e6903f135426484bf103d20ce419889302ea20fa419c17902ee20ca026c4cd0986295a013c027009933ce0d880528e2f1bcc26a87168d571d041df83bd0d5533a60b585e08c6b101c08042038c6a080a654c47f1a3532960b68aca809b06ac026404f8046013a22fc01308bd310e107825897e7017402d8bf288bf006c17540a7803a006c05340c5825a117c0624adb8a162b6a5fdc33d0d01)) (q (ReplayFast.packedGroup 6 0x1e445298d7114650b06391844704d609cc078858106c20e9c2dc85ad0c3a2b141e982c115060afc319855b0d3203c42c083a70c3a0f4c137826b04e60d8439182c10876111c2d68ac50a022fec44288cb0e521e1234cc34515ea1aa2319c2f10b5a2b141d385b30b4e28ec54584870d510b062c085b30b4e2eac07f8a3b0582004c182847f0c651a062c08d1507a5187630e86990e46111c1b083a707ee09cc34086a88c3b1874391827307b2111c21d83610a0209bc1fb878594021da44fc89a9119225b46eb461d86c21c8c22386990a020e9c139877b0c3a1a0613985b904d61a0419e8d0900260bb23bdc729119518763a784f90c391d3e45088e88d331c8c2dc826b04e60f64223843b01e20d84280826f0b66169c2db83f70f0a1d3c3bd869908fe2bd234cc69910331c3426c87648d331a643ebc9b51ade22d234cc7d71bae1a6436185850ae227bc26c882a8faf23946b78a248ef709bc135827306c21c8c223843b11e21e4c3bd89931c3602cc51a477b8c7e155452a8dd713a11d3e50b877b0e9d1e161d3827304d616e400e801b002e28c4684477b888e10ec3bd847f1b56161436385551406375c3b5477b874e23b43ea8d088e53280c3b58d7113f51c8e394872301e11d3e4d088a91ade1d3a391c3a70b720bf439182bf0b4e16dc3bd8a8b161605fc490477b8b722b82394c0f104e616e41b085010e511d9e2d985a70952091a0d7c767035e206441187051ae2201a0d7c1af149a1dec6b78a1c8ecf237c0d787b68e530e9c17e8d8307ee0f64394833d09fe28243b389f51ade2312394c3f10d5313fc27b878488af132441242978fae13e43ed40f1852e0f641b0827304d609bc3548729121a03c413c87391c4e02cc54983f7127d03c614b83f108ae1ca4139836101e22ace51281470ee503c622b890d0e5209ac1398361052e1aa41ec840707ee03c4059814715262952078c20d0f261ce454985d3074a03c463c445784d609cc1b082970d522434106872907b20e9c2dc82950cba198431c864d0aaa088459b80e914d60cc421d8457144a273e0598782921b225c394826b04e60d8414b86a907b209e448686ad0e4e051c1f888e4921b0a5c1fb88f08e5309bc39488b4920727a45f4472984de0a5c1fb89d104de0a5c135827306c21aa41ec86b50e5635bc48646b58ae62f7c55946a9914a0f641fb89730d5202cc3a546a99526264a1e7c74b12e635c44c9429786c21404139826b04de240c14b86b516de16b42dc83cf0e5213dc35447298b6e303235ac5b7128613dc606894c852f240c1378501052e16dc4d584f7181a273a14bc26b04e614041b085b90e520a5c2db890304f21ad45b7844709ee303435446b58d6a03a42ec8bc19a4a361a14bc501119609ac13985010e522f041d3829708761b64327429784f20e9c14b8c4301d22fec327c4f711dd0a5e327864d0aaa19743938147052e11625e0c5b90b5a2f041e788e497830e9c2dc85ad1186111c5a34729912e09bc13582730a020d845e085ad18ca23cc47c8729028e35c4482809711ea0f6c1c58c7f0f7d3196137826b04e614041b08bc11256244439c80b3028e072c10087cc981b120419e832e978324942dc85ad126e0f3e340844708d20e3c1e7490386c21404139826b04de240a1b5c36b1b4d1aa64778a530f22264449e8a330416051c05982790d512dbe4fd876b1196259c49280b3041609e411086370c72378432e8b6f052a03a40a38a6b1405240e27f84f7141627241d38a2d0f122624474893914ba02cc5fd88ff01d218dc6f08b6e86c316e4139826b1a9a358c1b080bf0fe20cf427f84f714b91dfe254824286c3169c2d985b904d609cc6b182d30d020d84334c3a706f635045f987f119fa0bc230ec4cf13e10d8613782511ac616e4137826b04e614046a685ad0c3a0cf414682d3037a0fac1bd866906b602bc1b088130efe38d427c88ef13e2294c5328dd907c22adc55989028eff333c6668c0d18ca1dfc64080cf17820c5c2f2477f88a604343bd84f90efd18761d3861d06f5358e6a68d618a0213fc5054d598af20f4a6a6c5b905a229cc6a0cc9506f5296e33e81dc879f0e9c1e74a4b8aa20f4a11ac235051928a66b7873a92db353c1dd48a1945a35d43c447858f0a23bc5258a5b1ae228a2334ca6b088e19a23a2c8a112da25fc3a28d71130d095e621825703c2363c6e34d0981fe0c8264ac0b90182007a61fc12b19292fb62178bec973310c461f4af197322bc20aec57d02b933b62b68cec8d030ce434044fd84d634220e6c4fd0399017602e8d4c99e7024467942ab89260aaa001c135000531d62e08c7481933674064404f810e013a5f9c3eb1a811aee21486ba80b301645f94d518b2e152c2a985210966166450281f30019350e6b0801b03d619ca090c56d0241348613781e4898b141426246a18ac21a821e2c5030789340e2b28d20813f04d404f4a3b8b3228ea0cac431032933f61098dc487270c741c94cf9807a356264ac0891bf508ee11b823b058112862508304854b00ec15c836105d50a6e14d82a50b75153e20e834a8093153c0244c8d87d22ed2578caf1002131fe1008b2c95e314545784c798d82193462142b1890a0d020c8c47f19f20642156c5c104e20ac4156426181d6098263bc4331a850526057814898eb10cc6c94c3f8802) (ReplayFast.packedGroup 6 0x8c0148c1107e2119401482730b5a013c0734029804611941f88273005236245fe402988960fc401180290256023c0428bef03c217f46d78d2f1afa18642ee81510216302c0e98c011c7a07a4602410b84d609bc1488c1303de0a346038c05044e06941b9408584e63622014c02308ca0fc4225802906c2021469781e102150d861f88465004618646d781e104e616b45c7804f17dd021622583f108ca008c014808502173114095810b029a02545f781d71899021631480af004611941f8844b04e616b409980e1010a013c07481bd17fa20a40a680951816301c2f681eb1825021609980af01d2112c0428bfd1052053404a8c0b03a6301c0af8c00810b02bc07082730b5a013e33681951be900a61e781e11b5e186401483cf026602140698c29009e02540a6408584e636245c4404f81d209cc6c48828805300a4069800503ae30b2014cb8903ae2efa011c465010a0fc422582730b7216b40de8361009e04340958c3f0c2e186401480231b5e07841e7cc1d01a62e3a027c465009d0d36395875a809f0fc462281e10bee34bc6e885dd17ce034c5cd84df009e0d341838bcd17410dae2c08da50db90216139826b04de06f41f885ad17da11943a088131a1a112c04280d318d20fc42258d0d0e8216b45f68465010a034c6c48c110b5a1d0406983f117da11942258361989e07846d78619187e3222042cd89073e16cc2d380e7079e0dac05c839f0796346c15b8da901ce08d464a816d06c22fbc6098c07010a30121b0c36108aa2e3c62280231c2d11560f08daf0c3230fc6458c7d010a31ea1e7c0e71b12204c05c839f1882316c5fb812d01120f3c1e58d1b056e115411a80b90b66169c64a8cf9194911561cf85b30b4e36a21e7c39f06d735645f9825086c304d40998c50825f316c6208c6f18c6180c6394115822618343048d3f0d062d62078caf71539026e04d83f10b5a16e404d8447074e2d1a04dc26f04d609cc07886330136160408a83610ade0dac472812f13050dae04d858104de09ac139857d0b720e9c0788633022a0d841b5893b06f61fc405c80c1146212ec5398e34825f1654106812f11ed0dae2b0828d079e1c9c1b588b4879f11544a883cf122111562b0828d06d61d2c39c83cf8b2a1c4a1b5c1471ad22d4457f80d106f50d863c98a5511e227444c9893f028e159c1b541cf9a8e0516057837a822b09bc135827301e218cc04d856f0afa160408a88e50f06260c51285e70b2a27b208ac77b13fe04542ca83cf1149045608a875b116a1b2c4da4115822a1c9c6bf8772822b051c34985fb07ba389a04dc63304de09ac13980f1074e16e404d8331087604543bd89ff028a239439388b5114a234c0a38595106d05160a2878313060d845124145879e16540a286cb136a25cc7058aa5035a203a0a2c74b0ee616541ee8e431afd0456137826b04e603c431985b901362a0c1d38331028a16cc2d383eb06f602e406080af146204540b581cf116a31644a841cf84e609ac0e7872718b21d2a0e7c56104d6073c47288a5112e051c1b5c59504f217ea0e7c26b039e260c2f38e2c839f09bc13981471ba6046403081dd03ee056c6f6825115f9051621d879314aa23c44e88993028e159c1068595158204be1ec81cf0ead04563ab83a70b7200fc15c85b31486169c6a08669091e0b4c34040ff815a172206ec16d0489026e139826b102618cc04d88a513061dfc1e7409b8f0a1584135827301ba03fc04d841d102610ec074863304de03c42ca86cf1bc204543ad88b5166e04bc1ec83eb0fad04be37389c30eb6158421184f308421a5c3ab89b51c662f7c5f48df3183a1154619812f028a0daa08ac0f10f0a158413582730b2a108434b80dd102610ec08a88e50e4e375c1ec83dd0eae234a08ac78501d203c43b383d907d6165455281730ac208341e1867908421b04139811512521dca3b3c59501e209ac1398785154a05cc2b086cf1bc203a459b8277041a2eac40983a707a61d5c08a87830e561dcc1ee87671b5904562b0842309e609cc4f68ab3022a37b43d8c06103ee07723c2c27304d60374409843b01d218cc13780f10f26295447889d11326051c2b385951582108c1ec84f30eae2fa451a477f87d61d5a06ec3a707a20fd406e477b8f2623c44c98a3506c316541b0443f90f2297a0d7c8310402274206ec5b904e609ac56f843f074e0f5c1e883d90c6609bc2d985a70efe12a454587670ef607ac0ad80ff07d603741cc8b45035e2e7426488308eff09cc1358baa8ef716cc2d3877e8d6b09e4621443f874e16e417e827304d60f5c1e886330b66169c5d580ff0abe1e1436c86b50ef62b7c23f88e9099210fa3c2cd15090e0fd4178477b86020b5469e46b5874e09ac36c8a670d6a0f4431980f107d60f644368a348d6b159c2d985a7074e09ac1398bab0abe16e41e883d901d218cc13780f10d6a0fd456f847f131221c405984c90e911ad61d88567041a27b435a872b0c422cda395c2790e711ad63ac86b50e551c8e2bc83a7088e0fbc1e846a98d5202cc29d8d0304411aa62b386998846150c6ae46338b5a3612120c55b04810d860598a84858315942b387b081e316b40788ac50e46111c13983610a020b043bd8a16858309ac139836101e21c8c22382c10b020e9c2db82d50d522fec19e8bab05f607cc0f882468c3b))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac13785ad011a024c562875b12a226fc4da89d101d60f7c4cf838f1356140403f409d8eb20f7c3a64093813609ac21d827304de024a04cc0eb073a0242049c9110eb6254445a89bf136a2f7c1ce80eb081e2da4343408d887600041ec809b04e609ac13785b90b5a11cc09f808c8123284c621408f91e62d3c44c408d8eb6254445a89bf17be022e0758114810b16042d985a7151e0f4c476855d075209140cb801e81030b145028460809315642ad8a8f090e123c056830505ae007a013c32f05f6156c001c1f104890006139826b04de16e42d681bd07e2000c2398027158a00040248d23113201745148944809309bc139809b07e2000c2d685b908e6009c000805d005101165078a1107a500965ca88b3137a38c4078400187e2000c2dc85ad08d211cc09f8027158a0114137826b013609cc02e8059009202041e4808513fe29842db800103ee075c0e981eb03da09142ad829913160cdc2c68d27084a0d04536400187e216e42d6847301ae040c113800103e6022c13d808d011e09546158c4b176e32f40128ca6811f31045c98c5f013238e2046cc6304aa32da045cc6b19c230c46288cc11792009465740018b5a16e41f8846908e6035c562813f03ea09dc14a865d0cbe19343618001035e161429b84a504b203ac043c4d50e1900065f08c63189a33245df8cad06e204cc0498319000100960498025034a0dba042c09b04d609cc08185b30b4e08dc0cb823b095202b418282cb0099020601385ad158a16041f885b30b4e2a3c1e988ed0aba0ea40428245032e07a40cd801f009a05fc0404085804e16041f883d3075216cc2d38a8f11da16b456281eb03de07cc6368085003e17a40be804c810b0104040c03b03b901262d685b907e2000c239802700ba01642c080e500aa0f4c55d81ef0091015602a801705fe015a02ac05b096201540178305033608f40f581dc80bb34343a08bf301a20172022c0270b5a0fc42dc800308e6011406880591a1a2fcc02ec2b700b724841b5405981a209cc02c81eb03de235c10a8bad167a077202cc0d104e616cc2d38aab047a23b45d68b3d03d20772022c5ad013609ac2dc83f1000611cc13981030e82010c6118c1d186e016c09981e11b5e34bc60e804500b22e3406b8c2e80b317740498bd718760c640f68cf31859009e001826b013609cc137884f004d010e452874b016625ca015c8970e7202cc49540278b5a0a341f885b908e604fc234843b0206009c4a88907114a264c3a5820b0d5a15cc55b80af0055009e09f83f1004e010c13c86ad17ca31aa021c13f07e224cc44b873901d631ac634811501a200ae05987411c4d009e1f8802701a21d04014c9bf116a26d45ef80f0804f31a4667834d01d626fa001c26b013609cc08183f1000631a4013826b013609cc08181d70006074c0de802b03d600a2015c3f118822fdc62e802b0896316c0f5812d0c2e022441480d303d22b2a014c00307e209ac04d82730206009c63581d700b22fdc137865501a2035c6388c2318820f5469282f917262ca4022804f010e36bc0148c6e804f09ac04d827302060fc400180271882089c631844b04de06f4634804300ba2e4c0488203010a04e406580810bf902166348c6b0472317c0d287cf0bb21eb202ec0d701a6316c6118095013a0312021c26b013609cc08183f10006009c6208227037a010c5c980d701a6316c1418c23011a31ac5fb835d03e604ba021c26b013609cc08183f10006009c620822718c609bc048804318d608e462f85df034a316c0c78655027631c2021c26b013609cc08183f10006009c6208045044e09bc09c8283019619546d78c7107aa34940278c6f18c20dd44e6402787e209ac04d82730206000c0138c6880530dd46e0402784de16b45c1402380820612001c05d00060fc4011844b013606f41ea8d25009e009c0eb81d3008635940144043811e3372014c0e905f20214085815f0052078462b8bef171e021c02140298bee17fc6e484e50bda00a4671405d80060fc4011844b01360f54692804f03d6009e6638cc3004e3132001c5ad07e216e4011846d0896026c00183d51a4a01740278ceb18aa04dc0f085ff09ca07cc317844280bb02140458c57026e0dd401484a700ba031a045c273026607842ff84e50052022c1bb81f319dd022e572808b1b123052042ccbf1896009e09b80cc80070fc42dc85ad004611b4225809b04e606f4001835d03b6021409a808f0216009c65f80cd1895042e6518c47019b102c1ba8b1f03c1009e0af85ed0c4e176c6d7802703c2031e5c780d7189d023e65d8c9f18aa057c64781e0810b338c66e813708160dd4220868f1b5e0784628400387e2008c225809b0006338c09b8c5107aa34940f0804f0bfe3374272802988160dd422040038b5a0fc42dc802308da00a40458003010a313c572837519b502161f880030136344c66a404f8b5a16dc0474003811604d40fb85ad07e216e4011846d0896026c2db80d101ae0f546928003009e010c042808f857e283c5028b99066e147c1824085946e31545e786491965013e62b8bd3164632d2001c08b026a07c44c5804f008630e465f810f0005010e02d840b06ea03345728043171d013e62a862f15c900a660a8c1101a2035c0028bef171207840488d2f15ca17741be80c7182e07c4602402387e2) (q (ReplayFast.packedGroup 6 0x2bc3a088f1146a02cc3c94071800601fc0158279041e213c04d827300e223c411086371bc22f946214071800601fc015809b04d629841398561010a09e439388dd01d6310c2c5864d084a1974038408784ae08c2042c279041e17cc11086370c72190c6f0865d1c5e389425f82568057000c04d826b14c2213c0158993010a22941058d47008a134c4ae404585b20b4c0224085800609ac015809b12fa22944b98aa9073a29ea015c26b04e602bc3a080428007000c135826f04e6026c000802b120d01c62958292805716b42dc83d90b6e16544998739112e00ac075820d1c36351c31b863f0d06378427982590d2a044c08b813f08da10ec2078411073a0ca427183511c4e24f44928d0d0e8202e419782cd0dc100ae05787410055009e10786390c9a088462180af01d61d04013405393b61d9446080cd13bd000e00083d90b7216b40018bf300a6346c02e847280a7000c5f982b70e8202e4686839f0b66169c67e801e809f080438540038b5a2b1413980030063021c3c940038062026c001802701d616b4562859500020f6402788f111a60f7c46080930876014c28084ff11960b54474404f800616b456280b300a9009e50d80b311b9000e135809b04e6040c2d68ac500620004027843b00060eac10a80ad0ca203440138071094a2922038c59501d601c470d88f111a60f7c02985011182065446540718c6e1a0c2078059873a015651a84d5101d009e2ca87930e4e04bc1068d47032a14043b540038b5a16e4139800107b204ac061826f04d6013c2d68ac5087627fc04d8273020600c42ca807f027e195401380710006016404288dd073a03ac1308c210a463092013c273013601fc01885ad158a04fc137826b00020f642ca85810b6e1574104855b07a6015411a8027140a022c393810b0f21022e4ff808a825f1dcc1ef876480ab160400083d90aba01541e9412b84e62e82061cba117cd013e04d82730b5a2b14018807f00020f642dc85b708da0f54692813f009e27fc038808b810a165446e832f0c9e1b5a042c595041a08840e5863f09e6356c50d852b13d901c63938c1903950166469808b143500c62d68ac500020f6404d827304d616e42d985a70b5a2984018847300e21f744518567010a02bc02c898702f208942c48b20810b00041ec85b90b5a00c45f3407180020f642dc85ad00622f9c2dc826b000200c42d385b304e60f642d6847300b201c2040c4c90fdd01c63ef84d11311016602c858117420eac4768ca907a5016668680b900931af409a404589fe14044b1403184de01641398655027e09ac03f809b14c210ec08180310b02034402e89ff018617ec21282770b1a0a640138081009215642ad8a8f058602b4022404983ee09dc018800107b216cc2d38049002e17d40428237027207d2024c5b30b4e23b4135809b13fe016421d8045826e01c409589210005009e139826b0136040c2c0800107b216dc01380450676012419b851f00061574097846082730c0c290412b8b7216dc1b4807103ae007c0cb81f4818709cc137805900ba27fc32a826b087600c42c0809b0b7216dc0618461151e15741d583a900060bdc1a5812b047204dc1b4807103b617a400f412b93fe09ac02c843b00020f6404d81390109000e0f98002818709ac02c827300ba00c406b80d10136040c2db83c90186156c16180ad0256012450782fb03e6009a095c9ff04de09cc32a843b013609ac2d985a7069604ac09cc071026f25f44b98991147e259a095c55b0b02007c35e816b02de0a5c12381eb1739030e02c83c904e609bc32a858100020f6404d85b30b4e23b42af8213025604bc0618378825f160402282bf05e20b5c490412b8b6601641e485a70b02157c139809b04de1954181892101860204072c51f16e9030e2db832f00e229b40bf834080e316e42db807106d101662c0800107b216e42d985a70b5a11a45e58d2507aa17d402c824703e60c74250405983360c7418240318b0200041ec82730b4e04ac328855d042a0f4c018805900ab0154072403181c6039c01880c28257160468682410269031e104820b041a04da03fc0c7019601fc135826f0b4e04bc0958209041604de42288f2825709bc135809b00fe213c0de812f1a461d0405780cb14c2351c0958949099e14145cb8940825f09bc427812f13a104d64228133813a2482097c07f0e8202bc137826b0136032c1068a611a8e04ac09782d30266134428287e2826714044d1412f825e134426c899a825f1f843f3412b80fe1d0453980f185a23252063c0c7090203c403f800107b20af4065826f04d6026c4278a610e8202bc0de84b5060a0b4c187812b165e348a095c20d0a02351a063c0f100fe00041ec854d057a16b42d385b30b7209bc1cf812b092205ac0b78dff057a1d0468d830508e60c7c06880c682570b6408ac305096903c603f80cb04de09ac04d884f0e8206f4243847f14c202bc0788949138a0834085c4f71a8d03c62b380af09fe10942c484c916b9032e13788b4813b0adc5f9407f84de26d4427826f04d609cc04d800100fe26fc1ec85b90b5a11b409f81bd019602740788d23116638c46ad860d1a7e100a078c3df1282229c066c0eb0166240a065c00100fe0f6404940c7970e1fb2062ca730595024e2d685b9011b11a418e83d480ff10ec000809b04e6) (ReplayFast.packedGroup 6 0xac13580010086026c4ba859304e61d0c001896b1526254c02284ff0a0225fc16a8960808b158434c4043813609ac139802b0006010c04c804507ba25a439f8593028e030c47c820b16fa14ac6a340c3813209ac0218003005601141ee80c312de131c3e940c384d6010c001802b04e6000404c804507ba254c2c1808d0fa613443a2404584e609ac549873f028e011204cc04304d600ac001826f16b62512021c09b04d600ac001826f0b7216cc2d38043128e164c04c80c3161e23ca061c09b04d6000c01585a70b6616e41378043128e164c04c8b6d0162252c2b88ab7018e0dec05c80c1014e1af4247894909f22532058c5a70b6616e41cf8cfd014f0dec5f982b7192902661cf83d907c21c444a082d305b20b244a18949192a141425d8713129633f4479404384d609cc3a5802b0006051c0218045808a0a6465c865d0a6e2be2022c52b16d9010e2dc83d90e2209ac1f080b9007e051c01580030ac2169c02181f716fa0a6432e86390442089429d82090842048424a804505a60b64164896311fe26140358de5098e1f6a022c03f0089010e1ec83e1028e00ac00180431a9619742e3863902320894030817303b9011647a804912ad010e13b839f0b721c4404d826b0056000c13785b30b4e0244021811900c202642be8a6112ba0b640228e350e2612ec4804099817209ac2d985a7014e33e40ee404584d60112021c60d1ba634fc554822511ea0b6424a88fe805709ac45280430002026c139826f000609ac2dc85b7037a00ac456809911aa23341ce80eb0dbe16542c18561077219d433f85430d06155c36384230d16103c089811706520d4421d837500c2230c1b480b1018604140658c23116e0f7c2f283231715032e0a1813f07b20e944978a9a81870eac68e83f51c3902c60a180eb17420eac0518d1d07b203541d2892f187902660218001013600ac46a80eb04de22b42dc85b30b4e0e7c1bd80b907d6030404c80b10c8a197406181351122083c71287b481871af42e488df09762382058c64d0c96310c12c88910a822a346c1409984ee09e404888908057026c46e826f0006010c015814701950246060839f0b022fcc09a82b70ab6037464a402b8b2a15846ad86d70c1a155c27986790d3e198404888b5052a0a6413c802b11a61b5444b409187ba2a72021c2730e4d000e02180030f5d022e37788e48007010c3de80030086134426388e9011a23aa001c0430006225a035c921003e123c42240538b720512021c0af0b720dec021827304de2f7a021c043015e1584000809b0b72014c275808b016601ac048809900e203ac50c84d11005026604580af00a616e427580b300d6026427f88068133026c057804300a616e4275808b016601ac04c84ff1431026600082730b6e02640bc874e81330fd404c839b02ba13442638a2681330db431b868301d62dcc207841308760ca42718d25065e1872048ca1d09a22012035c08b016600042dc80af00a613ac001806b019a249a035c0530086165404d85b9015e13ac0358aa5011615840598e0b00e203ac0d6880280d7022c05880b3013600042dc80af00a613ac0218003037a02440b9836d0c6e18fc31c868309e6155432e8099019a051c6a5829904f6030c21d8a1b0dd2203c075843d07ea360c0ff869100d60e6c1a88412819b0004402808d098e287a061c14711b5026605989270f8a024e0a38b02812316dc585808b016602bc02985b909d62cfc27b880b098e28ba045c0af000209cc2dc808b07b21c443c183dd0ee5022e00082730f0609cc02980030e72022c2c285710f1a02346dc8788811b16cc2d38a7308fe23f2045c04300a6165405785610d821b1c3648639084215542c6836d16e205cc13985b7027e0fd407088c71b3d014e139805301662062029c5b9015e0dec13987730086022c0a3809b04e616e4057837b09a6014a045c00104e6273c00085b9015e0dec512407f96d60a52038c5951c162a9421281f702e6155c0ee80610d21010e05785b906f609ac452826b04e6010c05984d50df1010e13584d50fa5000e2dc80af06f6000c1358273008500ae21d852d08b1009e057873b113202cc1bd8944800709bc13980010006009c3a9809b0ae616143608677005602cc2e288aa805709cc13785c50ea1009e04d826f04e6000c05785b9004e0dec01440278b7209bc1ec871109aa1f92001c20f0ae606f413c8003074a1ab42e986c10d7e2cac32686430bee33dc1178dc902c237340db400384f2083c2ca8573015e160c2b0800104de16e40de83d90e22000c31c864d084233dc6218027052a29fc32f865b03c2172c2fb822f1b9205840db84e1071a0e6c1d9802b098e068c6bb88b702ba233a015c09b005603ac401402b84e61bfa013c583027e0f6411380af04a2038a001c279041e16542b985610c8a1974712822f04620a4c25f852b0c42095a000c09b04e609ac0de800100fe213c001802b00e216b42dc83d914c202bc3a089ff0116024c2b98279041e16dc0138779025e1dcc1ce80b5011a181c0488473027e0a542e785fb0cba05cc35c849508ea0d043c4409188960dfc1c7876b0a0217ec30b8ad6811b024421d808c804f02bc3a0809304f2083c01380b30c8a1974712880e812709e41ec85b90b5a1c9c46e88d301d60264621843b0c9a11b432e8cd68117))) (q (q (ReplayFast.packedGroup 6 0xbb41748511161500ce01980cb00ad046610081fd0de5044e2fa88588217006c59840ff875e03fa082c15d0752312207fc3ad003d03362ac80fe819700cc13f8167019a2d0c0f7859f009a345c06540cd863e0c9406640dd8f4a07f43f540cd99f62f8a065c49911f9031e17a800c807300e40c240c38b2a264a058c50f091e0cda04dc26b0c1502662b380b3163902461a6874a811f12342478c94811b15b4329407f84d2097a038c81d00e2293a037c06f0f7a01c60bb8d7880a70e9c1e840459c7e0a32021c5b50b5221d2005c00b1026105c199402980522824284887c8053141c2828868804f1404367402581d201fa001c48f02e10006139826b0b72169c0de8003008601140128633004e1d243c58595041a00043b881cf06f602bc70d86370c86378403887370aea09e435a8cf704622c540f0818d0bee372427b81b6800318cc1398003004e010c3c580010f0e12f43854001805218cc13582730006009c3a48595008a2b3c319826b04e6000c01387490b2a000404d80450ace1e0401484230a3a1ddc1ce80530ed236340468b3f0f1d0236685832d0899014e319800304e600040138781013600a43bb82d516ce3632014c09b0c6609cc00180270eee0e7400087810052150c27f85010f0e1da416a8b67076900a631f80450c6609ac1398003004e1d2410684ff09ee1e1c3c7821f02e62cfa013c0010006026c3198025008a010c1358027130216e42d380291446014c057808c80a728e4075820d0b2a030c0388934805328e407580b3080618fc2798090804f000c04d8633004a01141358147004e014c0148b051029014e02980eb004a051c001863304d61f745828045004a009c0598147044a05cc48a867f0b1a155c14c87b10231014e0228027016600940a38003013618cc1358be90c1a34fc33c89150053100c4bd40278052009c13586330006264a013c5a70b72010c3198025028e000c04d80450b2a08340298a41102a01c44988575031609e4013407180560dec16c80af0196351a029c045004a03ac0a380030c66159c02185b90b4e013c038893f00560dec16c80ca8053000c3198a34804f2ea414a4025804a026c13789be804b09bc00180270086272c01284b9138d009613780030086009401389b313960b64260899c804f009413785ad1c3226d2012c5ad004a0f642f5800304de2742012c26f04e6026c0de826b00060ec42dc85ad004e2b140128d22804f009c1d88028804f1cec013808f15222a72022c26f116a16b4135827300a63864000809b04de02c42d68045158a1ea43da87b30f56051c075804e808b16b45628201018e011432e82990526051c13c8890808b193402288d5112203ac35a4045828e025c04c804507b6234a04cc8b901d60262063c89f113a051c04b889b07b60112058c26b04e61c6c021872100a616b437a8201158a1c6413c865914ad026638e81471136229c027888880a7000c4784043800618cc478826f000618cc4e880030c6609ac4c98003013618cc524804301360004001863300a6026405889e91c2902c651c80eb018602c449a40c39552352435a409980a60004001809b0c66010c1358099130225ec4b881470186197414c82010fb9030e1ce86770771026670d863f09e602440758a4881232d8452a4053800618cc02180b300a628d2046c37b1445013e13c8d550d69010e04d82730086000c3198776808716b413582730006010c02785930122025c3a4808d0f0e13fc6cb8aa4812309cc00180910ec6135c38540918b5a2b14021404f958a1c92022c20107162cb2021c5ad04e6000c0218d850e49010e2d6826f04d609cc00180430b6e18cc3a4873704f2159c2c9804f1a22189427f817316161e1a021cd850eb100ae68c8bf28007134c0158043041a1654001809b04e616e42d985a7008a02440428099018e030c16c84eb05a6351c065872f0a0a1cd2065c2d305920b6c05c806b14d9030e1cf80c30e59031e70d863f09e608342ca8e151a8e277c16c84ff1479026601580030086024470d863f09e6011404d80c71c2a0262063c00300560114048827316b6010c10685951a8e02143ae873109fe1db4046876f098e1bfa04ccb5b14350246022802b008608342ca800304de02646a38b5b018e024427f89ae818f13fc4cd40918056000c0218e1b0c6e378404d826f04e608342ca8d470b7216cc2d382db09d60b4c06580c7019a1d544dc80eb04b209dc04840cd8a0a13e425d89a7134a121c09a40cb9c3618fc27986370d0608342ca8d4704e609bc2b98ab709fe1d544dc89a301d6356c08b844f06a21042063c90f0a0a242a061cbf3014e0adc67e8304813309bc022802b008608342ca80031a8e026416c82df0a02265204ccb5b1369011601580430006000404d826f008a02644cc89b705b229f44d64099808a000401580430006026c04c80c701d6277404280c2818f00ac0018043008a0004139875f010a1ccc046877d098e1c0a04cc00104e6031c04c8782818f00ac00180431c3618dc6f086b5008a000404d89dd018724b40468e3a813300ac00180431c3618dc106863f09e61a0c02285950002351c08b89e505b202641a8868b14490266015800104e60b6416a8728808b000452784ff0056010c0018c5880870114135800100860264269895481330b64264897e808b) (ReplayFast.packedGroup 6 0x15844f2876510be083c4eb418b89a603ba08bc0e9022d050e1488756811b1454046412f87d60982043c37d08fe021c3d784d300fe355c0b9819b0ac213543e187f3162e35da043ce4509a623040c583d906fa04bc26983af074a066c03f849f0ac210841e184250c8a34fc2c584d5010e247c1058d771a8e05cc0578b0b008716dc0aa80430c2219ba043c583117e2234008808702850e96460807f0ac2108c2a18d5d0ec904be0c583df075e0df409780ef076a1ebc6b583a4876b0f7c03f85611a5503be0cd80ee874b2c2c27a85a90b6a144413883df00fe0f642b08425078616242c586791a3e02bc37580e9076a0e9442b43b598ee184454343a58b06276400881b3028504be0c5837d03361ebc1ef8561025e05cc1d283af89ee140c42e43a580fe026421287a10e5904be1ef807f0ac22c2c27a83c30cf23574097418b8316134c4608173033603b4077418b86fa2c2c27a84d300fe062a002c0b300090e3607687bc8193032468b437d8b0602021bcc2d101750dce3a3879486bb13541ae435189aa0d421b5c4bf06d50b5e26a82d685d70eac17543718866170469d436f8a262b8a1b5c4f70a0228321b0c3a305f1066e26a819a864712fc404419b8646066c26987f486bb12fc3dc429589aa12fc14a881a86a312fc3f441138932044a1a6c591105d0b5e25f82d710350c8e25f882a8617134c185430f93fa1e9a17ccc9513c10bde2b58597090223b2175c58115850b5e3dc87071ae22022162cd6d03c50b0e2c0839f05090ad62ad865706810ab62418114815b248400f81130756365405642a39a7a23b214ec3fd04aa1d5a14dc75705220ae464a4297884e16ea14ac3dd10110a4621487f0850b15b42af85a506650a0e11f80c884ff35cc00f4261886a098419982cd1929098617083a284bb122c2ac8489192a0cca01cc1df0072078a12ccd0d05d501ae2cb806a84af14245ee425585923252120c215048508f62808d5e83370c041fa84b5033615fa11dc59114b908de1808bf2846b135427b882084631354382422f89aa201a113c26b15e508861d48da8841f0e1c56c42039c2633b20ffc44700a507d6218847283c309cc0398439024907764f584d10fe9076e0ab82ac83a7074c48481d3148e25020e9c95d04f2247a09ec273027905be1e18d3f1aee2aa40b980af02de21240fb883c839703d457741a3852607dc569418b94ee14d46df414392a6256a09ec51500e60792043c20f04f215cc0438b14826f09ac0a140ff9b76062203fc18b027a0b7c20a859313be16444f88137031604f4172807f0c620cfc20e8e1304cd01fe4eb818b0b26277c1d08429027a16444f882e5026e105469982fd167203fc19f8765042e068c03f885f00fa267c03281fd040e2a520d1c2e51bbd04f62c989df03160e842c889f1082a068c5fd80fd05c204f20d1c59313be062c20a89d7034627941c8838703a6072c30281d707d236da0e5c9d7026e16444f881cb0829075e59d89ea83a727ac2c989df031610a41d082fd1b6e0fa459d41a38b26277c223859313be062c21483a105fa0fec6db418b8b2227c42c989df0316120405581a2839713f43b2885f00ca2b4455141a3831616444f884810a161f54318418b93d60b9c2c889f10b26277c0558487097227ba09bc59113e2164c4ef84150b1e04dc2b4818b0742073c0d1848107d21d5c01f82d11c262d920d1c59313be062c21483a10346279409b859113e210544eb838707d236dc3ab8605064202bc01f876501d203f407a860f0395062e2c889f10b26277c0e7859113e2074c24081a313ca04dc2c989df13ae0e441c383a70af207bc0c581f316ed074e2c889f10b26277c17381cf8a1a0cf40f982fa8397062442f418b8fea27bc2b484150b1e36640ce891f03162c9a0d1c59313be111c2c989df084e04dc2de859113e2068c1d083f90395068e2c989df026e10540d1825d14d5068e2c989df0b7a16444f884270ad2163c66881a30a160b9a09bc59113e2164c4ef841513e6073c1ec81d3110a0e843ab803f011e2cec25f89eb13de0b442be813683a7074c2c9844713bd074e0e783d90b2227c42c989df03a6075c44241d3839e0f642c889f10b26277c0e989db03af0e8435d86d91b6e07cc56d41d38b26277c2c889f107621b940f98adb05cd073e4f982770b2227c42c989df082a163c2ce81cf13ca23040e9843b03ae276c2b6842903b61d9459d89eb0a1607744cf8285053a2bac14d891f054603b457e817316da044416f861b15a22a620eec59d1a96163435041db8b26277c4f2843b03ae276c1d0859113e2105429980fb17f620e44eb41d78b26277c20a8533152602bc059876516322bea0e9c1cf13ca16444f8859313be074c4ed83a10db2275c1c8838707d62de20e9c8c113e6164c4ef8415152602cc35b8764839f27cc2c989df0b3a23040e789db0742381c4f041cf8b26277c20a8a93015e02cc3b2815515f503fe07f8bb9003d072e36c8bea835703d42af41a3885618520cbc50f0b75063e2828d5e831b13ec54f4171880e0d0a0b7c27300e614540f3415183562eca0a2c03f0da1050e13282630ab607cc577413b8ab6154425981f1056904e668182210a76150460f41378ad6166c7048c08826b15b405283bd19f104ae242816706810206040843e82430ccc2d284a88197)) (q (ReplayFast.packedGroup 6 0x6e4522814f1bba05842738d67025a06f45ed43df802e006c00e8a3087b3005c00d801d03de0886518800c827704ec11040e387ee038a148c5130902220423080ab0521037e0fd8175039a037c4cb4293899e1f9c0fd8850809f27044208091170a019449283d9009e26aa0d8c17f02fa007a0d4c29305320f7c0a38090834f069c0d881a91955069e5dd81a7175d05de0bb8e21115e05d442842b980820ae223cc3f118e901a623c84f719fe01a434484ef0a4a0d4a19dc26b15b60b8c19d81f31c45148e146800c89c3170427044fd82e608d2270c56b09c113962b38b1c87970f2c1e4816a89c70fdc2f142ed80260bb2270c5111a01137e38486f90e021bcc37e8a970ded133e10081fd0f3d116e26783c283f307e412b430b828e116a0c9c2cf032629cc00f817f06150e8e17283a28483160412044db85a20d8226cc5970a160dc21f6c56b01860fb44318211090228ea268c5670f6d131e2b284c6899f140c27b87a2898f159c46944bf859e0b8c490423b899a1c2a102c47707f50456246811482ef124c0bb41978b2e065a0e7c3a30475026e102809a8293386c0a48b3681ff0cf40e780fe897b14644bb44bb8b26205a001c217000509d60008274806f00dc0f242eb80360baa010c5990b2e281401044b18a0217c2140c565050104862b681208953082c10687be894f07ec12b44a1882e022a24fc4c909aa1e7a24ac7a7104a35ec3de44918b822d2a23ec47f1aad0df6139837c857300ec0f2422f8b020eac23e4037806e373a024c2e50091050e0a18757057208ba244c5131a41120e0528ba088eb0d2400642bb85762ec21bcc2e506f111a60598a7b169d11962ca87de88c309ac0d04291852200ec46c44598afa0a6a14bc5c1052d105e59f80428357165c0d540dd882e037222ac66d166a038220bc201082d1136266887c888705ac3334441899a1ffa21fc4cd105910f640684cd14550a9e6a982a6882f07ec4294415865218c2208c7dd099a261a066c55b0199103e28184ff0f3d1036281850110d10f861f088e2880313dc5aa43fd83ee34a21fdc5630c250fe62ca8591131d0f8601d83e087db164c52443378a0613fc43e40f581ea0cda1f0c07911c50cee246833a87bf260c4e18279126d03d607a8520857f0afc19743d98e96259c032884c87af0bfc1eb43a599e20e921e7c50109fe282214bc599052d0ef62c9859512f50cee19d86628297140c28084ff10c904ee181813a825b04b40a543b580ca27da1d9c2b71a6108865288221003d0ebe2cb848719d90bb600d82ec874b27541c389e2862335b46ce430d8622334c1868bc6866f03d419b41a583d207bc157415182a22c045d381a519310546656815119250c461888bc506122f0a188c31116350e8616f839086fb16642168b0686d703e400f435d8a7a0ee21abc2d317b10c8e23f8cec82ef1e64710817710690ab623f82ac86170b3c36942f98b8231da07fc26b01fd0b5e2b38a70858b159c56e429b8b36302214ac579191901a627d80688523143c6ea42358b2a2a92118c50f0ba908be1a28290810f0c0c25b4043833612fc26a80430f92021c12a804309aa13240cd87c68087010c045c4d508ad010e0438255010e12fc26a808b0086209c2c882d9045d022e16a87fc8087021c12a808b09aa12fc04388270b22010c16c832280870d7410585730ac210046f984250466162405783b31aee341c0b984751aae010c1a0422f8ae6021c11782d506d508be14a8dbe832b16a42d681de82b31474543806106b1022e045835d010e022c2c18255108d02ee200818a8117022c26a808701760d34264842f0336158416c87c7046a208438282330e260b4c367842307360e843fd86830a3a2044196835719fd02ee05d84d50646135425f819b0e0e209c3e4820b0b22383a08cc0b3157227b205dc15908fe021c16a808b0176158420084d50ffa06541a68425078616342c486791aee05cc5858d570b5216d40c58473027e08bc6ae86fb023237b2117c79b164a1f920cac08702b20b5426a87fd0336158437b87c50f96164434c418b8b822c320acc19b09aa132440388210e0a1f1c11a80b30b2208ca077c5c102b20652045c08b010e0b6440f80870316022e11780ef045e022a077c8ef09aa066c07787a8845f0b5c1178255010d08be26a84c9045d03be2b98dcc8177021c077829b05b20e3c0cd84bf09aa1ff41a6823104aa202438380bb0f9108c626a87bc81df0a6c04383ed097e1324077839f063a2f8c52c40ef89921354077808705360e3c536819b0b06211c118880701761f1a14dc0870536095416c82d68537021c14d82d3072d0a6e2c184d50992211c117c22f180608c212ac30108fe17340ee423b87fa0954199420f84d6006c0098e2284070e7420641dd8afa2b320c5c39f02b903be2c88c910475021e043830a81db0b140ef40bb841627b2043c18b09a6021c07681dd08fe29cc1728d5705a205cc05d87af17a203ba076c18b06fa021c53982e507460b4417c837d010e0b44076847f05ca166c10140ed83160df423f8d5702e6021c16f84d30336083c0c5837d08fe355c0b987af01da0f6404382e514e60e8c2be829b08f9083e03f891b1112244c47a84fb1549062e043863b041e062c2698087085e230404384d300fe0ebc26d420f89a601fc04381dd05be) (ReplayFast.packedGroup 6 0x1d4070410389561604089810303fe056c07041138516083a065c0ad003215b40318547042a032c0f989768197151c2d78581078e091a00cc05b00321d04065401980b602b406a8063168a0eac55384ab1b2a0a8c2868019042a167c029800113620bac1224105863e0c945c840ad80a2016c00d8013003215ac05640d5851208540b140ad893202b2065c757045d016e00d8019192a04145e682ed0226016c06a80ca8227004c00c8113016e1a12082c3ab042a004c00c8581157a0fd45c8831d020a06141208b450ce2034424c82a11476118c2244185842a06140f78162830b04142c083f517220c7c0c2856b05ee1264476825f0105061600c8013030a04162cf801900260414028804c85d707ac28a80388197006c00980cb05d5016e00d801300b5044e2b584bf02250c1e2128d470b12083411287dd02ea212a171c40115aa012c6f142dd814a384c10d42cf873e34641e941d582f214140ea423b8a3a08ea130c26108bd0b2e0fd83b48583158c2684017802e19ca15fc4c914c50aee38284b90e0d0ac626687f481db120407642618032098417642a18ad623b42c082bb003d0a4e13981968523105c69f8d6a82870b4c0a1428382ea08d213fc50300bd097e2cc838115cd093e2818b41078508fe2d481e480f709cc03d40e3849a038a08ac4870229068628781a084771424706422b89f60d4a0edc48d057d03d624380f4838f093c0ed41c5838a071c6f441618b3611fc2b5851314e6058409d8458817f02fc2d58e1884530ca42f741a3844a05cc0d141d18a06217a0e0c56717ea05d460d418d88f606320b7c56702dd04460e0850702f607f40e885671a56089408886f0838305ec2838b48835305ec1068544812b025414841a784de065a0c8c42f0529060621886ae82c301041a0414f81d608fa087c56b19e9042e41987a90f2e05ec3e340fd80de20944c6887e81e70b3413f40dd93a229540a387928153042c0a740998ad60dba04ac481031205f40bf8ddb067e007a048c269050e098a03dc06d03c5017e2b3822880a7014c574819b04a2127c10384c905262d04264819b09aa1f1c28184250b121252029c053089a1e92029c20701ba060c0968c9704a22c4419b884715d2109411a80530b1a161c2c484110e8e2c940e88225042209dc088825f04da08ec3c340538fd613344e340518066105c4188255082e00cc2618a62809f15f40c8404789862032019c3f30af2011c5c88047012e16a41f9884f00a2014c019804e80a70d0416e86bc80a3011c2bc82d907e6178c04b85ad0b5216fc0ee805301a60f5425a83d3018a15741d380d705aa34b40e08051049a0cbc23884c710ce37f469b8425051a163402f809109be387c3ad405f851a29bc4e0828d045629ba029c04707e6213c027c2d5072e0c9a023c3f30af202a402980a90602025c2d685ab0b5215e416c85bf07e6060402f804704ee0f445e58d2507360eac1a080c505aa0c7c16e820710ce013c5578246809f389c5a18565138237f42118543077202bc07083e1027e01ec048804f021e2e1202fc0970b52060405480970b5a15e442783f307a22f2c1d580c51a6e0044080404781520c0404b85a90b7e15e41f9804700be167c18f83d11a4a0eac1a080c51686081c0d34047808e02540b9857905b20b0404b83f314c202a42d685ab05aa0f441cd83ab018a0f8418780af078634fc33c82250772234a04ac0a9012e16a41f98094808f025c2df83f30b520c040c08a050152213c16c82a100be2f0402340959a4a0d0202fc0970b7e03f2023c5830b3e0b045308521060e20bc1418c9d19ca337c5a1805f06ea32c427b8047058210942c680990bf606a404a8131089e058407940998df61eb404c87e485430b04530852101fa339c417828389ee10244478d690fd9060624082d5110503f62cf828c8153213c224831f012e16ac1e4856b0af216841f980fd07960bfc2d685bf109e0b5416e8499059606042af80a5015203841908345050608c433e4283824e056a115c4c3127503f61e4830105fe0fcc04b85ad0b5616842d482d90b7e213c1588b3f05aa0c7c16e8283167e213c2f185790ad609340ce84490456007c0748b5f08aa03f407081e514ce04fc1548867009e2e74160845b0bf634fc37d87ad0fca2d3c3e0428385fe245c224411b83da3682051c03f0236028c38f881284f3057402641cd880e11220e1c1cd038618b20ddc2790049064e2bb8334816f154c02582cf1aae0b5405b8dcb06ca37d40dd852f045902de01a85990b2e0d2c141800c8097064c4458073087209cc289835d05c62afc16780b7024e04f40be81b101ee012a05bc2cf016e0a821aec15505aa0e62150c1b10279012e02582cf06d508fe20186370d06105434541a3828e16342ab829907fa309a076c6b301d905262b385950a02009c2fd84251bc204fc0a44025804a02bc70d86390cba068a012c43900e609cc4248127027e009209cc565027105262c48148844307b407641d584461a9c31f84970a860d720dcc56b09b106d620a841282b31a94057815882c312741f1414f883a0d0a096c7bb025a20fc6e1883a825b208c41f887c802f005c02b8083002e006c00e812d03e60882096c01700ae006c00e812d146208fa096c01700ae0f640da8007008e166c0dd83df001a075414682a106ee)))) (q (q (ReplayFast.packedGroup 6 0xb6403f40fb89a601fa078c4b9057d03664588052814f20c42668a5e814b096c2a4815d0ad215ac040409f8866029a03fc07f109e06aa049c3ff014901fe0d5807f049a138c0d5407f835629d44cf88c101b22794049876501e2062448f820b01b2027c03f8ac9161503c627f850103a227ac02589d68127247c1058567051e027c03f8147015a217c04984ff09ee14044f589f113ae2c2c19d817303a6173a049c56700fe108432e80930fe9036606c89ee80c709ac440806281b3130c3fa40a78b3604d204fc8c1014e267c2da85b70b460ac44f585a9160e217c0d0809f0b6a16dc2d182b113d616a4583885f03fa14444eb850b13e2159c03f81c304ae35dc4ae87651a7e03c411e80d581f6032a04fc5b50b6e168c15889eb0b522c1c42f81fd0a22275c28589f10ace13d403f891f0fea05d40da84a704221d9406a88610a82032c68286ed09ca027c3a340d58b6e23ec45d40a7814e144c0c440a78fea029c0d684f500fe035426689eb0a16246c02f885c81ab029c0d585b70b6a23bc421850b05ce0d9c0d540a78fea13343fa80a704a613742db85b50b52168c4f58b070369029e3fa81410986256406c80d50a26029a06cc511014d035642d81ad123222f46fb863d01b213740d58a7913a603540e78760828305040d541cf87de00420dac9f11182257406f885e835b092c0d5c7f509aa27ca0d0c1750fe9062615889ea830b140427e8b3e82d7085c69b4169867601da0b2c0b3076d058e2808b7a82871c9462c8748818b144c2408ddb0c6203143ea413584da3342099c503050504866a385410d9904561688c95090a04d41a040b7886202dc04c41138ad6120a082ce4b10d62152081c1790a0a075429f8541092e314c1dc409d8a020e1c04e41018d0603ac0da40f5870e0c4c1e240f183fa36f431240e1874603c419940dd8b2e02dc23a40d582ea0b2a065c4a51492032c4ef8529006628f2065c4d7102d02b628181470de1029e26689ea814b15ec3fc409d846a0b5c35881ad0a61023e0398a86811b1594212408391921c94032883a800f165c2a585531aa2010c257851b000d01de04a895e80c70cec076405d81ea062202dc06d01ee186c07a86b2802b0fbc53c4009800218ec3a08d0d00120b7c16880b90a2606c46e74009802a0d5c28a800d00120a941ad8355002a0b341ab8d0d0e82006c000839f0ada165c02e857d090e0ebc02d82dc80bb0054004835b001a0f941ab874100020bc40eb8165011e0acc0d040098036003431d801506ae1d0420d83e50002343416680451bf200ec28a842f001209742be87410ada029408d805c8077166c2914015807600541df800d011a18ec1ea8655019e034418681d6802b006c128803b0c76003400d839f002a0efc22f8db3011a36d415e80630106027403b81d6813b19ac0008101149634da03bc28d123a01da041c189008501de6658ccf06120e54666406380760f0431d80010ada03740318042802b00ec00a800d1b69005600a8bf9007600346428083190e0d3c03b808d19060c241f58c88811b0adc6d94083801a0e5203bc9eb0992275201dc3eb001a0e7c01d807587aa0ecc1e8403b8e821d5c22440158c7619b400683eb04c200546c4803b003e0adc0b281d680bb006c0008ced043605a40ef405b82d6123c0d0402b800202340068b0705290036015842f085211241f3802b0852003428782c905a63494056402b801a143c16482db05a613ac05c80f500560a74056402b801a143c31d82d300020884058400d87ce0e7c553863b05a6003416c82db0002373c2d48e190099003601582c905b60004711800d05b20e7c16d856d0c4615e4169863b07ce050c4bc817305b2010c153857d0af2298c16c820514bd01067098264805718ec169802b073e057402083e7073e292c16482d9001a15b41cf805d08850106020831f06020b641cf82c9001a15b402d816b00bb15e4026405b85b618ec1f382d306c2073c64a801f1bd603846b682a91a710106169863b005707ac52d400d87ce0b4c00085a30b4a35cc31d8dcf0b2e16641a4800d03d60c4200dc05b010601045f983eb0daa006c015830300ea16842cc80210892367412c836500ba07d203ac581073e15b40b58b450bf1006e5f983eb0c76016c0418041003616041cf856d05a6057417f84430aa6008414280771b39016e0418075073e09e402d8bf307d6020c0208001073e005422f82b7014e325400f83050b6a048401d824503d6079a02dc3eb073e0b4c28a862b05c200040208581073e0efc1e982b7060a016c01081de80b70e7c2b6805b1b35020e0208083108a0b641f582ac81070fac16c855305ca02dc2cc804100360e7c1618349001a020c55882390042367403b837902fa3842041c057010501d60208581073e15b403a8ac5049a090c2d0816d014d01d62d58ac4808304cc1f580011ae616d415c401b8036084c10a807501820274172804108521f64275808080832fcc00d8211013a156c17282e10e82143c0008a0f05e6146402082db007612840f380bf077a0f3c1d281f715d21742056c343065d0276099801a80eb027400f40638b86065a00dc597108a16041cf856d0c760fac08a801905b606aa00cc3f50b02041405680d507562af402d84ab0036004c5c8831d003216bc2b685b100c6032c2a783690206) (q (ReplayFast.packedGroup 6 0x158c2f740e5814e02dc149809b04721414136850f04ca098c1048277050e04bc042823d02e62dfc22840a782fa039406a80e9013602dc14980ef0c7601a611c806900a9026e0f8809b0b8618ec05380ee80f701ec0e5409b80e607c404d85c282fb02dc026413b851e09e411c85910d460632090c6650d3608aa05bc63b016d02ee138828e816f09c42cd828f017602da06ec387044102ee12a817f02fa012c23f813b0c8102de23e828e808f03540e44037824214e45b14013809a09bc28982ed01da00dc0098597039e076a009c04d006e02dc176837f0a2603b4147801301de0b64023839d077219ec277822b047100de026851304de02ec0ef804d0a2602ec076803f016e0a3c00980dd03da00dc26181b481bb170402680dd0a2603b4176848103b60d7c197403784de03bc1628279065a00dc61a40dd84de2c1c0d380dd04f20bd2076c29d0546074205dc04d010a05cc17680b70a2609bc01f801301760a8c11280ed04f203bc147863d09e2063411c42ed83560a3a0edc04d007e09bc05b851305da1b6c0b881db09450bb628980ed0a410abe061823d04d21d1a138c4c3048507661768238838b140c045406580ca08420d0c1c51a8d01960328216802b021405980308027004c00a8031002a0684059808483432ccc02a410785621242009c01308f100be0d0824e802702bc1f88157086609c40918a870b820be400982af1a8607d40ec802f15d9004e54382f90866055c1388123007e0a1c179838f00f2004c08342f3950e37d457642f18b2e345401d42ed80ca022a175c56309d90b9e149817901090b8e16c83a080d30e74034407f863201fa170c31500fd0b761c5807e85b70c5c03f42d7863601fa166c3db00fd0b2e26b807e858b101c1a340cb8662032a15fc321019509f613e80ca857b0cf406542b9867e032a159c33901950ac622380ca85570eb406542a9885a032a153c42901950a8e21380ca85430e9c065429d8b32032a0aec3ab02b9018e2858062831f158c0c7429b8afa149a06ec59901b90a5e541844881e710d407942958ace020c5504215899601fa0bbc80f0f9a08543de407180e205dc6b4870e841b04b41fd41ff91ca260c0388234838b083410581fe828f0e0c03f412f958e021200ec01d025d03e607c80ca8133051c0e24005800a0262149c00514bd029e00280a681ff001407f4143800a050a041c00501050a460028306808f0014023428f800a298a096c00502590a2e00283ec851300141d24285800a0fe2141c0050819030e00280c2835f00140d74029800a00a213cc0050a3509a6002891c84bf0014431425d800a100212dc005129d096600289f884af0014491424f800a2322125c0051401091e0028768848b00143c04243800a20c2120c00510dd08f600289d08473001450b422f800a264a110c00514a9085e00289648423001442541ff800a24120fbc00512e1071e0028748837300143ee41b5800a1ffa0cdc0051075058e00287a482b300143924141800a2b5209ac3c31a7e084207dc0050556380452f40ef800a2992062ca890a3a09cc07481270bae018409f86c50816058a04ac005127d022e0028886810b0014478404384e6087c0b9823e800b135407d819b0f9a115c20b8173000a0b6440783dd071900160cd808502b2010c042881d0f7a022c07d80ef000a1282021c043010a025440e845704de119428980b703ee1284065817302821ef42b084a9043e162469f8425047a1ff437e87d1029e1fda04ac1090129010e09a8085103a166c10b84a108ae05040628042826b02140da881d011609a42cd84e109421ef4002c8011b021e9c3868065026a2f54002880e836b02140acc81d011606e40214095810a1c3401f881c810b115c0da81590086115c04282730096220440e843313821ef440081490fbd0216386815908ae010c04284bb012a1192042c0430ac21ef43e68291026a1cf4407880101660cec04287de836b03ec02181b506a1056622b858304a21f343de82070ac20a443d38105049d040e28786b303bd031e17e80ca813325c462c88d0807f026406386ab007e0b9a04cc0c702ae10cc04c804b072a0fc423140c78b82071c0ff84330086040c04c837d1b16031c12a851a8207071c21980bb01de1aac0ff804305c60dfc423843d14be10fc220883102f2040c0ac8a68839305540f041c5838a0b146f441c58392309c30684f31a7e198411281c50531086e57d80ca80bb03dc02e82fb03da01ea053c0a70b2228d42b2804b0f2613dc47884250b1222c45a7893e842f145421881d0842b1c34234839d0e46032a109c7e709721fa2108c36d02e604f20c4c26b032d061e2c88188814b02940c3420f814a13a20d3c0a5034d0816052829281470294051413b814a04ea0cbc0a5032d07fe052887a83ef029414b41f5814a0dc20f8c0a515e1079e05286ae83bb029414d41d7814a33a20eac0a51a1d0676052819c83a7029438f41d1814a2b8a0b6c0a502d9073e052845c838702942dd410b89ca08cc08540ff91e208344c94077842201da055c0ab0195023e21580ca807f02940ab85c104de14540478d0f00e6078401f8a151559025607f8094836b077428581f1083106b616882e5124106ae260807e83430e1403f418989ee04820c0c0a5030104d62698134828305fc0be84da826b) (ReplayFast.packedGroup 6 0xe00180b905a206c400b8003007a015c001849b073e003400b82b51626001c015400385be000c006863b015e005c004839105120304168801a8013000c104800d001602bc1f2800917960a0c15885931a8e0212001c017072a00340058003015e005c00e802f001a002414183e5002e0e7c03a800d00320ac42c9801e803b0034001800b07ca00741cf801705a22b0c31d800905060ab41e08085005200842858d3107aa02441584029817200341f280af003203442358473056216b42c986351a6e0682001c00d0016006431d83eb07820b4405c80c1015e170c001814104be021400fc2330129000e1cf8017003a2b0c2a582ad0a1634c400f81c307aa09d41978003015207bc133401d80320e7c5f182f10645002e00b800d073e002c069801d00520e44144822d0057043c1764029802e0fac1e0802a803b0f041f580170056003400b82d1018218ec05783910512006e70980c3003a2b4414182950522108c0a1824f0476066a005c3c1001a0b4406083eb002e18ec057802b006a2f2c01480cf0cda384c0058489003500a61f5803517960e7c00b83c105a21544561802b01ce028c1688029167e0d1201ac3c1002e0fac006802b05120e44006839f16ae043c59f802080570e540c5402184f2336200ec5130002373a00dc28305c60a24034814318ce0434643401787ce0e7c553800d05b20132006c0bf001a006c1f48a790032008400e85bd085e06440f3802b051a005a00ec39f07d200745f183e9003a02e4060839f017a15e418183d1006a074c0054035873e15e41f483d114f2006c010801d060602e406085c90002003400c8041051a19cc0eb81030052345428a82a503c900a60e682a7052d00761cf800d0af20fa4014801d158500a6006801b0af20fa419a85ab1769008600d80210582060c05c80c1073e02f4006857907d229e400c80290bc6034c20783d3056e34640e9828d08ca27040388ba305ae326a014c579112500862bc88930036060c05c839f001a15e41f4802901fa008401a80d303320cd45ce85ab02da03cc5da40358036060c0fd8c9680530fa453c820680430fa401080d30bc5008600d8183017200342bc83e9073e06640148021173a05b407983948053006c0c1800d07d229e401486e302a2034416d819f173e114c3ce402983320e7c2bc83e9003206740b6829b1929008600683e9174a0b5c650400d9c32003400d857903060fa453c8207073e0304169814b015e00642d085ab0b5a0b24010802901a62a9c0ce8d41173a000c1608e23069a084c085827706e500a61f485e280430fa42f185bd0b42003400d857903060fa453c8207073e02f4169814b0032034c553819d173a0b0423289c1042607fc6b482ba803715e41f4801b032616a42d08115017d006e16c857907d20b3a00cc01905ca008405c801a80430fac0148019055a06b4161401b805200645f9801b0c760b7c03e8049004200d4064404980920062014c2d9003301ac2d58ac500d6006c2d28581073e02940358437054e00a431a83eb00d610dc00c8260805301ac21a801b086e2b440358435003600a421b829300ca056403c871680cb006c096806480f305ec05382a680cb01ac21a801b005210dc14982a70b2616e403282eb0335019657480790c8e164c032821717fe09240dc81f904b501e601480eb17e208d4041406b812601e41bd80b917e60adc060806b050a0a4c10a8293046e0a3c23b801b05a600a4106407980360362034c2890722303a02fc02d0a160162028c1c7016607da007c2a90b6a016421c822f047202140288293031e34fc007824280a310e411c8501086610dc15485b500b203fc2c9812f02e6014402a88851b1901661218079095a025402281c500d2164c02f8084805b01640228087002201340a9826d005a026c2d481a48137147c20c402d808a021c008804d090e00b40404087810a0a4c03c817b013601ec28380450a2e021c053c59305d5026e2cd81f500b102460b8832e810f09b406a8d3704da03540b5843300ba011410c801f13ce055c029407b8b52011428680fa80f30114045406981aa0aa403482a1057d01a6034859b04da0aa40e1804500f6032c233812513ce34dc70982b300f101ee1368b4c80d30114008826d1a6e098c2ad8db080bb0aac15c82be80b301140294047859a3632022c04501ee011c02c80ef0a1e07ac0f9807a80b30114048803f008e035407480b7052607ac569800900d1011e048803f00122c2402280d500b202dc02280d501d20a4c0238687010e03bc287805d06521a2c02a40878ac613e46af4047816e0214022820901aa03a414985631a7e011c077821f0dda05cc09e8238808f34fc0428209008a34d4287805b11b10116136826301220114023818108ce0782023c091008e10cc1368144808f02dc09b825d03e6011c13680411a6e15442ad81ef010a021c09d80ee808b02440e4809102aa02447028045072a2882022c091086609b44f3809b007e34dc022855107ad026e1d4809104da2a040368040808f0244136843316a6011c5a682be808f02dc023829304da04dc1a281f31a2a0b1c69b81ef0aa212dc0784047808e024604d8239044202dc1498563014e039415480910b86081412f82a104520afa048c0a70121039604d82210b2603940778239065a02dc14985930472))) (q (q (ReplayFast.packedGroup 6 0x5600489c880271014002401184da0354131400d909e0012000c0130f7a0004006882509fe1aa2006c009000a00443de80010166003440e87ed0066144c166801b030e2004417833b005e1f7a008c005001215e43de8001016604241d885670fda003440e87a7002a041410380ad104a163c1a68ab50902044a000c009000a1c3400c87bd0ace1fb401280110b5a000413687a70e8e2b144e04011800a1c3400687bd003e20bc0138033104a00a43d3801103521f7a014c005003e20bc006881d0f7a0064386802509ee009c01988250ace0f0c69f802910020e1c26282810272087403080431b0900a600480050fda1ef40b7859f0f99009e00280090fda003440e80190e1a00943de8567003e20bc27b84250b160b3416e8187137602bc09f812301c603a43e686b50fbe011c06a401f80321c3401287bd003e009c440804b0fbe061440040278f7a209427f802702e60baa013c019032e003440e813d10020e1c1408061047d007e3de87a70a06009c00f8824804f002400287ed0f7a159c006881d0066120407a82dd100212f41e24025800a15e42c98465069a09b406a8e2900ba05ac0a281dc803b00240c180fd020a081c5884019803a0064386401d800a16ac04b80090f7a02cc2dc85b5001a20743f682cd003620040478593153a026433f87a70b12068a00dc2cd028e0eec6a7830a8033003440e84390552200400c8501008d006600285ab012d005e1fb8004801b0074412801b1002005c2c982a308ca1ef40068018802f001400b801b1002007441285050b7a1ef400c8433040a007e07e82ea802f0074412801b10021ef400c80170c76203a00bc005003a209400d88010f7a006441788770c020dfc21d8017056100760028033000a16f400e8193035620aa00ec3ef0009006e0028009053e1f343de85bd0fda000c0bb887706c60d6c1b2809f00761f7c14689c103aa1e9c082820711ce06fc44a40198e1a004c28286a8802b00243f6849303061e9c0378105040e2c4408840138006203a007c715145a203c005c00500660b2a004ca750009001e136850f11b2016c13140058006021400c8007002a014400240078ace004c00d84250b12003c4588009000e0054005822302e6007a00dc01b011616440778243099a018c149401b837a006400a85670026006c02880c30521006e0de80068033094c00a800b0009005600a8045045e090c00a800f007e159c009823505ce012c02a82210472037404e81850a3203bc05d80a100550016009813900090056003808b048604cc117400f80aa003c0428013002a04e2007c0130032009411e805504721594007808b0036097c3a38277003a08bc1368872803b003c016401b804a004c02a8239001e022c02f822f010a04cc121400f835e0074117808518b202bc11a8173047a09cc007814904f6030c046858d0aca009c3418299027e04a4091806100da03a434e815f005203bc72480f900360a4c35e8d568053007406181bd001e042426e8205046206dc2e182930c52112c140846f07120532012c085006200a424080250a1a004c6c382348053014c4ff8025002600a2018c9ff004a004c018802980520212018c025005b090c04580ef01be0212012c025045d00a62ca8134804b01ec02c4019803201140034019810a00642b382af0115006611e8269045e021400780190052009412b402984e6003c0a4401984e606ec0a48238802713fc1498013006a006422582d511090066280823909fe0a4c27b80ef090213d401684ff052613dc07781c5067608bc02a84ff052613dc07781c5010a012c1ce803102020592009c013038a13fc1498501009608e2009c085003200f413784f701de165c27f829309ea004c19d84e1006e2892009c019007a13fc14984f701de140427a82590052091c076814f0026058410b403d89ee03bc27f82930a0600f200cc4f701de13fc1498503003200f61418241010a1c5c24080070422053c0554019810a006401a4037848a00bc4c140358a0208e200cc055006213fc14984f701de006427a822f005f12040a7802d857a0cba015c5950d9e37841e18679083e13bc02382cd023e12c43ba83bb0bde0d6453b8131011210ec05a8329065611141cd868d04fa374407481b300cd00a6280824a804300e40b38194803f02ec00d847d0525007600c8293003713341214019810a000c022803100aa1aa400c84f701dd006619d80770032000c02a4019808a166c1d8801b0062006410485510ab6044c04282510231006e27b850101de0cec11c401982d2097c0228085006202cc00f4017865a0482003c0070109003615082b101aa032a003c00700be00442b380ef005a016428885b50b52164400183f102aa015411c846d004e10ec15886830405001e006808b000e021400180530516090c00581c0801b22c4003c08b010a001c001850300620034110800b012a374c119859304be0a8415182b1018e0af406581d9022d00360188095047a01540fe8b80800f001c0428567002e140c1e18d3f001a2aa404a401782c6001c00680850382022a003c0bb0b26001c2ce800d010a022c0018055048605d4266803705260954442400d8006002e00a80548013082c04a40078546041a001c00d0006005c040400380060dec15383eb0e82005c006839f03560a3c2be81cd07a1) (ReplayFast.packedGroup 4 0x262452e8b81002e1e240f980108007000c000800b000a13345164005800213340028001001a002c00d80310012006413f8029149e005443f82010c4a281c5c08277005a35843c48d451092178409e400580020034005801b0062002400c8567005205cc07e8179149e00541008b810f1204f46b08a0b0d9e114411982cb0d0609dc01680af00260014003821b0b5629740628e488037130c000400f8006003a00cc0290002133449c800b8016000200bc0b10a1e09ac11381eb0071002600b80db0036009c012802b002e002400d80270b5a03442d580190236122c23f801f023a008c11f401f824e01b40664019802e006c01385ab001216a406b8025003201b4039801f004204ac070804f07260f3430f401f802e0344004801b0032047403680cd00e600a425781f30006006c01385a10b5a03342598263041e065417781b102ba0ba200cc01b004e16b400485a903c50026004801b004e0094180801e8013006c01380250732005c06b8019001200bc17082d7177900be5df807f198900a60148017802e00ba010c5ad0b5207a40104031899a296200fc01f07a60f540e682a0800b064c002400980120412017c5e3000900b60048e34805700240ad4029849a0012013c335000900962de8004803f15e4002401b8aee001200cc009040d)) (q (ReplayFast.packedGroup 1 0xe00580010006001426680148007000c00e85910b2a164c0008025054613344c4818914b90016001801d0b2216542c980190002080400784cd149e) (ReplayFast.packedGroup 0 0x16000c00084cd11d1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25975 : (runProg 6 (evenMask 217) (s25975,get4 s25975 0) p25975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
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
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h63 h64 h75 h76 h84 h85 h87 h90 h98 h107 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s25975 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u56 Z1200 56),Z5736,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u76 Z2286 76),Z6955,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3443⟩,⟨⟨(R u7 Z308 7),(R (R Z5306 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1578 u23 23) u63 63),Z6012,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨(R u121 Z2538 121),(R Z7444 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3729⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5426,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u107 Z1799 107),Z6316,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u62 (R u56 Z2786 56) 62),(R Z4913 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5570,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u56 Z2036 56),Z6708,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u121 (R u107 Z3060 107) 121),Z5040⟩⟩,⟨⟨⟨Z35,(R Z5179 u84 84),Z35,Z35⟩,⟨(R (R Z1311 u28 28) u30 30),Z5770,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2344,Z7063,Z2344,Z2344⟩,Z3503⟩,⟨⟨(R u1 Z398 1),(R Z5334 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1638,Z6081,Z1638,Z1638⟩,⟨(R u52 Z2614 52),Z7557,(R u52 Z2614 52),(R u52 Z2614 52)⟩,Z3778⟩,⟨⟨Z689,Z5457,Z689,Z689⟩,⟨Z1851,Z6416,Z1851,Z1851⟩,(R (R (R Z2872 u103 103) u120 120) u127 127),(R Z4947 u90 90)⟩,⟨⟨Z973,Z5598,Z973,Z973⟩,⟨(R u121 Z2115 121),(R Z6796 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3195 126),(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5221 u63 63) u127 127),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1390 u75 75),Z5830,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R Z2423 u43 43),(R Z7184 u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3570⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1700 65),Z6152,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z7701,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z3859⟩,⟨⟨Z768,Z5509,Z768,Z768⟩,⟨(R Z1918 u103 103),(R Z6495 u28 28),(R Z1918 u103 103),(R Z1918 u103 103)⟩,(R u57 Z2947 57),Z4971⟩,⟨⟨Z1079,Z5636,Z1079,Z1079⟩,⟨(R u98 Z2180 98),(R Z6839 u28 28),(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u126 Z3306 126),(R Z5089 u84 84)⟩⟩,⟨⟨⟨Z247,Z5258,Z247,Z247⟩,⟨Z1496,(R (R Z5865 u63 63) u127 127),Z1496,Z1496⟩,⟨Z2487,(R Z7339 u85 85),Z2487,Z2487⟩,Z3618⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R Z5398 u90 90),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R u98 Z1756 98),(R Z6232 u75 75),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2726,Z7787,Z2726,Z2726⟩,Z4313⟩,⟨⟨(R u1 Z823 1),Z5535,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1957 98),Z6584,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u62 (R u57 Z2966 57) 62),Z4997⟩,⟨⟨(R Z1125 u85 85),Z5689,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z2259,Z6892,Z2259,Z2259⟩,Z3372,(R Z5115 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5152 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1235,Z5741,Z1235,Z1235⟩,⟨Z2308,Z6983,Z2308,Z2308⟩,Z3451⟩,⟨⟨(R u7 Z336 7),(R Z5315 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u87 Z1584 87),(R Z6036 u75 75),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u121 Z2547 121),(R Z7449 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3738⟩,⟨⟨Z652,Z5431,Z652,Z652⟩,⟨Z1823,Z6340,Z1823,Z1823⟩,(R u62 Z2792 62),(R Z4917 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5576 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u56 Z2046 56),Z6727,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R Z3119 u116 116),(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5185 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1353,Z5775,Z1353,Z1353⟩,⟨(R u126 Z2380 126),Z7078,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3522⟩,⟨⟨(R u65 Z430 65),(R Z5341 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1649,Z6100,Z1649,Z1649⟩,⟨Z2655,(R Z7578 u28 28),Z2655,Z2655⟩,Z3793⟩,⟨⟨Z704,Z5471,Z704,Z704⟩,⟨Z1871,Z6432,Z1871,Z1871⟩,(R u56 Z2888 56),Z4952⟩,⟨⟨(R u52 Z980 52),Z5606,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6803,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3201 126),(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5231,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u76 Z1426 76),(R (R Z5837 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z7232 u75 75) u85 85),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3579⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5371 u90 90),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u98 Z1740 98),(R Z6176 u75 75),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u56 (R u52 Z2677 52) 56),Z7729,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,Z3864⟩,⟨⟨Z778,Z5515,Z778,Z778⟩,⟨(R Z1922 u69 69),Z6512,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u121 Z2952 121),Z4977⟩,⟨⟨Z1092,(R (R Z5642 u63 63) u127 127),Z1092,Z1092⟩,⟨(R u107 Z2226 107),Z6852,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3323,(R Z5097 u84 84)⟩⟩,⟨⟨⟨Z269,Z5266,Z269,Z269⟩,⟨(R u126 Z1530 126),Z5956,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2501,(R Z7358 u28 28),Z2501,Z2501⟩,Z3645⟩,⟨⟨Z599,(R (R (R Z5407 u63 63) u90 90) u127 127),Z599,Z599⟩,⟨(R u98 Z1760 98),Z6252,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2740,Z7823,Z2740,Z2740⟩,(R (R Z4585 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),Z5543,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1974,Z6632,Z1974,Z1974⟩,(R u126 (R u121 Z2992 121) 126),Z5010⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5696,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u107 Z2271 107),Z6897,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3378,(R Z5122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5166 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1274 121),(R (R Z5746 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2319 u46 46),(R Z6997 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3456⟩,⟨⟨(R u7 Z340 7),(R Z5320 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1614,Z6052,Z1614,Z1614⟩,⟨Z2556,Z7496,Z2556,Z2556⟩,Z3754⟩,⟨⟨Z663,(R (R Z5442 u63 63) u127 127),Z663,Z663⟩,⟨Z1827,Z6359,Z1827,Z1827⟩,(R u126 Z2815 126),Z4925⟩,⟨⟨(R Z940 u23 23),(R (R Z5583 u63 63) u127 127),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6774,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1364 u28 28),(R (R Z5782 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2388 126),Z7141,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3534⟩,⟨⟨Z457,(R Z5348 u90 90),Z457,Z457⟩,⟨Z1658,Z6120,Z1658,Z1658⟩,⟨(R Z2662 u116 116),Z7604,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3827⟩,⟨⟨(R u7 Z714 7),Z5486,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1888,(R Z6452 u85 85),Z1888,Z1888⟩,(R (R u56 Z2902 56) u64 64),Z4956⟩,⟨⟨(R u52 Z989 52),Z5613,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2136,Z6813,Z2136,Z2136⟩,(R u126 Z3205 126),(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨Z164,Z5241,Z164,Z164⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5846 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2463,(R Z7261 u75 75),Z2463,Z2463⟩,Z3596⟩,⟨⟨(R u76 Z584 76),(R Z5380 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u98 Z1746 98),(R Z6192 u75 75),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u52 Z2681 52),(R Z7749 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3874⟩,⟨⟨(R Z783 u12 12),(R (R Z5520 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1934,(R Z6535 u28 28),Z1934,Z1934⟩,(R u121 Z2957 121),Z4983⟩,⟨⟨(R Z1102 u30 30),(R (R Z5652 u63 63) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u107 (R Z2238 u75 75) 107),Z6874,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,Z3335,(R Z5104 u84 84)⟩⟩,⟨⟨⟨Z292,(R (R Z5276 u63 63) u127 127),Z292,Z292⟩,⟨(R u126 Z1542 126),Z5972,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2505,Z7392,Z2505,Z2505⟩,Z3677⟩,⟨⟨Z621,(R (R (R Z5417 u63 63) u90 90) u127 127),Z621,Z621⟩,⟨(R u98 Z1764 98),Z6272,(R u98 Z1764 98),(R u98 Z1764 98)⟩,(R Z2770 u85 85),(R (R Z4717 u63 63) u127 127)⟩,⟨⟨(R Z859 u85 85),Z5549,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u7 Z1987 7),Z6656,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3020 57),Z5019⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5704 u63 63) u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6918,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3386,(R Z5133 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5172 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1280 121),Z5762,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,(R Z7037 u75 75),Z2332,Z2332⟩,Z3471⟩,⟨⟨(R u7 Z344 7),(R Z5327 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6063 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2596 98),Z7518,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3760⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5449,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u52 Z1837 52),Z6400,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2825,(R Z4937 u90 90)⟩,⟨⟨Z958,Z5591,Z958,Z958⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6782,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u126 (R u121 Z3156 121) 126),(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5204 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1372,Z5821,Z1372,Z1372⟩,⟨(R u126 Z2394 126),Z7167,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3564⟩,⟨⟨(R u76 Z470 76),(R Z5355 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6131 u28 28),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z7654 u85 85),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z3835⟩,⟨⟨(R u7 Z722 7),(R (R Z5498 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1902,(R Z6472 u85 85),Z1902,Z1902⟩,(R u57 Z2943 57),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R Z1047 u23 23),Z5626,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R Z2161 u34 34) u46 46),(R Z6829 u28 28),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,(R u126 Z3209 126),(R (R Z5083 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5251,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1470 u30 30),(R (R Z5856 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7298,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3613⟩,⟨⟨(R u76 Z590 76),(R Z5393 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u98 Z1752 98),(R Z6212 u75 75),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u52 Z2686 52),(R Z7762 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3878⟩,⟨⟨(R u76 Z803 76),Z5527,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1950 u34 34) u46 46),(R Z6560 u28 28),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,(R u121 Z2961 121),Z4989⟩,⟨⟨Z1118,Z5668,Z1118,Z1118⟩,⟨Z2242,Z6888,Z2242,Z2242⟩,Z3352,(R Z5110 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5297 u63 63) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1554,Z5988,Z1554,Z1554⟩,⟨(R u57 Z2512 57),Z7412,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩,⟨⟨Z632,Z5421,Z632,Z632⟩,⟨Z1788,(R Z6304 u85 85),Z1788,Z1788⟩,(R u62 Z2777 62),(R Z4907 u84 84)⟩,⟨⟨Z879,Z5562,Z879,Z879⟩,⟨(R u7 Z1995 7),Z6675,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨Z1193,Z5715,Z1193,Z1193⟩,⟨Z2280,(R Z6936 u28 28),Z2280,Z2280⟩,Z3425,(R Z5141 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5149 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1203 u23 23),(R (R Z5737 u63 63) u127 127),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u76 Z2287 76),Z6960,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3445⟩,⟨⟨(R u7 Z315 7),Z5308,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1579 u23 23) u63 63),Z6020,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R u121 Z2541 121),(R Z7446 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5427,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u107 Z1805 107),Z6324,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u62 (R u56 Z2787 56) 62),(R Z4914 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5571 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2041,Z6713,Z2041,Z2041⟩,Z3071,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5181 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1312 u28 28),Z5772,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2346,Z7064,Z2346,Z2346⟩,Z3505⟩,⟨⟨(R u65 Z418 65),(R Z5338 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1639,Z6083,Z1639,Z1639⟩,⟨(R u52 Z2620 52),Z7561,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3780⟩,⟨⟨Z701,Z5462,Z701,Z701⟩,⟨(R u98 Z1857 98),Z6424,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u56 Z2881 56),(R Z4948 u90 90)⟩,⟨⟨(R u52 Z974 52),Z5602,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u121 Z2117 121),Z6797,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3197 126),(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5222,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1391 u75 75),(R (R Z5831 u63 63) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7185 u75 75),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3572⟩,⟨⟨(R Z491 u90 90),(R Z5366 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1701 65),Z6160,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z7719,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,Z3860⟩,⟨⟨Z772,Z5510,Z772,Z772⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6496 u28 28),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u57 Z2948 57),Z4972⟩,⟨⟨Z1082,(R (R Z5637 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2185,(R Z6841 u28 28),Z2185,Z2185⟩,(R (R Z3315 u120 120) u127 127),(R Z5090 u84 84)⟩⟩,⟨⟨⟨Z259,Z5261,Z259,Z259⟩,⟨(R Z1497 u85 85),(R (R Z5868 u63 63) u127 127),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2488,Z7349,Z2488,Z2488⟩,Z3619⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R Z5401 u90 90),(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨(R u98 Z1757 98),Z6236,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2729,Z7791,Z2729,Z2729⟩,Z4369⟩,⟨⟨(R u1 Z825 1),Z5536,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1962 98),Z6588,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u62 (R u57 Z2970 57) 62),Z5000⟩,⟨⟨(R Z1126 u85 85),Z5691,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6894,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3373,(R Z5116 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5153 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1239 57),(R (R Z5742 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z6988,Z2310,Z2310⟩,Z3452⟩,⟨⟨(R u7 Z337 7),(R Z5316 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u87 Z1590 87),Z6040,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u121 Z2548 121),Z7457,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩,⟨⟨Z653,Z5432,Z653,Z653⟩,⟨(R u52 Z1824 52),Z6348,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u126 Z2803 126),(R Z4919 u84 84)⟩,⟨⟨Z926,Z5577,Z926,Z926⟩,⟨(R u56 Z2047 56),Z6732,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3120,Z5049⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1358,Z5777,Z1358,Z1358⟩,⟨(R u126 Z2382 126),(R Z7114 u85 85),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3524⟩,⟨⟨(R u65 Z431 65),(R Z5344 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1654,(R Z6104 u75 75),Z1654,Z1654⟩,⟨Z2659,Z7579,Z2659,Z2659⟩,Z3801⟩,⟨⟨(R u7 Z707 7),(R (R Z5472 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1874,Z6436,Z1874,Z1874⟩,(R u56 (R u52 Z2891 52) 56),Z4953⟩,⟨⟨Z982,(R (R Z5607 u63 63) u127 127),Z982,Z982⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6807,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3202 126),(R (R Z5074 u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,Z5233,Z141,Z141⟩,⟨Z1427,Z5839,Z1427,Z1427⟩,⟨Z2454,(R (R Z7234 u75 75) u85 85),Z2454,Z2454⟩,Z3589⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u98 Z1741 98),(R Z6180 u75 75),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z7734 u28 28),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,Z3866⟩,⟨⟨(R Z779 u12 12),Z5516,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6516,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u121 Z2954 121),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z1095,Z5645,Z1095,Z1095⟩,⟨(R u107 Z2232 107),Z6864,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3326,(R Z5098 u84 84)⟩⟩,⟨⟨⟨Z270,(R (R Z5267 u63 63) u127 127),Z270,Z270⟩,⟨(R u126 Z1535 126),Z5960,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2502,Z7366,Z2502,Z2502⟩,Z3649⟩,⟨⟨Z609,(R (R (R Z5411 u63 63) u90 90) u127 127),Z609,Z609⟩,⟨(R u98 Z1761 98),(R Z6256 u28 28),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2766,Z7837,Z2766,Z2766⟩,(R (R Z4669 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),Z5544,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),Z6636,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5697 u63 63) u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6898,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3382,(R Z5125 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5168 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1276 121),Z5748,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2320 u46 46),Z7005,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3458⟩,⟨⟨(R u7 Z341 7),(R Z5321 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6056 u85 85),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z7497,Z2560,Z2560⟩,Z3756⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5443,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u52 Z1828 52),Z6360,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u126 Z2816 126),Z4931⟩,⟨⟨(R Z942 u23 23),(R (R Z5586 u63 63) u127 127),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6775,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5193 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1365 u28 28),(R (R Z5785 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2390 126),Z7159,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3545⟩,⟨⟨Z459,(R Z5350 u90 90),Z459,Z459⟩,⟨Z1659,(R Z6124 u85 85),Z1659,Z1659⟩,⟨(R Z2663 u116 116),Z7619,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3829⟩,⟨⟨(R u7 Z716 7),(R (R Z5487 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1893,(R (R Z6456 u28 28) u85 85),Z1893,Z1893⟩,(R u57 Z2938 57),Z4959⟩,⟨⟨Z1032,Z5615,Z1032,Z1032⟩,⟨Z2140,Z6814,Z2140,Z2140⟩,(R u126 Z3206 126),(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5245,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1447,(R (R Z5849 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2472,(R Z7262 u75 75),Z2472,Z2472⟩,Z3609⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u98 Z1749 98),(R (R Z6196 u28 28) u75 75),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z7750 u28 28),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,Z3875⟩,⟨⟨(R u76 Z796 76),Z5522,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1945 u34 34) u46 46),(R Z6536 u28 28),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,(R u121 Z2958 121),Z4984⟩,⟨⟨Z1113,Z5658,Z1113,Z1113⟩,⟨(R u107 (R Z2239 u75 75) 107),Z6878,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,Z3339,(R Z5105 u84 84)⟩⟩,⟨⟨⟨Z293,Z5287,Z293,Z293⟩,⟨(R u126 Z1546 126),Z5976,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2506,Z7394,Z2506,Z2506⟩,Z3689⟩,⟨⟨Z623,Z5418,Z623,Z623⟩,⟨Z1765,Z6276,Z1765,Z1765⟩,(R Z2771 u85 85),(R Z4904 u84 84)⟩,⟨⟨Z864,(R (R Z5550 u63 63) u127 127),Z864,Z864⟩,⟨(R u7 Z1990 7),Z6660,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3022 57),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5707 u63 63) u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u107 Z2276 107),(R Z6920 u85 85),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3388,(R Z5134 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5173 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1282 u90 90),(R (R Z5767 u63 63) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2334,(R Z7038 u75 75),Z2334,Z2334⟩,Z3472⟩,⟨⟨Z387,(R Z5328 u90 90),Z387,Z387⟩,⟨Z1634,Z6068,Z1634,Z1634⟩,⟨(R u98 Z2605 98),Z7535,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3762⟩,⟨⟨Z679,Z5450,Z679,Z679⟩,⟨(R u52 Z1838 52),(R Z6404 u85 85),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u56 Z2826 56),(R Z4938 u90 90)⟩,⟨⟨(R u87 Z961 87),Z5592,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2083,Z6789,Z2083,Z2083⟩,(R u126 (R u121 Z3157 121) 126),(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5206 u90 90),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1376,(R (R Z5822 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2401,Z7169,Z2401,Z2401⟩,Z3566⟩,⟨⟨Z473,(R Z5356 u90 90),Z473,Z473⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z6132 u28 28),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u52 Z2668 52),(R Z7674 u85 85),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3837⟩,⟨⟨(R u7 Z723 7),(R (R Z5502 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1903,(R Z6476 u85 85),Z1903,Z1903⟩,(R u57 Z2944 57),Z4966⟩,⟨⟨(R Z1049 u23 23),Z5628,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R Z2162 u34 34) u46 46),Z6830,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,(R u126 Z3210 126),(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5253,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1472 u30 30),Z5858,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7303,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3614⟩,⟨⟨(R u76 Z591 76),(R Z5395 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u98 Z1753 98),(R Z6216 u75 75),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u52 Z2690 52),(R Z7763 u28 28),(R u52 Z2690 52),(R u52 Z2690 52)⟩,Z3879⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5530,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u98 Z1951 98),(R Z6568 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u121 Z2962 121),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z1119,(R (R Z5671 u63 63) u127 127),Z1119,Z1119⟩,⟨Z2253,(R Z6889 u85 85),Z2253,Z2253⟩,Z3353,(R Z5111 u84 84)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5299,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1556,(R Z5992 u28 28),Z1556,Z1556⟩,⟨(R u57 Z2518 57),Z7419,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3712⟩,⟨⟨Z635,Z5423,Z635,Z635⟩,⟨(R Z1790 u43 43),Z6308,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u62 Z2780 62),(R Z4908 u84 84)⟩,⟨⟨Z882,Z5564,Z882,Z882⟩,⟨(R u7 Z1996 7),Z6680,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3048 121),Z5036⟩,⟨⟨(R u56 Z1195 56),(R (R Z5716 u63 63) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u76 Z2281 76),Z6937,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3427,(R Z5142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5150 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 Z1210 87),Z5738,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u76 Z2288 76),Z6967,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3446⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5309 u63 63) u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1580,Z6028,Z1580,Z1580⟩,⟨(R u121 Z2542 121),(R Z7447 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩,⟨⟨(R Z650 u69 69),Z5429,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6328,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u62 Z2789 62),(R Z4915 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5572,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u56 Z2042 56),Z6718,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R (R Z3094 u28 28) u64 64),Z5043⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5773 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2347,Z7067,Z2347,Z2347⟩,Z3519⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1641,Z6084,Z1641,Z1641⟩,⟨(R u52 Z2623 52),(R Z7572 u85 85),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3782⟩,⟨⟨Z702,(R (R Z5463 u63 63) u127 127),Z702,Z702⟩,⟨(R u98 Z1859 98),Z6428,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u56 (R u52 Z2884 52) 56),(R Z4950 u90 90)⟩,⟨⟨Z976,Z5603,Z976,Z976⟩,⟨(R u121 Z2119 121),Z6801,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3198 126),(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5224,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1392 u75 75),Z5833,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7198 u75 75),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3574⟩,⟨⟨(R Z514 u12 12),(R Z5367 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1703 65),Z6168,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2674 52),Z7723,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3861⟩,⟨⟨Z773,Z5511,Z773,Z773⟩,⟨(R (R Z1920 u69 69) u103 103),Z6500,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u121 Z2950 121),Z4973⟩,⟨⟨Z1088,Z5639,Z1088,Z1088⟩,⟨(R u107 Z2217 107),(R Z6843 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3318,(R Z5092 u84 84)⟩⟩,⟨⟨⟨Z267,Z5262,Z267,Z267⟩,⟨(R Z1498 u85 85),(R (R Z5871 u63 63) u127 127),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2489,(R Z7353 u28 28),Z2489,Z2489⟩,Z3620⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R u98 Z1758 98),Z6244,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2732,Z7793,Z2732,Z2732⟩,Z4453⟩,⟨⟨(R u1 Z827 1),Z5540,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 Z1963 98),Z6592,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R Z1127 u85 85),(R (R Z5692 u63 63) u127 127),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u107 Z2269 107),Z6895,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3375,(R Z5117 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5155 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1242 57),Z5743,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2316 u46 46),(R Z6992 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3454⟩,⟨⟨(R u7 Z338 7),(R Z5317 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6044,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 Z2550 121),Z7490,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3752⟩,⟨⟨Z654,Z5433,Z654,Z654⟩,⟨Z1825,Z6352,Z1825,Z1825⟩,(R u126 Z2806 126),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨Z932,(R (R Z5580 u63 63) u127 127),Z932,Z932⟩,⟨Z2052,Z6744,Z2052,Z2052⟩,(R Z3121 u116 116),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5188 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1360,(R (R Z5778 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u126 Z2384 126),Z7124,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3530⟩,⟨⟨(R Z436 u75 75),(R Z5345 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1655,Z6108,Z1655,Z1655⟩,⟨(R Z2660 u116 116),Z7584,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3806⟩,⟨⟨(R u7 Z710 7),Z5481,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1879,Z6440,Z1879,Z1879⟩,(R u56 Z2894 56),Z4954⟩,⟨⟨(R u52 Z983 52),Z5610,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u121 Z2126 121),(R Z6808 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3203 126),(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5234 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u76 Z1430 76),Z5841,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2459,(R Z7244 u75 75),Z2459,Z2459⟩,Z3591⟩,⟨⟨(R Z519 u43 43),(R Z5375 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u98 Z1743 98),(R Z6184 u75 75),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u56 (R u52 Z2679 52) 56),(R Z7736 u28 28),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,Z3868⟩,⟨⟨(R Z780 u12 12),Z5517,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1924,Z6524,Z1924,Z1924⟩,(R u121 Z2955 121),Z4979⟩,⟨⟨(R Z1098 u30 30),(R (R Z5646 u63 63) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 Z2236 107),Z6865,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3331,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z290,Z5273,Z290,Z290⟩,⟨(R u126 Z1536 126),(R Z5964 u75 75),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2503,Z7367,Z2503,Z2503⟩,Z3663⟩,⟨⟨Z615,(R Z5413 u90 90),Z615,Z615⟩,⟨(R u98 Z1762 98),Z6260,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R Z2767 u85 85),Z7839,(R Z2767 u85 85),(R Z2767 u85 85)⟩,(R (R Z4689 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),Z5545,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1984 7),Z6644,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2997 121) 126),Z5015⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5700,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u107 Z2273 107),Z6900,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3384,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5170 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1277 121),(R (R Z5749 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,Z7031,Z2323,Z2323⟩,Z3469⟩,⟨⟨(R u7 Z342 7),(R Z5323 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6059,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2573 52),Z7498,(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3757⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5444,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u52 Z1835 52),Z6368,(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u126 Z2818 126),Z4933⟩,⟨⟨(R Z943 u23 23),Z5587,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6779,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z5195 u90 90),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1368,(R (R Z5788 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u126 Z2391 126),Z7162,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3547⟩,⟨⟨Z460,(R (R (R Z5351 u63 63) u90 90) u127 127),Z460,Z460⟩,⟨(R u1 Z1672 1),Z6127,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u116 116),Z7627,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3830⟩,⟨⟨(R u7 Z719 7),Z5492,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1895,(R Z6460 u85 85),Z1895,Z1895⟩,(R u57 Z2940 57),Z4960⟩,⟨⟨(R Z1044 u23 23),(R (R Z5616 u63 63) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R Z2157 u34 34) u46 46),Z6815,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,(R u126 Z3207 126),(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5246 u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1461,(R (R Z5852 u63 63) u127 127),Z1461,Z1461⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7279 u75 75),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3610⟩,⟨⟨(R u76 Z588 76),(R Z5390 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u98 Z1750 98),(R Z6200 u75 75),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z7755 u28 28),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,Z3876⟩,⟨⟨(R u76 Z797 76),Z5525,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1948 u46 46),(R Z6548 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2959 121),Z4985⟩,⟨⟨Z1114,Z5661,Z1114,Z1114⟩,⟨(R u107 (R Z2240 u75 75) 107),(R Z6884 u75 75),(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,Z3341,(R Z5107 u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5291 u63 63) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1547 u90 90),Z5980,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2507,Z7398,Z2507,Z2507⟩,Z3707⟩,⟨⟨Z625,Z5419,Z625,Z625⟩,⟨Z1771,Z6292,Z1771,Z1771⟩,Z2772,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z875,Z5559,Z875,Z875⟩,⟨(R u7 Z1992 7),Z6664,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3033 57),Z5032⟩,⟨⟨(R u87 (R Z1177 u85 85) 87),Z5711,(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6923,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3422,(R (R (R Z5137 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1296,Z5768,Z1296,Z1296⟩,⟨Z2336,(R Z7049 u75 75),Z2336,Z2336⟩,Z3498⟩,⟨⟨(R u1 Z389 1),(R Z5330 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1635,Z6076,Z1635,Z1635⟩,⟨(R Z2608 u116 116),Z7538,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3763⟩,⟨⟨Z680,Z5452,Z680,Z680⟩,⟨(R u98 Z1845 98),Z6408,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u56 Z2828 56),(R Z4940 u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5596,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u57 Z2089 57),Z6793,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z3181 62),(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1388 u75 75),(R (R Z5827 u63 63) u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2403,(R (R Z7178 u28 28) u75 75),Z2403,Z2403⟩,Z3568⟩,⟨⟨(R u76 Z477 76),(R Z5358 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6136,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u52 Z2670 52),(R Z7678 u85 85),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3854⟩,⟨⟨(R u7 Z725 7),(R (R Z5505 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1905,(R Z6484 u85 85),Z1905,Z1905⟩,(R u57 Z2945 57),Z4968⟩,⟨⟨Z1076,Z5630,Z1076,Z1076⟩,⟨(R u98 Z2171 98),Z6834,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u126 Z3302 126),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5254,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1476,(R (R Z5859 u63 63) u127 127),Z1476,Z1476⟩,⟨Z2482,Z7316,Z2482,Z2482⟩,Z3615⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u98 Z1754 98),(R Z6220 u75 75),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2719,Z7783,Z2719,Z2719⟩,Z3881⟩,⟨⟨(R u1 Z814 1),(R (R Z5531 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,Z6576,Z1954,Z1954⟩,(R u121 Z2963 121),Z4992⟩,⟨⟨(R Z1123 u85 85),Z5680,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z2254,Z6890,Z2254,Z2254⟩,Z3355,(R Z5113 u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5301,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1574 u23 23),Z5996,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u57 Z2524 57),(R Z7430 u85 85),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3713⟩,⟨⟨Z644,Z5424,Z644,Z644⟩,⟨(R Z1791 u43 43),(R Z6311 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u62 Z2781 62),(R Z4910 u84 84)⟩,⟨⟨Z897,(R (R Z5565 u63 63) u127 127),Z897,Z897⟩,⟨(R u7 Z1997 7),Z6688,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u107 Z3058 107) 121),Z5037⟩,⟨⟨(R u56 Z1197 56),(R (R Z5731 u63 63) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u76 Z2283 76),Z6942,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3428,(R Z5144 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5151 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5739,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2295,(R Z6978 u85 85),Z2295,Z2295⟩,Z3447⟩,⟨⟨(R u7 Z335 7),(R (R Z5312 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u87 Z1581 87),Z6032,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u121 Z2544 121),(R Z7448 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3737⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5430 u63 63) u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1818,Z6332,Z1818,Z1818⟩,(R u62 Z2790 62),(R Z4916 u84 84)⟩,⟨⟨(R Z915 u90 90),Z5575,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u56 Z2044 56),Z6720,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R Z3118 u116 116),Z5045⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5183 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,Z5774,Z1341,Z1341⟩,⟨(R u126 Z2377 126),Z7073,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3521⟩,⟨⟨(R u65 Z422 65),(R Z5340 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1642,Z6092,Z1642,Z1642⟩,⟨Z2632,(R Z7574 u85 85),Z2632,Z2632⟩,Z3783⟩,⟨⟨Z703,Z5466,Z703,Z703⟩,⟨(R Z1869 u116 116),Z6431,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u56 (R u52 Z2885 52) 56),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨(R u52 Z977 52),Z5604,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6802,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3199 126),(R (R (R Z5072 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5227,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1393 u75 75),(R (R Z5834 u63 63) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u107 Z2428 107),(R Z7211 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3575⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5369 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u65 Z1704 65),(R Z6172 u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2675 52),Z7727,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3863⟩,⟨⟨Z774,Z5513,Z774,Z774⟩,⟨(R (R Z1921 u69 69) u103 103),Z6508,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u121 Z2951 121),Z4975⟩,⟨⟨Z1089,Z5641,Z1089,Z1089⟩,⟨(R u107 Z2220 107),(R Z6844 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3322,(R Z5096 u84 84)⟩⟩,⟨⟨⟨Z268,Z5264,Z268,Z268⟩,⟨(R Z1499 u85 85),Z5930,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2490,(R Z7357 u28 28),Z2490,Z2490⟩,Z3642⟩,⟨⟨(R u76 (R Z597 u75 75) 76),(R Z5406 u90 90),(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨(R u98 Z1759 98),(R Z6248 u85 85),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2735,Z7795,Z2735,Z2735⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R Z5541 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1966,Z6600,Z1966,Z1966⟩,(R u62 (R u57 Z2972 57) 62),Z5006⟩,⟨⟨Z1128,Z5693,Z1128,Z1128⟩,⟨(R u107 Z2270 107),Z6896,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3376,(R Z5121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1248 57),Z5745,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2318 u46 46),(R Z6996 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3455⟩,⟨⟨(R u7 Z339 7),(R Z5319 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1606,Z6048,Z1606,Z1606⟩,⟨(R u121 Z2551 121),(R Z7491 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3753⟩,⟨⟨Z657,Z5437,Z657,Z657⟩,⟨(R u52 Z1826 52),(R Z6356 u85 85),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u126 Z2807 126),(R Z4921 u90 90)⟩,⟨⟨(R Z938 u23 23),Z5582,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2067,(R Z6760 u75 75),Z2067,Z2067⟩,Z3124,Z5052⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1363 u28 28),Z5779,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2386 126),(R Z7133 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3531⟩,⟨⟨Z440,(R Z5346 u90 90),Z440,Z440⟩,⟨Z1656,Z6112,Z1656,Z1656⟩,⟨(R Z2661 u116 116),Z7601,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3823⟩,⟨⟨(R u7 Z713 7),Z5484,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1885,Z6448,Z1885,Z1885⟩,(R u56 (R u52 Z2897 52) 56),Z4955⟩,⟨⟨(R u52 Z986 52),Z5611,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u121 Z2128 121),Z6809,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3204 126),(R (R Z5076 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5240,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u76 Z1439 76),(R (R Z5842 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2461,(R (R Z7253 u28 28) u75 75),Z2461,Z2461⟩,Z3595⟩,⟨⟨(R u76 Z583 76),(R Z5377 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u98 Z1744 98),(R (R Z6188 u75 75) u85 85),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u52 Z2680 52),(R Z7737 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3873⟩,⟨⟨Z782,Z5519,Z782,Z782⟩,⟨Z1928,Z6532,Z1928,Z1928⟩,(R u121 Z2956 121),Z4980⟩,⟨⟨(R Z1100 u30 30),(R (R Z5649 u63 63) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u107 (R Z2237 u75 75) 107),Z6870,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,Z3333,(R Z5102 u84 84)⟩⟩,⟨⟨⟨Z291,Z5275,Z291,Z291⟩,⟨(R u126 Z1541 126),Z5968,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2504,Z7384,Z2504,Z2504⟩,Z3675⟩,⟨⟨Z620,(R (R (R Z5414 u63 63) u90 90) u127 127),Z620,Z620⟩,⟨(R u98 Z1763 98),Z6268,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R Z2769 u85 85),Z7850,(R Z2769 u85 85),(R Z2769 u85 85)⟩,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),Z5546,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1986 7),Z6652,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3018,Z5016⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5701 u63 63) u127 127),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u107 Z2274 107),(R Z6913 u75 75),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3385,(R Z5132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1279 121),(R (R Z5752 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2325,Z7033,Z2325,Z2325⟩,Z3470⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6060,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2585 u34 34),(R Z7512 u28 28),(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3759⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5447,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1836,Z6380,Z1836,Z1836⟩,(R Z2821 u120 120),Z4935⟩,⟨⟨(R u87 Z954 87),Z5588,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6780,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u126 (R u121 Z3155 121) 126),(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5197 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1369,Z5819,Z1369,Z1369⟩,⟨(R u126 Z2393 126),Z7163,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3563⟩,⟨⟨(R u76 Z467 76),(R Z5353 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6128,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2665,(R Z7639 u85 85),Z2665,Z2665⟩,Z3833⟩,⟨⟨(R u7 Z720 7),(R (R Z5493 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1897,(R Z6468 u85 85),Z1897,Z1897⟩,(R u57 Z2941 57),Z4964⟩,⟨⟨(R Z1046 u23 23),Z5625,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2159 u46 46),(R Z6825 u85 85),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u126 Z3208 126),(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5248,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R Z1469 u30 30),Z5855,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7287 u75 75),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3611⟩,⟨⟨(R u76 Z589 76),(R Z5392 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u98 Z1751 98),(R Z6208 u75 75),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u56 (R u52 Z2685 52) 56),(R Z7759 u28 28),(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,Z3877⟩,⟨⟨Z800,Z5526,Z800,Z800⟩,⟨(R (R Z1949 u34 34) u46 46),(R Z6552 u28 28),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,(R u121 Z2960 121),Z4987⟩,⟨⟨Z1116,(R (R Z5662 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6886,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3351,(R Z5109 u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5294,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1553,(R Z5984 u85 85),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z7400,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨Z631,Z5420,Z631,Z631⟩,⟨(R Z1787 u43 43),Z6300,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u62 (R u56 Z2774 56) 62),(R Z4906 u84 84)⟩,⟨⟨Z877,Z5561,Z877,Z877⟩,⟨(R u7 Z1993 7),Z6672,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3046 121),Z5034⟩,⟨⟨Z1182,Z5713,Z1182,Z1182⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6928,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3424,(R Z5138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5178 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5769,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2342,Z7059,Z2342,Z2342⟩,Z3501⟩,⟨⟨(R u1 Z392 1),(R Z5333 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1637,Z6080,Z1637,Z1637⟩,⟨Z2613,Z7553,Z2613,Z2613⟩,Z3764⟩,⟨⟨Z683,(R (R Z5453 u63 63) u127 127),Z683,Z683⟩,⟨(R u98 Z1848 98),(R Z6412 u28 28),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u87 Z2864 87),(R Z4946 u90 90)⟩,⟨⟨Z971,(R (R Z5597 u63 63) u127 127),Z971,Z971⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6795,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5216,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1389,Z5828,Z1389,Z1389⟩,⟨Z2405,(R Z7179 u75 75),Z2405,Z2405⟩,Z3569⟩,⟨⟨(R u76 Z479 76),(R Z5361 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1698 65),Z6148,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z7682 u85 85),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z3858⟩,⟨⟨Z758,(R (R Z5508 u63 63) u127 127),Z758,Z758⟩,⟨Z1914,(R Z6492 u85 85),Z1914,Z1914⟩,(R u57 Z2946 57),Z4969⟩,⟨⟨Z1077,(R (R Z5631 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u98 Z2177 98),Z6835,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u126 Z3303 126),(R Z5088 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5257 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1495 u85 85),(R (R Z5862 u63 63) u127 127),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2485,Z7328,Z2485,Z2485⟩,Z3616⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R Z5397 u90 90),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨(R u98 Z1755 98),(R Z6224 u75 75),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2723,Z7786,Z2723,Z2723⟩,(R Z4287 u90 90)⟩,⟨⟨(R u1 Z817 1),Z5534,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1955 98),Z6580,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u121 Z2964 121),Z4995⟩,⟨⟨(R Z1124 u85 85),(R (R Z5686 u63 63) u127 127),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z2256,(R Z6891 u28 28),Z2256,Z2256⟩,Z3357,(R (R (R Z5114 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5302 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1577 u23 23) u63 63),Z6008,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R u121 Z2535 121),Z7440,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3715⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5425,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u107 Z1793 107),Z6315,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u62 (R u56 Z2783 56) 62),(R Z4911 u84 84)⟩,⟨⟨Z909,Z5566,Z909,Z909⟩,⟨Z2030,Z6700,Z2030,Z2030⟩,(R u121 Z3059 121),Z5038⟩,⟨⟨Z1199,Z5734,Z1199,Z1199⟩,⟨(R u76 Z2284 76),(R Z6949 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3430,(R Z5146 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25975 ok25975)
