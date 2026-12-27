import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s33192 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351036649479) (lf 936859786321412164) (lf 90117)) (node (lf 10625473221738958618640) (lf 1026906483658915868) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 56629748359235) (lf 8412724216084984234060) (lf 56629748359235) (lf 56629748359235)) (node (lf 3014704) (lf 7453223277486374420500) (lf 3014704) (lf 3014704))) (node (node (lf 79791760533807327459983364) (lf 125351036878859) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 981901273039798312) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 101166479269930) (lf 16040714439) (lf 16040714439)) (node (lf 3326221) (lf 1044942875756363798) (lf 3326221) (lf 3326221))) (node (node (lf 3288473613) (lf 1035953265466703883) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 1026920777309929524) (lf 16040452263) (lf 16040452263)) (node (lf 120410617757850) (lf 6493992579054663139336) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359031) (lf 936857584882204704) (lf 3359031) (lf 3359031))) (node (node (lf 32437673631771) (lf 1026922976333217816) (lf 32437673631771) (lf 32437673631771)) (node (lf 1432179319744348190) (lf 9150566945342316298294) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 56631493189671) (lf 6272586616372495335436) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359079) (lf 936845490925207594) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597573) (lf 1053928081825431563) (lf 1597573) (lf 1597573)) (node (lf 3422855203) (lf 9150638988642703196188) (lf 3422855203) (lf 3422855203)) (node (lf 58829040083011) (lf 8634085152666482901082) (lf 58829040083011) (lf 58829040083011)) (node (lf 1728691) (lf 936856484565254164) (lf 1728691) (lf 1728691))) (node (node (lf 1400971) (lf 102263641669690) (lf 1400971) (lf 1400971)) (node (lf 102815948431523) (lf 819749693805723692) (lf 102815948431523) (lf 102815948431523)) (node (lf 1745107) (lf 15570960507) (lf 1745107) (lf 1745107)) (node (lf 3408153) (lf 6493992588950267789338) (lf 3408153) (lf 3408153))) (node (node (lf 1543675923) (lf 1008892084880637976) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 126450682888244) (lf 12282388643) (lf 12282388643)) (node (lf 1827035) (lf 882806691161735176) (lf 1827035) (lf 1827035)) (node (lf 3547567) (lf 936842191987621924) (lf 3547567) (lf 3547567))) (node (node (lf 6862900449933387776138) (lf 1117004865827602456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292319) (lf 8043699252721969889338) (lf 12819292319) (lf 12819292319)) (node (lf 1071984270166999206) (lf 7453232280287582666764) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3482023) (lf 882806693846089776) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 123154362794024) (lf 1409392645) (lf 1409392645)) (node (lf 55528088969251) (lf 123151745187880) (lf 55528088969251) (lf 55528088969251)) (node (lf 1679437) (lf 114358337052680) (lf 1679437) (lf 1679437)) (node (lf 1007723) (lf 828750302432985110) (lf 1007723) (lf 1007723))) (node (node (lf 95118293049477) (lf 119856096297032) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351104630041640972) (lf 8633913990591875072044) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916693) (lf 6493920521460625080328) (lf 14295916693) (lf 14295916693)) (node (lf 3195173) (lf 7453376403172240179226) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 136347495235608) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 1117012562409111604) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709957996704) (lf 936859782294880264) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342667) (lf 936857585150640164) (lf 3342667) (lf 3342667))) (node (node (lf 86322065875085) (lf 774704900767809564) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 9150620990736868098106) (lf 13624713411) (lf 13624713411)) (node (lf 13355992207350703931434) (lf 8191264172823892541452) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3416479) (lf 8781560002974881234992) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 1008900883859898412) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 1053944574500093992) (lf 30239724216359) (lf 30239724216359)) (node (lf 936861435992506508) (lf 101165405528090) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3318163) (lf 936839992024809494) (lf 3318163) (lf 3318163))) (node (node (lf 1302673) (lf 981901276328181844) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 8265123224305089069100) (lf 4228259887) (lf 4228259887)) (node (lf 2040033) (lf 1044917586049024008) (lf 2040033) (lf 2040033)) (node (lf 3375405) (lf 7231916398394055458848) (lf 3375405) (lf 3375405))) (node (node (lf 1237015) (lf 123151745187864) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1026920777310076982) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442787) (lf 828743704692031500) (lf 15772442787) (lf 15772442787)) (node (lf 3490139) (lf 114361558679590) (lf 3490139) (lf 3490139))) (node (node (lf 6375858207) (lf 837755296490618908) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1035947767908483144) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449960551) (lf 936833394820726804) (lf 7449960551) (lf 7449960551)) (node (lf 9060024344) (lf 999910180299456586) (lf 9060024344) (lf 9060024344))))) (node (node (node (node (lf 286727) (lf 136347495104519) (lf 127557309087814) (lf 286727)) (node (lf 10625756950164750401552) (lf 8043735265026314502172) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98531217785703672605851654) (lf 8265123246295321624660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 7305658332095684329492) (lf 974947) (lf 974947))) (node (node (lf 79174032212100) (lf 136347495333899) (lf 79174032212100) (lf 79174032212100)) (node (lf 1400875) (lf 1117009263874179112) (lf 1400875) (lf 1400875)) (node (lf 123159329751244) (lf 111063023394890) (lf 123159329751244) (lf 123159329751244)) (node (lf 3260687) (lf 936859783234404374) (lf 3260687) (lf 3260687))) (node (node (lf 9731940489) (lf 1053968763756265483) (lf 9731940489) (lf 9731940489)) (node (lf 3288703017) (lf 102259413696564) (lf 3288703017) (lf 3288703017)) (node (lf 12913153249393756454942) (lf 936838891573641224) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359035) (lf 1044946174962384928) (lf 3359035) (lf 3359035))) (node (node (lf 50031738740763) (lf 112155286896664) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 8634103147273783115830) (lf 12819325087) (lf 12819325087)) (node (lf 13208400242012121219110) (lf 936833394283855884) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359083) (lf 114361558712362) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204363) (lf 94567328481320) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 918828887084204072) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 9150621008329054142554) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958549) (lf 936857584076898324) (lf 958549) (lf 958549))) (node (node (lf 42334217707533) (lf 981886982677020730) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633859947400709554314) (lf 981879282806980652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1794259) (lf 6272523563778688778248) (lf 1794259) (lf 1794259)) (node (lf 3162395) (lf 7453232287984164061210) (lf 3162395) (lf 3162395))) (node (node (lf 5570224147) (lf 94560953106456) (lf 5570224147) (lf 5570224147)) (node (lf 837769598262853778) (lf 981896874993221684) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827023) (lf 999900281473581064) (lf 1827023) (lf 1827023)) (node (lf 3211591) (lf 7231916400593078714404) (lf 3211591) (lf 3211591))) (node (node (lf 8043618172539877081226) (lf 1117009263874179096) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416589985) (lf 8265096210403906191418) (lf 12416589985) (lf 12416589985)) (node (lf 136904835916005) (lf 7453277316283856453644) (lf 136904835916005) (lf 136904835916005)) (node (lf 3252619) (lf 127555698294832) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 136347495235591) (lf 4630683653) (lf 4630683653)) (node (lf 55528088969221) (lf 100060390408232) (lf 55528088969221) (lf 55528088969221)) (node (lf 182524098199564) (lf 693631316683603980) (lf 182524098199564) (lf 182524098199564)) (node (lf 16040845503) (lf 936836693489877014) (lf 16040845503) (lf 16040845503))) (node (node (lf 7527046286980976582794) (lf 125353386082376) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686315) (lf 981879282807144492) (lf 11879686315) (lf 11879686315)) (node (lf 1728711) (lf 7453151213295266594824) (lf 1728711) (lf 1728711)) (node (lf 3227943) (lf 127557308727322) (lf 3227943) (lf 3227943))) (node (node (lf 46732801155093) (lf 954857684640038936) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091735) (lf 1117015860944044084) (lf 105015777091735) (lf 105015777091735)) (node (lf 6778806339) (lf 999913475613114376) (lf 6778806339) (lf 6778806339)) (node (lf 3490125) (lf 6494019617145101828134) (lf 3490125) (lf 3490125))) (node (node (lf 86321998758028) (lf 1008892084880736284) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 1026932871938015304) (lf 15235342531) (lf 15235342531)) (node (lf 131407411962059) (lf 5903633724897170210836) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539325) (lf 127556101013566) (lf 3539325) (lf 3539325)))) (node (node (node (lf 581639) (lf 1116987274916986924) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 119852807815208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 114359545061402) (lf 7449731147) (lf 7449731147)) (node (lf 3547567) (lf 7453277321781414592534) (lf 3547567) (lf 3547567))) (node (node (lf 1433739) (lf 1026937272601968724) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 8486511174787770613804) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 1044919785072312328) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506477) (lf 882806692772347936) (lf 3506477) (lf 3506477))) (node (node (lf 10256524826167014998022) (lf 136347495333912) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104749883086422042) (lf 8043699250522946633782) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1603345245797105700) (lf 7453151215494289850380) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3408225) (lf 7453340380972290916390) (lf 3408225) (lf 3408225))) (node (node (lf 14966595743) (lf 1053928081825628188) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 1053965465221333064) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076833839) (lf 6493974571253223391252) (lf 61030076833839) (lf 61030076833839)) (node (lf 100064618266648) (lf 130855843856494) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 286739) (lf 85771235524636) (lf 286739) (lf 286739)) (node (lf 10805813393) (lf 8412697168098940895260) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 8412724220483030745172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007699) (lf 6494019607249497178132) (lf 1007699) (lf 1007699))) (node (node (lf 9664798854) (lf 918834388870463542) (lf 9664798854) (lf 9664798854)) (node (lf 58827831877675) (lf 1026943867054456872) (lf 58827831877675) (lf 58827831877675)) (node (lf 123159329751184) (lf 15570763899) (lf 123159329751184) (lf 123159329751184)) (node (lf 3195157) (lf 127557308694550) (lf 3195157) (lf 3195157))) (node (node (lf 10805715081) (lf 85764591550488) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 1026922976333217844) (lf 11879686289) (lf 11879686289)) (node (lf 123710025195727) (lf 936839991085285384) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506491) (lf 828753601907441700) (lf 3506491) (lf 3506491))) (node (node (lf 85232590957989897477251082) (lf 125351037042712) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564847) (lf 918836583665827898) (lf 1564847) (lf 1564847)) (node (lf 131407277777095) (lf 7305631306099873546252) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506539) (lf 7453376411968333201450) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597587) (lf 100064618266664) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 1053936877918584872) (lf 11476983971) (lf 11476983971)) (node (lf 120410416439491) (lf 8634112177562782056544) (lf 120410416439491) (lf 120410416439491)) (node (lf 7986798647) (lf 8191264177221939052564) (lf 7986798647) (lf 7986798647))) (node (node (lf 80999653353768227677749252) (lf 1035930178205564986) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 819749695013699628) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 7453115184498247565320) (lf 14698569875) (lf 14698569875)) (node (lf 3293467) (lf 7453277323980437848090) (lf 3293467) (lf 3293467))) (node (node (lf 12013707411) (lf 4832165912) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461588500) (lf 981901273039798324) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 193520556818464) (lf 936853185225015304) (lf 193520556818464) (lf 193520556818464)) (node (lf 3342663) (lf 882806693040783396) (lf 3342663) (lf 3342663))) (node (node (lf 15944730714125) (lf 1053962166686400536) (lf 15944730714125) (lf 15944730714125)) (node (lf 12349472928) (lf 8412697184591615311930) (lf 12349472928) (lf 12349472928)) (node (lf 136355080093924) (lf 114361558466572) (lf 136355080093924) (lf 136355080093924)) (node (lf 3449251) (lf 936856486444302384) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 94567328546860) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 1026920777309929512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027432139) (lf 720657312494387220) (lf 14027432139) (lf 14027432139)) (node (lf 15973728446) (lf 828752501456273430) (lf 15973728446) (lf 15973728446))) (node (node (lf 385041) (lf 136348502523976) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 1116987273641525292) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630359) (lf 6051207670890045292552) (lf 1630359) (lf 1630359)) (node (lf 3408169) (lf 1044925284241145888) (lf 3408169) (lf 3408169))) (node (node (lf 83418980840616371454885892) (lf 1053936877918584856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015642742935) (lf 1117021358502264884) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504023779) (lf 1071984263790706696) (lf 15504023779) (lf 15504023779)) (node (lf 3424597) (lf 7453277330577507614758) (lf 3424597) (lf 3424597))) (node (node (lf 2214846487) (lf 774704901304713244) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 981901273039798344) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 936831195797438484) (lf 1925349) (lf 1925349)) (node (lf 9060024331) (lf 999906881764573252) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1630343) (lf 102258474123275) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 128649974579240) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 909817292534661156) (lf 14027448523) (lf 14027448523)) (node (lf 3260681) (lf 909828289865531414) (lf 3260681) (lf 3260681))) (node (node (lf 1695879) (lf 1026940568519524363) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 9150620983040286703660) (lf 11879702699) (lf 11879702699)) (node (lf 12765696389844702937114) (lf 828750301493461000) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244337) (lf 7305766425083811184672) (lf 3244337) (lf 3244337))) (node (node (lf 12282159251) (lf 1008906378532012056) (lf 12282159251) (lf 12282159251)) (node (lf 104466155454634) (lf 8043735279319965663286) (lf 104466155454634) (lf 104466155454634)) (node (lf 128108474425541) (lf 8781316788803793485836) (lf 128108474425541) (lf 128108474425541)) (node (lf 3514795) (lf 7453376409769309945894) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 8264961085922410414108) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 1117021358502264904) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040943791) (lf 7305631310497920057364) (lf 16040943791) (lf 16040943791)) (node (lf 9060286488) (lf 7453376422963449479230) (lf 9060286488) (lf 9060286488))))) (node (node (node (node (lf 1106053) (lf 954848892238331932) (lf 1106053) (lf 1106053)) (node (lf 1008894837821505680) (lf 8634085118581622439964) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1663051) (lf 9150611997831264501844) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 1044931880505704468) (lf 679987) (lf 679987))) (node (node (lf 352267) (lf 1026920779927552054) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 1053967664244621352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933443) (lf 114362766286922) (lf 5704933443) (lf 5704933443)) (node (lf 3227927) (lf 7305631313796454940698) (lf 3227927) (lf 3227927))) (node (node (lf 14027071633) (lf 837755296490422296) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 116553870278708) (lf 3959857203) (lf 3959857203)) (node (lf 1843423) (lf 828759097586614280) (lf 1843423) (lf 1843423)) (node (lf 3244351) (lf 1044926384021225508) (lf 3244351) (lf 3244351))) (node (node (lf 102814874558611) (lf 954875276826345496) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325111) (lf 1026922976333332538) (lf 12819325111) (lf 12819325111)) (node (lf 131407143526567) (lf 7231862344203410636812) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375473) (lf 8191264189316566958122) (lf 3375473) (lf 3375473)))) (node (node (node (lf 872488965) (lf 112155286634507) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 4832264232) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 9150639028225121796196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 206716307161204) (lf 1044957169273520148) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 81000834017453136196747268) (lf 112159246352456) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 9150404810258172526636) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531287650685304852) (lf 5682263782215928414216) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3178785) (lf 114361558581274) (lf 3178785) (lf 3178785))) (node (node (lf 14161207443) (lf 123151745089560) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1117009263874179124) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321425) (lf 1044942874816839688) (lf 15101321425) (lf 15101321425)) (node (lf 3162443) (lf 7453340379872779288612) (lf 3162443) (lf 3162443))) (node (node (lf 1279038238836817932) (lf 1053967664244621336) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033746499) (lf 8634085135074296856634) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 936856484028383244) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 1044943977012838448) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 918828887084204043) (lf 13221601413) (lf 13221601413)) (node (lf 125355399856260) (lf 102259413696552) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027432133) (lf 127553281941524) (lf 14027432133) (lf 14027432133)) (node (lf 3195139) (lf 1044925283570057238) (lf 3195139) (lf 3195139))) (node (node (lf 647215) (lf 1026932871938015243) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 8265096202707324796972) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966907031) (lf 7305586267904576503816) (lf 14966907031) (lf 14966907031)) (node (lf 3195179) (lf 7453232291282698944544) (lf 3195179) (lf 3195179))) (node (node (lf 954848892909928580) (lf 4832264216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855784546461073558) (lf 8633913996089433210934) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15772475619) (lf 6051198665889813790732) (lf 15772475619) (lf 15772475619)) (node (lf 3359067) (lf 855785095410728998) (lf 3359067) (lf 3359067))) (node (node (lf 4228112411) (lf 8412490002516081475612) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 1053958868151468104) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876141) (lf 6125012668180596998164) (lf 1876141) (lf 1876141)) (node (lf 136348770959367) (lf 114362498351174) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 22541666230281) (lf 112155286732811) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981531652230) (lf 1008918473160097832) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198023) (lf 101166210834470) (lf 13893198023) (lf 13893198023)) (node (lf 3195149) (lf 7305793441184017317910) (lf 3195149) (lf 3195149))) (node (node (lf 7600842271574581133446) (lf 1117012563684425818) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 918834384642424884) (lf 11745452199) (lf 11745452199)) (node (lf 122610245001371) (lf 8191075019440519381000) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 936856485370560544) (lf 3424565) (lf 3424565))) (node (node (lf 18143619768329) (lf 918836583665713176) (lf 18143619768329) (lf 18143619768329)) (node (lf 855786745484361882) (lf 9150539923744552026166) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 128108474179749) (lf 7231799293808627335180) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424613) (lf 1044946175365038118) (lf 3424613) (lf 3424613))) (node (node (lf 1318945) (lf 837755297430192156) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 8265123241897275113548) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 3014766) (lf 6125057704176870785044) (lf 3014766) (lf 3014766)) (node (lf 116557561364504) (lf 1044946176975650878) (lf 116557561364504) (lf 116557561364504)))))) (node (node (node (node (node (lf 155653) (lf 125353386082328) (lf 999913479639646276) (lf 155653)) (node (lf 87046200935750735069642768) (lf 1116978477548503068) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630151028807) (lf 9150611993433217990732) (lf 56630151028807) (lf 56630151028807)) (node (lf 958563) (lf 936838892378947604) (lf 958563) (lf 958563))) (node (node (lf 79791760605864921497911300) (lf 125353654517812) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 1008922871206674472) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 909820591069544490) (lf 16040845519) (lf 16040845519)) (node (lf 3162383) (lf 7453376400973216923670) (lf 3162383) (lf 3162383))) (node (node (lf 2214731785) (lf 1053967664244621323) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 1035927976698888244) (lf 16040583343) (lf 16040583343)) (node (lf 999919527894007962) (lf 828752500516749320) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408183) (lf 1044943975939096608) (lf 3408183) (lf 3408183))) (node (node (lf 32437539397651) (lf 1035930175722176536) (lf 32437539397651) (lf 32437539397651)) (node (lf 11732412989545260630046) (lf 8412724203990356328502) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 65428391780423) (lf 828747003226963980) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408231) (lf 1044931881982099498) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1204359) (lf 1053928084040663068) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 819749693805658152) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 9150593986731289870426) (lf 58829979623499) (lf 58829979623499)) (node (lf 15168323762) (lf 8191237155624174780436) (lf 15168323762) (lf 15168323762))) (node (node (lf 1663115) (lf 102263910105146) (lf 1663115) (lf 1663115)) (node (lf 129205167038635) (lf 837764092583641132) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698586323) (lf 5460866824533992112136) (lf 14698586323) (lf 14698586323)) (node (lf 3424537) (lf 828752501724708890) (lf 3424537) (lf 3424537))) (node (node (lf 1812111379) (lf 1026906483658555416) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 128649974579252) (lf 12282388627) (lf 12282388627)) (node (lf 14967070879) (lf 891813890416492552) (lf 14967070879) (lf 14967070879)) (node (lf 3195205) (lf 1044928583044513828) (lf 3195205) (lf 3195205))) (node (node (lf 8043492070650799079562) (lf 981901273039798296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819308721) (lf 8265060181606887161914) (lf 12819308721) (lf 12819308721)) (node (lf 1044962122311188646) (lf 1044926382410612748) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3506545) (lf 891813893100847152) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2483134469) (lf 126450682626059) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 125351036878888) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 114358337101832) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007707) (lf 7231844335302459260950) (lf 1007707) (lf 1007707))) (node (node (lf 6346382602072256233604) (lf 123154362794056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510409228) (lf 9150422824656682041388) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295802005) (lf 828743704423596040) (lf 14295802005) (lf 14295802005)) (node (lf 3227941) (lf 936857584479551514) (lf 3227941) (lf 3227941))) (node (node (lf 29139004465171) (lf 94561490010136) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957927) (lf 1026943867054456884) (lf 101717107957927) (lf 101717107957927)) (node (lf 1859683) (lf 8191264170624869285896) (lf 1859683) (lf 1859683)) (node (lf 3375437) (lf 1044943976207532068) (lf 3375437) (lf 3375437))) (node (node (lf 88521223348365) (lf 85765396955164) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 9150639005135377612858) (lf 14161584323) (lf 14161584323)) (node (lf 16040943819) (lf 1044946173620207628) (lf 16040943819) (lf 16040943819)) (node (lf 3441021) (lf 127557308907568) (lf 3441021) (lf 3441021)))) (node (node (node (lf 73735) (lf 1035922479140667403) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 1116994970222805032) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 909811794976522266) (lf 1695823) (lf 1695823)) (node (lf 3416479) (lf 6494019608349008805910) (lf 3416479) (lf 3416479))) (node (node (lf 1433745) (lf 1008922871206674443) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 8634058105779951190060) (lf 7449485359) (lf 7449485359)) (node (lf 16711950549) (lf 828747002958528520) (lf 16711950549) (lf 16711950549)) (node (lf 3391789) (lf 7305703374689027883040) (lf 3391789) (lf 3391789))) (node (node (lf 30238247673875) (lf 125351036878872) (lf 30238247673875) (lf 30238247673875)) (node (lf 32439015923739) (lf 1053942375476953142) (lf 32439015923739) (lf 32439015923739)) (node (lf 8634112179769926238370) (lf 7010429357724455305228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277151) (lf 999900283486847014) (lf 3277151) (lf 3277151))) (node (node (lf 10805829787) (lf 85766739230748) (lf 10805829787) (lf 10805829787)) (node (lf 46734412128261) (lf 1053962166686400584) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449960527) (lf 6051252713483388846100) (lf 7449960527) (lf 7449960527)) (node (lf 94567328481304) (lf 127556906319946) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 155659) (lf 136348502523928) (lf 1071971073811923014) (lf 155659)) (node (lf 10805829789) (lf 8412670146501176623132) (lf 10805829789) (lf 10805829789)) (node (lf 12027736546106405347334) (lf 8412697198885266473044) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 974931) (lf 7453232284685629177876) (lf 974931) (lf 974931))) (node (node (lf 79174032212100) (lf 136348770959412) (lf 79174032212100) (lf 79174032212100)) (node (lf 32438747504683) (lf 1008926169741606952) (lf 32438747504683) (lf 32438747504683)) (node (lf 1008921229322190992) (lf 111063023444042) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293455) (lf 8191264178321450680342) (lf 3293455) (lf 3293455))) (node (node (lf 10805715085) (lf 1053968765970890854) (lf 10805715085) (lf 10805715085)) (node (lf 3288670225) (lf 954865381221548084) (lf 3288670225) (lf 3288670225)) (node (lf 1576312652513787934) (lf 1044925282630533128) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3391803) (lf 127557308776480) (lf 3391803) (lf 3391803))) (node (node (lf 50031738707987) (lf 116553870278680) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564859) (lf 9150611981338590085174) (lf 1564859) (lf 1564859)) (node (lf 131407277777123) (lf 6272613637970259607564) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391851) (lf 127555698245674) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335435) (lf 9060122664) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 954857684640038952) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 9150639022727563657306) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958517) (lf 8191246162823429537812) (lf 958517) (lf 958517))) (node (node (lf 42333143932933) (lf 1008908580441292858) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633913991695816810634) (lf 1008900880973856812) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1728707) (lf 6493884492663606050824) (lf 1728707) (lf 1728707)) (node (lf 3195163) (lf 6494019610548032061466) (lf 3195163) (lf 3195163))) (node (node (lf 5570256915) (lf 3489988632) (lf 5570256915) (lf 5570256915)) (node (lf 1387172460461703204) (lf 1008918473160097844) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1826975) (lf 127555697967112) (lf 1826975) (lf 1826975)) (node (lf 3227975) (lf 7453277329477995986980) (lf 3227975) (lf 3227975))) (node (node (lf 1286173) (lf 1008926169741606936) (lf 1286173) (lf 1286173)) (node (lf 12752191664) (lf 8412670162993851039802) (lf 12752191664) (lf 12752191664)) (node (lf 136355080093924) (lf 1044931879968833548) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375481) (lf 7305766433879904206896) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 136348502523944) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 918834384642424872) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495237412451287052) (lf 909804098395127820) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1949918) (lf 1044923084546768918) (lf 1949918) (lf 1949918))) (node (node (lf 7527046286980775231620) (lf 125351037042699) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 1008900880974020652) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728663) (lf 936830095480487944) (lf 1728663) (lf 1728663)) (node (lf 3260711) (lf 6125057710773940551712) (lf 3260711) (lf 3260711))) (node (node (lf 46732801187861) (lf 981879282806915096) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 1053967664244621364) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181492323) (lf 127557308579848) (lf 7181492323) (lf 7181492323)) (node (lf 3539277) (lf 828755801064947750) (lf 3539277) (lf 3539277))) (node (node (lf 87971467526284) (lf 1026906483658653724) (lf 87971467526284) (lf 87971467526284)) (node (lf 14161633475) (lf 1035940071326974024) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962027) (lf 828744804740546580) (lf 131407411962027) (lf 131407411962027)) (node (lf 3383707) (lf 891820490707484740) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 100059182432263) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952419553286) (lf 123151745351720) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 909815093511405600) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 936845489583030294) (lf 3178761) (lf 3178761))) (node (node (lf 1695883) (lf 1117009265149542484) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 8634085127377715462188) (lf 4228243495) (lf 4228243495)) (node (lf 50033349713947) (lf 6051252706886319079432) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522861) (lf 891813892027105312) (lf 3522861) (lf 3522861))) (node (node (lf 10256632915856673923078) (lf 100060390408216) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 94905178124557991190806554) (lf 8265060179407863906358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 13134604253569890156580) (lf 936830095748923404) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440993) (lf 7453367402570055188518) (lf 3440993) (lf 3440993))) (node (node (lf 10671579287) (lf 1116978477548339228) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 1035953265466703944) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503516619794991923246) (lf 828750302298767380) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 100064886702104) (lf 130857454469230) (lf 100064886702104) (lf 100064886702104))))) (node (node (node (node (lf 548883) (lf 819740903416971292) (lf 548883) (lf 548883)) (node (lf 123705863938193) (lf 9150566931048665137180) (lf 123705863938193) (lf 123705863938193)) (node (lf 40136939708425) (lf 8486511196778003169364) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007667) (lf 7453250299084138692628) (lf 1007667) (lf 1007667))) (node (node (lf 1138699) (lf 954863185889493046) (lf 1138699) (lf 1138699)) (node (lf 58827831894059) (lf 1035951066443415592) (lf 58827831894059) (lf 58827831894059)) (node (lf 123159329734800) (lf 909831586185822270) (lf 123159329734800) (lf 123159329734800)) (node (lf 3227925) (lf 6051252716781923729434) (lf 3227925) (lf 3227925))) (node (node (lf 11879456905) (lf 774704900767711256) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 1053944574500094004) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101321435) (lf 1044926382142177288) (lf 15101321435) (lf 15101321435)) (node (lf 3522875) (lf 7010510435711887654948) (lf 3522875) (lf 3522875))) (node (node (lf 85232590957989897410068490) (lf 126450682888216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564831) (lf 954865381221662778) (lf 1564831) (lf 1564831)) (node (lf 131407277777063) (lf 7453205258689818394636) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539307) (lf 936857585553293354) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597603) (lf 100059182333963) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 1116987273641295912) (lf 12013854883) (lf 12013854883)) (node (lf 129207314800843) (lf 9150621011627589025888) (lf 129207314800843) (lf 129207314800843)) (node (lf 2039929) (lf 1044946174157078548) (lf 2039929) (lf 2039929))) (node (node (lf 81000833945388945089052676) (lf 1053944574500093963) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 8264961094718503436332) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 936825697433911304) (lf 1744981) (lf 1744981)) (node (lf 3440925) (lf 882806692369694746) (lf 3440925) (lf 3440925))) (node (node (lf 14161191059) (lf 112155286634520) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1008922871206674484) (lf 1499191) (lf 1499191)) (node (lf 193520556818464) (lf 1044939576281907208) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408201) (lf 909828290805055524) (lf 3408201) (lf 3408201))) (node (node (lf 18143888187405) (lf 1117012562409111576) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 8634058113476532584506) (lf 1597507) (lf 1597507)) (node (lf 16644907238) (lf 127555697999884) (lf 16644907238) (lf 16644907238)) (node (lf 3473785) (lf 8191237171017337569328) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 819749699509993516) (lf 13221568645) (lf 13221568645)) (node (lf 94569074278532) (lf 1035927976698888232) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082829) (lf 101165002874900) (lf 114912724082829) (lf 114912724082829)) (node (lf 15973728446) (lf 7231862349700968775702) (lf 15973728446) (lf 15973728446))) (node (node (lf 647185) (lf 954875280248963148) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 8043699245025388494892) (lf 11879686309) (lf 11879686309)) (node (lf 14967005383) (lf 6124994647185017716744) (lf 14967005383) (lf 14967005383)) (node (lf 3457321) (lf 828753601639006240) (lf 3457321) (lf 3457321))) (node (node (lf 117108525670547) (lf 1116987273641295896) (lf 117108525670547) (lf 117108525670547)) (node (lf 855785096552530086) (lf 837769591081353270) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15772459235) (lf 5534689831825006821388) (lf 15772459235) (lf 15772459235)) (node (lf 3473749) (lf 936845490656772134) (lf 3473749) (lf 3473749))) (node (node (lf 4228128799) (lf 7822194192156302082076) (lf 4228128799) (lf 4228128799)) (node (lf 42336097181763) (lf 1008922871206674504) (lf 42336097181763) (lf 42336097181763)) (node (lf 1925325) (lf 1044917586854330388) (lf 1925325) (lf 1925325)) (node (lf 102263909990407) (lf 127556503666756) (lf 102263909990407) (lf 102263909990407)))) (node (node (node (lf 1122313) (lf 102263909990452) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 136347495497768) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448519) (lf 909817292937314340) (lf 14027448519) (lf 14027448519)) (node (lf 3293449) (lf 114361558548502) (lf 3293449) (lf 3293449))) (node (node (lf 1433759) (lf 1026940571136852058) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 9150638997438796218412) (lf 11879702695) (lf 11879702695)) (node (lf 12765696388194831515674) (lf 7305631303900850290696) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3309873) (lf 7453340377673756033056) (lf 3309873) (lf 3309873))) (node (node (lf 819742003734659206) (lf 1053942375476805656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155454618) (lf 8265096208204882935862) (lf 104466155454618) (lf 104466155454618)) (node (lf 128108474425509) (lf 6051207673089068548108) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539297) (lf 936857585284857894) (lf 3539297) (lf 3539297))) (node (node (lf 14966579351) (lf 8412535038512355262492) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839618) (lf 8043735291414593568844) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911055) (lf 7453205263087864905748) (lf 16040911055) (lf 16040911055)) (node (lf 112159246352408) (lf 936857586895470654) (lf 112159246352408) (lf 112159246352408))))) (node (node (node (node (lf 1138821) (lf 981870490002604060) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 8634103132980131954716) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 9150621005030519259220) (lf 50033081294923) (lf 50033081294923)) (node (lf 111830139851395718072385586) (lf 909828289731313684) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 614411) (lf 1053942377423388726) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 1117018059967332392) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5704933395) (lf 127556905771082) (lf 5704933395) (lf 5704933395)) (node (lf 3277079) (lf 7453205266386399789082) (lf 3277079) (lf 3277079))) (node (node (lf 14027202705) (lf 85766739034136) (lf 14027202705) (lf 14027202705)) (node (lf 3557187603) (lf 119852807815220) (lf 3557187603) (lf 3557187603)) (node (lf 15101321423) (lf 7453277314084833198088) (lf 15101321423) (lf 15101321423)) (node (lf 3277119) (lf 828755800930730020) (lf 3277119) (lf 3277119))) (node (node (lf 120407060603027) (lf 981896874993221656) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325103) (lf 1035930175722291258) (lf 12819325103) (lf 12819325103)) (node (lf 127008828350631) (lf 7453223273088327909388) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408241) (lf 1044946175633473578) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409359877) (lf 116557292929064) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 112155286732840) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478226456714) (lf 9150639029324633423974) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 25233924212) (lf 6051225692985136201750) (lf 25233924212) (lf 25233924212))) (node (node (lf 95117487743109) (lf 116557292929096) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351106279510458404) (lf 837764093523214380) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12544308434414017740820) (lf 5903624711100845686792) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211553) (lf 127555698114586) (lf 3211553) (lf 3211553))) (node (node (lf 12013756563) (lf 125351036780568) (lf 12013756563) (lf 12013756563)) (node (lf 65425170161703) (lf 1008926169741606964) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101321377) (lf 7453376393276635529224) (lf 15101321377) (lf 15101321377)) (node (lf 3195211) (lf 7453367401470543560740) (lf 3195211) (lf 3195211))) (node (node (lf 1279039888305586188) (lf 1117018059967332376) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5570617411) (lf 9150593969139103825978) (lf 5570617411) (lf 5570617411)) (node (lf 13355992209000575549514) (lf 7453376395475658784780) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3219847) (lf 936859784979234864) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 981879282806915083) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 954865381221548072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 101165137092630) (lf 114912724033677) (lf 114912724033677)) (node (lf 3227907) (lf 828753600967917590) (lf 3227907) (lf 3227907))) (node (node (lf 81605370723245044590002182) (lf 1035940071326973963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 8412670155297269645356) (lf 1433647) (lf 1433647)) (node (lf 122059885166742) (lf 7453160220494521352200) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244331) (lf 1044926383752790048) (lf 3244331) (lf 3244331))) (node (node (lf 116558702747794) (lf 112155286732824) (lf 116558702747794) (lf 116558702747794)) (node (lf 16711622839) (lf 918834384642572342) (lf 16711622839) (lf 16711622839)) (node (lf 15504007363) (lf 6124985642184786214924) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 882806693175001126) (lf 3391835) (lf 3391835))) (node (node (lf 6375596059) (lf 8633850931400998748188) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 1117009263874179144) (lf 46734412161093) (lf 46734412161093)) (node (lf 1679533) (lf 6272586620770541846548) (lf 1679533) (lf 1679533)) (node (lf 85763786211335) (lf 999907981276201030) (lf 85763786211335) (lf 85763786211335)))) (node (node (node (lf 40134926016521) (lf 116557561364532) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322024707295297670) (lf 1026932871938015272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 909818392046288934) (lf 14966972619) (lf 14966972619)) (node (lf 3244301) (lf 7453367393773962166294) (lf 3244301) (lf 3244301))) (node (node (lf 1187857) (lf 1026943867054456843) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 954863182198259764) (lf 12819226795) (lf 12819226795)) (node (lf 122060489244874) (lf 1044923083607244808) (lf 122060489244874) (lf 122060489244874)) (node (lf 3473717) (lf 8191237162221244547104) (lf 3473717) (lf 3473717))) (node (node (lf 18143619751945) (lf 954865381221548056) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 8265123229802647207990) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 7453160222693544607756) (lf 15369543845) (lf 15369543845)) (node (lf 3457381) (lf 127557308825638) (lf 3457381) (lf 3457381))) (node (node (lf 53328528793625) (lf 7822257242551085383708) (lf 53328528793625) (lf 53328528793625)) (node (lf 8412670172895966150788) (lf 8412697194487219961932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 24696963120) (lf 6272631656766815633428) (lf 24696963120) (lf 24696963120)) (node (lf 119855827861528) (lf 127557309022270) (lf 119855827861528) (lf 119855827861528)))))) (node (node (node (node (node (lf 286725) (lf 126452897726488) (lf 127557309071428) (lf 286725)) (node (lf 10625756950164884652048) (lf 7822338307344378200092) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630151012419) (lf 9150621000632472748108) (lf 56630151012419) (lf 56630151012419)) (node (lf 958547) (lf 6494001592850987663380) (lf 958547) (lf 958547))) (node (node (lf 79791760605869319544422404) (lf 128649974415371) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1333091880732508196) (lf 1026937269984591912) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 123709085573325) (lf 909820591472197674) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211535) (lf 936857584211116054) (lf 3211535) (lf 3211535))) (node (node (lf 3288473609) (lf 1117018060974129252) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 1053942375476805684) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 7010501413119470108680) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 936859783905493024) (lf 3424567) (lf 3424567))) (node (node (lf 50031738724379) (lf 1053944574500093976) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 8634085132875273601078) (lf 12819325111) (lf 12819325111)) (node (lf 61029808136231) (lf 7305604284502109274124) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424615) (lf 891813892698193962) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335431) (lf 1116978478823964700) (lf 1335431) (lf 1335431)) (node (lf 3422871587) (lf 837764092583575592) (lf 3422871587) (lf 3422871587)) (node (lf 99739700883462732043010058) (lf 8634103167064992415834) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991349) (lf 1044942875622146068) (lf 991349) (lf 991349))) (node (node (lf 1155085) (lf 918836583665713163) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 94562832252972) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916739) (lf 5903588682303826657288) (lf 14295916739) (lf 14295916739)) (node (lf 3490073) (lf 7453223280784909303834) (lf 3490073) (lf 3490073))) (node (node (lf 1812127763) (lf 1053928081825431576) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 136347495497780) (lf 12550824099) (lf 12550824099)) (node (lf 14967070927) (lf 909828288926007304) (lf 14967070927) (lf 14967070927)) (node (lf 3342661) (lf 828759099465662500) (lf 3342661) (lf 3342661))) (node (node (lf 8043618172539944263818) (lf 1026937269984591896) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819308705) (lf 9150503897146556252218) (lf 12819308705) (lf 12819308705)) (node (lf 1071984270166769830) (lf 7453250294686092181516) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3359091) (lf 909828291610361904) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630618117) (lf 126453166161960) (lf 4630618117) (lf 4630618117)) (node (lf 55528357437477) (lf 126450682724392) (lf 55528357437477) (lf 55528357437477)) (node (lf 182524098199620) (lf 666609718516678668) (lf 182524098199620) (lf 182524098199620)) (node (lf 1007675) (lf 7305631311597431685142) (lf 1007675) (lf 1007675))) (node (node (lf 7526974222789667537028) (lf 123154631229512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 918828887084433452) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112082825364) (lf 7010429355525432049672) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162407) (lf 936859783502839834) (lf 3162407) (lf 3162407))) (node (node (lf 29139004497941) (lf 837764092583575576) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 1035951066443415604) (lf 101717107957911) (lf 101717107957911)) (node (lf 6913040483) (lf 1044946173351772168) (lf 6913040483) (lf 6913040483)) (node (lf 3440973) (lf 936859784173928484) (lf 3440973) (lf 3440973))) (node (node (lf 87971467575444) (lf 954848888546983964) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235326147) (lf 954875276826345544) (lf 15235326147) (lf 15235326147)) (node (lf 16040943787) (lf 127557308612620) (lf 16040943787) (lf 16040943787)) (node (lf 3473789) (lf 909831590682116158) (lf 3473789) (lf 3473789)))) (node (node (node (lf 188423) (lf 1053936877918584843) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 112155286896680) (lf 56628540137507) (lf 56628540137507)) (node (lf 5302214727) (lf 909811795379175450) (lf 5302214727) (lf 5302214727)) (node (lf 3482023) (lf 7453250300183650320406) (lf 3482023) (lf 3482023))) (node (node (lf 1695889) (lf 1008922874092453972) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 9150566939844758159404) (lf 3154468903) (lf 3154468903)) (node (lf 16644833492) (lf 7453178234893030866952) (lf 16644833492) (lf 16644833492)) (node (lf 3440941) (lf 7453277327278972731424) (lf 3440941) (lf 3440941))) (node (node (lf 30238650343447) (lf 126450682724376) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104751532957909034) (lf 1116992771199664182) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 127555698212902) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 981870486713958428) (lf 10805829783) (lf 10805829783)) (node (lf 97926090784102505085681668) (lf 1117012562409111624) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449960495) (lf 6125039689778361270292) (lf 7449960495) (lf 7449960495)) (node (lf 9060122648) (lf 122059750834270) (lf 9060122648) (lf 9060122648))))) (node (node (node (node (lf 286731) (lf 136348770959384) (lf 999913480042299466) (lf 286731)) (node (lf 123705863954589) (lf 8634031075386093895708) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106338197510) (lf 8634058127770183745620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974899) (lf 936839991890591764) (lf 974899) (lf 974899))) (node (node (lf 79174032212100) (lf 837769595577647158) (lf 79174032212100) (lf 79174032212100)) (node (lf 32438613270563) (lf 1053962166686400552) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912791199888) (lf 13960151157) (lf 114912791199888) (lf 114912791199888)) (node (lf 3326223) (lf 1044946174291296278) (lf 3326223) (lf 3326223))) (node (node (lf 11879456909) (lf 1117019160754192486) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 981886979388424244) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1576312102422429726) (lf 828753600028393480) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3440955) (lf 6272640672762163413028) (lf 3440955) (lf 3440955))) (node (node (lf 85231410240267290920763402) (lf 119852807815192) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819292319) (lf 9150620988537844842550) (lf 12819292319) (lf 12819292319)) (node (lf 128108608643271) (lf 828750301761896460) (lf 128108608643271) (lf 128108608643271)) (node (lf 3441003) (lf 7453340383171314171946) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597579) (lf 3489988619) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 981879282806915112) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 8634103170363527299168) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147495) (lf 1044943975133790228) (lf 8121147495) (lf 8121147495))) (node (node (lf 42334217674757) (lf 1026922976333217803) (lf 42334217674757) (lf 42334217674757)) (node (lf 8633913990596238000266) (lf 1026915279751774252) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728659) (lf 7231754255613330292744) (lf 1728659) (lf 1728659)) (node (lf 3244315) (lf 828755800259641370) (lf 3244315) (lf 3244315))) (node (node (lf 10134659219) (lf 100059182333976) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703188) (lf 1053954470104891444) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1843297) (lf 1071957875511640072) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 936845490522554404) (lf 3260743) (lf 3260743))) (node (node (lf 18143888236565) (lf 1026940568519524376) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752191648) (lf 8634031091878768312378) (lf 12752191648) (lf 12752191648)) (node (lf 136355080093924) (lf 891813890684928012) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408249) (lf 7453340386469849055280) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9463472261) (lf 136348770959400) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275589) (lf 954863182198259752) (lf 55528894275589) (lf 55528894275589)) (node (lf 182524098150412) (lf 909804098797781004) (lf 182524098150412) (lf 182524098150412)) (node (lf 1949886) (lf 6272631657866327261206) (lf 1949886) (lf 1949886))) (node (node (lf 139275) (lf 125353654517832) (lf 139275) (lf 139275)) (node (lf 11611234469) (lf 1035922479140896812) (lf 11611234469) (lf 11611234469)) (node (lf 1827015) (lf 8191020976244990836744) (lf 1827015) (lf 1827015)) (node (lf 3309863) (lf 7305649331493499338784) (lf 3309863) (lf 3309863))) (node (node (lf 83417800140907063963435012) (lf 1008900880973791256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642841239) (lf 1117018059967332404) (lf 105015642841239) (lf 105015642841239)) (node (lf 6913024067) (lf 1071971069651173384) (lf 6913024067) (lf 6913024067)) (node (lf 3375445) (lf 7453250308979743342630) (lf 3375445) (lf 3375445))) (node (node (lf 1302559) (lf 1053928081825529884) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1053954470104891464) (lf 15235375299) (lf 15235375299)) (node (lf 131407411765419) (lf 7231799298206673846292) (lf 131407411765419) (lf 131407411765419)) (node (lf 9059893259) (lf 909834889216999492) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1237127) (lf 100059182432267) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 125351037042728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 909815093914058784) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 882806692101259286) (lf 3211529) (lf 3211529))) (node (node (lf 1302663) (lf 1008926169741606923) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 9150593961442522431532) (lf 7449468967) (lf 7449468967)) (node (lf 12765696389844703002698) (lf 6125039683181291503624) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178801) (lf 909828290536620064) (lf 3178801) (lf 3178801))) (node (node (lf 10256632915856606773254) (lf 954863182198259736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 8412634131997808754742) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603345245796859940) (lf 8191020978444014092300) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3473761) (lf 936856485773213734) (lf 3473761) (lf 3473761))) (node (node (lf 12819095707) (lf 7822239228152575868956) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 1053967664244621384) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943847) (lf 7010483405318030360596) (lf 16040943847) (lf 16040943847)) (node (lf 102263641554968) (lf 7453367415764194721854) (lf 102263641554968) (lf 102263641554968))))) (node (node (node (node (lf 548899) (lf 837755301926486044) (lf 548899) (lf 548899)) (node (lf 15100813469) (lf 8412724189696705167388) (lf 15100813469) (lf 15100813469)) (node (lf 180324806475844) (lf 8634085149367948017748) (lf 180324806475844) (lf 180324806475844)) (node (lf 811091) (lf 7453277320681902964756) (lf 811091) (lf 811091))) (node (node (lf 106507) (lf 981884783653765174) (lf 106507) (lf 106507)) (node (lf 58827831861283) (lf 1053965465221333032) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728595) (lf 909831586588475454) (lf 1728595) (lf 1728595)) (node (lf 3162391) (lf 6272613645666841002010) (lf 3162391) (lf 3162391))) (node (node (lf 14026940553) (lf 85765396856856) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1116994970222805044) (lf 1466419) (lf 1466419)) (node (lf 123710025195679) (lf 6494019600652427411464) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162431) (lf 7453232293481722200100) (lf 3162431) (lf 3162431))) (node (node (lf 102815008792731) (lf 128649974579224) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309487) (lf 981886979388538938) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608413863) (lf 936836692818788364) (lf 128108608413863) (lf 128108608413863)) (node (lf 3285391) (lf 1044943976610185258) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 102263909990440) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 100059182432296) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 9150639026026098540640) (lf 129207314768067) (lf 129207314768067)) (node (lf 206716307161204) (lf 8781559987581718446100) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 81000834017446539126980612) (lf 1053944576715079738) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 8412535047308448284716) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 1044912088490803208) (lf 46734814781461) (lf 46734814781461)) (node (lf 3490077) (lf 891813891624452122) (lf 3490077) (lf 3490077))) (node (node (lf 10403111059) (lf 116553870016536) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 1026937269984591924) (lf 34638307680295) (lf 34638307680295)) (node (lf 193520556818464) (lf 7453367386077380771848) (lf 193520556818464) (lf 193520556818464)) (node (lf 3457353) (lf 114361558663204) (lf 3457353) (lf 3457353))) (node (node (lf 1279039888305635348) (lf 1026943867054456856) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4765294659) (lf 9150566947541339553850) (lf 4765294659) (lf 4765294659)) (node (lf 16644907236) (lf 7453340366678639755276) (lf 16644907236) (lf 16644907236)) (node (lf 3506553) (lf 7453376415266868084784) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 837764092583575563) (lf 10000375941) (lf 10000375941)) (node (lf 125355869642914) (lf 1053942375476805672) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758980293) (lf 114359142359060) (lf 13758980293) (lf 13758980293)) (node (lf 3162371) (lf 7453223278585886048278) (lf 3162371) (lf 3162371))) (node (node (lf 647179) (lf 1008918476045942860) (lf 647179) (lf 647179)) (node (lf 11879686285) (lf 9150503889449974857772) (lf 11879686285) (lf 11879686285)) (node (lf 14967005335) (lf 6493929528659879837704) (lf 14967005335) (lf 14967005335)) (node (lf 3522857) (lf 7231871362397781671968) (lf 3522857) (lf 3522857))) (node (node (lf 117108525670533) (lf 100059182432280) (lf 117108525670533) (lf 117108525670533)) (node (lf 855785096552530070) (lf 8264979114614571089974) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15369789635) (lf 5682263784414951669772) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 1044931881713664038) (lf 3490133) (lf 3490133))) (node (node (lf 6375612447) (lf 8043555121041219354652) (lf 6375612447) (lf 6375612447)) (node (lf 46734143692867) (lf 1026937269984591944) (lf 46734143692867) (lf 46734143692867)) (node (lf 1925293) (lf 5903651739295679725588) (lf 1925293) (lf 1925293)) (node (lf 9060286475) (lf 1071964475802632260) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 13745036271621) (lf 9060286516) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035923583015338118) (lf 954875276826345512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 127554355683364) (lf 14966989007) (lf 14966989007)) (node (lf 3326217) (lf 127555698081814) (lf 3326217) (lf 3326217))) (node (node (lf 1695903) (lf 1053962166686400523) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 837769590141796404) (lf 12819243183) (lf 12819243183)) (node (lf 122610245066955) (lf 7453205256490795139080) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375413) (lf 7305793446681575456800) (lf 3375413) (lf 3375413))) (node (node (lf 18143619768341) (lf 1116992771199516696) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466155389082) (lf 8412670160794827784246) (lf 104466155389082) (lf 104466155389082)) (node (lf 15638241477) (lf 6272568601973985820684) (lf 15638241477) (lf 15638241477)) (node (lf 3375461) (lf 936859784308146214) (lf 3375461) (lf 3375461))) (node (node (lf 14966841503) (lf 8633895967397272535068) (lf 14966841503) (lf 14966841503)) (node (lf 954875284410613892) (lf 8412670172889455689804) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911023) (lf 936836693355659284) (lf 16040911023) (lf 16040911023)) (node (lf 116553869885447) (lf 936859785918758974) (lf 116553869885447) (lf 116553869885447))))) (node (node (node (node (lf 1204357) (lf 1008892087766876188) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 9150611967044938924060) (lf 2617548835) (lf 2617548835)) (node (lf 58829174317131) (lf 9150639019429028773972) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859795) (lf 114361558532116) (lf 1859795) (lf 1859795))) (node (node (lf 1155211) (lf 1053942377691824182) (lf 1155211) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 1117019159478976552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586627) (lf 127556905820234) (lf 6107586627) (lf 6107586627)) (node (lf 3293463) (lf 936836693758312474) (lf 3293463) (lf 3293463))) (node (node (lf 7674638256168252833928) (lf 918820090991050776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 123151745351732) (lf 3959873587) (lf 3959873587)) (node (lf 15101321375) (lf 936845488643506184) (lf 15101321375) (lf 15101321375)) (node (lf 3309887) (lf 7010528450110397169700) (lf 3309887) (lf 3309887))) (node (node (lf 120409073885339) (lf 1008918473160097816) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 1053944574500208698) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 1044925282898968588) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441009) (lf 127557308858410) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483101701) (lf 116557561364520) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 116553870114856) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 909801899371872264) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712016057) (lf 6272586621870053474326) (lf 16712016057) (lf 16712016057))) (node (node (lf 95118293082253) (lf 116553870278667) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 8264979109117012951084) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1531287650685190164) (lf 6051198663690790535176) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3244321) (lf 7453340374375221149722) (lf 3244321) (lf 3244321))) (node (node (lf 14161240211) (lf 126450682626072) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1026940568519524404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025113761) (lf 936857583271591944) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244363) (lf 936856485638996004) (lf 3244363) (lf 3244363))) (node (node (lf 88521223397525) (lf 1117019159478976536) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644359235) (lf 8634103149472806371386) (lf 6644359235) (lf 6644359235)) (node (lf 13355992209000575549482) (lf 936857583540027404) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3375485) (lf 8191264192615101841456) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221666949) (lf 981879286095626284) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642884) (lf 1008908577555300392) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027432077) (lf 765696606900404250) (lf 14027432077) (lf 14027432077)) (node (lf 3252619) (lf 7231871356900223533078) (lf 3252619) (lf 3252619))) (node (node (lf 1187979) (lf 1053954470104891403) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 8634031084182186917932) (lf 3288719403) (lf 3288719403)) (node (lf 1843413) (lf 936831194992132104) (lf 1843413) (lf 1843413)) (node (lf 3260715) (lf 7305676353091263610912) (lf 3260715) (lf 3260715))) (node (node (lf 116558232961156) (lf 116553870114840) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513974) (lf 954863182198407222) (lf 16644513974) (lf 16644513974)) (node (lf 15504007331) (lf 6272559594774731063308) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 891813892429758502) (lf 3440987) (lf 3440987))) (node (node (lf 4228112407) (lf 9150359765465805717532) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 1008926169741606984) (lf 55530505183301) (lf 55530505183301)) (node (lf 128658162942124) (lf 828747003763834900) (lf 128658162942124) (lf 128658162942124)) (node (lf 85770966892568) (lf 127556637884486) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 40134926082057) (lf 119856096297012) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 1053954470104891432) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 909818392448942118) (lf 16040714443) (lf 16040714443)) (node (lf 3260685) (lf 936856484699471894) (lf 3260685) (lf 3260685))) (node (node (lf 1140957193) (lf 1053965465221333003) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 981884780365135924) (lf 16040452267) (lf 16040452267)) (node (lf 122060489244826) (lf 6125057697579801018376) (lf 122060489244826) (lf 122060489244826)) (node (lf 3506485) (lf 1044942876427452448) (lf 3506485) (lf 3506485))) (node (node (lf 1261025489527668744) (lf 981886979388424216) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11732412989545260630046) (lf 8412697182392592056374) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1044961022799544484) (lf 936831195260567564) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3506533) (lf 7305703380186586021930) (lf 3506533) (lf 3506533))) (node (node (lf 53328528777241) (lf 9150422815860589019164) (lf 53328528777241) (lf 53328528777241)) (node (lf 1026937276964839556) (lf 8486484170782192386124) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 24696963120) (lf 6493992585651732906004) (lf 24696963120) (lf 24696963120)) (node (lf 119856096296984) (lf 936857587298123844) (lf 119856096296984) (lf 119856096296984)))))) (node (node (node (node (node (lf 548869) (lf 128649974185995) (lf 936859786455629894) (lf 548869)) (node (lf 10625756950164884619280) (lf 9150503880653881835548) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027628456416746422278) (lf 9150639015030982262860) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1007735) (lf 828753600833699860) (lf 1007735) (lf 1007735))) (node (node (lf 79791760605869320014209030) (lf 128652189450292) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1333091880732491784) (lf 1053958868151468072) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 123709085556881) (lf 114360618754090) (lf 123709085556881) (lf 123709085556881)) (node (lf 3244303) (lf 1044943975268007958) (lf 3244303) (lf 3244303))) (node (node (lf 3288604689) (lf 1117018061242564708) (lf 3288604689) (lf 3288604689)) (node (lf 3288719401) (lf 1116992771199516724) (lf 3288719401) (lf 3288719401)) (node (lf 53332690034767) (lf 7453223270889304653832) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522871) (lf 8191264183819008819232) (lf 3522871) (lf 3522871))) (node (node (lf 32437673615379) (lf 1116994970222805016) (lf 32437673615379) (lf 32437673615379)) (node (lf 12819325103) (lf 8486529194683838267446) (lf 12819325103) (lf 12819325103)) (node (lf 65427854647335) (lf 7453178237092054122508) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457383) (lf 909828291207708714) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597575) (lf 94560953106443) (lf 1597575) (lf 1597575)) (node (lf 6644097059) (lf 94562832187432) (lf 6644097059) (lf 6644097059)) (node (lf 99740291179273090748661770) (lf 9150612001129799385178) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958565) (lf 7453376399873705295892) (lf 958565) (lf 958565))) (node (node (lf 42333143965709) (lf 918836587893719098) (lf 42333143965709) (lf 42333143965709)) (node (lf 6862972516324592599178) (lf 954857684640104492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916691) (lf 6051162634893771505672) (lf 14295916691) (lf 14295916691)) (node (lf 3522841) (lf 828753601236353050) (lf 3522841) (lf 3522841))) (node (node (lf 3422740499) (lf 1116978477548142616) (lf 3422740499) (lf 3422740499)) (node (lf 12550824083) (lf 954875276826345524) (lf 12550824083) (lf 12550824083)) (node (lf 14967070879) (lf 114361558433800) (lf 14967070879) (lf 14967070879)) (node (lf 3162439) (lf 7010555471708161441828) (lf 3162439) (lf 3162439))) (node (node (lf 8043618171440365453450) (lf 1053958868151468056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819243169) (lf 8043735281518988918842) (lf 12819243169) (lf 12819243169)) (node (lf 1071983720075411622) (lf 1044928581433901068) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539315) (lf 114361558761520) (lf 3539315) (lf 3539315)))) (node (node (node (lf 2483200005) (lf 128652189450280) (lf 2483200005) (lf 2483200005)) (node (lf 55528894308389) (lf 136347495333928) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495237412451287052) (lf 666609718919331852) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 25502367860) (lf 7453205264187376533526) (lf 25502367860) (lf 25502367860))) (node (node (lf 7527046280383705464964) (lf 125351037042695) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 954857684640268332) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827027) (lf 7305577260705321746440) (lf 1827027) (lf 1827027)) (node (lf 3211559) (lf 8191264180520473935898) (lf 3211559) (lf 3211559))) (node (node (lf 46731190542357) (lf 94562832187416) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091751) (lf 1053965465221333044) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181475939) (lf 8781559980984648679432) (lf 7181475939) (lf 7181475939)) (node (lf 3457357) (lf 127557308809252) (lf 3457357) (lf 3457357))) (node (node (lf 87971467575436) (lf 981870486713860124) (lf 87971467575436) (lf 87971467575436)) (node (lf 13624729795) (lf 981896874993221704) (lf 13624729795) (lf 13624729795)) (node (lf 15772246187) (lf 5682272796012252938260) (lf 15772246187) (lf 15772246187)) (node (lf 3506557) (lf 114361961480254) (lf 3506557) (lf 3506557)))) (node (node (node (lf 319495) (lf 1116987273641295879) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 116553870278696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 114359545012250) (lf 6375989323) (lf 6375989323)) (node (lf 3514795) (lf 828759098526138390) (lf 3514795) (lf 3514795))) (node (node (lf 1302667) (lf 1026937272333533268) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 8412724198492798189612) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 936833394015420424) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 1044931881311010848) (lf 3457325) (lf 3457325))) (node (node (lf 84022336846697872777953286) (lf 128649974415384) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909018) (lf 7822338321638029361206) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1603345245797105732) (lf 7305577262904345001996) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3342687) (lf 1071957877524906022) (lf 3342687) (lf 3342687))) (node (node (lf 12819112095) (lf 1026906483658752028) (lf 12819112095) (lf 12819112095)) (node (lf 97926681079912863791333380) (lf 1026943867054456904) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927759) (lf 6272613642368306118676) (lf 7449927759) (lf 7449927759)) (node (lf 9328558104) (lf 15570960568) (lf 9328558104) (lf 9328558104))))) (node (node (node (node (lf 548875) (lf 774704907143184412) (lf 127557309120586) (lf 548875)) (node (lf 15100813471) (lf 9150539909450900865052) (lf 15100813471) (lf 15100813471)) (node (lf 15503777987) (lf 9150566961834990714964) (lf 15503777987) (lf 15503777987)) (node (lf 1007715) (lf 1044926382947483668) (lf 1007715) (lf 1007715))) (node (node (lf 9195012228) (lf 100064618414134) (lf 9195012228) (lf 9195012228)) (node (lf 58826892337187) (lf 1117012562409111592) (lf 58826892337187) (lf 58826892337187)) (node (lf 1008921229322190992) (lf 13960151163) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178773) (lf 8781559988681230073878) (lf 3178773) (lf 3178773))) (node (node (lf 14026940557) (lf 1117021359777448042) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 1008908577555300404) (lf 11879702701) (lf 11879702701)) (node (lf 15101321435) (lf 7453232278088559411208) (lf 15101321435) (lf 15101321435)) (node (lf 3473723) (lf 6494001601647080685604) (lf 3473723) (lf 3473723))) (node (node (lf 85232590831888008332066826) (lf 123151745351704) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564855) (lf 9150639002936354357302) (lf 1564855) (lf 1564855)) (node (lf 128108608643239) (lf 7231844329804901122060) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457387) (lf 7453367404769078444074) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335443) (lf 9328558120) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 1008900880973791272) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 9150612004428334268512) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147447) (lf 936859783100186644) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 1026922978950807610) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695749628042) (lf 1116987273641361452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698569923) (lf 7305541231908302716936) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 7453250302382673575962) (lf 3277083) (lf 3277083))) (node (node (lf 10403094675) (lf 102258474024984) (lf 10403094675) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 1117004865827602484) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 23623114846) (lf 7453340364479616499720) (lf 23623114846) (lf 23623114846)) (node (lf 3293511) (lf 1044931881579446308) (lf 3293511) (lf 3293511))) (node (node (lf 18143888236557) (lf 1035947767908483096) (lf 18143888236557) (lf 18143888236557)) (node (lf 12752126112) (lf 9150539925943575281722) (lf 12752126112) (lf 12752126112)) (node (lf 15638249700) (lf 909828289194442764) (lf 15638249700) (lf 15638249700)) (node (lf 3424633) (lf 7453367408067613327408) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000343173) (lf 94561490010123) (lf 10000343173) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 981884780365135912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082885) (lf 114358605488140) (lf 114912724082885) (lf 114912724082885)) (node (lf 1818814) (lf 6493992586751244533782) (lf 1818814) (lf 1818814))) (node (node (lf 253969) (lf 126452897726536) (lf 253969) (lf 253969)) (node (lf 11611234445) (lf 1053936877918814252) (lf 11611234445) (lf 11611234445)) (node (lf 1826967) (lf 1044916486537379848) (lf 1826967) (lf 1826967)) (node (lf 3326247) (lf 7453223284083444187168) (lf 3326247) (lf 3326247))) (node (node (lf 83418980732527781374738436) (lf 1026915279751708696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 1117019159478976564) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181459523) (lf 1044957168468213768) (lf 7181459523) (lf 7181459523)) (node (lf 3391829) (lf 828759099599880230) (lf 3391829) (lf 3391829))) (node (node (lf 2214846491) (lf 1116978477548240924) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 1117004865827602504) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071985919098699946) (lf 7453160227091591118868) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 85770966892555) (lf 114362364133444) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1368199) (lf 100064886702132) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 126450682888232) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449862223) (lf 101166076616740) (lf 7449862223) (lf 7449862223)) (node (lf 3227913) (lf 891813891356016662) (lf 3227913) (lf 3227913))) (node (node (lf 1433735) (lf 1008926172627337306) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 9150611975841031946284) (lf 7449600047) (lf 7449600047)) (node (lf 12765696389844703002650) (lf 6493974564656153624584) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211569) (lf 114361558630432) (lf 3211569) (lf 3211569))) (node (node (lf 100615985488019) (lf 981884780365135896) (lf 100615985488019) (lf 100615985488019)) (node (lf 102816351084699) (lf 8633995060882726027318) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241507) (lf 1044916486805815308) (lf 15638241507) (lf 15638241507)) (node (lf 3490145) (lf 8191237165519779430438) (lf 3490145) (lf 3490145))) (node (node (lf 14966579355) (lf 8043600157037493141532) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 1117018059967332424) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943823) (lf 7231844334202947633172) (lf 16040943823) (lf 16040943823)) (node (lf 102263909990424) (lf 8191237178713918963774) (lf 102263909990424) (lf 102263909990424))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770967253020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 8486511165991677591580) (lf 15100813457) (lf 15100813457)) (node (lf 180324806459400) (lf 9150593983432754987092) (lf 180324806459400) (lf 180324806459400)) (node (lf 811059) (lf 936845489448812564) (lf 811059) (lf 811059))) (node (node (lf 221195) (lf 1008906381418037302) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 1117015860944044072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 114362766237770) (lf 6107603027) (lf 6107603027)) (node (lf 3211543) (lf 828750302701420570) (lf 3211543) (lf 3211543))) (node (node (lf 11879587985) (lf 819740897712504856) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 112155286896692) (lf 3691421747) (lf 3691421747)) (node (lf 15101321423) (lf 7453250292487068925960) (lf 15101321423) (lf 15101321423)) (node (lf 3211583) (lf 936839992964333604) (lf 3211583) (lf 3211583))) (node (node (lf 120407194837147) (lf 136347495497752) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309471) (lf 1008908577555415098) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407143526599) (lf 828752500785184780) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309935) (lf 936859784576581674) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1089541) (lf 9060286504) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 102258474123304) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 9150621013826612281444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 206716307161204) (lf 127557308678164) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 81000834017453136398098442) (lf 1116994971498381370) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 8633895976193365557292) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531287650685304900) (lf 5534689829625983565832) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3522845) (lf 909828290133966874) (lf 3522845) (lf 3522845))) (node (node (lf 12013723795) (lf 119852807553048) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 1053958868151468084) (lf 30239992635415) (lf 30239992635415)) (node (lf 23623114784) (lf 936856483759947784) (lf 23623114784) (lf 23623114784)) (node (lf 3490121) (lf 127555698196516) (lf 3490121) (lf 3490121))) (node (node (lf 1279039888305635340) (lf 1117015860944044056) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033730115) (lf 8412724206189379584058) (lf 5033730115) (lf 5033730115)) (node (lf 1925227) (lf 7453367388276404027404) (lf 1925227) (lf 1925227)) (node (lf 3539321) (lf 936857585955946544) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 837764098019508268) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 1116992771199516712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 114359142408212) (lf 112713566560397) (lf 112713566560397)) (node (lf 3187075) (lf 936838892513165334) (lf 3187075) (lf 3187075))) (node (node (lf 647199) (lf 1026932874287022156) (lf 647199) (lf 647199)) (node (lf 11611185293) (lf 8043735273822407524396) (lf 11611185293) (lf 11611185293)) (node (lf 14161600663) (lf 828744803935240200) (lf 14161600663) (lf 14161600663)) (node (lf 3162411) (lf 7305658338692754096160) (lf 3162411) (lf 3162411))) (node (node (lf 85771907383428) (lf 102258474123288) (lf 85771907383428) (lf 85771907383428)) (node (lf 855785096552431766) (lf 8412553067204515938358) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15369789603) (lf 5903624713299868942348) (lf 15369789603) (lf 15369789603)) (node (lf 3539285) (lf 8781442903887011250214) (lf 3539285) (lf 3539285))) (node (node (lf 2080595991) (lf 8264916049926136627228) (lf 2080595991) (lf 2080595991)) (node (lf 46734412128323) (lf 1035944469373550664) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876173) (lf 6051225691885624573972) (lf 1876173) (lf 1876173)) (node (lf 112159246352395) (lf 909835988728627270) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 40133852209157) (lf 4832264203) (lf 40133852209157) (lf 40133852209157)) (node (lf 1035927981061849222) (lf 981896874993221672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040730831) (lf 101166210785318) (lf 16040730831) (lf 16040730831)) (node (lf 3178765) (lf 7453340372176197894166) (lf 3178765) (lf 3178765))) (node (node (lf 1695919) (lf 1053962168901124186) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 100060390408244) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066907) (lf 936836692550352904) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 7453367399271520305184) (lf 3391797) (lf 3391797))) (node (node (lf 13745439023113) (lf 102259413696536) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816283967642) (lf 8634031089679745056822) (lf 102816283967642) (lf 102816283967642)) (node (lf 15638241445) (lf 6493929530858903093260) (lf 15638241445) (lf 15638241445)) (node (lf 3391845) (lf 8191264187117543702566) (lf 3391845) (lf 3391845))) (node (node (lf 8191210140627843104918) (lf 9150404801462079504412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026932878448541828) (lf 9150539935839179931724) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1076488969238724782) (lf 1044923084412551188) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 116557292929048) (lf 8191264200311683235902) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 1335429) (lf 1026906486276390940) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 9150620974244193681436) (lf 2885984291) (lf 2885984291)) (node (lf 50032947060803) (lf 8412724223781565628506) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 7453340371076686266388) (lf 1859763) (lf 1859763))) (node (node (lf 1269899) (lf 1116992772475125814) (lf 1269899) (lf 1269899)) (node (lf 102816082665643) (lf 1117021358502264872) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107586579) (lf 15570960501) (lf 6107586579) (lf 6107586579)) (node (lf 3326231) (lf 6272631660065350516762) (lf 3326231) (lf 3326231))) (node (node (lf 1204243) (lf 981870486713761816) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 125351037042740) (lf 12550856883) (lf 12550856883)) (node (lf 14967070927) (lf 1044931879700398088) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935))) (node (node (lf 120409073868947) (lf 1026932871938015256) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292335) (lf 1116994970222919738) (lf 12819292335) (lf 12819292335)) (node (lf 1071984270166999238) (lf 828753600296828940) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3457393) (lf 855785096081817648) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630585349) (lf 119856096297000) (lf 4630585349) (lf 4630585349)) (node (lf 29139809902627) (lf 119852807651368) (lf 29139809902627) (lf 29139809902627)) (node (lf 8634058124478159274122) (lf 909801899774525448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712007864) (lf 7453178242589612261398) (lf 16712007864) (lf 16712007864))) (node (node (lf 112710479126669) (lf 116557561364552) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510458380) (lf 8412553061706957799468) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295916741) (lf 6124985639985762959368) (lf 14295916741) (lf 14295916741)) (node (lf 3277089) (lf 7453367395972985421850) (lf 3277089) (lf 3277089))) (node (node (lf 7748434236364146507923) (lf 128649974317080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 1053962166686400564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101206689) (lf 1044943974328483848) (lf 15101206689) (lf 15101206689)) (node (lf 3293515) (lf 7453376408669798318116) (lf 3293515) (lf 3293515))) (node (node (lf 88521223397517) (lf 1117021358502264856) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 9150611983537613340730) (lf 13356277955) (lf 13356277955)) (node (lf 13355992209000575352874) (lf 1044943974596919308) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3391869) (lf 1044946176036126768) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221798021) (lf 1008900880973791243) (lf 13221798021) (lf 13221798021)) (node (lf 30239321546787) (lf 1026922976333217832) (lf 30239321546787) (lf 30239321546787)) (node (lf 13758931085) (lf 765696607303057434) (lf 13758931085) (lf 13758931085)) (node (lf 3260675) (lf 7453232285785140805654) (lf 3260675) (lf 3260675))) (node (node (lf 1187975) (lf 1117004867103031372) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 9150539918246993887276) (lf 3288719399) (lf 3288719399)) (node (lf 2040021) (lf 8191029983444245594120) (lf 2040021) (lf 2040021)) (node (lf 3309867) (lf 7453250305681208459296) (lf 3309867) (lf 3309867))) (node (node (lf 116558702747780) (lf 119852807651352) (lf 116558702747780) (lf 116558702747780)) (node (lf 1531963) (lf 981884780365283382) (lf 1531963) (lf 1531963)) (node (lf 15772442819) (lf 6493920523659648335884) (lf 15772442819) (lf 15772442819)) (node (lf 3473755) (lf 909828290939273254) (lf 3473755) (lf 3473755))) (node (node (lf 6375596055) (lf 819740897712701468) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 1026940568519524424) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 7453178241490100633620) (lf 1957999) (lf 1957999)) (node (lf 85771235328024) (lf 114362766786634) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 79790579942186610048679940) (lf 123154631229492) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 1117004865827602472) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972615) (lf 127554489901094) (lf 14966972615) (lf 14966972615)) (node (lf 3293453) (lf 8191237156723686408214) (lf 3293453) (lf 3293453))) (node (node (lf 2214731789) (lf 1117015861950873696) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 1008906378532012084) (lf 12819226791) (lf 12819226791)) (node (lf 122060489179290) (lf 6272631650169745866760) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522869) (lf 7453376406470775062560) (lf 3522869) (lf 3522869))) (node (node (lf 1269787) (lf 1008908577555300376) (lf 1269787) (lf 1269787)) (node (lf 1432179320012783646) (lf 8634058111277509328950) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1892455) (lf 6051225687487578062860) (lf 1892455) (lf 1892455)) (node (lf 3539301) (lf 7453277332776530870314) (lf 3539301) (lf 3539301))) (node (node (lf 53328528744465) (lf 954848888547246108) (lf 53328528744465) (lf 53328528744465)) (node (lf 43435608825923) (lf 9150566957436944203852) (lf 43435608825923) (lf 43435608825923)) (node (lf 24696963120) (lf 828752501322055700) (lf 24696963120) (lf 24696963120)) (node (lf 123154362794008) (lf 1044943978355015748) (lf 123154362794008) (lf 123154362794008)))))))
set_option maxRecDepth 524288 in
private def p33192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c3565193823611cc07c51918236463e23a80f8a1a7434c05a518d82e60074045518b813243528c4c7270cd5461e158830ca30b110424651618772458286cd0d901b5460e172909ea303046c8be517f8e521cee3dd873aa2fb028417880f88877028c21d443f814610fa8bdc06f05e603e28bac1d9012e45d28bcc0e501ee0c4a8bbc339215945d60929173867243528b8c29d002206328b7c039016945b688686daa2d714fc248468d8d1a036a8b4c6db0f521a640b4516785620c4a8b2c4c309c905a6031817902d1458e07080f3062545862dc842aa27b05e489e515f8d06036a850d0a104d11b3613386cd0eca1a740b65133a2661b328aec06304fe00f403f515b86c20df2863d0c70cd545660bc810305020b7c8565157839a0e02856c06321d21d9436682670022001485650e980c619cc34e90e8a1b34364135515580c605e40b5471b8f2a1c6a356c12503ae02641b08339031a450c86e86aca177005c06d90bb0cb1454e3b286dea29f076404b914ea2a304b488c47318e3e1cc28a7c37d031a1c743b286b0a1a7434c06d42cb80ae0b2c1158252a29b1a1406d50bd86c2036c85e818ca29706ac1005149a21e08028a3c347075d4516886867aa28704940b3429786c20a5a8a0c099052d44fe09781ca8e171f04385513d80c6040c0e8820102ce437435e513b8f2a1b7289cc299226f02c489ac6df22671d9433f5131813a043416890fea25f269c4b38b37028e27a24d3c9a7028a052450649a7934e052c492512d85a20c4a895c2f304e518de31b87bf8c8e1eb43e087be8da71bec3d086d2a25318f41ae512781c203b487046678cce1d52858d0b10db51d6e3e0875aa24b437436d47af8f621eba345c68b01b51d3e3e0874ea24718ac18c832ca0a71b5c829830ca1f7088c87d909ea24308541d7511f86320caa88ec10b2131446e23b80f88cc3042433051078c56441a88cc06d03e20d240b951078632441a88bc0db21761b6288ac7b90dad02260848088a227014482e51118f521b22887c6bd221b1ea4337510380ce0a04881510b80ca05a2884c1790401435603290d4a20f0cac83d83668e131f2c38450838c560cac8418636a20b013c81d5103807601fa33cc7bb0cf1409630d8647204a1e92880c10f21ff015c06150fd8132019c11190ed21f70a6436390f98f761b6286cd0d90d9143de10a83b0a1eb019c87650f3839e06bc878c0db0166434e34187b90ced198604e804d0185195e36286cd0cae1984335872f21a51a1e34380daa1a7434c041472b8f521caa877c6cd0eca1cba876c22304d143ae1dc840ca1d301fc0018166a1cf014481a50e581620c3433c90e38f761bba870c04f0111437e051847101f1436e86d80daa1af435c06d50dd8f521a6286dc69921b31ea434350d78d1241340b350d581b61a1c32ec65d0d3205b2379c6610de5434e0038408a1a3015c1295099813a070c84c50cf8f721a5285ac06521694336032803d020605e484dc07f01b6426c33550cb8f2a1aba854d0a90d8943260eb8166a18f195c34a8168a18b1ee436250c38f761aaa393c7b90e4d430606d86870cba1cac20350bf81b642f635590bb8f761a1285cc6b9040542de083820101b6426c35c41a5813e069285ac1252167036c34390b18cba1a640b450af825a05ca34dc69b0f2a1b2a856c16700fe42ae34a90a98f7219aa348c7bb0d210976050825ca07f028c81f50a78cc21b32852c04d01111e2e3e0878aa1470bd40868312a1431b3406d86610d15097617d82aa84ab095400f825c8353027c0d4509f8446099a0d4c1350351427618680db0dda426e3dc8682a1330154061509780de0bfc1148272a12b130c0ae479f8bf61996332879ea12700840198252a123014c81647bd8f7a191a847c11306251c1e04f81a88cd319a4383507ba0f61c22846c233046a188a333c6670f69422e0fe85308cc7191c3df866321131da429750878c5a18d2842c1850369420e3d686f78f821bda83ec6470a6641f43df5081845e00d2380c7cb0e0141fe297874f20fb1f043b4507b8f961bd2820c32d0df3191c82086f8a0f3198c3df8646a0ef1acc3a8c7b10ea11a9633386a48e9b1d343acc7cb0eb141d61b98375064a0aa2837d06f0c4541ce35990718f621be2837c02f0062158a836c23905fa0aa2835c211017e071a834c2fb054d419e17c82a8a0cb18d4831c52f09271ebc3d8876a891312240728492a0c3007401883f4a0bf1364269813ea0bb01ac047505b8262055a819c3c7206541660518479078e10fa82bc12d02ad41560ab802f04b1414e3dc86ec8e2b1ee438a505181ca03d410c408b8222022a827c72d209b1e5434d504b882241262c68622a08f03ac0788034a08b189c2b690438c8e1de4820c7b10f8508be116822f0c4540fe23d843ea07b120c07c503b822240d281cc53d206f11d4248408d80d6044c046503580d60232819c0a308f210da815c0a3078240aa818c473205f01c41df8410a05b01ac08a808aa057113c2388436a053190c211902789da191c3ac90258f961ef2811c5c520430bf4155501f84620a9a80ec643084616fa80dc6250c6e15a480cc7ad0eef1f043bb50178c8e1b9c3d087c4a02b190c21184f2a02704f40d1463b8c4a18ea31cc6250c5e18e2253c4a5094e00d2808c23105f209ea31ac6250c69) (ReplayFast.packedGroup 6 0xb848d881ab0dae036c34187b90d72081429684911d891b5e23584d11d8119be0e9810504460264170809d02f6440c335866f0f721ea436b86bd0532080415882b303563a948808ec48d570264170806d1a1e3aa476c810503b20d848ee8e0b025a05cc07091b50f761aac36c829d21a200448ca51dd82f606b48ebd17104014756047865d23ae47528edc1052205475e11181e505c201b40b9802f003a00c408f812d0dde377c8eb91d983c2133c76351d799ca00ec14081050446042c04c82e1013a01b48eb829905620acc06390ff1d49475e111806701321b6c36c87a90f76196c33786c90d0a005c04190ed01b610042bf846308223b02377c10b013a46cc0d586eea3ab023c32e8d0f1d5207940368173023e00741b081d9020a018c085809905c2474c0d5818d0d561eec34280db08c645ac7ba51d382160274377c0c50bb6030a047c65d00da023c7588f511efe025c0ec836105d6088c14e86df0eca1ac40448da9226e463477281af2366048c3778e14a31b01b40f28172a26f025c08f812d031a06c470a408f8cba0b848c6808f1d5e025c89b8edf020e02246d281af224f417401b80511e3e09f415c90e48ddf449c0b9408f85c201b404c8223226e02248de8d871d360ad414c86d90f761bbc8dd827d1d4a014404751d182020ad40d791caa39f047c09691b3239b47340d781ad1ad147366c981b11be546f617091bca39702641b0829d0dbe1d9433f91b3000602c28ddc2e1020e0c328dbc2b50566366a8d9c09903b20d848db818ca31b0b847a68ea9013207641b091371db2041c0448da1056a06bc14d86df0eca19fc35891b2a2e3026435f86bb0f2a1eec36e86ab22e10226026806d0111438e87186d8a26f01b40f2918ca18f44dc14d465d8cba431c7b48fad1d7a3e3416f8097044646ec77981070d5e36d415a81af05321b7c3b2867f0162470601b905ca377466c6da91bb237f465c79c51bb85be025c11182b505321b7c3b2867f0202010c05881b12373441470f408b809a022a863d0c71d623d447bf8e692287025c0ec8361024a019c1758223067246fa863c2e10d5e431c8a18eaf1cca076409283390d9a45a68898f1e8d9b019c10e827d0d99450e17080990446450c71f8d7b03b20d8408082b5053a1b6436f87bb0eca1bbc33f86b122d2391c0d791b38162000c0c65169856a04048cb8e5504fa0c328a1c22301320b840ee83392286361c15a829923661b628a1c33903ba088c04c806705c20d848e050c785c201ac7a68ea91cbe368404c81d906c2049415a829b0dbe1d94358818d035e06c476c8e0b02224382858c1d900ce0ce48a1509980ca42c2357c04d021240d232ec65d0d5e3da47d68ebd1f1a34bc73b82df0502025c1118105218e05e40bb8ef31c3e042c84c50c783ae0414111809705020b7c03391b9218e387c02a81d70446025c14082df00ce06ac0e18ef30d2a45a48dd4695824a075c33587b90d2a05a28ddc10523760a6436c87bb0d0a1aec06d820308c614b42488ff4a377041403f803f1fda027415880c708b63fd2863c12503ae041403390c7220546e68dc90fd053215fc36d86d90f521eec337868500fe021c06d803f080646ea8dcc09d05620acc79c8057018645a60878ff4a2b700cc87fc5d704b5426684c82b120a7414c14c50fb812e46e2357c65d22b63d447a68d0f1d52397c04c836103b20494357818d21f63b640d68e0b22d2015404c82e1053a0a6c10d821f0562094c78a50fb83560b8408590fb21a3026404e829d0536087c15890ff1e291abe1b0809905c21abc3ca86dd053a0a6c10d821f0562434478a51c9824a0764031836105c2471e0b691c58d3a470e38e8382a2b71974175915b067238fc73291bd812e07641b08223053a1b643dd91b58e2e0dfa8d8c05502ad456e175806722b633947588eaf1c7e04141408099044607748ac909f215a3a6c36481770f52377c36d911d05620a628adc2eb012e07648da836104460a7436c87bb0e2e456a34cc1e90a76086232ed1bd0cba1a647a88f4d1d523684170809906c2076415a829b21f71b643dd871705c20dfa34cc339236238fa32ed1bd21f646f404b81d90d323d447a68d0f1cbe3684170836100c6049415a865d05351a660ec809700ce0bac34c8f7f1cd20d8411191c1824a46fe14e865d8cba1b6a34cc2eb00ce076404b91b506c2088c14e86db0f521a64364909f0502336c092816ca36b399409282eb00ce07648da51bd9ed23eb475e8f8d1a5e39dc6da806705be025c1118281020a075c0928039056a0a6487e86db0db21b7c2bf87a90f761d9432d866f0d0a19fc00b808301b602d41e983ff23773fb47f890311fe943ee7548ce51d62361c757806705d60a0404a82b521f546e60c991b7a2760a728dac3810cba1c628d9c7bb0e2e0e0289dd13b0d5d46c604b82eb067239a466d8e651af60a04082836104460ad4829829ca35f0464246471d8eca1c728d6c2eb00ce07648ad909f0d921ea438c51ab9f4a0a0469251a99ebe469e19c8e708e831c7c3a0408d80a202328d2c7b90d51468e04a81010572010c05851a1824205d40b3519f813e07bc8c8519d83ca03e2344c0db0d121e543b18508a22f445c14e502181424082275c4eb204911fe23f85a6a337013481d51998d12036a8cbc051207546560d5818c8d5b)) (q (ReplayFast.packedGroup 6 0x13c632184f089db190c276456b8c4e15aa0c6c0970319099e0338266816b025405a40b9812a02e214cc0990531063e04b818e8327025c0c9440980d21022058c0950161109e04d8426880f01a4203440d80d21032205c0690815064604b819084db019c136426980ce09a2135c06704d505b6032816c82d701940b5416780ca059a212c09b084910a604d84288167025405940b7812a02da197c62b065d0cb6315832c866318ac19844bd8c5212f225dc629097512e631484b8865718ac195429d81320a72215c09b08550d96322836489e7190c27944ef8c8613ba1b5c64506d50da6322836886cf19141b344b78c5212da14dc099053515b6313856c8acf189c2b345698c4e15a23c2c06d21c11de63d887848e0b1ec438246a38f621a8a3b8c7b10ef11b8e3e086e28cb71ea432d46c38f521b0a349c7a90d251ce63dc915e8cab1ee432a47218f721ce2389c7210e251bfe39086fe8dd71c8437546d58e421b5235bc7210d6d1a9e39086a68edf1dc43b747618ee21d823aac7710ea91d263b887488e6f1dc439b46b58ee21ad23c4c7a10f1d1e1e3d087868e8f1e843a347358f421cd23bdc7a10ef5197e3e5865e8f031f2c3c447678f961e0238fc71f0ecd1c9638f87248ecb1d943cb47638f2a1d8a35fc7950d7d19663dd86588e471eec39146c18f761b02323c7c90c8d1f0e3e386468f4f1f1432347a58f86191a30dc7a70c35197e3d2861a802f197c00b465b8cb6005a32cc659002d195632a8016a18f040c03190c6a13f0d840ec82e706f941b603181cf020a05ec140803b035a431a834c0672305419e09280652191416e02d8156a073073c8de502580de44aa811c62b223d407e050906ca02702848335011814241a236fc05b20b51b6608c9038886f028c21b40cb813a032a063c09d018d09ce03782728873028c21c443d814610f213dc06f04f509de037827684eb01bc13a427980de09e2157c0a1055d0a9e05082a68553028415442ab81420aaa362c0a1203d0ab605082ac8d0b0284811441180e210420b9c06d02e502460358090818b027406240c3813a030a064c09d0191197604f90128347027c0d141a1813e06820d3c09f034d101608a90e681b701bc808408f8606446a044c65d011e3da47d68ebd1f1a0b7c04b8223080a3bcc08380891b6a0ad40d782990dbe1d9433f80b1006e00e482e8d2e81133eb42028ef31d7a073c7c68097192a324c0448d2f040a387c096810700da05cc0f98ff701b60ac415991e91e71036e11182df00ce0a6436c87bb0d0a036c354c46b1b8108161408107039e088c04b82df00ce048c0bd81ad0076440c33587b90caa1aa43628017040a46f26e0c4d11fe110167c682231d7a025c7d682df215e387c2028db502020ad402081b1227110168578e1f1d7a022c6978fad1f1a1014341c1db099e3fda202c03b050204140918223012e0b7c03384d1099e3fc48f08ff6840b063c876909f0a9a12741b186312049022e036808a811f19740478205080a3ac468d8f511efe36a404b81d905d60d8411180fd053a1b7c3b286b1226e463477281af237a472c70a82b1056e47a4795440585c210143418ea919ca361c7578e9b0502025415a82230532438c8dd468385c2025c0ec86831b82345c6d28edf020a0a0401c81af2202439470982b105723c7c8f4c05b025a01b40b980e709a2132c0ae822f0986096c01a8555079d431e8a4807e9b83019c0ec809705c201b41b08223239e0a740b986d90dbe038407a81f30f761d94342867f23a2041406d91e9218e37028f4c105012e370415a81af22de11042468f049b83370423584d11b75478e033807f006e055a8e8c2e119ea474465850c7856a472a341c09705c23d346878ed91b420d8408281af00720ad48634405880a3abc7a68d170502041403381d9012e42bc70981e505c201b40b9802f003a04e409b91e3043a3c7c26884cf1f22188c7cc846b1f36036c2b9868304ae1ee415891e78dda0c328f2c2b104a5478e140810500ce076404b803b02460b8426884cf1f223e648f0c46b01b6428434186850f721eec33586590106100400b440585c202642028ea919ca361c111810505021b2615a9052880b42bc0f282e100da07641b091d502e60b8404c836104460a7436c87bb0d0a1b6c3d486c90cb6019c0ec8031023e46cc8ef81050502036c87684630afe47840d8803b002e10142088dbaa3c315fc2318d690072005c20284111c4d477e66481b11961475604c8da11c160ad409181b1053644ec0c650af83ca1b9e03690ae840b023c32e82051d62346c7a88f7f012e07641b0806305d6088c14e86d90dbe1eec3b286850d621b9c772810301b646f470a812d00da05cc0f98fbd08d613447da51bd812e048c0d6818c8dcf01b40f28173003a047c3774205811e19741028eaf1e9a345c04b81d900ce0a043738edf220246f4709455f8abe00d28dec12d00aa0b84036817301c21b5c01f91b5a12a3e3a8cac45b09194406082817b035a452488146e79e9a07940368173025a384c01d801d02160a0403381d9012e0b8436bc105013a13442678f911f3211ac06d909d0d060ac43dc80c70cd6020c2098f9708b63e3a355c6fb0cdf1e843734205811e19748ea806d0d56019c8de8ce51d3619bc6ef812d02e607cc76380f501c204b40e981050132) (ReplayFast.packedGroup 6 0x1fc8b7ce0b02f2454472f5159a2b23d7a378c2dd01320c3482986f1000a443403f5161839e06b401d90c6a2b331ec705915122b2397a8afd0cf02d145660bc8055020e4564158869500fe00fc7b58f7522b7043c22d80c6a1ff01540ab80cb005e43fa8acc10702f202648ac807f000a414a8acc2dd020e453e33986f3061931f610f803d053245b403f4c7b80c6041c0e78c7d18f60b7404c81ad02f6048c01d807f0cd619b433891a50e721a4435f818f029e080c24b90278a0e409a89cd0fd1db21abc6d081af05ba3b640838da1056a44de89391131e2944ae49f85d51251449e021821f223f02c489a8298a133426414c510381320acc10f9052a1fb02241d28f5ea1e7437488543c588d61ce21e1c3c50786188a876c05705ae117c06350e980fe42ac833506d8a32192a38bc07f053719ac0a8d0cf2215022604483330536054438b4fada1da0a72366c04f20691a0e0d890d082a31a0c14d808902a21b347d6505b8ede14ba7d6cda51dbe3abc0d78dc11e3e0ccc7d68d170f5241b47328e13025a016c0e381569f5b369476f8eaf035e040404b82df224d370616f827d1907040402182b921b11b360a8829b05be1a0c044833304461b3436e871b1906370475e4c8385360224199822305be1a0c36686db2222099c140827d0dba1c6c0a88c8323a234ba641d09f22263ce2366c2991f5a0ad46c341518536416c0a8827d05023c7c8cb8d1682a3022414d905b1d5e1a0c6d286cd1f1a0ccc87481511a2d1e8608c848a82a300e408081d9012e320c64282df00ce054436390a70cf21a2c23187a11e3e447c0598441235e3e5a3d0c0390202429c33980830d8e1b0433c821d057209443d083dd044f1114112c7490f85054601c810103b2025c16f80670666099c135821b0022089c112821d1e3e447c0a88e1300b643cc8a6867921fa02c2879c0392205054601c8101012e320c64282df00ce43cc8a686870cf21a44861910d016606340c780830f4a41c43a8902302a2125c880c3db096d43ce01c810119063214880866b0cda4694348818d031e1e943de90712046054424b865f0b0e43ca880d1010105447e0d581b11fe2384a874d0e9232e3c7a874c10105be087415c8267218a479a366cf8d03b20ccc73281250d9a345c140833302020b7c0ec81250d9a345c85681771c26447c10e8f1f00b6086c8f2810106660c3487486f0a23f099c875c6cb209a05b2366c2df232e1b3478f505b85360b7c34180890666088c82d8d87056a0a6436d911104ce09f41408ea5232e339282dc22305be3eb436d86dd22221c6c133827d0502427c8df8d2e9fe304b482d4fad853a0a641b082b51b691a0e14d808906661a0c38bcfad1d623dfc173836104461c5a36bc17920cd1a0e357829b01121a0c7578f8d1a2e025c0ec86d71dbe41b470983330f52399402a8f8d020a0a0416f809d00ce3e1c2678f991fe2099c10d821d1e3e43ac7c8846b213a43f6158878e9fe31b2c38d83808daf0b7c14081051fe2042c7c681d9012e019c19990e31c26048c01d90fd043a3c7c02b86d6a20f18f42d95103820a440404186730de647941865101880643ca87ed0e31c2600ec082828105be019c13386c7214e19cc34580830cb20ffc879c4d11f21438e02a81c323a53fc67c681d90666399485681771c26070c8d8832306b11a0e14d82df0d5e019c04483330132088c34190e31a5e324c64a8ebd1de60a0408287a9039e08148348e771c3e1b1c85390f90d160a641598f3900aa02742678ff708d63fc47e290eb825a01b41a2815d0982188c11783c90069438e11182df0666438c1408ce506c21c5e84f829d21f21c5a871c22305be0ccc83486c70d9643e438d829d06c2370674d81d307011a0e111809905be019c19990e31a5e3af4140810520d21b1c853911121f219cc14c82b1223a387c091803b23b6196404181771cee370434186869b830ffc6e050e384460b7c19990e304fa0a046838ce500ae474c0e186ef02463322871d0e30446026416f806720d21b1c88890f9053a0d84672810521d6476434350eb8216118c8b58ec4a1c7088c16f90e30502339466d836103b2049414e86db21d343740b650e384460b7c83486c7214e43e414e829906c20ac46728e3f223a04140ee90e902ee377a868c12320a90a6e04483331d523da47a68f5106c20b9c8688da1056a0a6c36e871b213d4386092816ca1a33aa47b481d91e9a0b9c1b08f5101120ccc04e86af1a1e04148e48e5f00da434476c837d21c61c5c70590f900aa04b414e829b0436004410f82b1006a453c78a81ab21c2032a868cea903b20d8486890eb0386382a875cea906c2076487590d182160b9c86890ed8dba1c6c1be50eb9d52048c17383610356453a872c1e1238d438e0e791dca0a70b7482950e18042456a86cc09521c9434e04a90d2a143019c85050cd80ce4362864c0ff21e5412e038904a8caf01a432b50a583a2433282ac2e723650a5e04c82968f97026c8b047c988de14323e3c2eb22e91f1623390ea8f83016c82a47bb83a246823dcc11321491ec6038919282d307440b447a983a245623d0c09522dd1e5e17290fc8f2b1914883478f80b6094a041c063010501fe031807e810b018c042408180c60202043c063010d16fe32085be8b8319042e045bd8c8216f22ddc6410b75))) (q (q (ReplayFast.packedGroup 6 0x476c335866d0ce2469439c86910d7e40e40c7814d029e080c18c8365092e141c388876109d9042635791cb0d2a043c084827d0502341c02b91c682131a5408791cb04460b74357808906f64794083810918c6319467287951bbe01548a88e3f02f21ea40e8833719360ac4063845b1d7e00fc03f866b222a31ac14e41098d2a043c8f291cb01120424638805522a238c40bc8e8d0c7a327415883c5018d327664e87969c63454402a81cf021e478464d4e27807e431a64dc107021e088c03382dd01320a6436d90f9221a43748a6807f08c6000c01f848d08b605a473d4c71839e041c087822305ba026404e8c7102f605e46e7806d03e2133c2688e311c4e11ac8508585011e38d2638c1f9021e31c402b8c9b1e8a0ac48d54f458f2e18f464ec57f0b651a568e586af193a1a547624c6b86ce1bc638487bc8d2b1bc40858c6b2396022434a8108992f457c3354695992e45447198695192d32662e882548d2b454464c82b118e6015407d8f451d1243fc05f869500fe00fc800857b04b63de601983f698d731ac74d4c9984460b7414c86db1ef23a2264bcc971932081471746f1a3961abc3788c9d85023502378c6f11d891e5611182dd02f600ec8ed8c730cd619b475290c5222a1a4402b826721ea0a6414e863105621e5418e80c306ce06ac386814d0e0a048419f46f1a3ca472c04481090de2007402a8057223231c40bd81791b9d1bc664e91510de238ce0bc8e888de324fc71981070de1327664e817b1c5d327611182dd127e327414c8e338562475264ec6db221a476c7174c7198e631c40d68e009937327464d82051c6547960448c6b23a30e9474d51cb80123aa28c6c7392171179e29c849082130424044800922b246348e58055020e073c111806705ba02646a085e70d16454c8f082988bcf35048a88cdb024a01548e88d070bce478615891bc8bcf118c3cb857f0bce351c18185f705ae47562e980c6a3a3118c111806705ba02641598797053215fc36d85e71a8e19246a1846b1a7640c469a841100960ecc32d51cb80aa40d28e4c1cf0db61b7487c90dd21961afc8a6818f0406141c6a186491a8e11b48858d3b09b2336a8c6d18d021304240878d40a31b07e411182dd231a472414c82b10566472a8e4c09d020e073c03382dd013243e48a9914d0d5e33240ba8cdb00da07c426791c91a8611bc6a3518d84460b748c6829905660ac40fc91cb8d5e341c02b91ab838a030a8c6c107039e1b7435f86af199206b4100515980120224635827d050245648c68cf522263b3a8c6c223231a44141d291aaa31b0b741d28daf1c360ad408081b10082447a8acc28122b20e948cd91aaa2df00941294f098562031a635c009044602648c6810518d63c248e88d92a25346643b1850a9e130024111918d01121b2463591d48d93041416e80990d9131ae8c681050012088c16e8099011245bc63591cb1be63bb48a88e4703ae04948f091291e1131ee8538c7aa3c30ccc8759068a3bb175c12a51cb80ce048c01d81771c8e13442678eff1e0e076c8f04c6ba2de46340448c6b23963bb28e9c3b51dfd472e8a88e47024a075c6398ecf00ae04148e591d3017e0a6c03f803f1dee3c242bc84c307f9474e08290ff05621bc28e5c05705ae31b663680c6a277063489d829c98db174c49f4c6ba2de46346398ecf00ae31b463580090446019c16e80991be6048c8ed803b0cd619b486291150caa1a4413390f505320a742a6863105620d8c8e981ab0186043c782516fa31a04140048223013202248e583a522de04141118e1b02ee39c48818f3300ae042c04c90530562031c2eb84cb23b308bc12d51d3829a47640a751cb874a472c02b8c730446019c16e80991912322c87191d31c3606ac8ee51cb874a3ccc639c10505ba0acc63e4c718446019c16e809923960acc7008c7118e6477609191db007619ac33690c5222a1954348826721ea0a742a6814d029e18c41b191d9a046126432f86f4a397041411182dd18fa0a6470086db221a476a8c6c0090446026404491cb231a364c15a810120a546368c6810123ab0e946d7518d844602648c68cb123a30ad4829518d8222439c111918ca397456404486af074a34928e4c30301f2118c241868b03b6350a8e3c2d7237b117406351b383e21b9a8c9c1d7024a442a8c6c0992206414c15a8d9aa2df44741589052a2b31abc67a5137a09a442a87ed0430ad531ee235868a878b11747444009811243f476c8c7b226e343c7af800902f645ba004d1371a1e3d7c08383c51b42002415a81af007245440588e5f0cf63de60929158878b44dc6878f790506041c16e83c4a2eb15e41fc43c59ebe3c548ba83c51c16454472f81250c7a0d74199913c878b3c548ba803b02463d7c03181cf0132464c72f84cf0c7a13447bb918d078a3dc28d8c03b039e46868a48080a32700ec0918f5f039e18f48af918d8d1e1ae40a782030966460e29684e4a2eb015c0d581ad0dbe382a8acd0dd02d11b7e3e086df02ae15cc099c1330c4544de16e81070d5e368415a81af226d002616e81071b420ad40d79127039e026470591d502460104058867b0cee19f434991a5222a1afc0a7814d031e0a6410184972046002437a873922731d6428384ec98f743f476c8107011244e468791591b420ad40d78039016219ec7af910d18f6) (ReplayFast.packedGroup 6 0xe0e17282231a86351c697836103b21a0c356829d1992336c36e90af0e360ccc1c14d4785ca1c0c6a391be9b870bdc1894d4784461a0c04691051c01350e05282e5044606c46258d2f23be34d61b0829d1b861b72625d1b905ca088c1b0829d0dba1c6c1d48d351c351e561ff82e5044602640338009189639a471387951a5e32c467a83610d5a02748b8829d19b6080c36e90f900da432c8a6819108c6141c6a181f309b203e469d82f708da351a3cac3ff04461e5471a4e6998960ffc1728223001239a4697836120aa0a7409186dd1b863322734cc4b07fe088c8cd8e359b6a415435681231af61e146b44d1b9f8a088c82a81231c35312e00483ff1896346c6588c6b85aa31aa68dc2e504461abc68d8db49c630d841bf4c4b98960ffc17282230132019c7188d2f19620d840ec809d053a1b6c87c90dd229a42c42318cdb00da4672718c3ff05ca088c04c806700d6466c6da836103b20a7436d90f921ba453485884631af6079407c83750fdd36a60ec81d71ced312e0d583ff0012312c6d44e2783b2073c7794da985ca088c1878c6b1b6a32c468dd1cd06c21e1414e8d7b0db6327686e90b098d706ac33080c319ea01540d68cc89897002418783a91b5e198469243ff8012346c1ff468f823612321ffcc6b1a1e32746d080fd1e9a3aa47b482e706c2312c34783ff1db131ce07b848a8d1f31ac6878f4d1ed20b9c64e8da101fa312c3818f1500723aa4639866b010219dc05980b105621a3c7058f75088207640318097001236a423191991b871c6c69a4da9822e1232347cc730d1e048c341814f04360f6c129805f1ed5312e7548c9d1b4200240d78c4b1db134d61d4909f066642bc8d44c9d8012327468dc3a31ebd32767548f4d19363b647b482e7193a31ac687810306c20ffa683c3a71ed13276004810d03563aa464d8ed9035a382c02a82d50185326e62580089917018c813873898f731cc335807f0006001482a4c7386c20b9c8d2911518e2004414e4c7186c207640c64c6b9d5200243ca8c4b1db23d7c6d080ff035e3d3463583a31ed131ae1738703011a3c52625c3a91ebd1e5605b80088dbf0bd40fa9190811307d404443ff839e475a1e2c3b5080d02de03587b8801302dc0048fa4811f07c4036808e8537080c05986790d75002605b80091f0d081601c81af218d04261a6862281130c0c81e4009816e3adc004822305be022415a80b722b206bc36f8151006e41746924089816e3adc05b8daf22b2073c083809900120b7c03380b701121abc6928281021205ec0bc8e1b1ce207c40968173099e0ccc2688fe120d231ec7eb4109839e0424102828118e63ccc02a8fdf05ae030c06381ab08b6389c7e64205821e3f7a084cc891916081470d40b78112042405b8f511d623dfc6d482e5074a3b940d780ff0e063cac3ca8d1b053638548a8805b1cd204941e28fbe85370b9411181af00720a6c07f81cf012e019c0918fbf0d2a433c32a873902d239a423183b3053646c488c83ff027204dc8258fb48f2b36a47a882e51d623b940d780ff0e06444c7954703856e449a19bc2570ae6188a0a8c03901fa447a05bc1090112002416f8151020e02dc7578d8704460ad414c86db221a0cdc6ef91511c7e1c0c6728281007205e403f470385be3abc6c38223066e1c446ef4337820e06cc0208336816f02dc3818da50f2a05ec0bc8e1322a239923cac039035e0a040e790c68e2f0c641b2470385be088c38180390dbd1c0e0838281189a312c1028d6922a235ec0928703007e36dc0bc8c731b36370c2bc8255056244aa381c179192e01fa05bc0b71a2e1c0c38b8c6b1cc91c5e0ba87111c251c0e05b8d170e0609f48b44703816e3694895893f05620ae464c8f1e816f1c0c3ca8037016e417438b40b78f2a00dc111810705be05d48e08cb119920ad40d78045053234d48a984c30cfe057405b803108820fd23cac22305be1b7c65887951af631ae88c8c63803a41723cac2df04461b7c0ba8d690e23013c82e470384460b7c381827d18c61c448e087168e23019c16f822304fa318c00181cf0e221e5415a909898c71b7c6588795a226366a38bccb119b601048a88cc88e23049404b810719620ad40d791c905311c0e1118097020e1c0c16c91b712511c0e49f90530562326236fc107035e0cde15a911e82a302248e8808922b20e9476f40099d5200247a641098112027435781091ea23ac47bf8d1b00ce0b9404b83a51dca073c081829b1f76043c19b827f1f7e0544734806d03e2454470a81ad0d2a1ce423180f906063f04237846d1f7a13647da4151839e049414d8f2b00ae040c1e28e15035a054434ac6b904010f1631e835d0dbe0ccc0d5913c866f043c14d8103039e025c172822300ce02741bd833700fe19ac33691a5218a445439c869120d243d414e8463063a18c41e28e69067e01b40f891510e0603e470a875b0606048c0d6814f1f8219540c7849908de13b21e2c1250e2d0cde08782e50446019c01b803f1f5e116c06382b105321e5c36d90f90afe44348a69031010e100c7da429b82f605e470a91511cd1005e885904d002d0426357808902123d347578d17020a0cdc70991511cca075c09290e31dbe0a6c78f8f9b05ae15dc12a429b82f20a6c8ae4337820a3abc04b82df00ce0dec091803b074a3b7c0e781ad02f6)) (q (ReplayFast.packedGroup 6 0x1a4e34983a3074e312e6d780ff1dd91a4e61f80fb009a40d2045c0870012022c63586931d6232c407f8cf48d27312c1ff808701a6034400480b7044634bc1b0829d0dba1c6c36d872b20aa004c3498c7d213e098c20684d11a7531f61ba892e98d7022c00483a9220a3492625c08b02820ffc04380fb0012312c6a38c6b1d6232c2635c00907fe021c0458141189603ec6354c4b98960ea4692408b87fe088c04380d10012022c3308c7d016e325664a812320aa36d407f8ef2992b37cc07f8d6898fb0ffc004808701a2022c63e8d1a99133f14111866898fb0ea400446619a5e4344664408b8116473405b8150811706ac6a183a90cc236bc0458d248cc3088c3308693844634bc66d83612162449414e46619b5e198415882990db63f1464e8e7082a333240d68cf4810f0024043815107463e1a347c4c307f1054604381511f0d0816888826682a3021c7578f8d03b20ffc1758151012e019c004820504fe3c7c24c8da50d2631f434790b11cca3fc4636c3a9038d1a3e01c8697209a19e48cc80b308c611043478f968d273abc0ec8eaf1e3e12646d28e1303620ea476f82010362048c01c86bd0d7644343498679218602040a6814f0166063481183db088a1d2437e4499821a1262102ceaf1f1a076417591771cca31b46d2803900fe19ac33690c50cf231f405882b11912384c10283331926099c78f821b0f1d081685782051dbd31f60d783a91dbd31b67c682eb1d5e07648bb8e6518da31f2649c21d22ba42a41334c898752458476f4c7d821a0ea476f90c7007a00fc78f90ed1f1d31b60d583a91dbe06b4709805520ad054600480871a2e04ae0898090810f0ffc004812b010e3a340a881cf02c30e8c1d38eec82a30b941118161074636bc0a8811b1fbd054617a83a71dda06bc8b3815082c30e9c0b086710d7e31b413f83a31e663bb48a5913098db0b940b0866b0446445414c82b1053a191433886bf07463bb463e8e1b191231b263ec10d00aa452c0614161821a0bd48ae83a3225a3cca043c00902c23af464980868f2b0bdc32640878256058400483ff18fa3af40c8808702363b12043ce9b010e09fc7528d8700720b9404c80671b361e540d58c948f2b016c17282231fe238fc19c879505320ac46dbc78f1b5300bc0ab4d9b9d36361c01c82e50132019c6ef81b3192b080435d86b90cf21ce405984630882123476240879b0e00e41728223010e45dc14c8e3f056e3a9475b83a91d36431c0d581b31fe2377a63ecebd18fa324e0e98c8b83223a6a63ec10d03223a6c63e827f09323a9263ecc7d229204348ae807f1d4a00fc8768ebe98fb043417281ab22623a9463e82b1019211747624c7b8a32193a0b0c3ff0012058408b811b07ae3fd261ed14501650f5e71383d68a9b473461e8d7b035e391a0b0c00902c2076471383a91f89058609583ff02c209fc172809900ce00242a68c7b1f8a36d401c83a91de606bc10086bb0d7219e439c80b308c611042468ff498f70f5c1ff4c3d83563fc46cd81af1d9d19a672a8dae8c37366c3418e008a9b0f5c79c849985a2015c8ee80c687af0b941b1c223067f0d8414e86dd0e3638c20c3c3a91e65058609583ff05ca088c04c8067001236a40b08c3d03b2389c19f8db5007201fc335866d218a445433c869120d20a7414c83330302061c15b90af0166195479c8e1f08820ecc0a784b307ae3fb402f83fb0af23fe219fc1d9192a324c71382e5044602640338f2b223a387c091803b00fe19ac33690c5222a1954348906921ea0a742a6863106c606040a784990c3619a419f408785ca026403386db21f24434888914d00fe021c87a8463007e00e4201857f1b6e40bc6dd4c3d80120ffc0958c3d1b5131b617282230132019c091803b035a01fc3358671234a195435f818f040612746454c3d98da30f463d8db5040a3bca63dc2e504460d8463d91cf053a06ac8e686db221a478a61ec2e51e763bcc8b08c3d1c3d3cee17282230132019c1b08c7b053a06ac36d90f922624434888914d22ba01fc04390f508c600fc201857f1e7640bc79f4c6d875231b47e28223235a0ccc6d790af1cab1a0c70d4c6d87523954168805718d939567e282e504460d8414e8f330db644348ae4da99b520b941118f451cee0d8463d91ad053a06ac8d386db07524434723915d040a39548988d7a9e8b0b9485683391f8a0ea477991611c3e08146da8c3d987a3cae15882d118fa3ce261ec0550186031c0d590c7007e117c7f6412b87fe00240958c3d1d193b962f7864a9d63044c3664e8d87463ada61ecc3d187f0e8c6924c3d987e30f273dd1191cd3007481a4c3f874e0b941d18c3f0e0602347994e35a19e42e261fc1af1dd930f605b83a31b5d1ab68b3829887070ac414c412b801204ac089811b1a8104ae1ff82e5001204ac75e8ce503223a6c05b8d87070638fc35681b30f0a377a1c1c339016e361c0c88e9b03a60e0c1728223056e0a643cac6db21ba05aa356c70307070234752419187523ada095c3ff05ca088c04c806700121e541c18e271a8e1ab461e8c3f1a5e33d41b0905522e20a7409582030dba43e4865914d0f7a44e40c846ad85ca1c0c356808d1e711ab6172870304461a0c3568e350f0a02347004e35811a39526a3c0a505ca088c0d791cd19ea3bcc1b0829d0db6437485887851c8d) (q (ReplayFast.packedGroup 6 0x19042e086030f4d1e463a586eb012a026436d89090baa1ee443146db8136026436d4703813602543c887890e921c0c2e985d71212240432086270f4d1ee6160824510851cbe3d7878c8e07112446d46db8a8e1702361c0670e5e1cac8538687001a09a2356c09b08d21ce2354c01d04a51a4e83580f9013a071a341c059018919fe02d82588cd319e4394466188124624041465d83d204648c7456180ca1f14827816c8a9b010403280ff0a3e1eec86786768a3f06cc058437d85c20df224cc2e123861a2a1ebc101088601148694383807e104c204918901010d8e17b84770bed0cfe28f81f7895213ea0c8c1eb026a06820c3c4f70cb902de17a8312811b044c0299034810f077419c816680eb12a428784fa809b06840d2813d09f500260048087009a3d340958d17030e3b7c0bd81791f0e384c732807504fe3c7c7f88499038d01d62678f9922a23e3417581031d5e073c04b806700ea369401c81af1f2e046c2688f9108d6432439c84410cee02c4158808b862603dc2464075825a133c7cc91511f1a0bac0818eaf039e025c03384d11f2211ac39c866b00ea020c01e84991e3d01d602a84132369013604380090116023407d804d00f2040c03a80fd016e3c146c98eed05ca088c033819100aa31aa0c8ce9b0cc237cc0c883a31de50646091809906c2415414e81ab028a1b6c89886c30cb63b3c12782b10186016426891d31ded02de1d48eb707520d8c30d8dae809b02340048683009a339474d806b01fe1ee46c3404d8d0602340458009009a02dc692808d01f61b3205bc0cf05ca088c75880b719b6454419f8d2e816f3ac48a1854c809b088c05b819101f640d40268c4a832301ac3dc91cd07463252046c08b05ca088c0338099010e0024046819103ee3a6c0bd81791d6e377c71f9151099e3af476381d31d8a0e0c07984d11d8211ac63e4383899e3b1c172822300ce02642688ec108d61a2c8539153070604b40b98333099641a413f8c3f1d4907de0c8808d01160b9411180670132021c00486930cd2046c0fb82f507ae1c0c8a88fe11dda13440ea8fd708d61ab21ebc4cf0e0507de0048087011602340c886690d260b9411180670132389c2b0867f01e607dc1eb8ff70d5231f6345915305320ac4377c11b062519fe71382e50446019c04c867f025a05cc19986ef019a1a2c8539153099641a414c827f05623ce461fc22f0f1d1bbe61f86a91fed19fe713811b05ca088c03386ef06c2033414e846322a619fc63e81791d1611bc2358e8f1d060bdc3d8809d091a35ec2208039035e02ca63ec36105ca019c7238c7d1e0d15860c880870116326c046455f8ac2157a64dc4cf1c4e0b94111833f0ddd19a633486930e0645447ef4703993a05e41d18e708cd31a4c71387030cd207cc64d8ff48d5b1a2c8a986ac9937088c03380cd09a2322e806846b200d19a671386ef1c6619a2644c5970c4519a611182e506c20a7436d90dd0cd2391a381ce270e0604b40b983331fea30fe172822306c23eb2381ce331e091bbe77981791ced1a4e17282230dde0e8c34946ef9c3605ec77646939c4e0cfc70f817b1de519863308e4702f6373a330c17702f237ca0c8c00903220024045836305ca088c1d386608cd3049419c816c8cc30ea469a8fc48c370b5488e4363874e0ea41118fc50cd20ea47e2822305ca0d8414e86dd0e3607641be8333234e386c0f2817302460074377408d81160024341808d19ea3494672854d05ca073c1b1454d874634ba0a8c339213d02de0a88c3f0cc10236004808b1d620b942a6808d1d36377c75280b71b0e06cc381454d811a0b94111854d0d5e4734349454d811a01ac3dc91cd0a9a0e8c30d4c7d824a0ce487246838012022c17282230d06441467283a71a6a34ba349cdaf0e063cca341c0090752349400483a91d6e002404583a90d5e0e9c644461b9b6a1c0c79c454da0aa186c09187031ad1022e04380091d52022c687806319363b64081817b02f23d7c7058e5f22a2133c7b48f770a9a11ac2688f708a9b3b640e780cd0022087c1ff8f15035644c42a643ff81320b9c85e408b80123ac404540cd81320b9c1b0911681170024043808d1e2a087c0898ea91c16048c0458ed902ea06b47af8e5f20aa39ec7b4408b8012023478a8e0b1d52087c8cd8da10d06341a043c009010e022c0668d1702063b7c0c3c3a91f0d033634980868117021c004808b0206033464541618a7e1222066c087011603f40818009019a364c1d48dae819b021c045810307fe0024066818702c231f20c3c27f1a764474168818698fb0334043808b02060ffc06880091a363bcc1b08c7c9a37088c88e82b105321b6c8889069066642bc1d491a91f890336043808b0012346c0664d3b89323b3a68dc10302c132761d18eec88030f0c1fa40cd810e022c08183ff0446033406780d100ce002464e8ef31be63c141b0812300760a7489d86db03564434888865b22620ecc767827f010a43d4200857f19623bfa64ec08b07fe088c04380cf01a2002464e827f07523f1470d8f3306c2048c89881ab22753276043808b019a03441ff8009193a0ea470d812300763f14111806706c20a7436d910d2222196c04290f5076610042bf8fd7196311cc2084c9d87523f7a045c08701163394349c0fb0121022e04380090d26022a635c2d52379) (ReplayFast.packedGroup 6 0x6c04f81ab030a137c44987eb043205640fe81471ba91fe63f387f9103e204c0c2889110a51fe605187f891230274050809f1d5a360c14880af113a174c4484f998522108c7c34f818eaa12da793cfb522453c763228f138c4a3c3683c8e958f5a18ea749c6351f321eb271ec37b0c9938ee32287c290c337ac6ee81af1ac11f8e40787e301ce037404f8861043207f474b4df39f6a0cb26f6c5df0c99379e3178ddb8c8a221a6ecc09d01420b646ebc5d9204d362e2b48d818ef61bea41ec317028a0cb2411c3170659207e04e809f1079204612183172105107e050809f083e174441182911c7a376c0ba8e94883f2044158801b0056027c12d881f0496375c74981751c75106e20d841f217534166f986468fcf1f9c1ae4c6d8df2408a378c2910de1221e31286369107206c47b8291107d2146051809f0a2613fa41fc0a11b0220fc0d781b11bcd20fe6c0809d014235740d68d8a907b08540e347e79fda03a406e801b005640d413987e71d3e0ea41d28215107a20fc439882f18da094c4288d05048a220c2e88887052203ac06e80a10bae123c1848f809a0b0284682483f813a027c6e388150392050441f4c6d803600ac6368d7f8bb2096241fc3170c560cb437f9071107e3762682cd7f1bda0d847898d0505023c9a6f6cf1d1c9a0ce47864dd98c5622a46e4c6450f49371e04e80290036027c0ae81c891470524196887b9d4232e2437c149197120fe3218646907b2234437862b063220f419686ff0c8a191a41ec09d013e05040e447e789be1f9a40ac0a3013e42b23f3c0290036055c3f38815111a1fac409886f11260c6419686fd0d6a1d5441e84b90146125c44a80752166225a41ec81301ce037405181f9043206d40c287f980ea22523f3c83d107e1f9c0a587f8907f051c0a2887a907b1f7c40881491031205640a80290036055c074802b04e63fb407380dd103220f42708218907b20f43fc80dd003640d445181fd09c2239240ac83f102a204418e832d0dfa1d5425c8497201a206a451cde51976372419c82811bda0e8c6f4483f907e21cc41a8317065a1bf435287551146028c03a88a91973125c25c48a38fde22ac0fe817d00fa228a41fc0290036055c074802b04e6037481a8fed01ce027404f900d1bb2138410c8dc7107e061465c81791ba920fe41f88ef118207f403e8cba9b8f371c6a981af1b91376618e809f0fce1ff419681850dea371c6ec870906720d9a859c1fd0c7a37da858c4b9215f0cb4750c6ff0ead3a7e04e809f038d35fe04e80a1013e35fc74f82b51d4142b6251850098db0274050809f18da0b62854c01b0056094a84cc6f9065541ae01c807ea0af162c31150558c56222a62ec7a70cca17e2378c6450142027c1b48c5d0de1414e3c4870e8f3f1e7c3d3504f899e193a81ec7a70ef6159a6c0c09d0142027c6c08e950366376a81cc5510c45409e00d802b04b1406662585bca01b028c04f8faea003191483c4ff98a8e15a27c8c6451f213fde16983129f6b1bfc7da4ff5813a027c74b8d83036637727f8c31920813fb601480e702e536260d981ad1b113f8607480dd06253f1633287a69f83125c68dcd1b0f493efe6d784b69f7b190c83c4fbb8c4a18d43d6877720f2183c2b44fb58f6e18d27d7c4a90a42140a7d6c2f9046209d27d2d0ab02cd3e6e02c80c694eb2a1453a83dd14cd3e6631590789f230a443de870906c93e3e11b82390c453e3611482749eef11941dc840d22fe10aa32ac067043a19527b8c469077216142064f6b8b0a102a7b4cce5087d3d3604d84670e713d16080810719493cfe02a810d058e031a79dc1ed1e730db40d04f2b83ce03e278fc1171e2b07a407c4f0785e20c4a782c47309193bde80c863491af151c2b548b99dee22e41ef88d69def0f841ed88c89de718943df86388e5f1cbc2de4eed8bf63b7e33287b29db3173c2e984369d9f12043254ec78232042c6b54597899a0f24325859708213b1627484249d7f0ad475f4ec180b6057275fc0b1226a450275ec76f0f853ade05082fb01f13ac617f82729d5f14843834ea9824204946aa4ea580ca42ca74dd16d22813a3e15a8e8d84464502745c05f0af20962741c05f006939ee2ad86229cef0b7410f82b3053139c600f90349c1711e47054e6583a2436c0b54e5f86da404272ac2d51c8f04340634e3f870a0c7c1b84e338a8a15a20afc12f0341056e0af801d02b5389e31387c29c3f043c2474e0b878e10426f9c6b70371111e1ee84469bbf0cbc69dc6170ad5111e36d8d3b088d0ff631587a687e70fcc01083fc9b9f1e9c6ddc6650c0136d608780c69b5f1d543e14da58e8e112a6d0c6170acd366e3a787770ace185425b4d93894613126c3c3ed098935ee3d387890b81351e38690712245350e10a83ac885f10bc27d4d3b8f021d0a69ac19d09f934be3ae8d1b8ea212e2687cd0f0659345e0aa84c48aab155c2aa80349a1f183431a4d07894613ea67ac19d19cb12a427e42138bbe192a106c213041a03e266dc1f9036d32763cd85f899371d2c37582c0992b17dc63ec3030c9d312e3c487a69213191c303863492031ef418c870906d1236e1c588638a42193a421c2a306e11eee11287b88f230c641b447038e061e443dc88db0ba6175c48486db12011ee604d809508911e4604d80990e8e1e4448085d11212))))) (q (q (q (ReplayFast.packedGroup 6 0x5d466b4deb80da372c0358cf09b9737ac0bc817b1b9537ae6f581771c813e9e875826c9f3f33740ba8cca9f33008c00c815c9eaf05dc7394cdf80da01ac66f8cf902ea333268fc27d1a3d375e00c80250bae176c12d48cf82f205ec6e84831906218f44678ea309be20ac3f08023003220ec0ae81491c6d233e418863d06b603c406f8f57092201ac00c80251bae09647878d4b00de01f444788cf04c63dea7abc06f003200943f48ea31bae09647878f7b1e4b098c40247ed87160eba3f2c7e520461fb278dcea12245399e037806d07320c7c1ac4dd780de01ac6a58f7b04fe3d1a418c06f00da399c4184923850209fc792483181e2037c037806d00d612447f28e731ec2349c4918fc706721fa4418807d111d248e0358d2700de3d840388fd900da39cc07680230c923fa4176858508da248c75c809703ae3c6c1d38fa7020a0a046eb8f51a1423d2600a840c9e3701b473981d7012e01ac6938f1b1dde040c85a4f3385021f8278dc06d00d639cc69381791ddd3c3e038806f1d7f15442d14eaf8032009412c4ead901e4222751c0f101be1242733c38f06ad394632683a30c7d0df60e9837c9bbf42ac0b54dd785be1b0a6eac2df2141195e32b82689b4308746cbc2ed04d1014e029905c9a63411c2084c8189021042636c5951f19318617181010d0d13de27b870692470e2c757467da11a09ca0c6c361056a19f40c680030022248a33ec6b12196454c33e8297000a02c262dc4e90325248e16e8ebe9217075c87048f9874a0dc247bc4ab079a188a479c4f920652386172826c91bf07040af48d58c920dfc69848c583ba05b2458c42d067d22be10b84870a81227e0e381cb025e1c1a44bc47d0b920f3421c4895841a1502448c7a70f1216ea446c7890ebd220e3c086f490e721cc44189230292282a441c14502962692439c96313ce051c59a485d80de09d401580f890af1eb43bb856690a71284311475787be1d5c25d86150c3215ac6c0832c8eaf1d4c3ab877b0dfe377a423c5470acd2116305860d216120fe1c7864e904b12a427d8e0b09b5206e1ee85669033091c19786fb0dfa1dec3aa85690c2a12e2407c3df1b3512d630a84b50ad51fbe0e381c500aa031a3f5c7490ef91f8e05787df8f4e1d1c22647d9a0e21dc46d0832c8fa717842a585ba8e03016406546f18c5631b212fc0090bb2097a210cd0d1eb6104c7ae425f8fce097c20ec5af0c7d097e004825f0bb216b220dcf4b1ebe16e47b3425f80121f9c12f85d5108a03ac07488470bee17847f5425f80121f9c07580e90146028412f8f8b1fc617542fb890b0b723faa12fc0e900121f9c075825f04c317542fb425f81d200ac139825f04c23faa146c7710f3909862f085d51139097e1318f648127024c6eb800881271fbc3e9888d00121f9c7f680e901ba028c04e8093003600ac2ed85d50bb209cc41a9035114e22d4457825f048e21ca12fcf331e22365c7288d0308421074130825f02ca058c07e803921750a2e838832a815341e430884b88013002405488b70fce22343178fed05160dec31a862f0c4a028404f87ad0f561c0483c86430c2619046408c5b18c20cf4172822303ae049487d428b80121f9c44688571fda03a406e802b106a0c2413983131cce3d3c19c8f9e815b141429940a9801222343f3885309c218fc05488b110ae03ac07480dd0146028441a8313015a0c241318f510ba23d2445a85f70b723d5a056c8af10ae03a406e801b005620d41898257061209141318f0e8153215c07580e901ba006c01585a9106a0c4c24888af04ae0c241228f2c801300242708009103e1fac78e87e710d2209405480ad10a223e2056c869103e209418e81850ba61bc448740a9813a027c46f80af10a2203c47c40098fd60c7478e87e70146028400488690fbe205447c87e311be02a47cc890e81533c7400487e70fd60c743ef87e311be205447c88690fb2028c04e809300360284015809f0ba2241c445825b04963a8c6cb8f331e3606240c580ad01520a2c146841a901f06146c147e38fc6174c48747e390d2415414886450f4e3e44337837b0756175c182888b120e092c15d47df9e3a002443487e70fbe174c48780eb01ba124405088968fbf03ac06e848f0fce3c74004886911be23ac016801b0142225c48785d1120e0fec1f08fce80131f9c07580dd005a006c26f87f909160fd400488e5118a224446a40098fce002426f87f901d6037424586450a5e1da46469078883f09142b64009a01a1fac3f38fed01ce03740168029003622543f1800911de206c47b84df0ba2238410c81590ffa23041fc88f303fa051c1ef8dee8013214c051809f0142002407380dd0052006c27484df043205647fa880f083e1f7a3f1c5b710ba137c40c880f030a1f8a40cc31d0522141407380dd0052006c10c8159107e2064314864f06f63e4242ec0e701ba00a400d885d09be08640ac8882912f0a447c448958fce18fc282809d013e072444a85d10c9617b42d7489581d603a444a85f70c95225607580dd014602742d485dd09221fe42618460912735f42218e7c90a703a4409c02b04e51fe607580dd01460274016801b0bae0fe424884608fd73c7444f87f90fd6403444a47eb89be1fac4098853112522461ed8fce90a718a4322809d013e07240a08fc08fd7225c07380dd0052) (ReplayFast.packedGroup 6 0x136c2608f9884cb03c406f806f00da008c00c8e7d1b9a3974248852d0a7e390c08181d502ae06ac10186bd221a45746eb8e52824b104c03b812501e2037c2468e20824b012c2828265082601dc038806d024a3f3c31e8c4108af139426084da824b03c406f812484cb104c03b80f101be389480281259882122a03bc019004e01dc1fa84bf00961414038806d09b501de0118019212a01dc68f8e3680ef012c66287fb024a14b4235806b00ee332c65b845b0a7e328c65d80ff0ae501de3fd863d00963314092826503be11ac03781630d461f1422d84571c1a315c62a8e171c5e026c1dc80768f8b01bc0308d6b1ab6357c227853f1ad2355c04d81791fd91a8e235844104ca077c31e81630d46113c29f80fd007202540ef846b00de01842da85b30af215fc3e28cc900fa05e46f28e2b1bc5332603780611fda37e414187e08f8b01bc0308e051bd238546fe81790f8a46248ae46a39c06385a132c06d1a3e3742092c04b198a11ac3fd806d0d4633247518dd103be386c22f8d6a80ef0b7c140810500c23fb434380770e560494206801104ca435270dcea30c7a110470181631c2d380e07e803900de38340308019004a0a0416f8e2b21a6380c158857904ad332607880df21a132de04a809b1946115c664457380d615cc0368cb703be01848944cc580e2347c6628e289bbb01c4036861d09b520ae37f83308ff71fec8318f988ff7400c013801920c60fd4227804b01e2037c70d84910a7e37ac03a882b0ff613a46ee5063a0c6400a85ec53f1d45418e07880df09ba1242801ccc51c39142e38f850a9fdf188426d46678cce12da7f6c10505020b7c39c8ea50cd6000c03f4fb5844642827d9cd810ad938e617290f49a3f03c406f8d1e992709fc6494e2b85be087415c90d3016a100c33d911104d1388e13e8dd49b733ed44114d4d8bda193268fc4590919239e07780df0625234e6a08443196522e645c88d307ba239a3e7c0f101be1144246404b8f9e31040254ce7804e0064666c3f90bae0fd2663d0030a7e3bea662c4c31f31310626e8f9891ff3fbc1d18fb29083123429ac5d70b69012e0258c4101e2037c0358cc50a6a20c42d94535906201c40258cc7188223fc07880df00de01ac2488d110c761ecc33285b50aa221042d385df0a6a09f42ff4cc7988203c406f806b198b12446a54cc184fe3cd2621c07100d6161e07880df0b0d23563d686f710451f9619c8ff28f9f1f943e7807100d6331c0258c408fcb1f3c03885191c551f3e07880df0f9e38dc2f38e388f9f1f3c02587e51d46104c46a8e2098831ffc03e884091ab235474c8e0291ab01bc706827f10811f963e784130fc920ae07880ed01be008c0d1919503951f9626e87e51fda388a3f2c4dd0a723fb471047cf80d6333428c86a380d61a8a2b9c06b00de32fc17582df198a0e8c660404b80d614b42b9804b0d473a8c665467f8e5a1cac82686870016442a025c52d0ae603c406f807100d6012c2c3c4911a79012e02585730a6b03c406f806b003200942488d091a9615dc12c404b8ae620c402585350ed61ebc351817d0b0318ec405404b8ae603c406f84910095049e68f8d1281ab18ec20b87370f69012e0358d491062459469b83b50096352c09380d51a3a058e07780df0b6a04a62ec831281ab01b40358cdd03a201bc688821d1882310c13e810701aa0492093c06b012a025c3e68cb319ce07f40e087ce824b0b7c030914d0d16375432c90a70b0e1604093812904ce197c0b187ab0c6a202a06ac06f00d6344416f806d19ba0744076806100460354236840308ca35341348d410d8e1b2c32c871b024a339c27c870706be23522b9c83100de01b485e906322ca15cc3f2841310563a8c7b6867f1cf920ae41891651055320e07680df00de3be47b682190752070c0d58fb11b8236e2415c0f101da037c03784911df23db41d48219038609fc7d881ab105636e23f2c0f101da037c038806f0fca12447b98f0104fe0ea410c81c31f6e06ac6de882b85be320a3f2c0f101be01c4037806d09223dcc742867f84fe05e43f04573a0c6436c012857308261f942bb867e8fcb03c406f807109223d022b9d0631062459407880df21ca418c41890bd09ca436c012867f0ae614bc1ae876910a61bdc18a831f065e1f9403e882aa1cb124479e50e18a8a159a86dd0db01e2037c03884912011436e07880df0826436c2489004a1b7418c4189164a0c703c406f906321a3124471b506381e2037c0389063092238a2831c4131d46388483188310b69418e0378e0d106215e4701827f1096418c31d50bd81e2037c85e84911c39432675190b8a17b20c407880df00e21394261849121713f767e984131fb942e67ec90b588263f3a859c027003245d274cc5791d5d36166c28e99036236426c2c1b3035a36126f8c07100da39140bb8df09b0f12846c350ab86720bac732442587721092844c1d72169420e3d6905b8dee0caa82ac24b0ad940ce00a80050cc14036036806b19c137ae036806b1bd5058e0b2816321753fd63358727080d19a633480b29fdb009c00c857507f13fae1ad863e9ea7052425e4383876a0e0a78bc06f00d6344478b82831ea53fa67198fc79b020caa7e0c5f91e4b416c3d147e982f21fa241dc82b029220ea3f4c7e11e4a1fa26f5cdcb1bd6330c036806b1c83)) (q (ReplayFast.packedGroup 6 0x3af429b4c4389f2068a32ac1d10ca93106037806b1a2123fe31e8162810f0744090808711cf437435e8206810f0f4c04388fe8ccf18ec24b86668fcb1d3c25b47d784fe3cb2364c30500de0a047bd8f1721663db232ac1071d490a6e0258141053637ac035806d0caa335c85e8f568cab01ac14d804b02ee05046f590bd1a4d0a6e035829b1a4e01ac036829b19ae195434f90bd19e20744751852d0a7231046944655a17a01ac14d804b00da335c0908cf103a2442a22ac0f101be465214dc29b00f61f8214dc07100de0a6c22a90b91ec23f9c8ae8e991e691156025829b0186104c07780df00de347c7ad915d23b63cc47fb8fa08537030c025803b01e203bc06f807100de01b403080250cd619b4390867905363f747b28e751fce1f5c29f812109161104227845b1fc636cc23283b9084e02d436485b705620aa47c5429b85361f9432a8027003211543fdc57507ed195602580c300da39cc090806f1ec219ac01d802700323f7c04d83b90caa3cd42bc8dd707ed1f9614d90bd0faf347c025806d0cd6433c7778e730f7f07442b9c12122150f4e0ef910a853719ac86780c30826012c0368fcf1cda04843fd853f02d23ba2061c0710536030c85e8fd88537012c14d80c300e201b485e83d302ee3a121eac2b901610f4e14d80c300e242f41d4806f1ee63ccc7db414f8c8a1efa061c29b009601c42b98eeb01863b8c0a782d511cd053e038806d1c8a04840378ed7028237c401d8061004e00646c8809501fa0f543eb867b016202cc158844118863b348ae821d0cda196434883d3029e3bd425983f48faf01c40368e45024201bc76b81411be2437404383a31de10f56038806d1c8a04840378ed7028237c40768023035636140d0835f07463bc40ee82eb0672471404340c3809601c403685731c8a04840378ed702820a6c6f880ed0046476c16f866b222a433c0438ef107aa06ac0618d911b0a3cec0d08edd06be3a3a061c04b053615cc03883d5035605046f8806f1dae476c33986f305be0a0408280df0032461c06143d580e201b47228121028237c40378ed723b619ac33686910cf2041401d8061029e12cc78087e51dea0f6c1ea80b30d92364476e82cb1d9a195404d87d708a63bfa3f2c071004e00641fa844108b602cc6c845738ae61f9414d804b02f601c4037806d1ee63a147db8c978242325a3f2ccaf0ae60a6c025807100de01b47ec8f731d0a04841d187e5227932be2b9829b009605ec08180ed01be01c4037806d004600640d581b3035a3dcc7428dbd1d86074406181a105620d7c6579131058e3d047c9915d043a0b9474d4caf804603b40d0835f00da01c4742806f1ee63edc65791db050245dc3358ff3222a3cec7468f92992f325c8ed4caf80e2008c16f82eb05ca3eac79d8f7c9907144c248457381e2037c2b9849098ab45148ed4573908215ca3eec12121e515ce14d804b02f605040e585730fb9310e00c916e8ae701c40258841036636b46df85390c7a15ca14dc07100d6012c0368cd902420a6c679817503a2442c86e86bd188634f464180ff18a9320e296806b00e201b466c81d102ea080c0d98c55908232ba2c3c1b30b0d1b2604c82230cb1161e07f80b2853701c40358587042a01c403580ed01be320c10c412583660a6a025c0f101be0494248804a88af139403bc4a10989012e03b806b1a4e01dc35186c9024a012c282807100da18f422b47cf80d633da351c06b1a95049603b804b00e201ac09287cf18aa1a8c6798c838a7e34f2351c06b190614fc3518cba991714142b94c8388d614b403580610d921f1467b81df21c632cc1d48d1d0a17142c04a82df02021a3262ac7cf00ee01ac678853f1a4d310603580711a4611ac28547cf89ba1f3a420c0f101be1f4622e848c8f9f012c28281f900ee01ac7cc8ccf09c215ca3e2c06d00d63372364c06b199515ce3e28540882b01b40358cdd082a3382092c07700de01ac6208cbe80ef012c282807100de049403b85731c11126e19c87a880ef0494038802500ee1f3c24d8223043a1f4420a8f930d923d023e8c0ef00e200640128f951e860b3415485d104b51f3e0388e291c5a105631e87c480ef105401f812500ee012c07880ef01be01c40368061004a42e473787cf217a077c2468fd71dd611042ed85d308ba119c08182a91b5a3e1417290d3056a0c4c7d1449b824a01c4036849b1d0e402485e8f0302f203bc06f80710fc20a0413f8fb91fee3d0a24dc12500961414078807100da009c31e81630f8a3a147db81df020a0a0424d87d10b6a15fc6ea85d70ba2119c21c8c8a8f8b03c406f88408f1f0ae405a449b81e203bc06f8071004e006401285ab0bae17442ec848d087217dc15480c7200e402c7c9849b1b791056092807700e210547fe46c9859a1e3a24dc5b90d91105607880df092201dc092807100da39e429f8ef502f23f2c7ff84150c7a1cd440582658f6618ea092c125082601dc3e2812504ca104c03b806d0a7e126c6e681791bdd126e620812584ca0494209807700da1fec24d8c5502f23a8c73e4c559d46320c6eb8f3c8ff701c486447c59882388224dcea31c410996025807708260494132846b01e2037c24d84911c42012c351c5050ae5126e0ef852d09c2137440587f70c761eb43a784bb0936125c88585090e3e1a7a2b9c07100da) (ReplayFast.packedGroup 6 0x111c41344f7863e0d4a223c2470ad10dae1c588a4857b0af41b58877013602542ec85d50bb62204442844710f10dae427830910590af641682bd110a17542e885d31172213c44088790dca09143b8836b0ad90af637187930dd613dc15e870289ef1b8c3c5879b0bc217ea15ec6e30f1a1dc415e884f0bb2176c44088790a8e159c1b5c3dd10ed0af61b58889105a025404c84f7057a18fc12285a911011b8e1b5888901361f4c36d8703110216a42ec863f09ee213a1b5c82d012e026c04c88411016177c41d886d0c5e18d43d686e30e1622e444285c10c2e19341bd838b06d621c245cc09501322382405c09b012a026440585fb0b7e213c3cd88850dc6174445c48e18baa174442788b99102091415e48418f1a1ebc42086350c5e21b227bc09b012a026427b8889057e1b9437087af0f0218d430485c090970e2c32648418f161e6c2fd85df10770e3c32644f78562025404c835b09ee1e4c37582be89ef16dc04b809b013216fc3e986db0b82177c38188810a8616a43258e510c9a16840fa838b07220a6c139908d1d5600bc27b480b8bb2175444088850db61e2c3cd85fa900b0914719480385e609e23ffc02f003a09623fdc34304ed1fde11482768fe718043f0cedf0c751f5e15991ba8caf40cc32b47cf844623823e6c52119c91f161f088d68d472c7c5ea814b1401199e1f083df14c917fe60d83e11809160609e84f68a6b08ac12b450b894613f2284c1ef02bd10562ae803487ab1644640429b8462404a102c57900be0b3412b416382220242092c1352231035606a812513a2091c4ec4125848609144f340d59382272c12589c281871874846808785e609d2025c5851b2d009e043829b01860494025806d01e2037c013801902c6122c06a87fb1d21058e07880df09220f5407880df092201b407680df00de03547308e491d2235f474c82190c7a058c72b81ab1b8239aa025c12500da021c14d80c3009601bc20a803b02f6081422085091d4639847488d7d0c7a058c2c38c551cd5142610280f101be12441eac45f01a908160bd8103007601b407880df00de009c00c848b01aa398474883f70c7a15942bc81631cae39ac13f821d22ba19b433c86c1040a09447848d7c840b06cc1ea4125810e030c0258205082a104c01d85390a7e14b403680f101be210468f8e431cfe35e4081817b03aa46140924415810e105414d4205810e0814036806b201a030c06a85091d323342284c06d010e01ac102829b201a18f4025816319aa01bc669827d0fc2137441d42058186021c06a806d0536012c0a0803b1d2218f41028e49119e021c0368e910a12058c7354509810e01b40378f331cc1081631e806d00de398401380191d32395c13f821d075239ac08282df0aea0fdc2d5844108be15fc6be826922661e3a06ac06d0f8a104c73e4087818603541028413010e142c29a8ef90a76331c0ef85088a6b0a6c06182050826035404390050c7a01bc7b6804b02ee325c0b18fb08a170a6c06182050826035404390050c7a012c0a08456810f42f407880df0922012c10281770f9a030c20980d5053601bc29685390a16074408185091ede325c04345098a5a012c10281770186104c090846b07a6137434f84e10fee1c7c40586670a11142e03780611df63b5477e81df08d623fc7f68ee0840b0354025829b00d608140ba85810bfe142c29f853919f2322c65f450b80d60354025829b040a05d42ff87cf0a763524025829b040a14d4061846b03be012c102817501aa1f3c620829b0bfe1374296806b00c20ea468e86a30a1632ca351c0df00d6006406385d9117234da29ac1750d46160429a46c9837e03122ffc14108ae160631e8cbe840b035414d804b040a17fc2c084e48bff050403b458180d618f47518d4a840b0814270880a840b18ec3d98735082e13743fb83db0fe60f7c2eb880281ab0a6c02583d1100a18f410281751016035414d88050c7a012c102817500e201b42ff87ff09ca160425f87b50ede332a2ffc52d040a040c025817503a20484473910a840b0a6c402863d07a2030c025807100de009c00c8ca50d92081440587d707f242cc2a885a70fc218ec2ef87b30e6a199420b85ff05020a0c76547d789ba012c061829b100a1b24102863d19911b2614d88050c7a012c85e8e99109605dc66b83d10fc20ea436487d71e2d212e14d88051d3242f431e83d100de01ac20b8d111a121cd43d983a90c76347413e884a994b0a6c402863d0aea16aa22ac497096d081631e814101e2037c037806b00c205dc6768cf708aa23fc6528cef00823d1466284e5091611041f68205196d3316035806f19da0184296853919be077c235850a900b012c662880502ee32fe0358d4b217a33ea402c80509be201466283d100e201b43fb84e10ffe20c428284db092a12dc3a787690a6d20161e880270032202c66c83f909ca1fdc4028cbe99b3331466bc4dd19931ffc2c087b50ede14da662ccc5009605d466485810f6a1dbc29684e5097e01c40368ccb8a5e141426d4cc989be339a662c04b02ea1ffc270804b02ea1ffc0138019101613741fc880519891f9624b87e4900b18b47878804998b012c0ba880b09ba1fdc1e88cbf8c6a1eb43a7807100da146426d8495096d32ee10e8e22996f3abc6754205843a0b7c13e878f1c5619ec0b28204995f))) (q (q (ReplayFast.packedGroup 6 0x19046064e878612373a742c309057539fe541824315b11fc601387f09cfb0c941b845578c6a36ec3d941998332155a73cc1cb014a1f7a2abc4df0aad39d621d8e6f88f611f432545578aae128472884c49cdb152c2f085bc9cd7190c3208b3e9ca736f40e281c9003e0844063419987e20fac2508df11ca6066404f838b1cc9394e078838b0c9a15d47294e6586e60dd405083249cbb141441c4e57813e02841ba4e5381de3c3c2fb4199864a00d40cc8dbc864b0c9419380349ca30e2c6f281bd1c870dd40508e429b2f18ac82049e787160eb2484c6430c8230aa3dbc7b71211155e18f839906e2279c15485571b2d279e1cc831f06e2373417e84cf13cd391617882a88f7714843dd4e43871641d41ba8e3d85fa19321e7c3cf0069373618f83991b9a0d62716c31f13ce0e64715c3710dd2188a5b5c64116f62dac714c7bd0eb24052712c3c10871388e10883ae9c37090c1954def970a0c5c6f7832a9c2f08bc1294e0d91ce1b92704c24b11ff23fc7dd4e058486322a701c62f1d2533ae3218cea9be30c942ab86229bdf090c54a4deb878210f247ec8fd0c0e184c6f941b583fa06d26c8c24b1b2137a61258247145d37961ae83ac9bc715743114dd78496091c5194dd180fa05f26e6c29b06e136b630e8dac9b8319043d24dbf838213126dec37706e60bec15448fd8c4a23f26d9c24b145936b613885a69b2f0c7c4294d918f4a41c43b8832f1afa15aa6c5c05d07ed36161218a9091ff183447f4d7d87a205042624d7b9b160cc26bcc1071975352602f805b0989347e8388c8a9a3b0c7c1bc4d0f9dee211a684c84719f33e043be4cf3a086211a677c3e107be2f32676c149097133ae24b8cb699cf0f846cd4cdf805e0aa266ec24b18b533661218a8499af42bc25e4cd5851238fa669c31f1c7e0e141ad829b06a533461ad835299971d9c3d54cc98a8a18b480d4cc7862e18c432f4cc5848e28aa65fcd81066132de3148fbe9237052448d4cb3849631366268638994b189c31b4c9b8c96177c2dd4c978496322e18b832a905720ac32342c1849602bc1604c85863e0e141b948458296211242fc77d0efe1bfc3aa8c85065d2116422885e990b186425d4c6b88e210e2634c6fd0dfe1d543238611097531961cc864e98c336bc25e4c5f878e11e421c4c5b8c82151c62ad0430ad1313618b9082912319042a38890989707f46574c4987de345a621c6250c4e2d32468c02711a13106018802102b92c4e30e859e93cf0e6432949c1a0f61c5a43bc6450c563fc2302c4bb0c071d543be436b86d6180c30285c1111a13ca1b5c7bd10ee1d641b549218bbe38f2481c1eb026a068a42fc6350f5a1bdc3a7885e9203046424848ffa10618ea47ed0790f4a1eb48388d0e91f7151481e48f59b5e12ea478c78b193923b62a3844691cf41c419848e382e6136a470c035064e2376256862291b304d426d413f895a04fa46ac02104b122e60f183ae8927124c31d48b38f2241ec81148ad91aa18e2452c14b0c8e21dc37f8617065922263128629167122160f180f89103019473248798292052c49048778c8235ea43ac02710e9205e013881690e312f4750833090db009c45d48598c4e2162432c23105f20aba42cc64110b1217e25c86190659216e322890090b3151c6bd48558c8a1904589418d85c206321ffc1d907fd03360ec80cc909f040486c482d812a31822b0c1df0ac11e3e021878e9043076c62d480788da3daa3fdc11b1e09147e020851e852f0b9c14b47cb88ca1f2a3e4c1e10f911ee611987fa8f1b07bc62145878082161a3a5c10f18d516060f785808187163c061418783de061a374c5cb203d1b1617c86c48db710ec21c84a3078213122e3c5850cad0dae30a84f2857b120c17e80f8844b0af4427822510b21d1c3a586b70db6025c04d85050b8e13c447a878d10421ba43b685050db60dac220862b012e025429987a703f221543dc8c490fde043c634478d8db6025c04a81b9028a201a2e3c36b0f1a1d7a112c2bd044a190c42d82bd109e08942e385d50db60dac220809b012a026427c87b9190a313442f80c9105a042c086836d075d216e2e885d5012a026442d88f10496326c42c47b98db60dac0ce882d0f71089615e862b044a217e15e88598f720daa42ac5d5012e025404c86430c8a23d4459819d18be0b3c62445c7812e026c04c8c650b8e317a374c5130dd120b63a587470dd620b2427c2bd0db60dac3dc874b0e8e1bac41c882d908220b42ea88b2908318ac32287a6905b18ac3d386451166174441648398716193a416c095013222b43a48854904f0c141d7474984960b02374c36b0136025404c88fd0baa174442f88fb04960b0437286e10dd241c43ac874908960f441f088e3104e13140a08330904f025c04d8495094613cc476480b842a15023ddc19d0a151b6e36d836a8f1b1d1c3dc470b8b5213342cf4703845209ca36dc6410c561eea1b5c62b0136026436d85d10bb2175c46e88590c82312c2df85c10bbe185c1b5864c8dc7405c15f436b86f63e441b546db8db618ac46c85d3120619046258641012e026c04c85bf0b82177c30b87bd0e1219341b4838b11591b6e38186e30baa176c46e86db0a8e1e343b8844710711c0e04c809504960b0437290710dd618ac19586130c8d1b8e42c85d310ca1b6c2a3878d0ee2) (ReplayFast.packedGroup 6 0x448283dc5130a81418e36285a6a08f119c2748424831b04040c65043842a072a820c497097540ce0f18706a03f072c0e3812f1d81402e19187069c830a4415d4dcb8a1e3392678cdcb19e239046614883910616f2716c0a32015066e0cd8e2ca0370a441b2419981c20662809c1eb026a05ca806c1ed0e0d1aa601786a8a0170f0401a500785f60aba801cfdd155d0a662dc829887970f2c21b48898c5622227ffc4b103363ffc76a85009fff13ec27e84390336411a7fec19709f93fce7e386229a3300ec04049239a32340c4918f10850b090c1424fed8486408a7eecb1505222d427e3c3211f8d3f2e02c915a9f63132c3114d199f6234627e3c32300693efe23a848a906f009c41b4fb9860209d27dbc0671fd93ec6141827d1a193eae6958fa91f470a047b2485b8c56216a68ccf4f124634627c2c05d02b904ce09881329e1f07bc0e34ef18c7a3f3a066c2230199394605e81c69c7b083407c80bd113d38b625884fc9b9b12bc21c4d7b849635ea6d7cfb3065536460ce85009afb2bc41258b4e99eb13740544cc58a8e16ea659c7bb015132961cc8c7a890f0f842434b838bbe41b2570c24b198924166d784548f770e2c63d46e98a1e33d22b4c6e90f790e761ce819506e5121e1ef8bce883f0f7420f432587c20f7c5e3428b873638f41b84265890e121407c40a995c209940548325185a19041458c2f1686380c6e68b82864b0c9413280a916962b843dd8c25051630e46e68e0317110c961928f0f063e1894320828b071620e428285691bc90c96054826505162b844828907094238b472885dd064a1312132c28b1e1e0c7c7788265168e30d45758cb3170909966528d9115c2151c7788f0f063e0c541328ab30c5e35f2132c24b04c932967878ef11b220c7c57f862f194936461458ef11e1e2d243108ae115da0c546c84e51863e3942604c641181136462a386410c4e3642714c6411c5135f62508d0f1afa37ca7c0c623082b156c20a4ca58c823292796c3e9098915a60fc907c84cb09942b448d79f8e235a787cae1094238b2771c62704961e943b8907106620cac0a086171f0a1312716c38b1c5619326e6cdcd0942133c7164e2786120a1a570ce2701522b847498e8f984a3c4a713cae1051602a460c80a905162d3461c86410c521f0c3aa8e93184e2cee43789ba95c33a4c5708b3b15c6302259dcae10c4e2cec74986271d1d167e30f859e95c32b847498627051624247138aaf15ca1e943a8886f12a5389e570838b1dc6125c1458e931212390c41c817f0a0a13bc3b08e269dc70a2c7498c2b121219342ef8c5a99bb1c8433b42658ef60992669c5290c95316e31390790f7a316c3cd87810bf60acc7c04ae19d262b847468c098c4e3c3259dc24b0c6d2b86313828b15be307466e8b3895971ba437a47b79c4603e226ac75508a90a2e26a828b1de202a45c187b709be30423dbc28b1de202a45738c2d0c8218a43d2907116863614645428b9de2189c1458aeb168e092c6698b85062e3b8c3db909885173a4c7788e43107205fc28284df05162aac570894d15962b640a483df092e3cb2145cb3b0c82189c3de87a50eb213bc30c84971666092c1454b3b967626ac5ee8f0f181136ce1238db29f43092c68f4f9982fe07127cac7710ed53e4e1938dbc9f0b0f442b54f818a8e16f27bec2471ef933ce3208cf298930914495432598920fa41924f7d991636047fc4ae38c8619045714f7384963dbe7e38ff89edb1e9483887710ee70cac30b85688d4f1a9c3b94f6b851a1802612c6430c8230927abc111039532764078c9c9e8b1bdc3504f438a9618c42f08f4184c61622799c64d1e63120c327488d911a16ea796c4bb0c06211a677c49719de32da78bc19d21593c3e0a4824b0ead3c260a48ecc9e07366c39984169e03189c66e4eff8c4e316a6d2c3e11a111d7e6d2875e9df707140e38ef980aa057277bc14910e13bd6180867c9d87052466b40a99d26175c054419981ea122a054c19901523bc47618b329de30e2c41c864d0a0a177c7e0470b8aa21c2a775c5df0a0a192a74dc3090bf5394e2558622981b1d640bf8c208dd31d6427740a98332175c054819d19ea1ba46de8e531363007c017815c8dd3067431083270a0211ec21c802102ba3a6a054c6e9033220e4282862b1dd602a43218662815318ac60689b1029202a2775c62b0c82198a774c3db20fe1152771c19d1c8539fe3b787a29bdf14141bd864e993701640e44c658846405427886150a0a326a5b5c29b133b0d1c1b846e98332175c26a8e4302fe06743db862b0c8e1e943e186ff0ea21d845b586e9062e0cac73f899d1dc52dae6f78aea8dd32dcc5b5849716f5135618f83991b9a38fc632864d0dd21352771cd97029226aa770c1491b2d3b760a48330933b125c80a84b90292267276bc309148d390e1c58e42815314bc3b4874f01513b5623d84389d57190483c4e5d8f661e1c2c4475b884639743ad8eaa9d9b0c5c6cb4ecb84563912761cb2b163a2cec5a383db092e108c22a874d1cbb39742764ebd8e8e1d4a755c7691d553abe31587c30ede3aae72e852e9d3707140e4810b018d13de71f829b070a13da610c49720291ede32186411841135626a86228c6f1edc37f832b0c26183431b4e998c260caa749c52119e93a3e7358f0c8e5f1cbc31a4e8d8c86)) (q (ReplayFast.packedGroup 6 0x5e48fbc1731aa547d616e82b3229d47ce2c98d6e8b37166c31151f1802209a2089c06b022603e28f7c5391ad547b61af91eb835606828f4c1d305c21ce28f3c09905ce1a1a8c0c2df05ca357c8c08d5ca3cb09fc6b0834b1ab53a0e1e18e82a3c701bc89d807f1ab200dc114803f006a0f0c6b251e19ac20d2c6a948138566357219fc233046208a416c8371074e08c411485d50bb608cc1bb82d904de09c4019802f00de072c0d18d6b023631ac19f8812a3bf0e8c6b050e588d643946b651dd875235828edc34b1ac1475e3818d58a3ab44a48e9c3471ac13ed604c8fb4a3a3133c6a951cf84fa0a046ac8ca3239b10146b54e25889e3892872c4651ad235ac05190e4a397113c6b251c989f241628e3c1e103b235b427c8d54a38b354c26c8d6ca213393c6b0508d85063562727d0131aaa073c0ec8d57074a358a6bbc585076a11b42064d479a8e42e25d9c0bd039521863208bb284a309444304d7389a64232553c1032211274e4e982b7056635da4e9cd73056a393a489c913154e274c0a489d0954f05140a38aa692272524489814b12852ece32186451765470e71784431ad5470602f83faa37f24ac49a814b122134ae79b8f6504fe34aa8dec37703da0dc26d1c3cb086e46e43114cb59b56368c65a4e19942e049a697c4971a5e13b2707ce19199e0a0470751bb827606826fec1150d9934064028a66916b191432088b49153052c6cb48a79152229c21188b491470c64451488d884622342764cab856e0ad46fe4ca9871e31ea448c6271121060e39590e2830306040c190ba994f32a46808ca7056632aa680c2b5056e340268ac0e90bed33fe0d78202995332a467f82b91a2946e60198031065110b6216851109f5443e290864a8413443c104484787c2211a82dd05b1671245e4aa896d0296245a82dc3e1165d34ee69d905a9bd329045a18245155536166f48d8515cd3a662b6877f0dfe3a6482247b792e61eda8c4d18921c546de229810f08e21232151c2a31c7d46d616f8268a3630054134468388b61a0a663c545198d46b60ee8572a35725a412589ba941f283c0a489eaa35326f40a48b4e86d30c6414883688b4316d42d051a7907e3c7c41d4f418c623d02397c54b0bc21cba142c6d3050942561c58f330c9e4254326436f86de061c71551a1862e18c41318e1b0b1246763b386f4a12b42544f3519b848a3fe28cac38b0755142628484fa9ef3007c7bc4ef19de240128c7c03304e5461e12388fea2ef17b441d51758c861e928b8c11104311c2e385864a9e3f120c78f516f8bda192a7b5cf6b0ad93e6e295864e9eab17b42d0433d84c60cf278cc45f0bb23e6a093cf19024e342a78ccf19050209fc7974f199e320a0c7aa5169899619f28a7d13b0506453a74bc64b0dbe19326c1c0571b69152655f8aa3048e2892128d1691d2e360a003c2b9002a001c36386790d821e3c128854907b240f28b6c513107145a60d98d828b8f11b42e34f319e6217da8b3c2fd055d3ea679b8fa904fa3d928b2d0830c9d0dae320836a9b1b18a483c4d839b1a06b46c14e9783623a5a8b0ca9b148e092c519515f848609145a6515ba2b62c041218ab4a2b7091c1228aa09027204c07c4da38502368a89dc03d227545661408004a2af423413a5149807202c28a2c13302ad450e7c782a6a15707440bc90aaa28318cc2da510fa21e01fa89dc28300fd44e601c8080a26b038407a848c9c4b11c47125133815e254a895c1a1003a44aa898c31d06cd44b68be8e3f06b9440e6af8d5922063572895c03107ed1a063928680942f0454048405180a209642ec825293e327c44e48263142d44a611882f904e5449e8768279027203cc0b95125809e057288fc00f002a428288ec3c11da94466237852ea22f144c27e4fbb860209e22adc55b081e168a62ac6271f7618243038c54a22b11ec21b428d8bf20a342b3510191e216ea70fc4531c3d43fe29081f6a1f70dd405085d30bb641d2152c2a5053e02a287ac1e3034143ce2698f8ea1df07040d150eda11a09da414c0a1013a0b64414502f8b2a40ba875c1df0ae5439608a806b03ea463a871c4650772101a0c7c123039e063a86dc1350f1943660ef816ca1af0e3c1ae50d3820a020a868c2471fd143262e68438a17b052c41150b986320d9a19ec31d067942ae08191a0a133104c8024cfb82ee05d467d4fb980da374a461c0271185372e2ce8fb88f7f05d43df478f82021e3a28fc0ff0a3d310e3158c4298fb190c2754c6185de455a5c7c62720f92dfe03390aa96ef019486b449983a6126233fc0650cfd09ae2c28f7121de09aa002c6cb0ce201fc002826896df025c8444b058c4e41e24fac62918c125ce188830f01f1226e4fa889b0a32150244ecc7d0c95226e84c8b6f12e6227444d8c7b20da137418184e116ee09945c781ed1b9618ec5bf87ad092e1d3c25c8149160942665b1909920da177c2fc879b0f3a1d3c3d7863509ba182c8808b76a16717d4326436386c61942857c14b224542b608c911aa13313845c749f58a3227d43275085a10a41cc89150778c9a0bf414583750276068a6f9c1451be527d610a89f507162d6444d889d042e420c28d8973041e07e4325847d009a13fc5bf907709ba2dda83bc497028e12e483b9084a12b0eac78fc2f71e3d420e1c9839101f141fe1c8864d05ee) (q (ReplayFast.packedGroup 6 0x197c65187ab00fa18d46b7863d13791b766b881351aaa07641bd82ed1ab6019c04b8139026e08cc08f8031005e188c2ac91d51aba088c1b086dd053a16e46b490592332432c0c984e7207e194a82cc137026a11bc2368d6d20be359a36ec0970466047c36e90f9219645340c9846d08d2139c6b390591ad147561b982ae85db476c17651818c4645a62c78d6e85db00bc139423385da0b6c017827305da45a46b882ef046545a617682db005e47ca2ccc5990c45457682b8d6e85db356c0118d6b05da35c400784772301446e2e58622a20f0e8c6af50e988fa17247b44dad864236b46f150d988da11a46b58d671ad2028c3d850c785ee03e4241883e868f355c0e8833301f603746af8301001e01cc0bc811d1ac20d1c6b19205070235bc38c8593221a3e349064ea982f2074408f80031d5247ac86350d38752355a377c2f10ddd422614090d2a0cf47746ab4e8385ee446a202c27d080a3562738d1df1ac531866ae821b05330ba414c47d78c92358a25fd0a70f9d003e0078d6a85cb13346b341f5a20e35820b5c03f1ac903b62358c611acd003e00780ed1945003e0b58d6303ce07c40f68d571aa63aa400781cda09a05a2007cd6f02d6358c0fa8d6d0fae07b40f38d57020612fc6b38c611aaa025c0078d5b00ce0734338915d1ab20b948cc4c6188de119c6b88e711ad10b960078d5b01e60b9416f8c60897f05ac6b181ed1aaa025c0f38d57020607d46b681f11aa63aa43eb800f1ab60734079846b07a63edc844904d1abe0b943388d5d22ba1bbc6ac416b9ade003c6ad81cd01ea0384175816b1aa607ac0f981e51aaa35b46ab8097020612fc74186b9040d3a0e0078d5b00ce07347a687391ad211bc2358d711ace39c61e383d4840f081c2968490897f311462384bf18b905ae07a80e102d605e46e5d16b1aad05ae0078d5b067207340b5800f1ab60ce417581cd0d3a1c741c04c619aba357c377c2c50ddd1f5e0f381f11aae05e46a943f59f1e0aba1c1c44f09190d3e08381051aae058c6514235820a44ea007c00f01e645a46b0400f81da003a119d1d31ac505be2ca8274801f003c6b88d53194612fc0b78234801f4864070801f206a003c0b78d52801f08a41188d5d0466003c6ab81e303ce35541bc8d631ac20d841d482619aba35646af82d90566289211acd5703ce358c0f18d5501e608d41399219066635c4833869d0e3a318211acd5703ce358c0f18d55001e08cc1188d5d06f20d84497416f9946003c081817902de35c490c8229046235646ae803d00fe19ac33990cf0de608d46b187d704c108d60e6823482df328c0bc921302de00f49078d5882df05e400783f5020607340b7807f00163e920b7c4bf00c6003c0e6810307ea43a484d8d5505de07b46b1400f81c203cc1a7800f02de39c4139416f82de47821a7c16f1aa60384079834f194640d400f91db04e50d3e0b78d5301e612fc6b88d61242e0d2c381416f81e605bc19980ed1946003c25f817900fa35c46ab921703c607a41148f8d1d5235b46e5857f1ace4364235921482df03840798273003e08a40b79035194612fc90b8d70846b442c0f68ea882df03cc139801f01c240d400740ed81c2024203dc46d1ae1003e0798ca3001e3e3413c8d5923ca01ec6a9400f9ade328c03181cd01c203cc2bf85930b2a35c46b3846d001e354c0f881eb03ca358c6aa8d5705de025c0818383229a359487c80ed04e644a410d8d5d052e0ac418483131abd03b607680e704e247941a7816f1d063562007cd6f0b2635c42ca8d6708da328c00780f304e608a46ac807b994635841418d5f07520e8c11a8d56801f359c6b8857f039a0ccc0b5869f0e62102c206807b001e004c5bb82ef05d247546b1521981e647ce8f98274a42f356414182619ade09846af52158d3e1cc420551b18ec61cb225fd1b1097e355a8d8c0f302f2354c6b091b11ab645a61a59168a363484c0bc8d5309a2359c08181cd00c607c46b182ef03d6355404b868722221cac90a8807081a01f48d852158b0a19fa25fc1e5097e354a909c46d08de48466b390a5899a35b233fc4d11acd12fe0bc8d5701ea03848b58d6a87eb0ccc8948d5d05d2026407982730452356400f827901c240d465190a51ade11b42ca8d66846b35bc651810301c203cc33f83330e0609cc13c8d59003e00cc11a82330afe16542c982830c46359c6b88d5f08da0e0c6b284bf07ea35ce2ed83128cff35bc65181031ac603cc9078d590506357c1308d7105de19fc6b3859504ea3eb46ae8d73013235b4237888084c303d407080f30b2609846e1467f839a0bbc236867f110202640078d5d081a15fc7d6520f9ade328c08180f3045231b47c68d670afe164c6b8846d07063a2c6b2520da2763562905d12901323572904c33304e5481e8fd8d5ea3ab47546ae520585c20bbc6af8d71023611dc8bd520386c2064a7d3c1dd00ca0ce47d3868721aa4444008826c9f4f002c0068fa69bab02641118cbb1baa356414090e71945242e16d82f305ea356c6b18223067209b434d890a990735c407b80e308da11bc2348d6b1ace35b46b4840f240615646418ed8a40741642879036944f0b641598283144d480639c86b90d161c74199834b06fa427c6a9835f1aaa05e45bb8aa7023e47aa8ffc1d103a647f66a983511ac547ee08d8d6aa3f3) (ReplayFast.packedGroup 6 0x1e465141138afe358c6b7858f0b26044c0028d671ae205462368117802a354c04b81d7023e08cc86a4113800a359c6b8846d002a354c0eb809700ca08cc08f8031005e0ccc0a88d5f069e09cc894914d0d1a03dc6ae90c30e620d840c984e71db210fc6b483b90819001600a8d53022e00546a98113066e356c6b083391ac6441c00a8d530226358419c8d6318c6328c0b5857f0466047c1a78281074a355c0bc913700090de617a82fb1abe35741a782811f690cde0b582ed8b2a35ba13bcd631d6e3572130c0151aa6008c014800f04c105ae018816b0821098636f811b1ac645ec19c8d5a8227044c0b5c4731ad5044e00e8d6b022640b465141138226357c6b58031095a104400a8d53023e13346b681df02da41340b581791aae3b1c8b5416b869e15fc00a8d53046645646ad859b0b3a04ec6b88d5508de2dba089cd6b006210440118029001e044c08d87b11d0645f4641411783be4292089c0151aa6047c018811305e60bd41788d5b1ac63574208857f118a1a6c3e74113802a354c119811f0062008c014800f01f2044c07d81171946355c0bc81d116ee025c6aa813b027a412c6b7415185e600bc904413f8466047c01790d502730ccc13b40cd864604fa025c6b10e3a054200ac233023e00c409a81370272355404b8015019a012c6b882f706060bf41808d5f1ac635746ad834f06c2019c0b58d6709b235b436e8d691042119c85f416b802a012c6b883011ab60bf46ae8223003a038c17b8d5f077635bc09a8d550606358c1b0813706f2033409c811f005e09840b581930d62454c14b82b1066d05ae00e801501c6012c6b883011ab60bdc6af83bb05fa35741768223046609a481a8ca300ce0d3c06681351aaa025c27383e70cda453423284031ad235ac844902b02d50f9e2738015009635c417b8303026e04d417e83791aaa358c6ae8361003a038c6af83011ab60eec1308223046635bc81a8ca301ee00c401790f90e460a5c14e82b10b6e095c21f85650af235a46b283b90846104c01f83e687770a041dd42ed802a012c6b883011ab6019c09a8d550606358c17e8d5d06c2088c17b8d5f069e033407b80970466047c01886c7222243e48618687053a064c23285b70b91012e0668015026a355404b8139026e08cc1768d5f05e6172c025812b194635846b7865f2092359a32fcd5b00ce11b48a680798206434a025c5cb0d8e00541768d5f05e6356c03381351aaa0bd46b182f11aba0d84111813706f2033404b823320b2453432f8d670b0a012c0958ca300f2260a32fc01505da357c09a82f5026e177c82f86528b9704d46aa801505da357c17a8d6305e235741b082f31ab6088c06680f70466047c01890f921860a740c985b70b721726273843f1ad10bb61768d5b1ac204dc09c802f0696460413b42eda39e0d3c2678d6d08de0bb2215c34f0b0a32ec8e68d5885db033403381351aaa025c11986870e561a2c85384d11ace16140edcf490095033609a8d5503b60cea00ac67f085635c400a80290046003c06680f901f60bb46ad81351aaa025c119858508da3b1c6ab81cf0d863d4200ac0151ac60bb41de8d5a885700c409a8137027203340148023001e03e41768d5b1ade415c36580fb002a358c0338d55012e08cc31186491ada076c8cc8763085635a42e488068857076c274850c819b00546b182ed1ab60ef46b5842b019a357423180e5002a358c1768d5b026a3554119802908e6023c23a8d671ae235b42c281db1f6910ae00a8d630692328c08281031abe0e9c6ab4349942e35aa066c0151ac603346b083491c9d033606684711ad50ef68e791df1abd0eee81a8ca2819b04d46aa80970466118c1768d5b00ce4664865811f005e35a406682af06be208419dc4cf1ad903366b48463012e08cc033868d0e8216dc2e880cd09d235b419ac4751ad503362318031003a10ac21483b708820fdc6b2401585da356c03381351aaa025c09b8233023e00bc1bd81d9002a0ef432f90cb019a118c240848308fa1a346b38d6d1ad21d04274882107720d841dd842a819b005409c813722ba197c8658015077a04d46aa81d906f60bb46ad8139026e047c018802f0d9632240668d690f92475481f8d5d09ce480a066c031002a0ef409a8d5503b20bb46ad813702721b2c32f871b21960dec08f802f188a03348ea8d5d06c2427c311819306760cd42a18c7c819b019c2db86230b960332644c015077a04d46aa82ed1ab600c409b81390d96197c865837b023e00bc6b68c891ad220841b08d5d22364752644cd550f92201e27e843e8f93019c2db85cd019b03346ae46cb8d9635b42338d690dbb43a431146cb89b2359c3e484651ad1197e01881370272005409a8d5503b2025c11982ed1ab6019c1de91990052008c007846301f21b746b686cb06f600bc6b59191022a357c65182810cbe359c2328d690f9215fc71c8d5d0b9a47523e4c5f70f57172431146dd88d6359c32fcc8919010ef60118029001e03ec07c826d88ee35aa00ac1351aaa0bb46ad80230052003c6b8801501f603e46b5847308ea11c46b38d6d1ad213a413643bb8b6e47546ae426d9ee246c43e440159ae204d46aa81d905da356c03380970466311462386dd20b21a2c34390a70e5613446b385851aee201c2068d65002a0ef41dd90a104da0cec19a80531ac2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9c3458803204a454c19f829703b504e66b38d6b04c2118c07b80f101d6003c09f919108e235c41898d6d1ad20ac409c8d5b04da35643778d5d0b721e5a09cc3b90692328c20687290e5a43e4826871b04f60ccc07681391aa64554833427ba04a44a4630413981da04e41a882ef1ac509b61588da1043a1b1c87c829905923572134d1f91aad09861308dc306260bd4326426184c2356c1878d6b0afe003c09f8d710b0a359c23987b1005a1042130c57f1ade0bcc18985d90b5d08ce171868683eb08cc0d041db83423552076c1df03c247f2067cd6101da357c17380990326040c199834b1aa635ac440811b05e6003c23190d922f6033c6b840ed85ce0a2404c819323fe040c199806f00c60014007830503b60a0c6b08d6f1ab20d2c90082291aa6118c0fa8269010203b46b2805f04c109a6231806f000a00dc01f8d6504c338b48178d6908ca359a0fac66b03ea1c54119c35f06f903b620980ed242107d6002800f0cd619c438a86bf213e2a9c8f58d5483b7064c8ff83331abe0d3c002800f23a6358c0fa81db1ac20d2c1a18d5323c63aa47d241f59ac6357404f8d551a3a0d8441a41db83260ccc1a7800506be0c7c1be8719221a478a0c9c17923c105b61198172827f05b408a8ca3027e357c6b78d6102d6064c6ad828105be355c1a78005001e076c2bf85910b16359c31e85b503ea195c2098d650af2356410e8269218a19ac89d817923f2354c119c3451f6107d60768d6d009647420edc1f51add064e071859304f20d2c1a38d5282db11dc6b7800f032604fc6af82df1ade05b46b0816b1aae0d3c23b863d092216cc29c857f0b2235b46b380ed03aa01e20b6c477001e05b46ad8281080a328a0c9cd5b02db0c042c9885c82d7046423b916a82a30efc1ea413f88ee046c17b848d027b046c6b9413986660d441c08d62822f1c1c6aa40d983aa3d32043c11b1d05012e6ab8ca302f2021c0258d5f1ce2034c06c806f1ab603bc06f833919263fdc6ac4087819e003c04382f72321033e002802b003600b40518d691ade11946b385911a61012e037804b1ab5021e6ab8ca31abe0054231800f01f2012c6ad8347194600540bc80d301b21c0c6b78d590b26453c06d88128097126c3eb401586020c0c6ad849b1ac5001601880051ace012c6aa813b027a0054231846d08d611946b88d6d1ad213e43d5843e802b012c6aa80151aa608cc08f80230052003c09c8d6d019e045c6b88087090603e46b58ec7233e04546ab8d5f194605e432a4117819e04e46b6816b1abe00546a9813f1ab6054411980051ace161408b416b800a359c09f8d5b0b0a04e46b680cf02a200546a98233004600a48e7807903a2355c32e8d6a819f04fc6ad80051ace00546a9823302d6033c0c98d710b0a3e9c6b182f505f6357c6ae91cf1c7235ac36787311ee235dc6b4902b1ac9033e07b813f1ab604e46b680051ace00546a9811f019e0d3c6b58d5f04c20bdc178816d1ae2357434e8585097d064e09f8d5b002a354c119811f06060bf46b18d5d03ba0ce48c5416b827e356c09c8d6d0096355400a8d530466047c27c8d69013605ac0c98d710606358c0ee9172832705ac0258d55027235b427c8d6909ce04fc6ad80051ace00546a982330b0a3e9c7bb8d630b720bec6ae416b81ee04e46b680151aa6047c067834f1ad6357c13082f705e205b46b88d5d0d2e1cec0b5413f827e012c6aa813d027646020b5c04b1aaa00146b384e709f21f2c6b4413f82d60bcc6af834f002a354c17f8d6303ba0be46ae8099027d05ae0258d55027a00c400e8023005200bc139827522d23fca0a8c0230052003c07d833501f104e600a80050a0a012c6aa813d09b5045e7d38e70810f012c6aa8031005e026404d8d5d010e35a2089c5cd22cd03362c291cf00f1021e23e85cd055e067c21f40798d86447c206404b8096021c6b880230052003c17b807923f603e203cc08704da35c2025c0871ae209b46af834f002a354c0eb8233012e0194066868d0e3e01e46ad804b0672358c0438d710c9235b400a8d53010e35c40eb80310a1a139c2748d690b8610fa066c0151aa601e46ad804b0672358c0438d71000a359c23586491ad9012e6af804b00f2356c0028d67002a354c0118029001e03346b1811308c6439407c8ec719461ea46ab41139abe0d3c08b40cd80960d3c03c8d5b002a354c3e380151aa6008c014800f08c603e46b581151d8e328c24d8d5680970d3c0438d7100f2356c00a8d5303ae00146b3811f006203dc18182fd1ac6357419c83610096045c0c9846509ce35a42f8843e810f01e46ad80151aa6075c04b80051ace08cc2c2846d010e044c6af834f08560334651833906f2358a089c087000a359c03c8d5b0b0a00546a982f112163572043c0051ace01e46ad8585002a354c09c834f010e044c6af4139800a359c23680791ab6161400a8d5303ae025c03282330d161a3485387310272357c8e781da827300546a980791ab60334089cd6106720e8c6b140cd800a05446b34087800a359c00a8d53023e008c014800f01f603e46b5847508e235b42b08d6880f300bc03c80cd069e021c6af40cd82fe01e4066802f0272045a066c0051ace0054017846d1ae20c04066827a80f300bc03c82ff23a609ca03cc015005e044c1a78d6b1abe409450b832306aa) (ReplayFast.packedGroup 6 0xd2465180051ab235ac763811b1aae357c0bc8ddf227500360168d53002a0d24236846b1ad63b1c005cd71009635b2002c229002a038c13a8d6f18da164c03d8d66800300140008d5b0016474c00a83491946425c6ac8283240d002e002802d1aa60d24651800b005a354c006807903c1003600280011ab600340168d53002a03ec1a48ca300c6426c001803d16ee3564199800e801b026404b8d5d1aaa08c41b68e5f0baa2192000c0050692328c0168d530002002e6b08179074a355a000c005005a354c00a80fb0692328c0318c45188e0004335867104da1afc6ab81d1154e1ce404b8d048003002c00a80fb0692328c03f80cd00020032066c015005a354c0e880cc801b00346af802d1aa60d247db8ca2801b477c002400b877a001600a920700160d24651800505060a0409c8d590452356a002c01501f60d246518063005a354c6b181dd001a1a1c88890dd000a356c19c813d00222312002c00b0692328c002803d1ab2003e114801501c609ca002c00b005a354c6b181dd0692328c031801501f60034002800f213647e403c8d56819f0d24651803f022d00360058d63005a354c00a80e3013200040068d5d019e35641158139022e19ac862813d0e06356a09ec33904cd04e600a80e30692328c14082731ab5045e00a80fb0692328c002800f00fe3b1c13440cf801600b46a98d630692328c14180cf1ab60ce441940cfa416002e0058d6280f33b1c00a400b802a481c03c80971aaa002c199802d1aa6077400a8349194600140078ec71aae05e40b3913d0d3a06ac38e81f480f30ccc0168d5303ba005407d83491946018c39c86870d7243740168d5303ba005407d83491946018c002800f1ad63b1c08d8d571abe1b5c24c8d5523da2a9a016c01523f619fc6af802d1ab60cec16f834919460a0400a846b00f20754066cec71aad01e600a80fb00f2064c6b5402d800a003c8ed8172802b35ac09f80cd1ace11cc0388349194604e40168d5b05020d3c007813d02da3adc6ae81170afe40c46b2803f002a1cf4886911100fe05948344015819a359c23981170afe10441d980cf1ad235c40078071027a05b475b8d5d0b7200548c2842683c307446ab4117819e35a46b880cd1ace11cc0078071027a05b475b8d5d0b7200b46ad8223002a04e416f834919460a040028e390d8e43e439d829d06be1234220842909ce062408b413d819e35a404d80cd1ace11cc00a8071027200b46ad82df0692328c140834f001e07847da813d04ed078609c802d1ab60b7c1a780cf1ad2026c1a48ca300c6005434687411ae203346b38473050215fc81884111aca0ecc01f84d12136354c0bc82611aad04f600a8139005a356c16f834919460a041a78005001e4334199813c82db358c0ee81e12389033e0668d671c1615fc01680cd1ace04e40678d63002a356c16f834f1f4e354c26c8652819f03346b38473002a01c409c802d1ab60d3c0078eb71aba382c2bf8dd509a213346a981df1ad900560678d5308c603346b3807102720d24651800f242635c40b68d6d08ce35ac6b490df002a372a0b6c0cd05c9033e33f80cd82da0014007826b066647dc066826b019e358c0e88d5704db0e946b0416586660014007816523ed09ae6b58349194604e41a7802d1ab60b7c1408193027e35c432b84131aca09ac6b481db88e20e0a0c9c58501d905b6232846b1ad235b46b584750692328c0b6841323de472c245416d9ad604e40168d5b05be0d246518281069e171c076c13f1ae1033609c802d1ab60b7c1a780ed1ae211b406640ed827e35aa067c1dd03b500b66b58d6f005a359c2ca8cb10792394c3dc8d60805b00b417c8d5d01320bfc6b183011ae20b6c09c834f0692328c031846d019e03b46b48e250782113c81585b70ba20fdc8e3805f0d1635648a98e7681db00b417c8d5d060235c42dc80cf02720d3c182816d01da440a0b6c34919460a0c6ac80ed84523a2a067c3491946359420980ed005a0be46ae8139060a033c3fb8a271ab1033e1a48ca3005a0be46ae82ff1ac6033c6ab8d610c7a14fc22b40ed805a0c046b8846d05f2357404c82ff1ac60b6c07b8139069e0d24651857f0b1e09bc0b68d690706359401f83b5082603b4330416d9ae2357404c83050692328c20c85b90772173c0768a71082635947458d5905b20acc51840ed8afe11b41a783491946018c002800f050635646b08e8b1aca104c204872b02da1a1c0ee8d52805b01bc0078d6b21be35a401680ed1acd00b66b5806f001e11cc07c802d1ade165465840ed9ad603b46b6847523de1242076cd6b02720014007813f1ae203b417183b908ca026c1a783491946018c343872b081a0b8c1a7809b0692328c031868d0e821ab43358005001e15fc7c68d59227609846ab819323f1098629f85e10912110421340ed81da077c8fb4139827235aa09ec33923ed04e66af813908e604fc6b8800f00e245f46ae82e90ff61104130845108b235a46b284690b720edc213873f0eca17aa09cc2611ace04e46b5813f1ae21234136813d088211b41a48ca305e2357422884591ad235942dc8413084e45fc204426d87720ed46b483831ac9076e19991091aa504e607b81390626118c1a48ca300c6001400782b105920b4c6ae8d590132087c13f8d5b1ac20ea41d18d570396358c08181d3019e)) (q (ReplayFast.packedGroup 6 0x2206036806b19e21fc2432c5451cb9215e1088e50906b017464d48338c4e23ea410c38b1cae4252409d0830519203e6a590992011201e316862f14a5167e30f86210b463bd42cf47fb8bda1c2a2f5c5eb065a184c30c88f48fef37c447047e19b0a37a23ebc7d7036206bc6fa47d7800206b46ca47cf813e22122a6cf0b1b8a153471b47cb8dd639023e4c0af00011f1e09784f90f7113d627a847b07951ee606683710e0d1ec62118d2e8f57224c74445098a1217f23d4c54b0bc22232397c62d0e5d1e5e1ee84448ee714e4244476588fa432215ec0a105791d8e07080f509211d061c583708de3092c378473f99560002399c64d1e3e193a03fc03b020605ec03f471f82e60794777409981320b74343471b82361242369c6d3050d1c6608e86da856f091c15b47158c86191458647038c4e33ca377c1ef03491b7e0fe814522463d146e846dd8c8a1bc236bc02902ad1b3e0c28acb22451b2e07e906a822f045c4d1814b12bd1a3e365868f12ad1b2e0a2814716151b260f38f9a8d8f3c6c65c46c58d8a283c0a3814516711b164d48927029625a2361cd8d0ed218a41ed89f50a6e06cc3ef46c186323b82358cdf719f6392a356c3190d37091c7b7468f8d1e27ec0a489188d1f052c0a2897a85d70bac1738f4a8d1b225c27d437d9d420df20c8c825099e064467246838a523b3a09dc13b034d1a0672b90748b2b073c2ca43cf8ab20f3a0b6c32302d919fe235840a8b9b00bc2e6418d83b20632212c4650849010e08d80428ccf15647aa466181fa44e232fc4711c3d063e0d6818e835307ac0d44657821e1a0a102c22b0409194e1cd90768c6f190462d46318c5618da2f5c62918d1173600e8ffe8b970c846f145c988e646ba2e3c6250c562d022cec10b0d91166e02d90808b2b03fc67f458b856a452217fc2ff04f1160631688868afb14dc6dd876c8ad341e43b48c5d0a133bac297431b86362d4426cc62509de3c3225fc21107610c6e4b3850913d212fc59184df166e0c6c26c856886370c6c5a3857d0e661da420b853702f6005442a89f48afb203c2b4c5d7169512fe596856916a213bc2c0864b0afa177c59f85f90f361d3c591858b08aa12fa2c5c3db097d16062b48b510a0a14842c08b3e867b18c419e458186362d1c5968b231dd212fa2becb2d0ad22d440fb841909be2c8c59b862907b6089a2b4c31b168e18ec3d987b50cca1dbc2b0c52f0a0a143632585df0bf1142618d8b470a1a142459b84ef1b191426277850906362d1c286c7690a6e07f44b34509a0f2189426f8b5089df39ac46d885489b30f7c25fc4df166d12f633782c28937221c31a860f10ad09c6785863d1ddd08ee138823a893306142b4431b8a320c6a21fceed0c6910be24b8cb909de05047cc442b8a8a3d02214c1ed03490c6e18d864b0273177c09c400f98f6003c836440988fa41b218dc4e116a1093e2d48fea8287052c25e406784963fa2021c4770921001e13e821d00ce0ae402180950d8e001c33c86c10cb2468c127831b0286365a202c35302e5100e2918ffc87cf02bc80b82c2879f17b42e785d50d890f06313862917a90ef62ac855d055d0a0e261828287770174347427b84f6274c6ba4383871635321c0c05d098641840ae437d86320cba1bcccbf1c650d86267883e86ab091c65f844686a33b4c72d81791a190d3e2ba85ae869318a468d428d851a193a1a3c24705e10cfe2ef80ad0ca50cee29084a9085d0cde3ce83358ef23d0217cc04507ca1a0405942f18c563db2176c24b0eee1bdc3b942e582aa130c1e742df83a2080a15bc3191b5d0a7628d82998be6192a146c3ad07563c7c326426f8342069c0f784fa84db09b41378a7a8507017462083f884f702944e98e4d0572398a13bcb1707c22c62137ca7504da0f6c536426d8cce29d2069c7290cda101c069808084d711c421b426988ce3b12133c1c700aa0712130c2911cd908ce3d2860f0acd08c62de905306c908a62848fae844704bc0d141f580aa03120b2c24702ca0cc20f0c36d0b0107362aa857c83270e2c799416d990a38fc1c281351f5a0d620b3c3e10acd05966c0856a827f3f247c583611d7504f614d835882731f842fc411d806200840ab4117822e28240a28b30822f051c0a489e481db028c23d8f14800b00146d58d9d0566369a06dce731c3a05dc69340cf83de1c1a066c31f2015030e7f58cd106aa0eac0618fb080f71514146407982963c6c25e404b8bc217e2016c6f91c0900562e985db0151003e1818f2a801b04bc877400b820e08ca002c0051f060adc797400585720ad47914003821a0b1c7834001869201e400080150096357c08e82e301d9000600a80031d8e0002001c04b1abe0d246518281000a356a000c0010692012c00a811d001635a46ab800d1ace00b46a98ca300f6356c001866b219e4314705857f23e205a2005c02d1aa60d2423484670015000e6ab807b1ab600b46a98349194605e40258015023a357c0078001001a359c07d807f019e000c6b290310afe07348ac407b801e005407191d7005a354c1a48ca302f2012c6af801501f601ec8fa8d5c80f7003c000800d1ace0bb406d40058096357c000834919460014846404ba3f60052007c0010666003c6ad802d1aa600541a48ca31ad63b1c08d8d570f52357a007c33301ae00b46a9801501f6) (ReplayFast.packedGroup 6 0x62193c18703460c9c71543cd8f96262215ec3cd162d002e00582bc8f9f002c3e748138016204a410c00b10411fde00587f68b37002c2cd473380161cca44fc00b2129003e005800e851b002c14642e580160b920e6c00b039903b600580ec912b002c44a441580161052448c00b1f01223e00590de810f002c04348818016431a3dbc00b0f6d21d60058ff28aab002c2aa486f801644b2436c00b234d21660059164906f002c74b4833801639f2418c00b12e5209e0059082902f002c856480580163c7a3fcc00b1c59099600582648fe7002c7e347f1801638f2106c00b04191a4e00586928cbb002c32e40898016022207cc00b01f100d60058034894f002c25347838f161e0a3eac14b028e25621e6cb1b079a0c6a3a9c37d0ea51f2e4ca83cd13191d4e5f483cd17b91bc61f089888cff176c2e98cb28c6f144c88b8dcd09fd157e290863680330064290855e8c6f12a43278393107e192c0cd863721fd157e1e0855e8c6f05cc2e185a398be136a2afc64b0bbe01b462e454f809a13fa299c00b01ea44d444a450780da3c4a26ac521107d0f8e005829d22c90df61f08d9b064b1da43cd856085030abc8b382fb0c99006600c828117262f5458c806d0bb61bc4563428189aa0064283855f05022c6c564898d06320524125832f0df61dec53488ed0ba62f8a140c019064a1354283855f0a66138400583c10ff2174c146838f06fa251c1408eff13290df624b837d063a228c1f1437d95622bdc125814906fa33b2299c3c100320c9426a85070abe0d6c03685d30a660c743e186470eaa1bfc1f1886f192e251a1f1caa507c60c6a299caf7114625aa283cb9915762c2478085d3173913562ed8018831306247fc44bf868e29ca1f1c63712423e42192c32517aa2f6c58c918714cd0c961e0832507820f8c03687c30eaa2c9424b8ced132d0c961928be487c70f04192c06d1e1906263e5877e803300640c48bcd1792299477f8247162d062e005828d0726204c4b984be831300641e0818b03122f4419287528313062c00c84d51cea0f041f183cd117e22f4211806d0f4e1ef43e1889110b21e2433287590ede177c2f185e105223194326864b10762f5c563817f030a06241c8850513fe13b433f849509122f4c33e8eff0a1214cc6bc8f7487c7062c00c806d19de2f620c5c01909aa0f045ea8bed17be108c24b88cb118e01b43de87a70f8638a481487090f021d1c332876f030a06240c585050fa628043258beb0bbe009c2d185bb052a0a4c5f3854f044e141c224850907c6040485d44d5973a2e6426a8b928ea733cc5f1467f80160a7410a885704ce071c8418e55075d168e00588cd0c960a743278303112a083489a848d021e227a26acb95079b125c6d243cb86f60d9a00cc3cd079613548b785ed1a9a19fc00c85d521e6404226ac7d500da13545ea85a314cd13561e684d5092a157c1f084d5096e1d4c3bd90e114de0adc59044d5973213545c947e999ce3a521e5c3cb09ea3b923eacbc914ca01b41a38b168b470d1c58c44d587c213545ca455f97be26444518b1e879b157c7378437079a170c41d8da289ab2e6c87084d50ef9157e1e0855f0cfe17542d18bc7178a2b145e587e917920f0403687a70ef6201413645a38cfe175403685a30cfe0f043ea87f1158e2f5c03687a70ef634023f8c3e10fd301b448247d587822f5458f8701892e01b43e1875519da264233fc5590bda173a2afc55f0b8b171432645a397be2f445f083251065157e17d85d5228510d6005819d1e2e10d4732448781961c0402a84c4873718846c8433597b6121c5f7428192b2092c4c841fb8c46002c2af40ef8a26192a06fc39b0be21932038c51922dd01b6005806d0c82181c321838b1cae01c406f85130a3a146c5f180ef17ca19342ef85f101f210fc10b88268253098c63f40df8c86037c0778be517ba01c4282806d0716181c32685df087e18d418287b5075e1dbc078c1f90a6103be00586430c822f8c036838b1cae183c84a83830c9a0d6c58d8be10bbe29a45af91a10baa2b2206fc52100e320e4036406f99ca404c412406d80da19143218863172901b63228643172a1484322838f16a619045ce860f0c9645bc2ef8b9b0bf21e7419a8a5880d739fc2fc40278c9e192c1bd85df06ca185c2de40258c6a008e76f85f8803315642ea90630b9d002e00c84e10015006600588310a0a0094037806b0046006403680711fd618fc0138875106e1fc426f8ddd119222ec093815d048e05241d48cbd0b4637e2038c07100da002c01280230032009c43a88371192091c26f815d11761fc40a48dfe80db00940368ea300e21fa441b40718c7a002a036c02501de037c037806b106e04a40934061876a0f92005c83711a20184461800b10da2284011801910ea0d740ae88451102085440b4061a306002e3f880271142223c26e88c30faa03c406f84910c721ed43b787b30cca009c038806b00c214bc2fc853708de1fcc0fd806d00160a04131872b0cfe34f2450c0271cce3c7445047e980d6349c0378f3504fe3d822d1c07100de37dc7dc85a30fd123861ae89e68927124c2984025803200944708252807b00f4855406d80de01ac03681791a2101b6037806d1cc1238600c80251afd1a6634c883e918b139c21b48978bc20c6a449c6470c1e15aa442c4c31f09))) (q (q (ReplayFast.packedGroup 6 0x8a608e822890bb147407c44b7896e41e21b9c89f06e50e867d6899c86e339141d1837081d7039c05080dd01d203ac42e9035013a0e82414c683101d0e86002812710510e5e1d08396988f413c1ac4c459366108c4d04bef88ee11d43284bed859244825c9cb931a652fae4e78a7f015e28ca5f4c5f10bde03e25f3c74f0649066e87f852103350b4602b82d097c73e3c1404be1872242ca5efc5590bda0f3c2d0478388461e0a5eecded0bf11e7e312879e8f071f4c3c18f4297b73b4472c81791a152f661c981a080d701ac29b4bd387be3c0a4bec6430c8a25f219acbd306692f5e31390fc86d7108c1b5419b98be066a5eac4ad20dd233e4678f9e8ac719143208bc287873de41e18562973b408412e864c972b0f8438147cb8e7e37ea302c489191d088e6de822301e60aa48de416787c218140b346e3815e1b8a3d5cb9d0f9605dc3d54b47a02607124c5c4590bb909ee13d8177194d1bc61ee8b9a8d631ac45ca8cce8db7262c3788990894737ac88e84a30db527d660e8b47175d12d63d389f5196e1dec25a4bd397a630641ed83df18052f4e1ee83df17ed2f2e4348291116d2f26321864517692ec6321864517610fd616c85d507e92f1e4cd807d14ed1c6e8bc871a978b0fcc5b74415882a169a5dec0af058523762748d448d631ac40bd81791ba512ae2ac88dd095600d25ced1c31c410fe601883f897373bf469c81791d012e662398490972b33ec6704363904e0d8a5c9cce10672344a5c7c4891fcd2e1e5a8801896ef017c1fb4b6f901e00625b0d0251d620eba5aec3f316a12d6e07180f304310b161628eca96b300ec01c80008117046c0454b519fb242d469343ed87da12225a5c5a90c7d2d1e1488ade967f3c943004b37a0a21e82596c2f70bed2c8e82889008d4f07f403e81470a6e1a9c0be4b1f8c521e9c3bd83df0ace185465b4b19993a3bac7564337866e17e2466c55511992c366658634961700c40d04af7954e08ca565c243149d08ce3d687af0eee08ca564c61509752b1e2fc85370a5e180488c82e303aa42da558c6af1a19211e3b88846954f0f446c94a7b848e322a53ac07d1c4d29c632086250f4929be2e6819d1df529b604886af0e223d5a535c6411de529a63208f1294cb106487f48198a562062299c0f30a65165e341859694c318ac755479987161e622c5c0fd0b15173601885cc894b129479644c18c564002172c4c105c9060604b81808933191424c4a538c824062061c35b018508ce31382329463018c84d420982060822329c0f30ca5231e08391e88217042c78c48339cae20ca114c229087203d40af88c687f701741fd4a2787be0f744cc4a0f90c23c4a251c0f50945280605f81ca8a531934294882693ff0e2c25f49e9842a410c09781c693c7190444d49d38c8a19045ac42d185a2391a1b1c363075d263e0fe8536931311d44b9c4770c9507ce0f981f10c9d238e317862d170d100e322864114c1067e0cf8f928337100c254819b11c51456107851492cf05fc66d444b9d7a112a490c14b19ad246e18b88a892170d7441043278716390c8b688390c9a07bc1934523894213ec28084a70a4646ea482c17f014a071a47ac15b000123b663d8519115e209a25bc611096d1ec61488cb70c2a4062346c1490f611876322864115810336066835881df1874289868d01dd0566099815891a720c410b83ae91a312fc326830106b1209629088248a2b14542a048cd8fe6214a3a9c3a10ea5095e0a58348804300cc01082569197007406348bb8c8a22ea464c4a109b5231e285847b0451100e25484029187082c1d644a39b2644ac2854229894608a243acdb3147d04f618f83850152321471f89030279129e2518622873f129c43a4397873e03e21cac395072e03e245fce7302f2349a288c83f090620ea216c51109f610b44058431086631aa45ec4830f6d17d62fa85f301f122ee3208bbc895712ac44848a3860a0dec89047198e323b52450cf8f0559227e4818358912b189c81e436f871620fc1b7883a8e1b151c386870f0ee219bc3c4856b0e92110c2e0436f86de38fa25fcf310c99006600c84df097d06462908190903314a407c47d587160b5416787ed037e0dd2399c3a70e651f2e4698d368f5336c47ef84431f9d1e661c78009104d1d4e28e864e8e0314a414c46a3875e435c1d843cda01a3e6c38343c18e0e071a15ec3910fe10a9628e87f0841b225410680f9021e072a00cc4bf00320e2c72b889f06b60a945ea8b1914ce2d7412383171fd23df45eb838317b10a9600c838b097e193c2828e57113e0d6c1e087cb054a1a8c15e870100da0f3430c8d1a8d4701b458f86a31d9a2d82380c7d512350f360368d96857b01b458e89e312b207f45c742a58f9600640c9838b1cae3e6c152838321661edc05442a580320e2c72b84bf113e1f2c00a864f098e19341528e2b062a0f042af82bd079a1c047cd81930152037c07c8e23060a177c1ad806d06fa17ec5e38bcb16b61e6424b8cc68e0329ac4c7814910310f363e58b1d06fa2c5a15ecb1f0e022f7a152c4bf00320e2c72b889f0b5e19341ad8fbb0f9600542af8f9b0c9e14140c987b71062038c15280df075e02441ba82bd037a1ea41e681491c1e1d4c53247a997922f7c5f58bed092e1ea215ec2bd163d12fe036850717de12fc59247cb8f76) (ReplayFast.packedGroup 6 0x20fc0c08233091e1ee47f380ad2281090601280bd027203ac0c3831110760bdc41f8dc7103108ce288881f0ea61fc20c0c527030222020c3c83b0bda1fbc26a8a0e81d7009441d80bd0a222cb42ea8025017a20ec31982f7071e04e41898fe122c6043414680eb030e0f0427286850f71061e1c7831f0742311a075c4d5004902f6012838f0272144441f883b075e388c105800b1c7e02f45f085ed055902f60568139004a0e3c711883f10760ebc105800b1c7e144431985ad01262fa407c8301017a0b643578127049102f61c791211195024e00d80ea804b04e40128093030e02f418883a7046617cc1854233815a024c12080bd830e009409c86331bb202f42f9835d031502f60568139004a18cc6ec8093030e0e2c1c985ad1f760cfc05e8be910c208cc319835c867f0e442ea85f708fa43fa0c3c139004a024c1c5910f030e0e9c05e8cd306173a7c4134241874618cc2d689cc84673ea41204187812604e4012910f1bb20e2c05e8cd3104d02f610880bd038e072c097900c81270094056863313a6061c164835d051a027c04985b5027d061e319802513a60c441878e571032193a012c187004a08cc1c58a0e846718cc4e98fe103370d7414641878272066c012c0ad027208cc2ef86330bda17c4185802506ba061a012c80700490c2e31985f113a60c4c1088de4846702b42ee910f015a18cc32683910716192c1ae8233015a18cc2d68187192209064038886846715645ef85a1231e44520c3c2ff0b5a061c8478fa8830f16b44ed4181902a371a0a7c83f10760e3c1518e3f063e321414f81871e6216641ab41398272053c1f3818104660902124cf130baa100a119c2490baa08cc5348a54846718bc31a87ad061618bc6dc8ef304660504321864107a22a32185c6251d5629c2124ca41146a2ab43178846848302b45288ef30c82175454c4181829e18e48c3833f029e18e4312854910aa0c6c2ab8af515f2277c4358c5d1b9e315438188870c8e177c2f285e30616092412083d90c1a1c4c0c083cb0c99155e2a4833f10aa3bca19fc14f0c72461c056814f071617541f386390636151c45d8aff15f20cfc30588db1072193457e85050bbe223219fc6350aae1ecc3da83050cca1dbc1d785f903f20cfa45dc62f1a1e278c5958847907214148324639815a18e42ea87e991763c4a31cc5d50c720e2c31287e90c8241e43cd8bdc8fd3286c5c4862f062e37cc4dc46398c4a2c0431c87ad0f66400433288e116210f9e0a780ad07ce1fa43dd85d5080613743128ef30f4a226c525884714991fa652887bb0c5e376c52f43e787ce461c1f387bb0a92215418d84dd110e18bc57c8b9515f515262ea814e87cf02b40a783e70f7613742ea88bb16ae3bcc18c89f311522dd21f3c625160218e43d690010f762c420a7c0ad07ce053c41d85df0fd215248c38e090bf2289433288408a9318942a489d9146d152631289cb0a911fa61b7814f87ce053c8c38e09144628a43178db90fd218d4466814115ee28aa0a7caa118aa2ab4122814e954318cc5508a350c5e155c1828bac95432a8c1c58aa10c721ecc3328bdc955b28dc6f38a349547091462a414f8c4a2a84551814f0c7115264438c550c8a09142a448cd9c12221c3218a2c87cf02b431283e71076177c1b788cd14be27663228c5c919b177c31288cd1397181c62e48cd815a18cc2ef88cd139616b42f688bb110d272e6ed8abe919b2ab4588830911990f9e05686251396181c3178b6d14a227cc55a915b06120f9a4e5cbed13b2272c52883171be624ea4eccbed110e318430989d91be6253a5f6caad14862c041848c6296af3bcc5ab4abf815a2afc52f4bad86ba465255fcabf048631d44434a7d870a2fb471f4a7194fa1fa45434a6b98420c6a4f1c3dd0031276e17f8d2a93a70d741d549cd99223c4a181c303075d23de8dc88f6896f1d3c25b499d8c8a19045d648cd8c8a1e7a066c1a90199232e26a80a9141d22d61f883eb1199227e2888c85032a21bc41047ef995202a23dcc3a30752071c0e581530f71135e46583c086e708543f7435789aa0dca156c0f9116a3c4a114c2291b250a6e267835684770c8411d425d84ba0a6c1569021114208dc6d684d706b102b60568139827220ea011c5df00450f0610a89e90781204631984e48c3b0e3c146436f86de3212056c5d91022187405685d10152274c78948118c3a174444f461d8bb202b42e88811015218743178403110d23861c58bdc902318bc31a87b30cca1464286461d8bb2316c317881111c2174462d861d1c0523862e880ad015218cc10a88e0913f278c78940ad815a17442ec899c815b174444f86250c5e18d43d687af015a27343d290010c823a348b68bac939b316c31786350f5a1bdc85e87af0ba218944ed8dc11399276e62d862f0c6a1eb437b90bd062e174470d8a6b0bb2276a056c62f0c6a1ed43b787b30cca1eb42e8889f0c4a29c480088870c822eb460a838b0aae17e418285df075e19440fc80ac94e3316c2e8862f0c6a1eb437b90bd0f6a1dbc3d986650f5e29c42b08a1898b717443178a6189de221a4cec6250c761eb4632899d18b6298455b4c659d562952631c62f0aad12f625e86fa98c318d43d686f71c36184c4434c5b848618c2546cd931519227e26e889e933b13bc83c489f8c660d742448c8f1e25)) (q (ReplayFast.packedGroup 6 0x25408c8ed301f603741df84cd09a213247b18e5b06a211bc0ea8a310caa248c08f822f0c7109167698d0d06a205ec3738e0683130c2412281888dc3461c52e45ff867622c4290870c8bd70e4c7cd439d938a28f40a2893486a71fcc1a942c38c5217aa0b6c2c3169e18ac37c839d143e2d3c0b685ff17190b0e16186410baa30ea1cec6e1073a2f04161816d0dd2038c07b829f061e0dd42ed9121033a30142478c290f0206f40df89bd2026175416c8c3b0876108c74491971c5e05dc6a0478185861ba4187839d0fda2f02374c6e1117a0b0a370c39d07162f021cec2c30bb230dc1ce86271b910e768388b4f02da2e3453d8a9c8377051441e81fd03750b0e1ce8a1f15e205b45c682c3180a02bc5a78a9d097b0c247028243097917fe41e89bc865f0cbc42f86fd0ad60e863aa8ac8873b2d3c578816d171a0e8461b8fa10c560e746e48bc0873b0e7431586e922ea30a21d0caf10742174461d8641086b18ac3d243a182da0e845c6439d95e205b45c68b4f0c560e7461d86410dc10e761ce85d1186d0e761ce8af1169e18ac161816d171a35f42ff8c970df61bfc3bd8892873b2bc45a7862b02da2e341ce87811782243461b8c9720e245d4614838b086924362e8839c8f032bc45a7862b02da2e3432286e18f4a0e868388e0515390e765788b4f0c5630cc0b68b8d187602a43208bc10522216c0bf8ecd028207140fc8cae8587174c5788c3b169e18ac0b68b8d0c821e9483885d7192e30da150c3190486386c18482c282db05b45e08645169e18ac7f882a1186605b45e08b4f0c56191441f82bb8a0a198a150d1a909ba306a13ac2431d0905b671f82bb05420a7c18f838502da09d41a9416d82da0c7c642838507420d640f5839d09aa068a1cec2bb063e24341ce42bb8b8a30ec71f8289070a2bc454e8b4f0612090c15d86e50dc241c43c08e1b0c2e37b42de4905889e122427183f291c3040c8c644d789ae0952432c57907e51f2e4fb814b16f10ede07f820084d30edc221826919ba02ca303c6270c0d09ee3168865210d000613d80010f95235600f8da891a71714054440b878a102c7ea85851eb5233610880f89197232c8b045c59c7e0e142e248cb9192457c6eb8aae9173458c45c48c99536457c57748c39382448a45ec5d5097d227e37b874f113d22ee1ad861c915b05140fe9084850b0c2413182851c09227e196861919d9220e14888832245225618482431c821aac7f6449989320614633488d96b20202180c30122ae16642c983430b3d21d6034809b08ca1a1a083c107061b0ae41864007843a001c13e91b490d7072c0e3812f22492156048905d01c200740b9484795b6336459a42ab81520aaa422cd25108734a42748ce28ebb151c80a875d0ee2159a41bc24514ad20d6315882a9053254c1488986904b3d0c8ce882290230b5c6c1409982020262403c1331d810fe600e83f88faf038c63947c985fe3eec32647c79bea33dc0bb8e488f67018c0348d228087010c41b47b18bae02b2241d1ab12a511fe241847e8e7f3d742358f628e332f2c487470d992a192a36dc7d71d3a1f5c6c48de08a9b1534748468f8bc23172064c9531342056c36280c90f92249a31cc05f0069182e7e28e9a8c0f18a43158b348b6316c481a8d2a837741cc0dd45e582962a222f1cadf029627722eec4d707e9157630a8894879b189c1e6455790ea36cc1228aa88003000439f82b91c21152649983e112690da61b485488213132c08445499252091c4a144b593ba05144a942c38df61bd433787090586241485c44a5863e0e140614485823a12921c6c38d1185117e322864113090e661ef8b2685470c7c421428b863e0a8c1458399097d0f3625a860f0c2233e42b54369849631220c0c29103020da2169c5db05a60092176c3e70bb60bb219fc47312010bb619f83e70cfe002431982ed079a1ccc4e943cd867e0bb4108820b090a0f9c33f80090ba615941c8882710321a0c2ab88c885db152419f848507ce19fc2e986330aca0e441c9855d0032117c38087990d2618ec05f87ad03961e2c0a08153079a43fc88784190bbe331418d85dd05da18bc55b445f89420e4c1c888250b56117c2f1900d02a6072a22fc1c70d26117c22e86af1051178e22f8dbe873b0e2c1ce828b107222f432645dd86360bb47938ac08aaf05cc09b85568b430d741d842998a4a0a62242c485102115768d98b468aaf1c045ea45498c663792299c0330b3512161f3833f0ba6146440f8215101622bc1f1848506c5149e2ea831a806700cc46a4435833a10d40aa88351b25135e16b901e824b454409281c4897707bc299437386e6135c383449b84aa009219fcc0907ce176c2a484bb0a4e382424d81411e260cfc5538ae28a9312ec7048565230e23fc06a88451455149e2e983e689770f9c2e9831a893738244568ab6880700c40d143e7804a08f462a43d997623c4a1e5c3e109750d5e13e843e867f189424d86090c0e40f2185c6451042255a172c99f134a0f6c4c842c9944e1b6a156c56513c508ee2ae823a849318a43d8424188f61c62119c15305c9061e06e88d28303092c386413983de1f1a08bc1ab0d1d03ae0d58116817b2c2c63540258272009441f80bd01d6061c16a818104163c3a0c0c139004a02f4075818704820b541648511062220ec17b8633113e) (q (ReplayFast.packedGroup 6 0x130c2858f5b084200fc1da8157023a01546cf81af04d20be47af844104d63d82008c1f1035603cc0738f6303aa04b4081888500e610847ad8f591d4e1cfc7ae812d00c6132c0588d9f00aa00440fd8f8f23a9020e006807303f211b439f8f5d013205ec7038351025a040c01084cb1f62025c6cf809d00aa22442aa8ef9110a137c7ad8421007e0f143988675010614cc2d840979d4e1cfc7ae8f6303aa040c0d78039025a025c0318021110a03ec7ad83c504d21cac0628f5e801b01cc0fc846d0e7e02647b181d502f6381c1a8812d0206018c010809f03d6404c202800d1b3e025406c81ab03fa240c79d84e71e961a241748f67011e3d82006c09f11be07040068395116207d206ccf5d025a00e406c8f5f110a03ec7ad90e3088619a206cc09503d604b40318021110a03ec7ad83c50e56031634382db0225026603981f908da3d8c0ea817b1c0e0d44096810300c600840628d9f012a03641a6831f110a3d6c07d84d11eba1cfc08380991d4e06a40f581f70227223c7b040999ec6075408181af0131041e16d86870e560f1207dc12d110a01cc268842081b303146cf807303f211b47b181d502f6381c1a8812d020609148d9901309a203cc7538f5d0e7e06bc1838099813202c67ac8039012a018c01083c50e521cac33c868701620b8415883131e9d031630f807303f211b47b181d502f6381c1a8812d0206018c010805501b207c40f58ea709a203ec06281590bae130c210801881f71cfc7ae80971eb203cc02a809d0356004411b8035076603ec203872b0d0e0b847a782c710720a9a07dcf610842116c89a40119eba025c7a582eb07fe479c345801300221cac8a98297080e0ac47b08fcb0841036602a809d0c3e11b41a8812d048a0d3418f832106a613447ac88df02ae05741d98f5d0e7e3a9c2618233012e1084203872b23ce1a1c7a582ef02263d9a04cc8851eb501fe0d98e350f7d00867b080fb0236043c08c81151e9e367c7698d0d012a00e40318107013208d404086cb1e2218e47d1807f1eba10840108579040a19e42da8f4b120a0b747af8465229901fe03f8f6702363d3c08a8d0d021e367c08380990d963e8c08c8ed30c7208d478880e501c613340a8859107aa3d8c7ad84d11c1617dc2d983b30792396c7af85b709be110c2338807084e381c3ee873c8133041c03f8f67022a0464769810f1b3e046c7a780fb01ca038c335866d221a1c8433c80d90c7208e470382b51ec602641868f5b1eca16441ea8e0b0bee0ecc7af85b70886119c213430d89860efc05ac05d19990266686806300720254210873f0986017446380991eca3d647a580b51e221e3c8d18441035606bc8308f3b1d4d02d64328579088214d415880b4856b343401c8539099a108402e8f65091211043c780b51e220ac415a85790a6a3d2a084c6491eb1036608c8ed30c7204241868f5f01b20eea186c11b02323b4c08a807f1ece041c31c8109078e0f547d5893081b30464769863901f6046c7a7810f1b3e045468681070472381c33886bf0cd6018c07080d905c20b747ac8f4b040206ac0d78ea7025e3ce211cc6710d7e0f5a084cf5d0ce21afc33590cf020e01fc7b381151a1a018c08c8ed3021e367c08d8f4f01f60424232873f1ebe133c72d919322163a9c08f914b0f1904263358727221a02647a58407078a438c1d98f5b1ebe113c3b24107822a3434031810f1b3e00e404a81191da6046c7a780e101ba0d440bd82451c0e04b426884cf09963d7439f8f6303aa0c34083866b221a1c9c4638099078a101c7ac8f4b1eb60ecc084823900ba00d2186c1151a1a0464769835102f6381c268812d060f2214210410780c6045408d80fb01ba020c491859b07660c1c860407f822a34340878d9f0072046407d807f020e3d8c2058421061a0204236c4cf06a10c362058f5d08da041c7b1811b1e9e0b8c08a8d0d00c6043c6cf809502323b4c07d866b061a1ce40e78ea68817041c1ddc4cd1ec5041e03f811b1e9e0b8c2ef81151a1a018c0878d9f012a046476980fb08de075441687390e56443435c83bb0842102c0838e0707af06cc100410782323b4c0ea810f1b3e025408a8d0d08de03ec08d8f4f05c601fc7ad8063105a44342ef872b07761084205810701ba016c2688e5b09921954117811f006a0f1c7af83d70562424a205c115023213441a843bb9a1a19841a884d108163d72186c66d0cf219ac03f8f5b02363d3c17181151a1a018c0878d9f0072025408c8ed301f60c3446387391eb2074472d81350776110c7af84f921b606a40d5858b09a70db47a543bb816a02cc15a81ab1e763d2a186c0fb023604540878d9f02323b4c186866d0cf2037423684691eba3d7c1e388f3239211042c38e0b1c0e134c333858d0266166a186c6730de63d3c1718923061a3c42010c05f00723e8c2bc83bb00420ac405a851f0882381c2618864820f025468680630e721bb47a78923020e3c4203fc1191da601fc31cc1d503a23d8c20ac4cf1cb501fe31c8f5d08da046c7a782e30bbe04546868063021e367c01c809502323b4c07d80e1105a45348868679082a28c403f8351048a381c0b88884882b0454686810f1b3e0464769811b1e9e03747d189230af2017c1dd8031082a16ba1ddc3f7077611042c38e068c73046c7a782e3022a34340878d9f0072) (ReplayFast.packedGroup 6 0x439c78880470cb2088403184eb1d4d018e034803f1ebe026c0098e0702420ee402386590436000c76984650e76109c2db842509ce00840318f5903ba0dfc1af8e692065018e1b69006808b00fc7af8f5d1cb600441dc8465002e004c703812100d2000c769809b001a00841e99193235a3d8c7538f5921ce3c440238045084e1cf432d821b043e3d2c0f082fb06da397c1d382cf07e90116010809f011200fc2db804480c3004c7038121007e3d7c1dc8465001a0084394872d0e76413421383d3232646b42db8f631d4e3d6404f8089008b106c0f0836d17c5005e0098e071a1a00ec0088e5b024200fc7af8f5d0772119403480031da6026c0068f6102d63d9c0308f6303be0f4c00b86970d3e086c39d8731084e10342db841b0bd23a9408280fd1e9e367c1638e44807314f47df40119ec2110400181611da5000e7b080031eb601fc01f8f5f0026381c0088d9f0886161c33d867921ba01cc01c8f5c8023000c0088f5d008a1abc2104011802200fc7af807f08ce075404d84d10072396c826806500c64662022c01100fe075401f8f5f008a060c43a4073802200fc7af807f08ce075404d8069008a4532031c1031561004606880131c0e000c7ad8049007e3d7c00680111cb6018c68684d11eba108407d40638022396c031812b1e9d018e01082e105ba0b8c7ac8f4b1ece028404740118026381c3df80631a1a02640084063a09a19c486e86bd01a2004c70380031eb6012403f81d5001a00840398081084211cc103400380fe07540098e07001a020c0018e5b0f7e437435e806301a20802031c07f0006396c0098e07024200fc7af846703aa026c0068ea50caa040c7a7808d1a19000e041803f1ebe01fc23381d5013600348488d0d00c6025475381eb0006139c48181a90162238429680d7802a1222058c09f00420b6c07c84771ece0bbc17484d31eb1000e2688f5d2122025475381f9000600fc7af90911a1a040c031808300fe119c0ea809b001a23848a6852d0e7610942208488800704d40f5809f0026008416d80f908ee3d9c17182ef05d23d3c7ac8f4b1e76000c0e540959a1a040c0098e07010600fc7af807f03aa0034274818f234a1a52041c0131c0e06ac0d986571b3d01fe7b08f6300c3008423a85e6808b03fc0818ab11b3d00fe022803f0775011606c8d9f01063b4c0098e0703663d840588f5b009200340228441142e34342108060807f020c76981d501b2367c0098e071ec211c407f800d0042134401c8e5b0d2e01fc33c852d007e122a041c0210106367c7b0847108a614fc24740838106029404a80131c0e00340108d0d01fa039c0d88ea701ae11e41e384cd09a21f3c7b18e5b05b604840ef8ea508de3d9c1ea8f6481af34340588f5b0026381c0068f5d084222343358727219e0f1406b873f0ae61052073cd0d01fa004c70380b11eb6012400680211ec211c429f80e708420184220848e81cf3d840098e0701623d6c02485c9099a11047b180e7016503ee8c4808081cf19ec86e80398026381c00684d1007103668db8f60816300840ed8f60813307440098e07036600343df90dd0d7a0eda022c4710042123201fc0131c0e110422985871b3d00e68758e5a8027004c04c8f61008a3d6c01c8d9f03863b4c0e08ea7039e004c0d5852d001a00846fe8d0d007e040c10186bd221a020421084730fa1011601c8d9f03863b4c0e08ea7039e01540d580131ec201148488d0c808b14b4006810304061af488680451e2208d43a58f4e808b116c4084039808a3d6c01c8ea7025e221201cc0b11da61c44686803901fa01147ad8013035614b400685950d7619e40598441070102c60588012808b011407e80ff01b23432022c0130042039c72d86cd008a0f440d5852d001a00846868f610a7e3b4c16f86bd0d76443433c8661016610842208f0481cf004c0d5852d001a00842678f630f0a34347b0853f1da6075410186bd221a03ec33040618cc203f461e40139ec2041c0098ed300c23d6c01086cd1a1a00fc5cc8f5d01ce19ac39383c50db21cfa073c00d01cd041e01086cd020d004e089801302b5044e7b080211bfa343408181151d4e044c08d866b0e4240dc24484910cbe3d8c2398f5f1eba1104823411b80c23d6c6fe8d0d007e00340838080822701847ad8dfd1a1a00fc0d5800d022504560308f5b1bfa343401f81ab001a0704089cd9f022602cc33d910d020e1982089c0210882110c0cc87d7111e3d7a083c061004210845cc8f6080c3018400983f9026615c47b240619f0a004e7b08489088212cc0068dfd098634347ad803f00260cfc7ae842100c21c9433a80e78cc202046cf81050c363d3a009cf5b1bfa343401080131da503161dc84651fea1982009c01317321082009c103007e0034040866b0cda433c391806107ca3d7400984d102d2396a006c00d1da600847b0853f018a1d8c10c40c5801a3b4c7b0853f018a367c0418d0d007203f401081ab0922122407b846308e611c423b84411eba3d7c05983b90cee1c8421385b70836176c15540d9a20a3b4a062cf6108ba03142448f60818b003476980b18a7e3d8204cc4dd02b5025e813853281070084048400d9ec2003450b8d0c80231abc6cf400d83f201cc1a884d1013201cc0fc846d1ec605ec7038351025a040c7ae800d1d4e020c008815b0966))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8414386d10eee107c2e98b2a8023004401f8b4901562aac5208309063619042fd879b0eee466c5a185d70b52122464f8dce802302ac5558a4106362d1408a806f04c21e2c008411594822d1401f8b4901560c6c55584a515fe3d0c3bc879d1d3502ae520831b007e2d2455585df0bc22d14385864d168606241c5806e807f02ac01f8b42815702ac2e980ac815702ac5a2862d14c100fe055803f05d902ae08a8b4305da18cc08a8b431556290405581070636062403740ab81562d0a08ac5d109b1044e5a2806f0c8a160201fcb451076177c2a2862d148210fc01f827d199103161f38b4881572d24062806f0c8a45dc2c08b44814f108c0c290851a8e448c0e986fb0dea1bf43c487590e121ad480a84f10f2206e430a849d093e0a4c14a80ab014e16ec23790ba821318ac3e141018496151c18c8291204622cc46b86fb0dea012433787890e121d2472085bd0b821c5c08081b108860bbc23481d921e1041e1c5864d107217b4290813c820b0c2412186d31c3503fe1aa80998c1e0d1a037c0ff013200ec5cb8a5d00de2af4184897f00fa0a1c36886f71dba2c3a07fcb0f14ba090c55e806f8bb201ba07ec63d1c39026626f8bbb0f6201be0378099177501be07e8bb7172e25fc587806f161e03fc3be875509be00ec1ef8f5281ff3fe42e98bb881fb02645dd88ab11762e5c5db8ba3161e2d5452e80ef87ba091c7d98a7a81332c3c3708bb680df091c52e404d979a2e445628895162d003e42880ff009a085c007404d80de41ec07f916d0a26026407088af01de45bc026863681df01bc8b68190813303fc07e809880df144c32785130c9601d4428839101fe144c1c9820d01fa1e6445780ef107e45b403784a70b86044a037d07b0a263104037807118d503fe28980ff12e641ea07fc0f50a2645b410a84090a9d03f6289916d0bb203fc07e81050bb613ec08380f508e210cc23e81a120f61944017801d0b3a0e9c80387ff05b1041e07e88510bb6175408340fd8a2612a4428880b01fe065c07e839122da20fc4c4820d106243dc46f821502120d72089d1b90871042627185dc820f144c8b680ff020a13ec21c8031034243d4070851507c60d8a082c4b117b2193a07fc513222e13fc32584af0bb611f42ea843881fb44845f7883081f702bc1ee87e3089a183c3a287711035039e1a38a8e81b3091c54740d384961b72040c081157103464dd8247128102f631580b9817202f42eb8962817302e405e89628173256c056896912b203441c780b9122a13842af84df12c2257c4ae832507b61f92068c64d0bbe193c2828c7b1f82258205ec0d1017a25a2068c0d105da45dc41d89650bbe24ac3168cc906ae09ea068c63301a102f64ac84e112c22c6405e40d189b225a2062c5c505d902f626f895c817302f4495844112aa02e44b1862707ba03144b287c90b5e04a447d40c58e060c6c0d580710bda0e0c3258489221e255c28286ef12be1c542ae84988173174405c40bd92aa25a41ae862f0616221a05cc4ef12b2138426f89610d862572026c0bd009902de1a2835c816728845098423140d02c662289be81331e6463d409580b636da047c7cb160d02364d09133124d02261c483ae810b00bc0cf401786d2005a041c8cb1e6d020641b8b8a80ff0e6c1bb4073842e083c5f0829d01f101a636288f480cb051c0a28afa80c71abc43540619f361eda023c29f070e0dd2022c2630005004e8bc8012807f18b45868588807700ec01f8ad9008a175460a4045807e2b640228b3315063df45b9403b80760d6c472861c808b1764608403b808a3054320803a808b305c59985d11822461c541403f808a011c2e2803f175101165b98b33008a2ccc5b980470c8a2ea41c18c13050a2a0a023cc150c82011c60b80611de62dca030cc150c82011c60b86250c8e1bfc44386090c1a20ec59985df0656294c159879e808f305402384a517522ccc44a8a82808f2dcc60a8b330c8201160168a828083079c8b8402d8c5600b201fcb330dba090c541403b9e26305a010ce330efe1bfc195861305e1005e4a78963048624ea009c313104e1e52008c79b1d35001604e80a11fc20014434400d876202dc1d6400b8a52192a001c00b00063b4c0108f6108e645aa005cf61142e3d84686800b084211640018ed302c23d82005c0131c0e00ec7b0800b035600fc7af8f5d077201a40018ed30136003406290e301a6367c3988691037e19d475380851a32048c0828659029a3d3c11f8f1100ae1d2a005cf6100063b4c29f80031da6002c0f280210431002e00b80110026381c72d8121007e3d7c7ae83b908ca01a40018ed30136011434b873b0cf2109421384e70b6e002c7b184e91d4e011c0d581bf1b3e01040598101017219647a782b104360a3c7228f4a808f000c76981e30346007481d400b9eba00fc7af8e5b0022011434b873b084a139c34e871d0cf2430c0018ed3004207a4023800b1e9601843248f5900c63a9c0d186ef003a00c4419406385ce075c71840618356018c0308ea680c706ac0018ed30026381c04f81bf100a367c7a78041020202ca030c0031da607a4010800b1e96004c703812118e20422023cf5d007e3d7c1dc84651cb60044030840d008a1a5c39d84270a96109434e871d002e004c703812100d2026c0108c7718f23d9c20d85e90b06) (ReplayFast.packedGroup 6 0x78681180bc835f137436241a79152186412b41a1828221da0cbc243128104fe59789eb015e2aba081cb5b0cb903063138646804718ec1768023107502ee1c38b5b075d02ce00d86d6814318ac625409d832e004204dc8cf0f8d025e26f805c80bf176c012405d89ba001c2ec85db091216d402cc35d1fcd00f6419840306e9001e00384a1045e17646a48258800f128402f84c5012e00f425080070b3220ea003c09700ba15fc2ec84df00be310c26e855b0bb60fdc02c8489027e32847bd8f471f86001c6e240978bb6017c2ec803d0baa128442983c30989017e04b85db0bb2128401e8e7b09ba12246c5805f09be1c442da8b6e812f017c2ed85d909be16ac26e84890e22130c5b7405f807a165c429405d8bb2137c2da403d8bb2137c04d85db00be128402e84c50646025c53681ab09ba02840f083451fde1dcc2da880f1e163d1c6a5803d1d21026e266883e80bf017c190825900ae1f0426e80a106660ac40f083450b6a12242a6405f863e0c8c2ea805d0452069c26e80a1094200942628157023a015421e85b509123c2c8078ec91b8a06bc059405d81420c8c190805d0ff2017c04e8035116a0fa41df86af09ba137c24485b503c20d141a183411a96403c7fd90091e163a447bd8103013611940bc8b7e80bf1374190832300ba1fe418f861f0142130c0e5852309be1754250826f00be0c846bf405f90c20f442ed85d90342009462180ba80bb0f440508323063e187c2ea84a10bb213742ed805d00be016426f81a10396310c25180250a4609bc2b180bb8db6281c059822681430c8418f85d50142006c05d805f00b20a0439982d8817702840f180bb01821a620f1c31f0142137400d84a100ee016c0aa8b5b10da0fd2050c4dd0142187426f85d918860c8419180a1006a176c0fc831f0baa0d0c1d4903b006600942b185b5024e32bc54b40a18bb2176c26f8815063e17542da8dd9074e0ea405041e1891216d47f3413f825612247a38d4b1ef638dc7f3827f0752019c0bd8f0a8143028c050809f027e229c7f141df8c8e365c37f83190662298c1218ac283bb222432341db8c8a190c60788db175d076610583ae83af451c1d841d38dba02f20e8cec10bb61aa20ddc0af0375073e37e876f131d026653d86fb0ef6026422341c1848e0de20dfc645068d06e629e87a080cb245c03289ed0292277a0d9c5770b5d06c60fe8dd08353091c1f0832e8333066402241a188b212220cfc3091779066617f88030755065e891806e832300bc0a981310445063e09386b100cd06266608d26830f248c5a8811283073b4476d827d1dcd05de1ef8ef682d305241614165a04601ba07dcab505da2ae203fc19d00fd02f605680bd09c201ba05ec0fb08be02f42b440fb81f617444c040fb8c4e03ec4bc8569067625f207dc13d0c4e059448c80fb0baa25120b2c0bd02ca157c4be856882cb05942e9898482cb02f40b48165130505a60bb89810306176c4a281470eee1e6c0b4418382ee2604056897909be0df44bd4177815a190438585df09be25ec3148c5c82d31804184806682cb190434741599cde10e20a3d19b00cd02b64c380b9015a26040a388fe815b175c0568986829b052c123833102ca0e8437e413d827a05344ca80b902b225ac25289770baa251c033816184861b720acc0b9029a265400c80670ff6264c14285d5128d05360ac896b029a019c0a889471d361e6c37b8e05017105660ac814d829a00620acc13d00320564127899282b305444a380671d361e6c3c5813d04c212944bb414d827a177c2f0814c82a3176400c414d8e16264a0a3c24700cd04f6283899682471ddc1238d3a81a70e740a381491385019e09e80d3028204d449d80671266189c26f89350a9246fc6758123079a24dc3b48017001e24e42ea8537127e07e43208e78827b019c05c89410c6208f401240d381a6250426f81351276019c05c89350a920b0a069c8fd0171019e0a680b9026a24ec12580d3125e0ac409e836f125a322c37f83170c4e019c323893d0c820e0c49f40d3817204d4069893a829b176c494413d8ba602e409a85db002e32cc36e892e826b04d42708129927204f449a8113025224cc1ed8123064904a609a813d025224e42d489350c5215a42ff8643126d04a62eb813d126a04d409489110ba224fc3208feb125a246c05c4129926624e409e89350c52044c1ed85d10bb224fc49480a90c8224bc0948eeb0cc504f626f81358f622502099c87b104504b62e284f68073046401c41298c820922091c629096d038607081868243052c24b81850d9e37bc6a34113822628e408d806d1262129426f8a590d82299a089c1130237141c539411380da292426f8a6712623c2451c40ab8c561e9412188e6802300440558526818b16bc7f540ab90fe02ac08d81131686004431985db0189044e0558113049e29a45a44113815621fc089811b91762d22089cb4501561cbc66a81128157004405585d9168502ae1768b490aca2c740558b2b09120f7426f811587e63bc2055c5db002100fe0bb8e908023290458e8011015600fc2e887e081573264008403f81562aac1848011007e3cbc2e885ae807f00fc38d8f34807f02ac5a2803f16920d6c57f8803017204ac131807d19f902ae01f8b49163a00443fd8a4115560c2405c8a4100fa29040088aab1686)) (q (ReplayFast.packedGroup 6 0x2262039c1e1053a18cc03985a103bb20c418881dc83c70bb404c83d883c302640f082ed03c60e2c1ec41e383c20bb404c864d0bda3a3a0f0c099020e45dc5074107829e041a0eec51d10b1076e74f88308133148446d81db0ba6009411e87b1107e0bb48b788e30131076e41f87b105da236c3f4416582ca00420e9c4891a9506fe6cb86190691008e531802314bd06be59c81af19522de40df807102da0a1454441bf967206bc6548b79062e41b42ef8c7b06f6003c60787bb175e0ac44758c1d13ea406c118870f0a961e240b6901d0e0223b45fb41af83b6222415887a70cde06bc0df81a39072390c1c588db0152194c295803d8346337c01e41bf96720ac44fa8275151106be0d78b39037e2ebc7f68a88837f076c59c85c516f200b454441af8dfe076c0ee40a7844a029a0d6c225158d06a61128658834f089484e41a5980e2b541488ba4833f0f8412381a90c2e18642b586030795065e3158c5c832b09dc1ee8398831718ac74341778486067a043c63d16a101fe26f856500fe062c043818b0aae06041ef856d0efe1b5437f8177155229d405c41778302155c0bb87fd1296381445d896e83172a040338a3f0302155c0bb407f80fe137c54081811632050e2708a8a80ff060426f807f16622c64270801080ff159403f818107be091c2b6877d0eaa050c58c8ef7056e1d5c4d5891f017a05043ea90428303141c080415d81c603943f8414786222062080c10117c904b665288d306dd040646088bb1636137c5e8898d00da3c245af40f382c60322068c8f7086d032e0a4889e819304ac1d840c18226240440740b19a2634fc2c28d50815b0c6c1238c38813318c44438645162102362f08a9e811317945234087966201fe605807f037e2e9a03fcc0b048e01fc47f8c0e80ff01fc2528b7080ff0264605407581e60e240ca8089038a071c87d8f3f06e901a61c58651010e1fb202ec00f185d00f60d281a3003a00f2028c05114ca01d406089bf0c8202e431587a70f1201443e9816d0532236c87f84d511ee10e2028c05100ea268406089bf00d2190405c862b01621e9c3a3878908921f4c0b68be100ba1c04046843b01520aac41484891f2d01d62eb85db137602e44a980c11e0226fa034c069124e26a406089bf0c82069c05c406980ea03044df8051015220a405e80b900d210644d4862b1c76216c3aa876102fe3ebc4d984e900fe07e4217407f8172014406089bf00ea02a405e8829136e216c034862b083205fc7d789b309d238ec3b7853080eb17642ed89bb056201a420c89a9018226fc05c89a101620f8403a807f015a12a46c8407f80d2106405c885b02fe3eba03ac54703561064320862b051216e403f80bd052613045eb87df0f360934123884f0bf901a603a828900d226a406089bf0c8202e431580c9114a249a064c0c1137e0a24064816d019620342ef883b17c20d74894864b1042062c1de847e819723c42df40c98a9617848804075817201d406885d900d101d605c86dd015a38fc485406992a602e40cb80b903a603044df80b900a2190431580a90d8a20aa028c0c100a2040401b800f016201d44a9808d09ba1b140ad80c900d2038c07280cb021a10ec00f8e151c020aa41598e1280eb0304080800f016226844df85d91376151c09e83dd0f2e1fac2b34037801e00dc08089a100a202e426e89a900ea176409e895300ce0f6c18482431e52022c79e4075936613744d480c1020202c410a89a1137e0f4483084451df630343a1403789ba04b40a089bb042a04044d080c1137e26a41f08037014a071c0bf8075136641043a68c2080eb04040968c410182143c03a8c6b101500de096810118820fec4dd89a113520f840a082150356014429680c10172051c2e68ef9224a05746c78cad1b3200dc1238208828f268406089b30162112c820412d818226fc4dd82150202268482181c5014a05fc0968bb3012e26a40c089b30162051a0c0c1010a1e12a4405842d0919051e1f0875f184104b610a81c502fe03044df89bb0202268405c8953030232cc0564101844a03044df80b9101204b42ed89530bae26ec0a38cb30201051e05c80c1025a176c4a989bf090632cc19880bd10521bec37a83190cde1c2472088a306c904b62ed80c1137e175c4dd81af0172254c24183310df61dec0a34051825a176c11e80b900a21dfc37f81e100a21dfc37f812d047a02e41668e3f191625d2028c051137603044df823d13421f1426e89a8825b014412a4101820202f2028c05120e203044df8641086a02e2028c23d0172078405c85d9047a03042eb85770656322c18a8975070a38fc0968b6b058a08ac890805100ce0b2c0468cb4818303042e889ba818302e42b281e303ca25d406080ad0baa120c68f86b30dca174c2b2848312a60e2c49380b9134202341608bbd05120c141ba89670fd903060f2897503c6249c0f385ed22de19341bd85050172030428c89b681831914315907d10ee03040d687132261079e05c81e512ea0c5c0f341e5817245dc2e2816d017a0c64868894083c702e40f180bd063207948bb81e782da434403341e5817225d42ea895303ca05b4142894083cb17544a981e3017a20342ac85ed22de19341bd81e5104e11fc23d83ce83cb02e410882a100cd078e2b280b9071617144ba83170baa120c7f48d4d02d9) (q (ReplayFast.packedGroup 6 0xd7c2db8073003217645ce85d7022602a45528291061213840368489190e373a054c113015201b40cb40a9803201cc2ef85e10e162b3444a8b20810f16dc01e8113003217642eb808701520c9c0d140a996a62c2455d8b9113f202bc25e40878bb216dc01e806d010e02a45a98b09005a2aea01ec15100e60d6c1c7803c810f1384039c5070032175c0398b9f02a22b440438a03164a2f3c0898fed0d5605da039c15115a22c9403683fd0cde02fc0398b64817f05445688b251c7e0a2413a8112810f006404385d117e1021e05f8b9f010e16dc060c5d9015102fe592811302a205845684087810e02662e88018810f2fc40438b9f164a00642ec8113112a2b42043c38b1a8632941ae4073805a046a034c0690026138460c4069950a004c60c8b35007601cc5ba831700d200644d2807d00d60414505863d15b629b42ed81d280d301a44108baa80e7004c60c88e9117501a601d8b350c8a01a4282864b0bbe065a035c1cf107901a632286070cc5015e02b856500320f7c18d8b191432053454a4057a25e0c6c07f8a86809b006c3f640398036279a019caaf0636225c2a58a5305121d047ee401b8f7600cc00d802b812e068a00dc4e50003000441c853b006600e40b184df104218f441c81a3099a17645e2400182c6000431f802b0072006c26680690066013403581b300ad01ae288883b1a2a187202bc7c904be1ccc491404d822604d45a88381099e036a000c069005614ec00d803303f20e941d4835b0c7a193425f87c9099e177c17e804d0702042c2bd81270bb204d4000806b145d0136015853b006601a400d83a506b6133c3e48f330c7a0ea401c84cd101e030409e812710c6131c06885d9187e013470b80570f5501a601584cd007200640b18069010e203a015c64b003620fc12f864f074a18fc0b1802b10b2120444e827902d60e9c2d78577069e061a015c64b113a006c01980e50bed006e3648be10036192c32785f3074e0e9405f863f1696044408c802a80372f8400d8073098e19f2039cfeb0b2620ea00dc01b06b60e3c14d401b8a761b2404c864d1e661e8400d85f500e618f408884cd1d7e01a45b740738d92006c2fa81110c7e2d2c015c59100e6006200dc02b003600a426f87e7065218fc5a584010b22058c5c340bf81f237643cc4099874a2d2c00c853b0912058c266807389be2d72019c03317c215648b791770bda19341c58073099a169a039c3cf09ea19f2030c9eb10ee27f2019c5d10066018403980130baa020e12a808280e700cc2e885ac80c300cc2e885ad074a19342f7803306ba20fc0dc85d100c2175412a40618066174400985d511963d1a019c5d10d9200cc252838b1cae037c41c882103261f24326873317d2205c29d863d0baa04442678255024e019c26680c1050600fe71b803f1a9500ce2e880c5006617c436485ef0ba2097c7dd873317d2205c10b811100c20e9431e864f0206049c26680c100d3137c1f940618ba21072019c5d10c9a0e9420e402781a604a2009c7b10bd60264013801305da3a3a013c5d3093600cc00982ed013201842ea802703f2193c28280970926176c0088c1f180226d4616868d0075009e03080271d3e0ebc799883080c30e2c00981e28067009c04c881f042a00cc02f80611016146c41887ed057a0eba030c0270066017c10a881f013214e4034815d1312216202fc81f01ea0e4c0ee81d8806718cc01380130936013c019906c809f0e4c8b181d880670854039881f04ca202c324819a8027009c04c8511071e20fc41d8033103e08548908ca50ea601cc4188013093500ce013805f1b8e013c013883f00c2082c41d821100be144431985f50bb616b4012848f0066439c8e084cd16dd0186027802710760e3c2888e9f00e60182027c05f0c761ed43b787ad0dee20fc282802710760e3c28880990936234c0278dc701e20ebc0398013a2c6004c34980bf227e033a02fc63b0f6a1dbc3d686f7107e141441d80270132017c04b88d30d0a013c078883b071e3a7c1d79163110204343dc405f871e18741d580dd01d2409c02f8312809f1f840b2403d87563f8414640278132009c01e804f0baa194c4ff404f8132035441d804e81ab009c8a080d501c2009407d8103a32e00cc6408b7716dd03ee23b91ae81c3176c01e40d5813201cc01380d50bee144402740d58baa00f2039c2f70605013e17683d8807b0264013803d05da238c31286350f5e013c8ba8b3c809f009c01e82ed11c618d43d7804f01320bb4312917516f9013e01e82ed004e313418b88e301aa37cc00b403d995200f4039804f107e0e3c08183ae809f32a4319849b009e1214272404f995218cc070905d00a6013c22b40e1a282144401384110c663f9c24d803d195220ec41f838f16de131c272830107de1fcc623407380e6126a049c8210b8a0c7c1b8407390760bdc1c780270ba612fa01ec83b0a22009c8a0802b0036096c01280930ba62cb2013c1e1195201cc0f08be1013203842f68027071620e4340851d0079009e04c82ed01c217b4612807303c203ec0f3802716ad079e779889a804f18943d387890c8e1c4c1488519004d03ee3198ef301f5038683681e080e7078414e8be101c201cc83640e1871e1d4c07080f905a637620f2c29d17c20e2c41c8e5701c22172039c2ed013217b461280731de6) (ReplayFast.packedGroup 6 0x50e0098ad4827b004c597413b8026273a09ac01313b904a60098b14824b004c583411b80262ce208cc013152d045e009884c822b004c424411380262b7a088c01315d9042e0098868820f004c5d2410580262b0a081c013175d040600988b681ff004c55c40fb8026298a07ac01314fd03c60098aae81db004c51940eb802627aa074c013148d039e0098a56819b004c54440ad829221da007c01300a2033460e800f186a02b45108a9f0d4e0062066c013019a2f0c007802a819b004c028801306360c64056800f186a28840a288ad065a01ac37e86b5036a05fc3e6400f89ba004c00787bb1785003e009800f00d60c6c0568a2102423072056c013153e004c066831b01ce2f0c36e85d90159033600980cd01cf1eec0098e93186a2424757831a819b2f0c18d8af302c22a7a057c31f0c45020e27d806a80bf0f6c00c40378ac62abc80189eb165e3b5c37140258bb21384536805f010600642ed821506ba02bc89081d7024a0b5c2da8025024e063c01b805d14fe0a0c37840af85aa017a041c2d521ed017e04b84e10bb6085426b802507e6207c0e384bb14da00dc2da833517363f4c8098125069629f40669121095210b40ed405d80ba03ac073805d80ba236c0358b4d188645d43a880e880bb2efc0418c2f00ba017c0358a1d09ba03c45a64083969a2efc18c8645188603b404185db143a02bc4548c1881e3048460c40ed80d62efc3228b4d18861f0c3aa80e9812e2cec60c408381d2020a075c0f1177d03a62ed84a900a22d3404b8c19029203ac0ce8d351b221754023885701da29ba041c4d506ba16d4041405f81d214b4483805d00be41fc28d82a480bf202c4c4907f00be1fc2078cb4d11921b72057cc030c8a02bc07884190576341a078cb4d0c8a089c1e881a11b2502be3228c030c8e1adc035818501e202bc04b8aee81e306dc0fe89ba81df1f3403540eb90ee2efa074c00f194a07942ed806b171605b460185d518721e0c54d40e7920e04b41c5819a81bf163c31140d59fa23f342748eb281a73f0c7a382b91b89034606991be819f06a4394406d8a5e17e4300846f05c601b2065c00f00d5031632081be817f045c4fd814913c1020641a8ecd0101008e0118a4715362a7c51983191ee502a65708846812b025c04a4099a152094c2d9822d112101fe6a491d880db14bc29b809903aa069a035c0cb00d61104062801909be1224036856507ba0452036c06b003202fc1ed80a900da033c51f807f1459033e0358019017e0f6c06740bf8152031426f806d01a200645b88b3115ae0c5c05f8a808153031426f806b003202a41ed85d9181502a605480c509be01b40678a81147e2f9c7a940cf80da006403e80a9082e1cd439b876d0f461582054c0cb018a137c036806b01a200645bd801100760c5c0a480a8817f01f4082406d817e01b403340bf81a225ba036c06b0196110406280bf091202e4036863d1942062c2ec894a80db0314068806d169626ba05fc06b003202e407789ac80ff03440a48ec310e20c5c565406b818a1384067806b01aa175c2e9807f01be218400c80bf147e2cc403e8bd2817f02fc00c40df90c2034459e8b7d1e12302a03fc07f135903665a8801881ab01ac5d086450032033c5f98b29163e2fec53b818b0bb22b4a035c0cf00d6031400a8bf3165212244cd814901b218f406a8e370e22352a06ccb29133605240688b69018a006470e83811f9e0f7c5fd8b4b17fa01b453b40d180d6031406c84a506b60e3406f85d721ee0f042ec80d081bf031406f88ef1175037e062835b01b2175c30280df01c318ac2b440df818a21f445d40d980d60314252807f167a2ec431580d903f208546578c1e81b303141ad83b1060a031403f8b3d094a18ac5d88dce81ab2f1c00c40d1821a0dca03fc07f0189033e26f80c481971384062c0131682032c61380d9018a2ffc0658c2703020f7474c8b40819717645a08ae501962f240c58a8e81970314096803986ba00e2062c0c516822f242eb80e7184d031633f806a81870f7c00c40bf868e2c7c540406b80d6004c062406b80d602fc3fe88ba817f01ac1ad84df02b602fc2528feb019e0344065813b0852030a068c019138e01f407e8a171985032e00c80cb00fa330c357816304a1032e540814301961da44c740bf89be27942708011017202fc00c40cf828a052450440c5818a32a403540c598462d040628bb51426040454786df00a10316062806b063e0e1464282a31206329408388d0818b01ac0968bc900d620ec2ef85c718b901ae0c0801300d603146138b811682033c5728317192e3dcc37d8c2b0ef641541ee85d317fd033e009806b018a309c5c08b410bb62ffc0778a8e818b01ac0098b4117020c5c2ec8ae5151e0064082807d00a102a61ed8cd680d7138426f801900fe02a403580b9123e268c4b789ad062e24841ed85d7133501ae26f801900d6279405fcb310d4e28fa035c0bf138e01ac52740bf80fe137c00c807d017e27bc5088317020a17644ea40bf81d606c435086f70196208c5b840a980fe137c00c801116f600ec4d58c1f062e3b0c1ed85d717f102660ff8536811300ec43c8010810f004c04440738026232a036c57f033100f645d838f01d2174425f401982a2044c039803d00da021c00c85d116c600b4567408780e6026418d4073810e)))) (q (q (ReplayFast.packedGroup 6 0x59c09680130012001401181470056044c09980fe805702ac76680e68047190c0a34013801200140c0808f0026003c0438285070605b2009c009000a023c0c08641005a021a004c0f1000a222441c884b008a177c7de81a4800b00dc01a80230bb6116426e80770ec600ac26f8009028200140af8013010206a40944037806a008c22c845d08a2137403b8153006e240436c8972806f1d8c26f81670942071c0ee8045010500d601184dd091100ae2e9802a8047008c26f80090b6900ce15690048047137c00280588013137c002835d0046002426e8d87171d008e26f800506ba137c0048051094213142b883f109ba361c244800520ba387406d8d271f6205ec09b871e801b134406c40098bae137c26e8489094200340a980970012016c01a80991fcd003604a80098bae137400484df000a12842448035191a3cd42e8800d207205b404b803321da121c01b818f03d5003626f80350912323c00488d5016604740a0800509420c5430f813106521fdc2ec805503d6365c09f40098ba213740a981550046137c04b80050012175c24484c3039a00d42d98097000a00241468391173a175c26f870120ba0644006809c806b137c002835c8047025c67a40138c8603ba003c5e1001d001626f8023000e12840288013006a001402984dd07d60fb403081b10aa2172c12e839f04a605440858193022e090c7904061801e19040b685b31a96327c03e808d18b9001600284dd002600d401180070942175c2628157228a05c409780850aa201cc450807f03b500d62e88022800b008c2e880070942004c82e8e1709ba001c4698023094213140a081530bae122445080050ade16cc311823b00da00d4030840f01b20d141a08fef03de04e4077406182a600d42078232800b00140e64013804612841f88d17004601842e8801280c3137400f800700c1004e01180930bae1374003814100aa003c32084890346065c009409d81b23e2462f87a90331024e01183f100ed01fe2d981c080e7128412085a280db054443b810080c338fc2e2809301760aa2011c4df000e13740ca8061015e01b40a9805102aa001c25081871d3e01fc388807304aa027405b81fb004501fe00384a100fd061e03080af00da001c0aa903b030d01fe03f80730b6a3cda0c3c05100e609542e980238b6a008c03e8d0a813b01cc12a85b517b501860368141015e13740308051188620fc28280450c863ef43d2876920e2422c04e40af800e04b2036c4df09ba001c02e84a1098a01441e880af01e20534088818702ce041432282b7160a1da43cd806c830f03c40288135030e263c3ec876a815f128426283d109ba014402e800703da00440f880af02ce150c07585671f2a263a0f8c05d0c4e04a432281a9027a1f7c6e782b9208907b625084c507a2017412590550efe1bfc19586131dc507ae2448db083cf192c2f98858834f069c07841a9835203c20e9c14301ea04f444a81068383003c2448f9d201e108c0cc40a38146076a0dac267042a071c6da880a832b16d4244807304aa3d1a0c8c20b1199059e410835d03220e2c41c85db009a0c3c1888e57103105760f38fde81db05742ed80ec82bb0174076815d02da031c0e0811a82bb05b42a280c701ea032c26e80cd092e059a076cb83018e01740b6854500e638cc07687750ece10ac1bc8ca9024903b602e80ed1af603a208dc025003603ac08d8888821f06cc1724087810e04ea086c0c3032a06cc15681451409031e26e80c7021902fe05f80bc821b13840ae40c7828204340128215038a06d48218541021e13848db81d303221174063801d03d5074e10a835d001904362708141042a410c0e9810d0d45074e0a0904303a6138440f821503da00320f7c47b03bd07b61ae8517072d074e2708025042a0ebc1898141038a07bc8bc82f31a8621bc26781ef06ba074c1ac832303b907ae0ee81e0801b0ec408682d5001907a66a788dd19d1046e06584e30bb6046a0bace7302ea3bba0f3cfe509d23ae20f0c1b90105006e00d81290c8a07843d38665008a14320f2c16d1e8603a20f1c83f024a45bc0b6801b0252193c1bd833d01d1059647b88c48237006c09481850baa176418d805d012e04f408d8165092e1d720f0c01b025203ac0c285db027a19143de8759012e046c2ea8a6a8033104c00c407d80fa00620efc4e708750776273870680d713f403541db8a0201aa0ecc50300d5075e218806a83ab149403541d38a1e01aa0cec19d00d506e6254806a832317143f74085810a0642027c025009d00ae26e802a807b093c01e4075841601d20dbc4e1002906d60f688b883671594164401b8bb6006a0a3c8db00d5006e0d9816d02a2006c41c8be1028e1fb20d9c0e90baa003c2f0854b03660cdc09241b38afe0a2a0d8c551015d06be19d806a8353175c3228c431b9e069e18480e8834b1e6c74d80e8834718ac09f8c4e8343090c08c415991ee0562022c52100d500de121804501fd004e009803680bb004c02e408180260202011c013004500ce009803280c3004c030419b802606ba0ccc013034904fe009813e811f004c047405180260142046c0130119065e00981de800b004c002416d802605b20c9c0130e31063e0098bea830f004c25a41818026178a0b2c01320b50586009856282bb004c36241518026222a0a6c01310cd) (ReplayFast.packedGroup 6 0xec4079801d09120eb417a80d909a2003401c816f000600440334003800612240c4400d8bb2003200fc3ad07620bd4847801d003e0ec4045800507e63f3c136810f00fa349a00fc3ad07620074851801f0702072a00fc007169600741d8808b22f20eb485180050396310420880d8801b122400f800d19e1007e2448005021e3f3a00ec0050036005403185db075a0ec417a837b001645e418991630e361a4c02985d702fe05041418d4701b202f4268801080371384003400b8016133c41f8007003a002c26884cb003e290c0148a450b52006a014c029063600740059013000a28f426784cb0bc2152c02591010f3610643a781d9007e1152014c01d003e290c00584cb0aa6188c09b81f302e5007e0058005003a28f426780c3003e2914109807a803f002c809801f0636133c8b7401f800a007451e80c30016133c2658d09092e01aa00ec0070016133c26880b909c2001403e801f1fd621548098d3f1a96353c67484890ec611ac2208173005e00a400e8031026e175c1fc8d39076a01042bf84ab081a1ca439d90471a8a11c47b44041800e002c00f8feb09c202e403e88551a961d8c0b984890bae1ffc01491270086386200fc00709c202e4005807d09a2132c31e80f30f66349c69184890ec6007c0b986e7026e330c2eb8007023e18f4002841d07f21ffc82b80df1a42340c6968003076a35dc024821d019d007e1b0800a8037167c81c400b800e007c05c800b00fa013c0b180551fd618fc6a58041074a03dc2398477003616940588b9316050156003820b09c218f4693804108e611d423884db1a4a06e4256884301ae0772027c007003e02e42708a6d0022015400380b9003e29b40088e9f001613847f586b100722d840278043024d013e00384e1000a07442444039800a26c2005c01f14da001c05c84e10072002c008804f00ab18f41d8871b0bb61222027c005188202e401f80b5173500fe0028a3d0186017c52185d7147500460038271117e18f46a581791d21002e0038039105e007c2708011042206f40e1803f009e18f402a80ef00161924409847d02b90156003863d03f20eac182857c809f001c00f81ab1fd618fc7488dc51d9228d41d283a91ff63f0c19c818d1ef644a47ce403f842220bc01f4039905e007c05c803919e2036c108803f82d6002a01cc007017218f4358803901ee00fc020c00709c2240201cc007017218f435883a5003e20bc7998190803f001c27080b9000a056c01c801f02c6013c003863d00fa0104667404f800e02e42708039003e18f4002815b01a22c8c71b401f800e02e402780390c7a00140ad86b1000e0d6c31e84e1002202e4357812b2226285c82e8091003e038c139805503fa034c4e84055800a056c0c180d11be900e6003800502b618fc01c8cf1142e001c0ba80fc8073001c002815b09c200e2027c007000a056c05c84e1009e015401ccb2301b604ac01c4055819233c2027c00709c2013c0b18b23000e18f4002815b017201440688e3680a301f46a5404f800a056c05c804f01361abc095911320ba02442ea82d9003e038c2ed804d055d013e003863d0172285c3584041800a010418489130bb2176c43983f3091204348024041800e00140448feb02b62cfc30085050f4619943b7853703f2010405c807d0d62352c80984cb091211440f4806a808300144208839017d00e602083aa806f11847378812803709e4589867c801f003c06a401993e2000a007c845003200da004c09f0145001e002801b001e001c0d48008806b090c706817680130024094400f80a200d40a48007018a06fc0078643035d00d60cd81130037176c003c04f0036001c00286450bb201741a380cd0072001a00dc005111200d400386450576001444480070c8a1ef438487a50e0a1e9c3c3801b02a220fc0f1864f024a003c1bd831d06ce07940bf885703cd013e0028889000e191402787a70cca015432585df034e17f202ac005000e191401a88890575013e0038005009e00e4089404f800e00140cd8039815a014201ac04f0bb2001c0278039006a003c02e86ad0232001c06580c7004a03d409d8115014d013e01a800f000e013c0088111112a0462027c007001e032c02c829100b604f402780eb030a0daa027c00f00b6001c14880cb06be085402780e9061201843c986eb057e029402a40618196003c02d813d0846001c148835f04c240740b685df053a19345ce81df1f0e0e8c7bf405b800e0a4406380cb06be448c46186fb06f61e2432685df203a074a02cc0c70196001c0788143029a2e0c89184230df61bd405387890eb204d42dd82150c2a13b4279850502fe06d201ac5d5006900e608d8010806b00e401a800700b217440764059818e032c1af85ed053a35342ac917706f6230c14481650b9d00e600885d100e203b201ac11103421b74003402183aa020a003c035001200d4094810501f60c24121803902da0164121862b004201742e880070c150166309832b1b761bea01cc0390bda1744094810501f6090c02e8255068e20ec1ae8c6e8073058401c4055838e27a40ee4039825204140c580fa806b00d40838005020604a407d85d900ba067c0a48050806b00d401c4013808a004a029c0e501c603740c88a00806f3f6c75a84e91fad00d62528167029d00ae0ed8ed500d5004e0bf81d88013)) (q (ReplayFast.packedGroup 5 0x2a2000c007001600243218645003a031c0a48013028202f40ce801500020712009c00b001200740a48641000a269c00b85d10025007630986112162002a00bc641001600142ea89a68027001c00180090c7a095400b8c74802317642e880670c82002c002912f12a200d44924009803a17640048013001600440a48067000a031c0a58089123a1f6c43983e102461da43cd81ac8013002c0088149018e052c00f89b51002002405e8841098219943b481ac80130044063800b029226d4009899f003a050400485d5092e1d6c4dc40098006067400481c50392188416788f8803f0044002800b0292004c0d9800b0022052403382470dba02f40098f6b060a013200ec00b0022052406380070006019c1ad800b0c5600741848109005a41e43b789710f36142200ec00f1299004e00580110292176c2eb80128033001c002800306b6002c032802d1225004e0338005018e002c00b86dd017a00541a38872802306fc005400d800e000c31e800509120fcc1369004801300242ea85db033a01d4023885703b600ac0eb80f880072084001800f0019000e001800502b6191405f8c52801f0384005400d800e001441084e10006002c01d806f001a003c00880130ba22852009c0c3056d004600384e1104201bc00685d1000e1384002803b001601e4061805f0ba63002007c007001a1384002882100de002c001803b1392048403c81af00be29e2006c00709c2000c007800d1431003e007800d000e138400189c8801f001c270882100de000c00586ad001a285440e8b4b007a0a3417f8018801b001c00684e1000a2084037800b0076052c09090af0bb61bf40008755075a12e41bd838f092a351c0ac8012801b001c2708005104201bc0058003007600340078b4b0022275c5758a2f15d2052c41286c7003a2aca008c00700061384002882100de002c006800f169600ec0088a1918622a540a58285170a1b1c00ec045107d004600384e1000a2084037800b000600ec00384e1112a2a4c4e485e10a96052c441400f80162b9c616889515210036003800b0632001427080570d363c045174003800e00140018001036e176c2eb85d3001a003c1088dc71026002c0b4845f1cde32dc67584950041003e005800500d226745709044801b001c0018211000a00046e388130d0600341e880370d5e0362006c0030422082c10a8489206e124400a847308e20784006800f08ba0722007c00304160854108903709120054248847308e2078400685db0ba61b342eb898b001d00360ee84ad11b1000e1d8801d00060b44002901e8007001c00e80050c7e000c2ba83f28007001c00f80250c7e) (q (ReplayFast.packedGroup 4 0x4002800306b6004400585d716cd002e0088005001a0024000800b0026051400a4013802200140048001002600562eb8a048027004c002800d0002006c01d800b03fa20f437e86a500fa05f2009c007001a00240008005003600ec001835b0016009c00a8a4c802300340048001000a006c01d800b002600440138015938a073c4114013800e0004002801b00761104001815b001a0d6c005806513da07f40508c51166e315a008c00b0022004c32080191d99004e009800d0002001400d803b00162b740dd8a0c8027174400440118bb20022006c00700120004002800306b6002c033896d001a266400980111d9a176400c40138356004c003800300160014000835b12da019c0048e050bb22522009c00500021fd400d803b0df61bf4332876f035900362eb8009801a00040028009134a004c2ed88468013002400582470dba004c05e8023068d004e0038009000618f403e80131e8e285c6854013801a176c12a400d800e002400080050036000c31e800b001a26645fa8247091201448898f46801b001c00680050036000c31e848907e600ca006c001000a01a2004c01b001a001400980d10002006c00580150bb6296c00486dc8027001c00080050006006c01d800b10ee296c033863d001a00540ad89c518b20282004c00b000a) (ReplayFast.packedGroup 0 0x485d10006002400d80c1000a00044ce801b001e00ea001c0070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33192 : (runProg 6 (evenMask 217) (s33192,get4 s33192 0) p33192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h52 h54 h56 h64 h76 h84 h90 h96 h100 h107 h108 h118 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33192 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4025 u76 76),(R Z7803 u40 40),(R u1 Z4 1)⟩,⟨(R Z779 u32 32),(R Z4996 u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1768,Z5732,Z1768,Z1768⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),Z7089,(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z163,(R Z4291 u90 90),Z163,Z163⟩,⟨Z976,(R Z5149 u84 84),Z976,Z976⟩,⟨(R u71 Z2022 71),(R Z6455 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3380,(R Z7270 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z337 7),Z4675,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5321 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6795,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3572,(R Z7469 u40 40),Z3572,Z3572⟩⟩,⟨⟨Z602,(R Z4820 u76 76),Z602,Z602⟩,⟨(R (R Z1578 u32 32) u63 63),Z5486,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2629,Z6920,Z2629,Z2629⟩,⟨Z3784,(R Z7638 u40 40),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4107,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z819 1),Z5052,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1877,Z5819,Z1877,Z1877⟩,⟨(R u121 Z2963 121),(R Z7147 u40 40),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4374 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R Z5193 u90 90),Z1054,Z1054⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6683 u40 40) u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3433,Z7309,Z3433,Z3433⟩⟩,⟨⟨(R u1 Z389 1),(R Z4744 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R Z5358 u90 90) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6840 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3620,(R Z7507 u40 40),Z3620,Z3620⟩⟩,⟨⟨Z646,(R Z4857 u76 76),Z646,Z646⟩,⟨(R u127 Z1598 127),Z5534,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2661 u123 123),Z6965,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3830,(R Z7689 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4162 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z868,(R (R Z5081 u84 84) u90 90),Z868,Z868⟩,⟨Z1924,(R Z6009 u40 40),Z1924,Z1924⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7192 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z290,(R Z4484 u100 100),Z290,Z290⟩,⟨(R (R Z1101 u30 30) u54 54),Z5231,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 Z2166 108),Z6737,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3489,Z7377,Z3489,Z3489⟩⟩,⟨⟨Z440,(R (R Z4766 u76 76) u84 84),Z440,Z440⟩,⟨Z1368,(R Z5395 u90 90),Z1368,Z1368⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6869 u40 40),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3670,(R Z7547 u40 40),Z3670,Z3670⟩⟩,⟨⟨Z683,(R Z4904 u84 84),Z683,Z683⟩,⟨(R u65 Z1692 65),Z5579,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2744 u54 54),Z7024,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3875,Z7722,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z88,Z4228,Z88,Z88⟩,⟨Z922,(R Z5111 u84 84),Z922,Z922⟩,⟨(R Z1972 u110 110),(R Z6255 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3326,(R Z7222 u40 40),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z320 71),Z4560,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z5285,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6762 u52 52),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3527,Z7436,Z3527,Z3527⟩⟩,⟨⟨Z493,(R (R Z4792 u76 76) u90 90),Z493,Z493⟩,⟨Z1461,(R Z5448 u100 100),Z1461,Z1461⟩,⟨(R u121 Z2551 121),(R Z6891 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3739,(R (R Z7592 u28 28) u40 40),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z725 7),(R Z4938 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5682 u100 100),Z1729,Z1729⟩,⟨(R u56 Z2826 56),(R Z7063 u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7756 u28 28),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4041 u76 76),(R (R Z7825 u40 40) u52 52),(R u1 Z10 1)⟩,⟨(R Z784 u32 32),Z5013,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1788,Z5761,Z1788,Z1788⟩,⟨(R u57 Z2939 57),Z7100,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4307 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1023,(R Z5155 u84 84),Z1023,Z1023⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6545 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3386,(R Z7278 u40 40),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z361 71),Z4695,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1195 56),(R (R Z5328 u90 90) u100 100),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2423 u43 43),(R Z6801 u40 40),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3589,(R Z7477 u52 52),Z3589,Z3589⟩⟩,⟨⟨Z615,(R (R Z4838 u76 76) u100 100),Z615,Z615⟩,⟨(R u96 Z1582 96),Z5495,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2635 u52 52),(R Z6927 u40 40),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3801,(R (R Z7647 u28 28) u40 40),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4124 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z5062 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1895,Z5830,Z1895,Z1895⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7153 u40 40),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z263,Z4392,Z263,Z263⟩,⟨Z1072,(R Z5200 u90 90),Z1072,Z1072⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6719,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3441,Z7326,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4751 u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1282 u90 90),(R Z5365 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6845 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3644,Z7514,Z3644,Z3644⟩⟩,⟨⟨Z651,(R Z4866 u76 76),Z651,Z651⟩,⟨(R u96 Z1649 96),Z5544,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2694,Z6986,Z2694,Z2694⟩,⟨Z3854,(R (R Z7695 u28 28) u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4181 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z880,(R (R Z5090 u84 84) u100 100),Z880,Z880⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6039,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u127 Z3257 127),(R Z7197 u40 40),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z297,(R Z4490 u100 100),Z297,Z297⟩,⟨(R u118 Z1106 118),(R Z5250 u100 100),(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6742,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3501,(R (R Z7390 u40 40) u52 52),Z3501,Z3501⟩⟩,⟨⟨Z456,(R Z4774 u76 76),Z456,Z456⟩,⟨Z1373,(R Z5401 u90 90),Z1373,Z1373⟩,⟨(R u57 Z2515 57),(R Z6875 u40 40),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3677,Z7567,Z3677,Z3677⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4914 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5657 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2757,Z7038,Z2757,Z2757⟩,⟨Z3879,(R (R Z7739 u28 28) u52 52),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4248,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R (R Z5130 u84 84) u100 100),Z940,Z940⟩,⟨(R u7 Z1993 7),(R Z6275 u40 40),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3339,Z7242,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z325 71),Z4568,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5293,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,(R Z6777 u52 52),Z2310,Z2310⟩,⟨Z3533,(R Z7445 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4797 u76 76) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1472 u30 30),Z5456,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6895,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3759,Z7599,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z740 71),(R Z4948 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,(R Z5689 u100 100),Z1743,Z1743⟩,⟨Z2838,Z7071,Z2838,Z2838⟩,⟨(R Z3990 u76 76),(R (R Z7762 u28 28) u40 40),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4060 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z798 96),Z5030,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1814 u100 100),Z5768,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2943 57),Z7107,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4328,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1032,(R Z5172 u84 84),Z1032,Z1032⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z6563 u28 28) u52 52),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3413,(R (R Z7285 u40 40) u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4733 u76 76) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1222 96),(R Z5334 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2429,(R Z6813 u40 40),Z2429,Z2429⟩,⟨Z3595,(R Z7491 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z623,(R (R Z4843 u76 76) u100 100),Z623,Z623⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5521 u100 100),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2645,Z6939,Z2645,Z2645⟩,⟨Z3808,Z7667,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4130 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z5069 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1908,Z5843,Z1908,Z1908⟩,⟨(R u57 Z3033 57),Z7160,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z268,Z4404,Z268,Z268⟩,⟨Z1076,(R Z5210 u100 100),Z1076,Z1076⟩,⟨(R u121 Z2128 121),Z6725,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3447,Z7347,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5374 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6851 u40 40),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3651,(R Z7523 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z657,(R Z4879 u76 76),Z657,Z657⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5560,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R Z6996 u28 28) u40 40),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3861,(R Z7707 u40 40),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4192 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z887,(R Z5096 u84 84),Z887,Z887⟩,⟨(R u118 Z1953 118),Z6111,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7205 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4506 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,(R Z5256 u100 100),Z1114,Z1114⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6750,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3509,(R Z7409 u52 52),Z3509,Z3509⟩⟩,⟨⟨Z465,(R Z4780 u76 76),Z465,Z465⟩,⟨Z1384,(R Z5413 u90 90),Z1384,Z1384⟩,⟨(R u121 Z2535 121),(R Z6883 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3710,Z7582,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z710 7),(R Z4921 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5664 u100 100),Z1712,Z1712⟩,⟨(R u126 (R u118 Z2803 118) 126),(R Z7048 u40 40),(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩,⟨(R Z3903 u84 84),(R Z7745 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4259 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R (R Z5134 u84 84) u100 100),Z958,Z958⟩,⟨(R u71 Z2007 71),Z6377,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3355,(R Z7251 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z329 71),Z4627,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z5305,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2319 u46 46),(R Z6783 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3547,Z7454,Z3547,Z3547⟩⟩,⟨⟨(R u107 Z535 107),(R Z4806 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5465,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2589,Z6900,Z2589,Z2589⟩,⟨Z3763,Z7612,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z748 71),Z4959,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,(R Z5703 u100 100),Z1758,Z1758⟩,⟨(R u127 Z2866 127),Z7075,(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨(R (R Z4002 u76 76) u100 100),Z7776,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z806 u76 76),Z5038,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1871,Z5777,Z1871,Z1871⟩,⟨(R u57 Z2947 57),(R Z7126 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4348,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5179 u84 84),Z1046,Z1046⟩,⟨(R u57 Z2091 57),(R Z6655 u40 40),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3425,Z7300,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z369 71),(R Z4737 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),(R (R Z5353 u90 90) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6829 u28 28),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3609,(R Z7499 u52 52),Z3609,Z3609⟩⟩,⟨⟨Z631,(R Z4849 u76 76),Z631,Z631⟩,⟨(R u127 Z1592 127),(R Z5526 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2652,Z6951,Z2652,Z2652⟩,⟨Z3826,Z7675,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4147 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,Z5858,Z1920,Z1920⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7170 u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z272,(R Z4470 u100 100),Z272,Z272⟩,⟨Z1088,Z5220,Z1088,Z1088⟩,⟨(R (R Z2159 u44 44) u46 46),Z6732,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3469,(R (R Z7357 u28 28) u40 40),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4761 u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5380 u90 90),Z1358,Z1358⟩,⟨(R u108 Z2485 108),(R Z6861 u52 52),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3661,Z7533,Z3661,Z3661⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4890 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5568,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,(R Z7011 u40 40),Z2735,Z2735⟩,⟨Z3866,(R Z7716 u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4211,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5103 u84 84) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u118 Z1962 118),(R Z6163 u52 52),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z3319,(R Z7213 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z316 7),Z4531,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),Z5270,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2233 107),Z6757,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3519,Z7417,Z3519,Z3519⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4787 u76 76) u90 90) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1393 u123 123),Z5427,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u121 Z2544 121),Z6887,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3733,(R Z7588 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z719 7),Z4931,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,(R Z5668 u100 100),Z1718,Z1718⟩,⟨(R u126 (R u118 Z2816 118) 126),Z7055,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩,⟨Z3966,(R (R Z7749 u28 28) u40 40),Z3966,Z3966⟩⟩⟩,⟨⟨⟨Z158,(R Z4271 u90 90),Z158,Z158⟩,⟨(R Z968 u84 84),(R Z5141 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2016 71),(R Z6411 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3373,Z7265,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z333 71),Z4644,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5316 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2336,Z6790,Z2336,Z2336⟩,⟨Z3566,(R Z7463 u40 40),Z3566,Z3566⟩⟩,⟨⟨Z551,(R Z4815 u76 76),Z551,Z551⟩,⟨(R Z1499 u125 125),Z5471,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2602,Z6909,Z2602,Z2602⟩,⟨Z3778,(R Z7621 u52 52),Z3778,Z3778⟩⟩,⟨⟨Z758,(R Z4967 u100 100),Z758,Z758⟩,⟨(R Z1762 u100 100),Z5725,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),Z7082,(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4012 u76 76),(R Z7785 u52 52),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4026 u76 76),(R Z7809 u40 40),(R u1 Z5 1)⟩,⟨Z780,(R Z5000 u100 100),Z780,Z780⟩,⟨Z1771,Z5741,Z1771,Z1771⟩,⟨(R u57 Z2935 57),(R Z7090 u40 40),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z164,(R Z4292 u90 90),Z164,Z164⟩,⟨Z982,(R Z5150 u84 84),Z982,Z982⟩,⟨(R u71 Z2023 71),Z6469,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3382,Z7272,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z339 7),Z4679,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R Z5322 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2347 u125 125),(R Z6796 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3574,(R Z7472 u52 52),Z3574,Z3574⟩⟩,⟨⟨Z605,(R Z4821 u76 76),Z605,Z605⟩,⟨(R Z1579 u63 63),Z5488,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2630,(R Z6922 u28 28),Z2630,Z2630⟩,⟨Z3786,(R Z7641 u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z5058 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z5821,Z1879,Z1879⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7149,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4376 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1058,(R Z5194 u90 90),Z1058,Z1058⟩,⟨(R u121 Z2115 121),Z6713,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3434,(R Z7310 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z392 1),(R Z4745 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R (R Z5359 u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2440 107),(R Z6841 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3633,(R Z7510 u52 52),Z3633,Z3633⟩⟩,⟨⟨Z647,(R Z4860 u76 76),Z647,Z647⟩,⟨(R u96 Z1637 96),Z5535,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2663 u123 123),(R Z6969 u52 52),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3831,(R Z7690 u28 28),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4171 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z875,(R (R Z5082 u84 84) u90 90),Z875,Z875⟩,⟨Z1931,(R Z6011 u40 40),Z1931,Z1931⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7194,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z294,(R Z4486 u100 100),Z294,Z294⟩,⟨(R (R Z1102 u30 30) u54 54),Z5233,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 Z2177 108),(R Z6738 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3491,(R Z7378 u40 40),Z3491,Z3491⟩⟩,⟨⟨Z446,(R (R Z4768 u76 76) u90 90),Z446,Z446⟩,⟨Z1369,(R Z5397 u90 90),Z1369,Z1369⟩,⟨Z2507,Z6871,Z2507,Z2507⟩,⟨Z3671,(R Z7550 u52 52),Z3671,Z3671⟩⟩,⟨⟨Z689,(R (R Z4905 u84 84) u90 90),Z689,Z689⟩,⟨(R u65 Z1694 65),Z5582,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u118 Z2748 118),(R Z7025 u52 52),(R u118 Z2748 118),(R u118 Z2748 118)⟩,⟨Z3876,(R (R Z7725 u40 40) u52 52),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4235,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,(R Z5113 u84 84),Z926,Z926⟩,⟨Z1977,Z6269,Z1977,Z1977⟩,⟨Z3331,Z7227,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z321 71),Z4563,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z5288,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2280 108),(R Z6769 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3528,Z7437,Z3528,Z3528⟩⟩,⟨⟨Z496,(R (R Z4793 u76 76) u90 90),Z496,Z496⟩,⟨Z1464,(R Z5450 u100 100),Z1464,Z1464⟩,⟨Z2556,Z6892,Z2556,Z2556⟩,⟨Z3754,(R Z7594 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4940 u90 90) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1730,(R Z5683 u100 100),Z1730,Z1730⟩,⟨(R u56 Z2828 56),Z7068,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨(R Z3984 u76 76),(R (R Z7757 u28 28) u52 52),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4042 u76 76),(R Z7826 u40 40),(R u1 Z12 1)⟩,⟨(R u96 Z787 96),Z5015,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1790 u43 43),Z5762,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2940 57),Z7101,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4308 u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1025,(R Z5165 u84 84),Z1025,Z1025⟩,⟨(R Z2078 u100 100),(R Z6547 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3388,Z7280,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z362 71),Z4696,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1201 56),(R Z5330 u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6804 u52 52),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3591,(R (R Z7481 u40 40) u52 52),Z3591,Z3591⟩⟩,⟨⟨Z618,(R (R Z4839 u76 76) u100 100),Z618,Z618⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5497,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2640,Z6934,Z2640,Z2640⟩,⟨Z3803,(R (R Z7650 u28 28) u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4126 u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z5063 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,Z5833,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7155,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z265,Z4396,Z265,Z265⟩,⟨Z1073,(R Z5201 u90 90),Z1073,Z1073⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6720,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3443,Z7332,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5366 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R (R Z6846 u28 28) u52 52),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3645,Z7516,Z3645,Z3645⟩⟩,⟨⟨Z652,(R Z4876 u76 76),Z652,Z652⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5545,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6990 u52 52),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3858,Z7698,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4182 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z882,(R Z5091 u84 84),Z882,Z882⟩,⟨(R (R Z1949 u46 46) u54 54),Z6077,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7200 u52 52),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z298,(R Z4491 u100 100),Z298,Z298⟩,⟨Z1108,(R Z5251 u100 100),Z1108,Z1108⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6743 u40 40),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3503,Z7398,Z3503,Z3503⟩⟩,⟨⟨Z459,(R Z4776 u76 76),Z459,Z459⟩,⟨Z1375,(R Z5404 u90 90),Z1375,Z1375⟩,⟨(R u57 Z2518 57),(R (R Z6876 u40 40) u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3679,(R Z7568 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4915 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5658 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2758,(R Z7043 u28 28),Z2758,Z2758⟩,⟨Z3881,(R Z7741 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4253 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,(R (R Z5131 u84 84) u100 100),Z942,Z942⟩,⟨(R u7 Z1995 7),Z6325,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,(R Z7243 u40 40),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z326 71),Z4584,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),Z5294,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2313,Z6779,Z2313,Z2313⟩,⟨Z3534,(R Z7446 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4801 u76 76) u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1473,Z5457,Z1473,Z1473⟩,⟨(R Z2585 u54 54),(R Z6896 u40 40),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3760,Z7606,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z742 71),(R Z4950 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,(R Z5693 u100 100),Z1746,Z1746⟩,⟨(R Z2851 u63 63),(R Z7072 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z3992 u76 76),(R (R Z7768 u28 28) u52 52),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4064,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z799,Z5034,Z799,Z799⟩,⟨Z1822,Z5769,Z1822,Z1822⟩,⟨(R u57 Z2944 57),Z7112,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z194,Z4332,Z194,Z194⟩,⟨Z1038,(R Z5173 u84 84),Z1038,Z1038⟩,⟨(R (R Z2082 u100 100) u120 120),Z6577,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3415,Z7293,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z366 71),(R Z4734 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5336 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u127 Z2430 127),(R Z6816 u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3596,Z7492,Z3596,Z3596⟩⟩,⟨⟨Z625,(R (R Z4844 u76 76) u100 100),Z625,Z625⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z5522 u100 100),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2646,Z6940,Z2646,Z2646⟩,⟨Z3809,(R Z7668 u40 40),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4131 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z5071 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1911,Z5845,Z1911,Z1911⟩,⟨Z3071,(R Z7161 u52 52),Z3071,Z3071⟩⟩,⟨⟨Z269,Z4407,Z269,Z269⟩,⟨Z1077,Z5215,Z1077,Z1077⟩,⟨Z2136,(R Z6726 u40 40),Z2136,Z2136⟩,⟨Z3454,(R Z7354 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4757 u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5375 u90 90),Z1341,Z1341⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6854 u52 52),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3653,(R Z7525 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z663,(R Z4881 u76 76),Z663,Z663⟩,⟨Z1659,Z5562,Z1659,Z1659⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z6999 u28 28) u52 52),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3862,Z7709,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4196,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5097 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1954,(R Z6131 u28 28),Z1954,Z1954⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7207,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4514,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u118 Z1115 118),Z5260,(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R u107 Z2226 107),Z6751,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3512,(R Z7413 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z473,(R Z4782 u76 76),Z473,Z473⟩,⟨(R Z1389 u123 123),(R Z5419 u100 100),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u121 Z2538 121),Z6884,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3712,(R Z7583 u40 40),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z713 7),Z4927,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1713,(R Z5665 u100 100),Z1713,Z1713⟩,⟨(R u126 (R u118 Z2806 118) 126),(R Z7051 u52 52),(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩,⟨Z3918,(R (R Z7746 u28 28) u52 52),Z3918,Z3918⟩⟩⟩,⟨⟨⟨Z141,(R Z4260 u90 90),Z141,Z141⟩,⟨(R Z964 u84 84),(R (R Z5136 u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2010 71),Z6379,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3357,(R (R Z7252 u28 28) u40 40),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z330 71),Z4628,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5308,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2320 u46 46),Z6786,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3550,Z7455,Z3550,Z3550⟩⟩,⟨⟨(R Z540 u76 76),(R Z4809 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5466,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2590,Z6903,Z2590,Z2590⟩,⟨Z3764,(R Z7613 u40 40),Z3764,Z3764⟩⟩,⟨⟨(R u71 Z749 71),Z4960,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1759 u100 100),Z5709,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u127 Z2868 127),Z7076,(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨(R Z4006 u76 76),(R Z7777 u40 40),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4092,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,Z5043,Z811,Z811⟩,⟨Z1873,Z5781,Z1873,Z1873⟩,⟨(R u57 Z2948 57),(R Z7131 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4354,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,(R Z5181 u84 84),Z1047,Z1047⟩,⟨(R u57 Z2093 57),(R Z6665 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3427,Z7301,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4739 u76 76) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),(R (R Z5355 u90 90) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u127 Z2435 127),Z6833,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3610,(R Z7502 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z632,(R Z4851 u76 76),Z632,Z632⟩,⟨(R u127 Z1594 127),(R Z5527 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2655,Z6953,Z2655,Z2655⟩,⟨Z3827,(R Z7676 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4150 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,(R (R Z5077 u84 84) u90 90),Z859,Z859⟩,⟨Z1921,Z5864,Z1921,Z1921⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7174,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z285,(R Z4474 u100 100),Z285,Z285⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5223 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2161 u46 46),Z6733,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3470,(R (R Z7360 u28 28) u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4762 u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1359,(R Z5390 u90 90),Z1359,Z1359⟩,⟨(R u108 Z2487 108),Z6863,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3663,Z7540,Z3663,Z3663⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4892 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),Z5570,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2740 u54 54),Z7016,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3868,(R Z7718 u40 40),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4223,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),(R Z5105 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1963,(R Z6195 u28 28),Z1963,Z1963⟩,⟨Z3321,(R Z7217 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z317 7),Z4535,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5271,Z1129,Z1129⟩,⟨(R (R u107 Z2241 107) u123 123),Z6758,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3521,(R Z7421 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4788 u76 76) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u96 Z1427 96),(R Z5443 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 Z2547 121),Z6888,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,(R Z7589 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z720 7),Z4933,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R Z5670 u100 100),Z1723,Z1723⟩,⟨(R u126 (R u118 Z2818 118) 126),Z7056,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩,⟨(R Z3973 u76 76),(R Z7751 u28 28),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩⟩,⟨⟨⟨Z160,(R Z4276 u90 90),Z160,Z160⟩,⟨Z969,(R Z5142 u84 84),Z969,Z969⟩,⟨(R u71 Z2018 71),Z6425,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3375,Z7266,Z3375,Z3375⟩⟩,⟨⟨Z334,Z4651,Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z5317 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6791 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3568,Z7465,Z3568,Z3568⟩⟩,⟨⟨Z557,(R Z4816 u76 76),Z557,Z557⟩,⟨Z1553,Z5481,Z1553,Z1553⟩,⟨(R u118 Z2605 118),Z6911,(R u118 Z2605 118),(R u118 Z2605 118)⟩,⟨Z3780,(R (R Z7625 u40 40) u52 52),Z3780,Z3780⟩⟩,⟨⟨Z765,Z4969,Z765,Z765⟩,⟨Z1763,Z5726,Z1763,Z1763⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7083,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4018 u76 76),(R (R Z7789 u40 40) u52 52),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4030 u76 76),(R (R Z7810 u40 40) u52 52),(R u1 Z6 1)⟩,⟨(R Z782 u32 32),Z5002,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1777,Z5745,Z1777,Z1777⟩,⟨(R u57 Z2936 57),Z7096,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z165,(R Z4299 u90 90),Z165,Z165⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5151 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2058,Z6471,Z2058,Z2058⟩,⟨Z3384,(R Z7273 u40 40),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z340 7),Z4686,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R Z5323 u90 90),Z1182,Z1182⟩,⟨Z2401,Z6797,Z2401,Z2401⟩,⟨Z3575,(R Z7474 u40 40),Z3575,Z3575⟩⟩,⟨⟨Z609,(R Z4822 u76 76),Z609,Z609⟩,⟨(R u96 Z1580 96),Z5490,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2632,Z6925,Z2632,Z2632⟩,⟨Z3787,(R Z7645 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z825 1),(R Z5059 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1893,Z5824,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7150 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z247,Z4379,Z247,Z247⟩,⟨Z1064,(R (R Z5196 u90 90) u100 100),Z1064,Z1064⟩,⟨(R u121 Z2117 121),Z6716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3437,Z7314,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z398 1),(R Z4747 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R Z5361 u90 90) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 Z2441 127),(R Z6842 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3641,(R Z7512 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z649,(R Z4862 u76 76),Z649,Z649⟩,⟨(R u96 Z1638 96),Z5540,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2664 u123 123),Z6976,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3833,(R Z7691 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4172 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z877,(R (R Z5083 u84 84) u90 90),Z877,Z877⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6029,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7195,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z295,(R Z4488 u100 100),Z295,Z295⟩,⟨Z1103,(R Z5247 u100 100),Z1103,Z1103⟩,⟨(R (R Z2187 u110 110) u122 122),Z6739,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3498,(R Z7383 u40 40),Z3498,Z3498⟩⟩,⟨⟨Z452,(R Z4770 u76 76),Z452,Z452⟩,⟨Z1370,(R Z5398 u90 90),Z1370,Z1370⟩,⟨(R u57 Z2509 57),(R Z6872 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3674,(R Z7552 u40 40),Z3674,Z3674⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4911 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),(R Z5653 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u118 Z2749 118),(R (R Z7029 u40 40) u52 52),(R u118 Z2749 118),(R u118 Z2749 118)⟩,⟨Z3877,(R Z7735 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4239,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,(R (R Z5127 u84 84) u100 100),Z932,Z932⟩,⟨(R u7 Z1990 7),Z6271,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3335,Z7232,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z322 71),Z4564,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z5290,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6773,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3530,Z7438,Z3530,Z3530⟩⟩,⟨⟨Z499,(R (R Z4794 u76 76) u90 90),Z499,Z499⟩,⟨(R Z1469 u30 30),(R Z5452 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2560,Z6893,Z2560,Z2560⟩,⟨Z3756,(R (R Z7595 u28 28) u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z736 71),(R Z4944 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1734,(R Z5685 u100 100),Z1734,Z1734⟩,⟨(R u56 Z2829 56),Z7069,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨(R (R Z3986 u76 76) u90 90),(R (R Z7760 u28 28) u40 40),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4044 u76 76),(R Z7834 u40 40),(R u1 Z13 1)⟩,⟨Z788,Z5017,Z788,Z788⟩,⟨(R Z1791 u43 43),Z5764,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2941 57),(R Z7102 u40 40),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4316,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1028,(R Z5168 u84 84),Z1028,Z1028⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z6549 u28 28) u40 40),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3390,(R Z7281 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z363 71),Z4704,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u32 32),(R Z5332 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6808 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3593,Z7489,Z3593,Z3593⟩⟩,⟨⟨Z620,(R (R Z4841 u76 76) u100 100),Z620,Z620⟩,⟨(R u96 Z1585 96),Z5501,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2642,(R Z6936 u28 28),Z2642,Z2642⟩,⟨Z3805,Z7654,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4127 u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z5065 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,Z5839,Z1899,Z1899⟩,⟨(R u57 Z3020 57),(R Z7156 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z266,Z4399,Z266,Z266⟩,⟨Z1074,(R Z5202 u90 90),Z1074,Z1074⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6723,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3445,(R Z7333 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4753 u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5369 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2454,(R Z6847 u28 28),Z2454,Z2454⟩,⟨Z3647,(R Z7517 u40 40),Z3647,Z3647⟩⟩,⟨⟨Z653,(R Z4877 u76 76),Z653,Z653⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5547,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6994 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3859,Z7699,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4184 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z884,(R Z5092 u84 84),Z884,Z884⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6079,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7203,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4492 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u118 Z1109 118),(R Z5253 u100 100),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6745,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3505,Z7404,Z3505,Z3505⟩⟩,⟨⟨Z461,(R Z4777 u76 76),Z461,Z461⟩,⟨Z1379,(R Z5406 u90 90),Z1379,Z1379⟩,⟨(R u57 Z2521 57),(R Z6877 u40 40),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3707,Z7572,Z3707,Z3707⟩⟩,⟨⟨Z705,(R Z4917 u84 84),Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5659 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2761,Z7045,Z2761,Z2761⟩,⟨(R Z3895 u76 76),(R Z7742 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4255 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R (R Z5132 u84 84) u100 100),Z943,Z943⟩,⟨(R u7 Z1996 7),Z6327,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,(R Z7249 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z327 71),Z4623,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),Z5296,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2316 u46 46),Z6780,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3545,(R Z7447 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z519 u43 43),(R Z4803 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1487,Z5458,Z1487,Z1487⟩,⟨(R (R Z2586 u52 52) u54 54),Z6898,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3761,(R Z7607 u40 40),Z3761,Z3761⟩⟩,⟨⟨(R u71 Z745 71),Z4956,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,(R Z5694 u100 100),Z1755,Z1755⟩,⟨(R u127 Z2862 127),Z7073,(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨(R Z3994 u76 76),Z7770,(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4068,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z800 96),Z5036,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5770,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2945 57),Z7122,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4340,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,(R Z5174 u84 84),Z1041,Z1041⟩,⟨Z2083,Z6579,Z2083,Z2083⟩,⟨Z3422,Z7295,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4735 u76 76) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5338 u90 90),Z1235,Z1235⟩,⟨Z2431,Z6818,Z2431,Z2431⟩,⟨Z3606,Z7495,Z3606,Z3606⟩⟩,⟨⟨Z628,(R (R Z4845 u76 76) u100 100),Z628,Z628⟩,⟨Z1590,(R Z5524 u100 100),Z1590,Z1590⟩,⟨Z2649,(R Z6941 u40 40),Z2649,Z2649⟩,⟨Z3823,(R Z7671 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4136 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R (R Z5073 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,Z5848,Z1914,Z1914⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7162,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z270,Z4408,Z270,Z270⟩,⟨Z1079,Z5216,Z1079,Z1079⟩,⟨Z2145,(R Z6729 u52 52),Z2145,Z2145⟩,⟨Z3456,(R Z7355 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4758 u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,(R Z5376 u90 90),Z1352,Z1352⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6857,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3656,(R (R Z7526 u28 28) u40 40),Z3656,Z3656⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4883 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5564,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7003,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3863,Z7712,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4199,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5098 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u118 Z1956 118),(R Z6149 u40 40),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3317,Z7209,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z310 7),Z4528,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u118 Z1118 118),Z5266,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u107 Z2228 107),Z6753,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3515,Z7415,Z3515,Z3515⟩⟩,⟨⟨Z484,(R (R Z4784 u76 76) u90 90),Z484,Z484⟩,⟨(R Z1390 u123 123),Z5424,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u121 Z2541 121),Z6885,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,(R Z7586 u52 52),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z714 7),Z4929,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1714,(R Z5666 u100 100),Z1714,Z1714⟩,⟨(R u126 (R u118 Z2807 118) 126),Z7053,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩,⟨(R Z3927 u100 100),(R Z7747 u28 28),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4266 u90 90) u100 100),Z152,Z152⟩,⟨(R Z966 u84 84),(R Z5138 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2012 71),(R Z6395 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3359,(R (R Z7255 u28 28) u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z331 71),Z4635,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z5313 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2332,Z6787,Z2332,Z2332⟩,⟨Z3563,Z7461,Z3563,Z3563⟩⟩,⟨⟨Z547,(R Z4811 u76 76),Z547,Z547⟩,⟨(R (R Z1497 u94 94) u125 125),Z5467,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u118 Z2598 118),Z6905,(R u118 Z2598 118),(R u118 Z2598 118)⟩,⟨Z3775,(R Z7618 u40 40),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z751 71),Z4962,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1760 u100 100),Z5711,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u127 Z2869 127),(R Z7077 u40 40),(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨(R Z4009 u76 76),(R Z7782 u40 40),(R Z4009 u76 76),(R Z4009 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4096,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z5045,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1874,Z5784,Z1874,Z1874⟩,⟨(R u121 Z2961 121),(R (R Z7132 u28 28) u40 40),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4356,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,(R Z5185 u84 84),Z1049,Z1049⟩,⟨(R u57 Z2100 57),(R Z6667 u52 52),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3428,(R Z7302 u40 40),Z3428,Z3428⟩⟩,⟨⟨Z386,(R Z4740 u76 76),Z386,Z386⟩,⟨(R u57 Z1248 57),(R (R Z5356 u90 90) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 Z2437 127),(R Z6834 u40 40),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3611,Z7503,Z3611,Z3611⟩⟩,⟨⟨Z635,(R Z4852 u76 76),Z635,Z635⟩,⟨(R u127 Z1595 127),(R Z5528 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2658,(R Z6957 u52 52),Z2658,Z2658⟩,⟨Z3828,(R (R Z7680 u40 40) u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4152 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R (R Z5078 u84 84) u90 90),Z864,Z864⟩,⟨Z1922,Z6005,Z1922,Z1922⟩,⟨(R u108 Z3117 108),Z7176,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z287,(R Z4475 u100 100),Z287,Z287⟩,⟨(R Z1099 u54 54),Z5228,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6734,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3471,Z7364,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4763 u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5391 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2489,(R Z6864 u40 40),Z2489,Z2489⟩,⟨Z3665,(R Z7541 u40 40),Z3665,Z3665⟩⟩,⟨⟨Z679,(R Z4896 u76 76),Z679,Z679⟩,⟨(R u1 Z1675 1),Z5573,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2741 u54 54),(R Z7017 u40 40),(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3873,Z7720,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4224,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5108 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u118 Z1966 118),Z6245,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z3322,Z7219,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z318 71),Z4539,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z5273,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6759 u40 40),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3522,Z7427,Z3522,Z3522⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4789 u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5444 u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2548 121),Z6889,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,(R Z7590 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z722 7),Z4935,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,(R Z5680 u100 100),Z1724,Z1724⟩,⟨(R (R u118 Z2821 118) u120 120),(R Z7058 u28 28),(R (R u118 Z2821 118) u120 120),(R (R u118 Z2821 118) u120 120)⟩,⟨(R Z3974 u76 76),(R (R Z7752 u28 28) u52 52),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z161,(R Z4284 u90 90),Z161,Z161⟩,⟨Z971,(R Z5144 u84 84),Z971,Z971⟩,⟨(R u71 Z2019 71),Z6427,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3376,(R Z7267 u40 40),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z335 7),Z4659,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5319 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6793,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3569,(R Z7466 u52 52),Z3569,Z3569⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4818 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1574 u32 32),Z5482,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2610 u122 122),(R Z6912 u40 40),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3782,Z7636,Z3782,Z3782⟩⟩,⟨⟨Z771,Z4977,Z771,Z771⟩,⟨(R Z1764 u100 100),Z5727,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),Z7084,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩,⟨(R Z4020 u76 76),(R Z7798 u40 40),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4035 u76 76),(R Z7818 u40 40),(R u1 Z7 1)⟩,⟨(R Z783 u32 32),Z5010,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1787 u43 43),Z5748,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2938 57),(R Z7097 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z166,(R Z4300 u90 90),Z166,Z166⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5153 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2071,(R Z6473 u40 40),Z2071,Z2071⟩,⟨Z3385,(R Z7276 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z342 7),Z4688,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1189 56),(R Z5325 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2403,Z6800,Z2403,Z2403⟩,⟨Z3579,Z7476,Z3579,Z3579⟩⟩,⟨⟨Z611,(R Z4824 u76 76),Z611,Z611⟩,⟨(R u96 Z1581 96),Z5494,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2633,Z6926,Z2633,Z2633⟩,⟨Z3789,(R Z7646 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4123 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z827 1),(R (R Z5061 u84 84) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1894,Z5826,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7152,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z262,Z4380,Z262,Z262⟩,⟨Z1070,(R Z5198 u90 90),Z1070,Z1070⟩,⟨(R u121 Z2119 121),Z6717,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3439,(R Z7322 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z401 1),(R Z4749 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),(R Z5363 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2443 127),(R (R Z6843 u28 28) u40 40),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3642,Z7513,Z3642,Z3642⟩⟩,⟨⟨Z650,(R Z4864 u76 76),Z650,Z650⟩,⟨(R u96 Z1640 96),Z5543,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2665 u123 123),(R Z6980 u52 52),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3841,(R (R Z7692 u28 28) u40 40),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4176 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z879,(R (R Z5086 u84 84) u90 90),Z879,Z879⟩,⟨(R (R Z1947 u40 40) u54 54),Z6031,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z7196,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z296,(R Z4489 u100 100),Z296,Z296⟩,⟨Z1105,(R Z5248 u100 100),Z1105,Z1105⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6741,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3500,Z7385,Z3500,Z3500⟩⟩,⟨⟨Z453,(R (R Z4772 u76 76) u100 100),Z453,Z453⟩,⟨Z1372,(R Z5399 u90 90),Z1372,Z1372⟩,⟨(R u57 Z2512 57),Z6873,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3675,(R (R Z7559 u40 40) u52 52),Z3675,Z3675⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4913 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5655 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u118 Z2755 118),Z7037,(R u118 Z2755 118),(R u118 Z2755 118)⟩,⟨Z3878,(R (R Z7736 u28 28) u40 40),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4245,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R (R Z5128 u84 84) u100 100),Z938,Z938⟩,⟨(R u7 Z1992 7),(R Z6273 u40 40),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3337,(R Z7238 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z324 71),Z4566,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z5292,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,(R Z6774 u40 40),Z2295,Z2295⟩,⟨Z3531,(R Z7442 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z514,(R (R Z4795 u76 76) u90 90),Z514,Z514⟩,⟨(R Z1470 u30 30),Z5454,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6894,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3757,(R Z7596 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z739 71),(R Z4946 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1735,(R Z5687 u100 100),Z1735,Z1735⟩,⟨(R u56 Z2831 56),Z7070,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R (R Z3988 u76 76) u90 90),(R (R (R Z7761 u28 28) u40 40) u52 52),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4056,(R (R Z7835 u40 40) u52 52),(R u1 Z14 1)⟩,⟨(R u96 Z794 96),Z5019,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u107 Z1805 107),Z5766,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2942 57),(R Z7105 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4322 u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1030,(R Z5170 u84 84),Z1030,Z1030⟩,⟨(R Z2080 u120 120),(R (R Z6551 u28 28) u40 40),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3412,Z7282,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z364 71),Z4716,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1210 96),(R Z5333 u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u107 Z2428 107),Z6812,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3594,Z7490,Z3594,Z3594⟩⟩,⟨⟨Z621,(R (R Z4842 u76 76) u100 100),Z621,Z621⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5504,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2643,Z6938,Z2643,Z2643⟩,⟨Z3806,Z7661,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4128 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z5066 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,Z5841,Z1905,Z1905⟩,⟨(R u57 Z3022 57),(R Z7158 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z267,Z4400,Z267,Z267⟩,⟨Z1075,(R Z5206 u90 90),Z1075,Z1075⟩,⟨(R u121 Z2126 121),Z6724,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,Z7337,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4754 u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),(R Z5371 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6850,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3649,(R Z7520 u52 52),Z3649,Z3649⟩⟩,⟨⟨Z654,(R Z4878 u76 76),Z654,Z654⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5549,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6995 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3860,Z7706,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4191 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z885,(R Z5094 u84 84),Z885,Z885⟩,⟨Z1951,(R Z6081 u40 40),Z1951,Z1951⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7204,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4494 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u118 Z1112 118),(R Z5254 u100 100),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6746 u52 52),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3506,Z7405,Z3506,Z3506⟩⟩,⟨⟨Z462,(R Z4778 u76 76),Z462,Z462⟩,⟨Z1381,(R Z5410 u90 90),Z1381,Z1381⟩,⟨(R u57 Z2524 57),(R Z6881 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3708,(R Z7578 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z707 7),(R Z4919 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5661 u100 100),Z1706,Z1706⟩,⟨(R Z2771 u125 125),Z7047,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3899,(R (R Z7743 u28 28) u40 40),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4256 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z956,(R (R Z5133 u84 84) u100 100),Z956,Z956⟩,⟨(R u7 Z1997 7),(R Z6363 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3353,(R Z7250 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z328 71),Z4624,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z5301,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2318 u46 46),Z6782,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3546,(R (R Z7448 u28 28) u40 40),Z3546,Z3546⟩⟩,⟨⟨Z531,(R Z4805 u76 76),Z531,Z531⟩,⟨Z1490,Z5460,Z1490,Z1490⟩,⟨(R u118 Z2587 118),(R Z6899 u52 52),(R u118 Z2587 118),(R u118 Z2587 118)⟩,⟨Z3762,Z7609,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z746 71),Z4958,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,(R Z5696 u100 100),Z1756,Z1756⟩,⟨(R u127 Z2865 127),Z7074,(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨(R Z3996 u76 76),Z7773,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4074 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z804 96),Z5037,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z5772,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2946 57),(R Z7123 u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4344,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5176 u84 84),Z1044,Z1044⟩,⟨(R u57 Z2089 57),(R Z6653 u40 40),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3424,(R Z7297 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z368 71),(R Z4736 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R (R Z5352 u90 90) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2432 107),Z6823,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3608,(R Z7496 u40 40),Z3608,Z3608⟩⟩,⟨⟨Z629,(R (R Z4847 u76 76) u100 100),Z629,Z629⟩,⟨Z1591,(R Z5525 u100 100),Z1591,Z1591⟩,⟨Z2651,(R Z6949 u28 28),Z2651,Z2651⟩,⟨Z3824,(R Z7673 u40 40),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4142 u84 84) u100 100),Z35,Z35⟩,⟨(R u65 Z854 65),(R (R Z5074 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z5855,Z1919,Z1919⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7165 u40 40) u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z271,Z4416,Z271,Z271⟩,⟨Z1082,Z5218,Z1082,Z1082⟩,⟨(R (R Z2157 u44 44) u46 46),Z6731,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3458,(R Z7356 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4760 u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,(R Z5378 u90 90),Z1355,Z1355⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z6858 u40 40),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3658,(R (R Z7529 u28 28) u52 52),Z3658,Z3658⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4887 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5566,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2719,Z7010,Z2719,Z2719⟩,⟨Z3864,(R Z7713 u40 40),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4200,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z913 u84 84),(R Z5100 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,(R Z6151 u40 40),Z1957,Z1957⟩,⟨Z3318,(R Z7210 u40 40),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z315 7),Z4530,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u118 Z1121 118),Z5269,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u107 Z2230 107),(R Z6754 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3517,Z7416,Z3517,Z3517⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4785 u76 76) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1392 u123 123),Z5425,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u121 Z2542 121),Z6886,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3715,Z7587,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z716 7),Z4930,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1717,(R Z5667 u100 100),Z1717,Z1717⟩,⟨(R u126 (R u118 Z2815 118) 126),Z7054,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩,⟨Z3931,(R Z7748 u28 28),Z3931,Z3931⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4267 u90 90) u100 100),Z156,Z156⟩,⟨(R Z967 u84 84),(R Z5140 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2013 71),(R Z6409 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3372,Z7259,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z332 71),Z4636,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R (R Z5315 u90 90) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2334,(R Z6788 u40 40),Z2334,Z2334⟩,⟨Z3564,Z7462,Z3564,Z3564⟩⟩,⟨⟨Z548,(R (R Z4814 u76 76) u100 100),Z548,Z548⟩,⟨(R (R Z1498 u94 94) u125 125),Z5469,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u118 Z2599 118),Z6906,(R u118 Z2599 118),(R u118 Z2599 118)⟩,⟨Z3776,Z7620,Z3776,Z3776⟩⟩,⟨⟨Z754,Z4964,Z754,Z754⟩,⟨(R Z1761 u100 100),Z5715,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2874 u120 120),(R Z7080 u52 52),(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R Z4010 u76 76),Z7784,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4100,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z5049,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1876,Z5817,Z1876,Z1876⟩,⟨(R u121 Z2962 121),Z7139,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4364,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R Z5188 u84 84),Z1051,Z1051⟩,⟨(R u57 Z2102 57),(R (R Z6681 u40 40) u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3430,Z7308,Z3430,Z3430⟩⟩,⟨⟨Z387,(R Z4743 u76 76),Z387,Z387⟩,⟨(R u121 Z1274 121),(R (R Z5357 u90 90) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2438 107),(R Z6837 u52 52),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3613,Z7506,Z3613,Z3613⟩⟩,⟨⟨Z644,(R Z4853 u76 76),Z644,Z644⟩,⟨(R u127 Z1597 127),(R Z5530 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2660 u123 123),(R Z6961 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3829,(R Z7688 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4160 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z866,(R (R Z5080 u84 84) u90 90),Z866,Z866⟩,⟨Z1923,Z6007,Z1923,Z1923⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z7182,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z288,(R Z4476 u100 100),Z288,Z288⟩,⟨(R (R Z1100 u30 30) u54 54),Z5229,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 Z2164 108),Z6735,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3472,Z7371,Z3472,Z3472⟩⟩,⟨⟨Z436,(R (R Z4764 u76 76) u84 84),Z436,Z436⟩,⟨(R Z1364 u28 28),(R Z5393 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2498 108),(R Z6867 u52 52),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3668,Z7546,Z3668,Z3668⟩⟩,⟨⟨Z680,(R Z4899 u76 76),Z680,Z680⟩,⟨(R u65 Z1689 65),Z5575,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2743 u54 54),(R Z7020 u52 52),(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3874,(R Z7721 u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4227,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z919,(R Z5109 u84 84),Z919,Z919⟩,⟨(R u118 Z1969 118),Z6247,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3323,Z7221,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z319 71),Z4548,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z5275,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6761,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3524,Z7428,Z3524,Z3524⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4791 u76 76) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1447,(R Z5446 u100 100),Z1447,Z1447⟩,⟨(R u121 Z2550 121),Z6890,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3738,(R Z7591 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z723 7),(R Z4937 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R Z5681 u100 100),Z1726,Z1726⟩,⟨Z2825,Z7062,Z2825,Z2825⟩,⟨(R Z3976 u76 76),(R (R Z7754 u28 28) u40 40),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z162,(R Z4288 u90 90),Z162,Z162⟩,⟨Z973,(R Z5146 u84 84),Z973,Z973⟩,⟨(R u71 Z2021 71),(R Z6443 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3378,Z7269,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z336 7),Z4666,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5320 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6794,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3570,Z7468,Z3570,Z3570⟩⟩,⟨⟨Z599,(R Z4819 u76 76),Z599,Z599⟩,⟨(R (R Z1577 u32 32) u63 63),Z5484,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2613,Z6918,Z2613,Z2613⟩,⟨Z3783,Z7637,Z3783,Z3783⟩⟩,⟨⟨Z776,(R Z4992 u100 100),Z776,Z776⟩,⟨Z1766,Z5730,Z1766,Z1766⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R Z7085 u28 28),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩,⟨(R Z4022 u76 76),(R Z7801 u52 52),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33192 ok33192)
